import leantermination.Toolchain.SCC
import leantermination.Parsing.ITSParse
import Lean.Util.SCC

structure BenchConfig where
  warmup : Bool := true
  interleave : Bool := true

private def parseFlags (args : List String) : BenchConfig :=
  args.foldl (fun cfg arg =>
    match arg with
    | "--no-warmup" | "--warmup=false" => { cfg with warmup := false }
    | "--warmup" | "--warmup=true" => { cfg with warmup := true }
    | "--no-interleave" | "--interleave=false" => { cfg with interleave := false }
    | "--interleave" | "--interleave=true" => { cfg with interleave := true }
    | _ => cfg) {}

def mkBigGraph (n bSize : Nat) : TarjanGraph n where
  out := Array.ofFn fun u : Fin n =>
    let b := u.val / bSize
    let nextInBlock := b * bSize + (u.val + 1) % bSize
    let nextBlock := (b + 1) * bSize
    let e1 : List (Fin n) :=
      if h1 : nextInBlock < n then [⟨nextInBlock, h1⟩] else []
    if h2 : u.val % bSize = bSize - 1 ∧ nextBlock < n then
      ⟨nextBlock, h2.2⟩ :: e1
    else
      e1

@[noinline] def runOurScc {n : Nat} (g : TarjanGraph n) (start : Fin n) : Nat :=
  (g.scc_alg ({} : TarjanState n) start).sccs.length

@[noinline] def runLeanScc (adj : Array (List Nat)) (verts : List Nat) : Nat :=
  (Lean.SCC.scc verts (fun u => adj.getD u [])).length

@[noinline] private def forceEval (x : Nat) : IO Nat :=
  if x == 999999999 then do
    IO.println ""
    pure x
  else
    pure x

partial def collectAllAriFiles (dir : System.FilePath) : IO (List System.FilePath) := do
  if !(← dir.pathExists) || !(← dir.isDir) then
    return []
  let entries ← dir.readDir
  let mut found : List System.FilePath := []
  for entry in entries do
    let p := entry.path
    if ← p.isDir then
      let sub ← collectAllAriFiles p
      found := found ++ sub
    else if entry.fileName.endsWith ".ari" then
      found := found ++ [p]
  return found

private def baseAriName (p : System.FilePath) : String :=
  let fname := p.fileName.getD p.toString
  if fname.endsWith ".ari" then (fname.dropEnd 4).toString else fname

def benchIpGraph (ip : IntegerProgram) (iters : Nat) (cfg : BenchConfig) :
    IO (Nat × Nat × Nat × Nat) := do
  let g := ip.toGraph
  let leanAdj : Array (List Nat) := g.out.map (·.map Fin.val)
  let start : Fin ip.graphSize := ⟨ip.l₀, sorry⟩
  let leanVerts := [ip.l₀]
  if cfg.warmup then
    let mut warm := 0
    for _ in [:2] do
      warm := warm + runOurScc g start + runLeanScc leanAdj leanVerts
    let _ ← forceEval warm
  let mut ourNanos := 0
  let mut stdNanos := 0
  let mut ourSum := 0
  let mut stdSum := 0
  if cfg.interleave then
    for i in [:iters] do
      if i % 2 == 0 then
        let t0 ← IO.monoNanosNow
        let r0 ← forceEval (runOurScc g start)
        let t1 ← IO.monoNanosNow
        ourSum := ourSum + r0
        ourNanos := ourNanos + (t1 - t0)
        let t2 ← IO.monoNanosNow
        let r2 ← forceEval (runLeanScc leanAdj leanVerts)
        let t3 ← IO.monoNanosNow
        stdSum := stdSum + r2
        stdNanos := stdNanos + (t3 - t2)
      else
        let t2 ← IO.monoNanosNow
        let r2 ← forceEval (runLeanScc leanAdj leanVerts)
        let t3 ← IO.monoNanosNow
        stdSum := stdSum + r2
        stdNanos := stdNanos + (t3 - t2)
        let t0 ← IO.monoNanosNow
        let r0 ← forceEval (runOurScc g start)
        let t1 ← IO.monoNanosNow
        ourSum := ourSum + r0
        ourNanos := ourNanos + (t1 - t0)
  else
    for _ in [:iters] do
      let t0 ← IO.monoNanosNow
      let r0 ← forceEval (runOurScc g start)
      let t1 ← IO.monoNanosNow
      ourSum := ourSum + r0
      ourNanos := ourNanos + (t1 - t0)
    for _ in [:iters] do
      let t2 ← IO.monoNanosNow
      let r2 ← forceEval (runLeanScc leanAdj leanVerts)
      let t3 ← IO.monoNanosNow
      stdSum := stdSum + r2
      stdNanos := stdNanos + (t3 - t2)
  return (ourNanos, stdNanos, ourSum / iters, stdSum / iters)

def runAllAriToCsv (outCsv : System.FilePath) (cfg : BenchConfig) : IO Unit := do
  let searchRoots : List System.FilePath :=
    ["leantermination/Data/IntegerPrograms", "leantermination/Benchmarking"]
  let mut allFiles : List System.FilePath := []
  for root in searchRoots do
    let files ← collectAllAriFiles root
    allFiles := allFiles ++ files
  let sorted := allFiles.toArray.qsort (·.toString < ·.toString)
  let iters := 20
  let mut rows : List String :=
    ["file,locs,edges,sccs_ours,sccs_std,ours_avg_ns,std_avg_ns,ours_avg_ms,std_avg_ms,diff_ms,speedup"]
  let mut seen : Std.HashMap String Nat := {}
  let mut okCount := 0
  let mut failCount := 0
  for path in sorted do
    let contents ← IO.FS.readFile path
    match parseITS contents with
    | none =>
      failCount := failCount + 1
    | some ip =>
      okCount := okCount + 1
      let base := baseAriName path
      let label := match seen.get? base with
        | none => base
        | some k => s!"{base}-{k}"
      seen := seen.insert base (match seen.get? base with | none => 1 | some k => k + 1)
      let (ourNanos, stdNanos, ourSccs, stdSccs) ← benchIpGraph ip iters cfg
      let ourAvgNs := ourNanos.toFloat / iters.toFloat
      let stdAvgNs := stdNanos.toFloat / iters.toFloat
      let ourMs := ourAvgNs / 1e6
      let stdMs := stdAvgNs / 1e6
      let diffMs := stdMs - ourMs
      let speedup := if ourNanos > 0 then stdAvgNs / ourAvgNs else 0.0
      let row :=
        s!"\"{label}\",{ip.locs.length},{ip.edges.length},{ourSccs},{stdSccs}," ++
        s!"{ourAvgNs},{stdAvgNs},{ourMs},{stdMs},{diffMs},{speedup}"
      rows := rows ++ [row]
  IO.FS.writeFile outCsv (String.intercalate "\n" rows ++ "\n")
  IO.println s!"Saved {outCsv} (parsed={okCount}, failed={failCount})"

def benchSyntheticCase (n bSize iters : Nat) (cfg : BenchConfig) :
    IO (Nat × Nat × Nat × Nat) := do
  let g := mkBigGraph n bSize
  let leanAdj : Array (List Nat) := g.out.map (·.map Fin.val)
  let effBlock := if bSize = 0 then 1 else min bSize n
  if cfg.warmup then
    let mut warm := 0
    for i in [:3] do
      let s : Fin n := ⟨i % effBlock, sorry⟩
      warm := warm + runOurScc g s + runLeanScc leanAdj [s.val]
    let _ ← forceEval warm
  let mut ourNanos := 0
  let mut stdNanos := 0
  let mut ourSum := 0
  let mut stdSum := 0
  if cfg.interleave then
    for i in [:iters] do
      if i % 2 == 0 then
        let seed0 ← IO.monoNanosNow
        let s0 : Fin n := ⟨(seed0 ^^^ i) % effBlock, sorry⟩
        let _ ← forceEval s0.val
        let t0 ← IO.monoNanosNow
        let r0 ← forceEval (runOurScc g s0)
        let t1 ← IO.monoNanosNow
        ourSum := ourSum + r0
        ourNanos := ourNanos + (t1 - t0)
        let seed2 ← IO.monoNanosNow
        let verts2 := [(seed2 ^^^ i) % effBlock]
        if verts2.isEmpty then IO.println ""
        let t2 ← IO.monoNanosNow
        let r2 ← forceEval (runLeanScc leanAdj verts2)
        let t3 ← IO.monoNanosNow
        stdSum := stdSum + r2
        stdNanos := stdNanos + (t3 - t2)
      else
        let seed2 ← IO.monoNanosNow
        let verts2 := [(seed2 ^^^ i) % effBlock]
        if verts2.isEmpty then IO.println ""
        let t2 ← IO.monoNanosNow
        let r2 ← forceEval (runLeanScc leanAdj verts2)
        let t3 ← IO.monoNanosNow
        stdSum := stdSum + r2
        stdNanos := stdNanos + (t3 - t2)
        let seed0 ← IO.monoNanosNow
        let s0 : Fin n := ⟨(seed0 ^^^ i) % effBlock, sorry⟩
        let _ ← forceEval s0.val
        let t0 ← IO.monoNanosNow
        let r0 ← forceEval (runOurScc g s0)
        let t1 ← IO.monoNanosNow
        ourSum := ourSum + r0
        ourNanos := ourNanos + (t1 - t0)
  else
    for i in [:iters] do
      let seed0 ← IO.monoNanosNow
      let s0 : Fin n := ⟨(seed0 ^^^ i) % effBlock, sorry⟩
      let _ ← forceEval s0.val
      let t0 ← IO.monoNanosNow
      let r0 ← forceEval (runOurScc g s0)
      let t1 ← IO.monoNanosNow
      ourSum := ourSum + r0
      ourNanos := ourNanos + (t1 - t0)
    for i in [:iters] do
      let seed2 ← IO.monoNanosNow
      let verts2 := [(seed2 ^^^ i) % effBlock]
      if verts2.isEmpty then IO.println ""
      let t2 ← IO.monoNanosNow
      let r2 ← forceEval (runLeanScc leanAdj verts2)
      let t3 ← IO.monoNanosNow
      stdSum := stdSum + r2
      stdNanos := stdNanos + (t3 - t2)
  return (ourNanos, stdNanos, ourSum / iters, stdSum / iters)

def runSyntheticGridToCsv (outCsv : System.FilePath) (cfg : BenchConfig) : IO Unit := do
  let nodeSizes : List Nat := [1000, 5000, 10000, 20000, 40000, 70000, 100000]
  let blockSizes : List Nat := [20, 40, 100, 1000]
  let iters := 20
  let mut rows : List String :=
    ["num_nodes,block_size,sccs_ours,sccs_std,ours_avg_ms,std_avg_ms,diff_ms,speedup"]
  for n in nodeSizes do
    for bSize in blockSizes do
      let (ourNanos, stdNanos, ourSccs, stdSccs) ← benchSyntheticCase n bSize iters cfg
      let ourMs := ourNanos.toFloat / iters.toFloat / 1e6
      let stdMs := stdNanos.toFloat / iters.toFloat / 1e6
      let diffMs := stdMs - ourMs
      let speedup := if ourNanos > 0 then stdMs / ourMs else 0.0
      let row :=
        s!"{n},{bSize},{ourSccs},{stdSccs},{ourMs},{stdMs},{diffMs},{speedup}"
      rows := rows ++ [row]
  IO.FS.writeFile outCsv (String.intercalate "\n" rows ++ "\n")
  IO.println s!"Saved {outCsv} (cases={nodeSizes.length * blockSizes.length})"

def main (args : List String) : IO Unit := do
  let cfg := parseFlags args
  runAllAriToCsv "leantermination/Benchmarking/ari_results.csv" cfg
  runSyntheticGridToCsv "leantermination/Benchmarking/synthetic_results.csv" cfg
