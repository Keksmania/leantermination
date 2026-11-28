import leantermination.Toolchain.SCC
import leantermination.Parsing.ITSParse
import Lean.Util.SCC

abbrev numNodes : Nat := 90000
abbrev blockSize : Nat := 39

private theorem mod_block_lt_numNodes (x : Nat) : x % blockSize < numNodes :=
  Nat.lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide)

private theorem le_foldl_max (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl Nat.max acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (Nat.max acc x))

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

private def matchesTarget (p : System.FilePath) (fileName target : String) : Bool :=
  if target.contains '/' || target.contains '\\' then
    let normPath := p.toString.replace "\\" "/"
    let normTarget := target.replace "\\" "/"
    normPath == normTarget || normPath.endsWith ("/" ++ normTarget)
  else
    fileName == target

partial def findAriFiles (dir : System.FilePath) (target : String) :
    IO (List System.FilePath) := do
  if !(← dir.pathExists) || !(← dir.isDir) then
    return []
  let entries ← dir.readDir
  let mut found : List System.FilePath := []
  for entry in entries do
    let p := entry.path
    if ← p.isDir then
      let sub ← findAriFiles p target
      found := found ++ sub
    else if matchesTarget p entry.fileName target then
      found := found ++ [p]
  return found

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

def resolveAriFile (query : String) : IO (Option System.FilePath) := do
  let direct : System.FilePath := query
  if (← direct.pathExists) && !(← direct.isDir) then
    return some direct
  let target := if query.endsWith ".ari" then query else query ++ ".ari"
  let searchRoots : List System.FilePath :=
    ["leantermination/Data/IntegerPrograms", "leantermination/Benchmarking"]
  let mut found : List System.FilePath := []
  for root in searchRoots do
    let hits ← findAriFiles root target
    found := found ++ hits
  match found with
  | [] => return none
  | [p] => return some p
  | p :: rest =>
    IO.println s!"Note: found {rest.length + 1} matches, using: {p}"
    return some p

def runSyntheticBenchmark : IO Unit := do
  let g := mkBigGraph numNodes blockSize
  let leanAdj : Array (List Nat) := g.out.map (·.map Fin.val)
  let baseVerts := List.range numNodes
  let iters := 20
  let mut warm := 0
  for i in [:3] do
    let s : Fin numNodes := ⟨i % blockSize, mod_block_lt_numNodes _⟩
    warm := warm + runOurScc g s + runLeanScc leanAdj (s.val :: baseVerts)
  let _ ← forceEval warm
  let mut ourNanos := 0
  let mut stdNanos := 0
  let mut ourSum := 0
  let mut stdSum := 0
  for i in [:iters] do
    if i % 2 == 0 then
      let seed0 ← IO.monoNanosNow
      let s0 : Fin numNodes := ⟨(seed0 ^^^ i) % blockSize, mod_block_lt_numNodes _⟩
      let _ ← forceEval s0.val
      let t0 ← IO.monoNanosNow
      let r0 ← forceEval (runOurScc g s0)
      let t1 ← IO.monoNanosNow
      ourSum := ourSum + r0
      ourNanos := ourNanos + (t1 - t0)
      let seed2 ← IO.monoNanosNow
      let verts2 := ((seed2 ^^^ i) % blockSize) :: baseVerts
      if verts2.isEmpty then IO.println ""
      let t2 ← IO.monoNanosNow
      let r2 ← forceEval (runLeanScc leanAdj verts2)
      let t3 ← IO.monoNanosNow
      stdSum := stdSum + r2
      stdNanos := stdNanos + (t3 - t2)
    else
      let seed2 ← IO.monoNanosNow
      let verts2 := ((seed2 ^^^ i) % blockSize) :: baseVerts
      if verts2.isEmpty then IO.println ""
      let t2 ← IO.monoNanosNow
      let r2 ← forceEval (runLeanScc leanAdj verts2)
      let t3 ← IO.monoNanosNow
      stdSum := stdSum + r2
      stdNanos := stdNanos + (t3 - t2)
      let seed0 ← IO.monoNanosNow
      let s0 : Fin numNodes := ⟨(seed0 ^^^ i) % blockSize, mod_block_lt_numNodes _⟩
      let _ ← forceEval s0.val
      let t0 ← IO.monoNanosNow
      let r0 ← forceEval (runOurScc g s0)
      let t1 ← IO.monoNanosNow
      ourSum := ourSum + r0
      ourNanos := ourNanos + (t1 - t0)
  let ourMs := ourNanos.toFloat / iters.toFloat / 1e6
  let stdMs := stdNanos.toFloat / iters.toFloat / 1e6
  IO.println s!"Our Algorithm T : {ourSum / iters} SCCs, avg {ourMs} ms/run"
  IO.println s!"Lean.SCC.scc    : {stdSum / iters} SCCs, avg {stdMs} ms/run"

def benchIpGraph (ip : IntegerProgram) (iters : Nat) :
    IO (Nat × Nat × Nat × Nat) := do
  let g := ip.toGraph
  let leanAdj : Array (List Nat) := g.out.map (·.map Fin.val)
  let hStart : ip.l₀ < ip.graphSize := by
    unfold IntegerProgram.graphSize
    exact Nat.lt_succ_of_le (le_foldl_max ip.locs ip.l₀)
  let start : Fin ip.graphSize := ⟨ip.l₀, hStart⟩
  let leanVerts := [ip.l₀]
  let mut warm := 0
  for _ in [:2] do
    warm := warm + runOurScc g start + runLeanScc leanAdj leanVerts
  let _ ← forceEval warm
  let mut ourNanos := 0
  let mut stdNanos := 0
  let mut ourSum := 0
  let mut stdSum := 0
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
  return (ourNanos, stdNanos, ourSum / iters, stdSum / iters)

def runAriBenchmark (query : String) : IO Unit := do
  let some path ← resolveAriFile query
    | IO.eprintln s!"Error: could not find .ari file matching '{query}'"
      return
  IO.println s!"Loading: {path}"
  let contents ← IO.FS.readFile path
  let some ip := parseITS contents
    | IO.eprintln s!"Error: parseITS failed on '{path}'"
      return
  let iters := 100
  IO.println s!"Parsed IP: {ip.locs.length} locs, {ip.edges.length} edges, l0={ip.l₀}"
  let (ourNanos, stdNanos, ourSccs, stdSccs) ← benchIpGraph ip iters
  let ourMs := ourNanos.toFloat / iters.toFloat / 1e6
  let stdMs := stdNanos.toFloat / iters.toFloat / 1e6
  IO.println s!"Our Algorithm T : {ourSccs} SCCs, avg {ourMs} ms/run ({iters} iters)"
  IO.println s!"Lean.SCC.scc    : {stdSccs} SCCs, avg {stdMs} ms/run ({iters} iters)"

def runAllAriBenchmarks : IO Unit := do
  let searchRoots : List System.FilePath :=
    ["leantermination/Data/IntegerPrograms", "leantermination/Benchmarking"]
  let mut allFiles : List System.FilePath := []
  for root in searchRoots do
    let files ← collectAllAriFiles root
    allFiles := allFiles ++ files
  let sorted := allFiles.toArray.qsort (·.toString < ·.toString)
  let iters := 20
  let mut okCount := 0
  let mut failedFiles : List System.FilePath := []
  let mut mismatchFiles : List (System.FilePath × Nat × Nat) := []
  let mut totalOurNanos := 0
  let mut totalStdNanos := 0
  for path in sorted do
    let contents ← IO.FS.readFile path
    match parseITS contents with
    | none =>
      failedFiles := failedFiles ++ [path]
    | some ip =>
      okCount := okCount + 1
      let (ourNanos, stdNanos, ourSccs, stdSccs) ← benchIpGraph ip iters
      totalOurNanos := totalOurNanos + ourNanos
      totalStdNanos := totalStdNanos + stdNanos
      if ourSccs != stdSccs then
        mismatchFiles := mismatchFiles ++ [(path, ourSccs, stdSccs)]
  if !failedFiles.isEmpty then
    IO.println s!"=== Failed to parse ({failedFiles.length}) ==="
    for path in failedFiles do
      IO.println s!"  {path}"
    IO.println ""
  if !mismatchFiles.isEmpty then
    IO.println s!"=== SCC mismatches ({mismatchFiles.length}) ==="
    for (path, o, s) in mismatchFiles do
      IO.println s!"  {path} (ours={o}, std={s})"
    IO.println ""
  let totalOurMs := totalOurNanos.toFloat / 1e6
  let totalStdMs := totalStdNanos.toFloat / 1e6
  let speedup := if totalOurNanos > 0 then totalStdMs / totalOurMs else 0.0
  IO.println "=== Summary (--all) ==="
  IO.println s!"Files total      : {sorted.size}"
  IO.println s!"Parsed OK        : {okCount}"
  IO.println s!"Parse failed     : {failedFiles.length}"
  IO.println s!"SCC mismatches   : {mismatchFiles.length}"
  IO.println s!"Total Our Alg T  : {totalOurMs} ms ({iters} iters/file)"
  IO.println s!"Total Lean.SCC   : {totalStdMs} ms ({iters} iters/file)"
  IO.println s!"Overall speedup  : {speedup}x"

def main (args : List String) : IO Unit := do
  match args with
  | [] => runSyntheticBenchmark
  | "--all" :: _ => runAllAriBenchmarks
  | query :: _ => runAriBenchmark query
