import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import leantermination.Datastructures.IntegerProgram

structure TarjanGraph (n : Nat) where
  out : Array (List (Fin n))

structure TarjanState (n : Nat) where
  time : Nat := 0
  low : Array Nat := Array.replicate n 0
  stack : List (Fin n) := []
  sccs : List (List (Fin n)) := []
deriving Inhabited

namespace TarjanGraph

variable {n : Nat}

/-- Arc u → v. -/
def Arc (G : TarjanGraph n) (u v : Fin n) : Prop :=
  if h : u.val < G.out.size then v ∈ G.out[u.val] else False

@[simp] lemma arc_lemma {G : TarjanGraph n} {u v : Fin n} :
    Arc G u v ↔ (if h : u.val < G.out.size then v ∈ G.out[u.val] else False) := by
  exact Eq.to_iff rfl

def Reachable (G : TarjanGraph n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen G.Arc

def SCC (G : TarjanGraph n) (u v : Fin n) : Prop :=
  G.Reachable u v ∧ G.Reachable v u

def succs (G : TarjanGraph n) (u : Fin n) : List (Fin n) :=
  G.out.getD u.val []

@[simp] lemma self_is_reachable {G : TarjanGraph n} {v : Fin n} : G.Reachable v v := by
  unfold Reachable
  exact Relation.ReflTransGen.refl

lemma succ_is_reachable {G : TarjanGraph n} {u v : Fin n} :
    v ∈ G.succs u → G.Reachable u v := by
  intro h
  unfold Reachable
  unfold succs Array.getD at h
  unfold Arc
  split at h
  · apply Relation.ReflTransGen.single
    simp_all
  · simp_all

/-- u->.. ->v->w -/
@[simp] lemma reachable_and_succ_imp_reachable {G : TarjanGraph n} {u v w : Fin n} :
    w ∈ G.succs v ∧ G.Reachable u v → G.Reachable u w := by
  intro h
  rcases h with ⟨h_succ, h_reach_uv⟩
  apply succ_is_reachable at h_succ
  unfold Reachable
  exact Relation.ReflTransGen.trans h_reach_uv h_succ

/-! Algorithm T (Tarjan & Zwick, 2022, simplified tarjan) -/

@[inline] def previsit (v : Fin n) (T : TarjanState n) : TarjanState n :=
  let ⟨time, low, stack, sccs⟩ := T
  let t := time + 2
  ⟨t, low.setIfInBounds v.val t, stack, sccs⟩

@[inline] def retreat (v w : Fin n) (T : TarjanState n) : TarjanState n :=
  let ⟨time, low, stack, sccs⟩ := T
  let wLow := low.getD w.val 0
  let vLow := low.getD v.val 0
  if wLow < vLow then
    ⟨time, low.setIfInBounds v.val (wLow ||| 1), stack, sccs⟩
  else
    ⟨time, low, stack, sccs⟩

@[inline] def popFollowers (vLow : Nat) :
    List (Fin n) → Array Nat → List (Fin n) →
    List (Fin n) × Array Nat × List (Fin n)
  | [], low, comp => ([], low, comp)
  | x :: rest, low, comp =>
    if low.getD x.val 0 ≥ vLow then
      popFollowers vLow rest (low.setIfInBounds x.val (2 * n + 2)) (x :: comp)
    else
      (x :: rest, low, comp)

@[inline] def postvisit (v : Fin n) (T : TarjanState n) : TarjanState n :=
  let ⟨time, low, stack, sccs⟩ := T
  let vLow := low.getD v.val 0
  if (vLow &&& 1) == 0 then
    let (rest, low', comp) := popFollowers vLow stack low [v]
    ⟨time, low'.setIfInBounds v.val (2 * n + 2), rest, comp :: sccs⟩
  else
    ⟨time, low, v :: stack, sccs⟩

partial def tarjanLoop (G : TarjanGraph n)
    (v : Fin n) (ws : List (Fin n))
    (dfsStack : List (Fin n × List (Fin n)))
    (T : TarjanState n) : TarjanState n :=
  match ws with
  | [] =>
    let T1 := postvisit v T
    match dfsStack with
    | [] => T1
    | (u, uRest) :: parentStack =>
      tarjanLoop G u uRest parentStack (retreat u v T1)
  | w :: rest =>
    if T.low.getD w.val 0 == 0 then
      tarjanLoop G w (G.out.getD w.val []) ((v, rest) :: dfsStack) (previsit w T)
    else
      tarjanLoop G v rest dfsStack (retreat v w T)

@[inline] private def popFollowersArr (inf vLow : Nat)
    (fStack : Array (Fin n)) (low : Array Nat) (h_low : low.size = n)
    (comp : List (Fin n)) :
    Array (Fin n) × { l : Array Nat // l.size = n } × List (Fin n) :=
  let rec go (fStack : Array (Fin n)) (low : Array Nat) (h_low : low.size = n)
      (comp : List (Fin n)) :
      Array (Fin n) × { l : Array Nat // l.size = n } × List (Fin n) :=
    if h : 0 < fStack.size then
      let x := fStack[fStack.size - 1]
      if low[x.val]'(by rw [h_low]; exact x.isLt) ≥ vLow then
        let fStack' := fStack.pop
        let low' := low.set x.val inf (by rw [h_low]; exact x.isLt)
        have h_low' : low'.size = n := by dsimp only [low']; rw [Array.size_set, h_low]
        go fStack' low' h_low' (x :: comp)
      else
        (fStack, ⟨low, h_low⟩, comp)
    else
      (fStack, ⟨low, h_low⟩, comp)
  termination_by fStack.size
  decreasing_by
    simp only [Array.size_pop]
    exact Nat.sub_lt h (by decide)
  go fStack low h_low comp

@[inline] private def flushArray (inf : Nat) (arr : Array (Fin n))
    (low : Array Nat) (h_low : low.size = n) (comp : List (Fin n)) :
    { l : Array Nat // l.size = n } × List (Fin n) :=
  let rec go (arr : Array (Fin n)) (low : Array Nat) (h_low : low.size = n)
      (comp : List (Fin n)) : { l : Array Nat // l.size = n } × List (Fin n) :=
    if h : 0 < arr.size then
      let x := arr[arr.size - 1]
      let arr' := arr.pop
      let low' := low.set x.val inf (by rw [h_low]; exact x.isLt)
      have h_low' : low'.size = n := by dsimp only [low']; rw [Array.size_set, h_low]
      go arr' low' h_low' (x :: comp)
    else
      (⟨low, h_low⟩, comp)
  termination_by arr.size
  decreasing_by
    simp only [Array.size_pop]
    exact Nat.sub_lt h (by decide)
  go arr low h_low comp

partial def tarjanLoopFast (G : TarjanGraph n) (inf startTime : Nat)
    (v : Fin n) (ws : List (Fin n))
    (dfsV : Array (Fin n)) (dfsWs : Array (List (Fin n))) (h_dfs : dfsV.size = dfsWs.size)
    (time : Nat) (low : Array Nat) (h_low : low.size = n)
    (fStack : Array (Fin n)) (sccs : List (List (Fin n))) : TarjanState n :=
  match ws with
  | [] =>
    let vLow := low[v.val]'(by rw [h_low]; exact v.isLt)
    if (vLow &&& 1) == 0 then
      let (fStack', ⟨low1, h_low1⟩, comp) := popFollowersArr inf vLow fStack low h_low [v]
      let low2 := low1.set v.val inf (by rw [h_low1]; exact v.isLt)
      have h_low2 : low2.size = n := by dsimp only [low2]; rw [Array.size_set, h_low1]
      let sccs' := comp :: sccs
      if h_nonempty : 0 < dfsV.size then
        let u := dfsV[dfsV.size - 1]
        let uRest := dfsWs[dfsWs.size - 1]'(by
          rw [← h_dfs]; exact Nat.sub_lt h_nonempty (by decide))
        let dfsV' := dfsV.pop
        let dfsWs' := dfsWs.pop
        have h_dfs' : dfsV'.size = dfsWs'.size := by
          dsimp only [dfsV', dfsWs']; rw [Array.size_pop, Array.size_pop, h_dfs]
        tarjanLoopFast G inf startTime u uRest dfsV' dfsWs' h_dfs' time low2 h_low2 fStack' sccs'
      else
        ⟨time, low2, fStack'.toList.reverse, sccs'⟩
    else
      let fStack' := fStack.push v
      if h_nonempty : 0 < dfsV.size then
        let u := dfsV[dfsV.size - 1]
        let uRest := dfsWs[dfsWs.size - 1]'(by
          rw [← h_dfs]; exact Nat.sub_lt h_nonempty (by decide))
        let dfsV' := dfsV.pop
        let dfsWs' := dfsWs.pop
        have h_dfs' : dfsV'.size = dfsWs'.size := by
          dsimp only [dfsV', dfsWs']; rw [Array.size_pop, Array.size_pop, h_dfs]
        let uLow := low[u.val]'(by rw [h_low]; exact u.isLt)
        if vLow < uLow then
          let newULow := vLow ||| 1
          let low' := low.set u.val newULow (by rw [h_low]; exact u.isLt)
          have h_low' : low'.size = n := by dsimp only [low']; rw [Array.size_set, h_low]
          if startTime == 2 && time == 2 * n && (newULow >>> 1) == 1 then
            let (⟨low1, h_low1⟩, comp1) := flushArray inf fStack' low' h_low' [u]
            let (⟨low2, _⟩, comp2) := flushArray inf dfsV' low1 h_low1 comp1
            ⟨time, low2, [], comp2 :: sccs⟩
          else
            tarjanLoopFast G inf startTime u uRest dfsV' dfsWs' h_dfs' time low' h_low'
              fStack' sccs
        else
          tarjanLoopFast G inf startTime u uRest dfsV' dfsWs' h_dfs' time low h_low
            fStack' sccs
      else
        ⟨time, low, fStack'.toList.reverse, sccs⟩
  | w :: rest =>
    let wLow := low[w.val]'(by rw [h_low]; exact w.isLt)
    if wLow == 0 then
      let time' := time + 2
      let low' := low.set w.val time' (by rw [h_low]; exact w.isLt)
      have h_low' : low'.size = n := by dsimp only [low']; rw [Array.size_set, h_low]
      let dfsV' := dfsV.push v
      let dfsWs' := dfsWs.push rest
      have h_dfs' : dfsV'.size = dfsWs'.size := by
        dsimp only [dfsV', dfsWs']; rw [Array.size_push, Array.size_push, h_dfs]
      tarjanLoopFast G inf startTime w (G.out.getD w.val []) dfsV' dfsWs' h_dfs'
        time' low' h_low' fStack sccs
    else
      let vLow := low[v.val]'(by rw [h_low]; exact v.isLt)
      if wLow < vLow then
        let newVLow := wLow ||| 1
        let low' := low.set v.val newVLow (by rw [h_low]; exact v.isLt)
        have h_low' : low'.size = n := by dsimp only [low']; rw [Array.size_set, h_low]
        if startTime == 2 && time == 2 * n && (newVLow >>> 1) == 1 then
          let (⟨low1, h_low1⟩, comp1) := flushArray inf fStack low' h_low' [v]
          let (⟨low2, _⟩, comp2) := flushArray inf dfsV low1 h_low1 comp1
          ⟨time, low2, [], comp2 :: sccs⟩
        else
          tarjanLoopFast G inf startTime v rest dfsV dfsWs h_dfs time low' h_low' fStack sccs
      else
        tarjanLoopFast G inf startTime v rest dfsV dfsWs h_dfs time low h_low fStack sccs

def scc_alg (G : TarjanGraph n) (T : TarjanState n) (v : Fin n) : TarjanState n :=
  let ⟨time, low, stack, sccs⟩ := T
  if h_low : low.size = n then
    if low[v.val]'(by rw [h_low]; exact v.isLt) == 0 then
      let startTime := time + 2
      let low0 := low.set v.val startTime (by rw [h_low]; exact v.isLt)
      have h_low0 : low0.size = n := by dsimp only [low0]; rw [Array.size_set, h_low]
      let dfsV0 : Array (Fin n) := Array.emptyWithCapacity 64
      let dfsWs0 : Array (List (Fin n)) := Array.emptyWithCapacity 64
      let fStack0 : Array (Fin n) := stack.reverse.toArray
      tarjanLoopFast G (2 * n + 2) startTime v (G.out.getD v.val [])
        dfsV0 dfsWs0 rfl startTime low0 h_low0 fStack0 sccs
    else
      ⟨time, low, stack, sccs⟩
  else
    ⟨time, low, stack, sccs⟩

/- two nodes in same component after alg => two nodes in same scc -/
lemma scc_alg_imp_SCC {G : TarjanGraph n} {u v : Fin n} :
    (∃ component ∈ (scc_alg G ({} : TarjanState n) u).sccs,
      u ∈ component ∧ v ∈ component) → G.SCC u v := by
  intro h
  sorry

/- two nodes in same scc => two nodes in same component after alg -/
lemma SCC_imp_scc_alg {G : TarjanGraph n} {u v : Fin n} :
    G.SCC u v → (∃ component ∈ (scc_alg G ({} : TarjanState n) u).sccs,
      u ∈ component ∧ v ∈ component) := by
  intro h
  sorry

/- proof that two nodes beeing in same scc
  is equal to two nodes being part of same component afer scc alg -/
theorem scc_alg_iff_SCC {G : TarjanGraph n} {u v : Fin n} :
    (∃ component ∈ (scc_alg G ({} : TarjanState n) u).sccs,
      u ∈ component ∧ v ∈ component) ↔ G.SCC u v := by
  constructor
  · exact fun a ↦ scc_alg_imp_SCC a
  · exact fun a ↦ SCC_imp_scc_alg a

end TarjanGraph

namespace IntegerProgram

variable (ip : IntegerProgram)

/-- u -> v (Prop) -/
def Edge {n : Nat} (u v : Fin n) : Prop :=
  ∃ t ∈ ip.edges, t.src = u.val ∧ t.tgt = v.val

def Reachable {n : Nat} (u v : Fin n) : Prop :=
  Relation.ReflTransGen (ip.Edge) u v

/-- def of SCC for IP, through reachability u -> v, v -> u -/
def SCC {n : Nat} (u v : Fin n) : Prop :=
  u.val ∈ ip.locs ∧ v.val ∈ ip.locs ∧
    ip.Reachable u v ∧ ip.Reachable v u

/-- The max value of all location indices. -/
def graphSize : Nat :=
  ip.locs.foldl Nat.max ip.l₀ + 1

/-- u -> v (Bool) -/
def hasEdge {n : Nat} (u v : Fin n) : Bool :=
  ip.edges.any fun t => decide (t.src = u.val ∧ t.tgt = v.val)

private lemma le_foldl_max (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl Nat.max acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (Nat.max acc x))

private lemma mem_le_foldl_max {xs : List Nat} {acc x : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl Nat.max acc := by
  induction xs generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h_mem
    · exact Nat.le_trans (Nat.le_max_right acc x) (le_foldl_max ys (Nat.max acc x))
    · exact ih h_mem

private def addEdgesAux (n : Nat) (edges : List Transition)
    (acc : Array (List (Fin n))) (h_size : acc.size = n) :
    { a : Array (List (Fin n)) // a.size = n } :=
  match edges with
  | [] => ⟨acc, h_size⟩
  | t :: rest =>
    if h : t.src < n ∧ t.tgt < n then
      let tgtFin : Fin n := ⟨t.tgt, h.2⟩
      let cur := acc[t.src]'(by rw [h_size]; exact h.1)
      let acc' := acc.set t.src (tgtFin :: cur) (by rw [h_size]; exact h.1)
      have h_size' : acc'.size = n := by dsimp only [acc']; rw [Array.size_set, h_size]
      addEdgesAux n rest acc' h_size'
    else
      addEdgesAux n rest acc h_size

private lemma mem_addEdgesAux {n : Nat} (edges : List Transition)
    (acc : Array (List (Fin n))) (h_size : acc.size = n)
    (h_bounds : ∀ t ∈ edges, t.src < n ∧ t.tgt < n) (u v : Fin n) :
    v ∈ (addEdgesAux n edges acc h_size).1[u.val]'(by
      rw [(addEdgesAux n edges acc h_size).2]
      exact u.isLt) ↔
    v ∈ acc[u.val]'(by rw [h_size]; exact u.isLt) ∨
      ∃ t ∈ edges, t.src = u.val ∧ t.tgt = v.val := by
  sorry

/- turns given integerprogram into graph in O(V + E) -/
def toGraph : TarjanGraph ip.graphSize where
  out := (addEdgesAux ip.graphSize ip.edges
    (Array.replicate ip.graphSize []) Array.size_replicate).1

/- proof that a edge in IP is equal to arc in graph
  after IP is converted using toGraph -/
@[simp] lemma i_Edge_iff_g_Arc {v u : Fin ip.graphSize} :
    ip.Edge u v ↔ (ip.toGraph).Arc u v := by
  unfold toGraph TarjanGraph.Arc
  have h_size : (addEdgesAux ip.graphSize ip.edges
      (Array.replicate ip.graphSize []) Array.size_replicate).1.size = ip.graphSize :=
    (addEdgesAux _ _ _ _).2
  have hu : u.val < (addEdgesAux ip.graphSize ip.edges
      (Array.replicate ip.graphSize []) Array.size_replicate).1.size := by
    rw [h_size]
    exact u.isLt
  simp only [hu, ↓reduceDIte]
  have h_bounds : ∀ t ∈ ip.edges, t.src < ip.graphSize ∧ t.tgt < ip.graphSize := by
    intro t ht
    have h_locs := ip.h_edges t ht
    exact ⟨Nat.lt_succ_of_le (mem_le_foldl_max h_locs.1),
           Nat.lt_succ_of_le (mem_le_foldl_max h_locs.2)⟩
  rw [mem_addEdgesAux ip.edges _ _ h_bounds u v]
  simp only [Array.getElem_replicate, List.not_mem_nil, false_or]
  rfl

/- proof that Reachable u v in IP is equal
  Reachable u v in graph after IP is converted using toGraph -/
@[simp] lemma i_reachable_iff_g_reachable {v u : Fin ip.graphSize} :
    ip.Reachable u v ↔ (ip.toGraph).Reachable u v := by
  unfold Reachable TarjanGraph.Reachable
  constructor
  · intro h
    refine Relation.ReflTransGen.mono (fun _ _ hab => ?_) h
    exact Iff.mp (i_Edge_iff_g_Arc ip) hab
  · intro h
    refine Relation.ReflTransGen.mono (fun _ _ hab => ?_) h
    exact Iff.mpr (i_Edge_iff_g_Arc ip) hab

/- proof that scc in IP is equal to scc
  in graph after converting ip to graph -/
theorem scc_iff_toGraph
    (u v : Fin ip.graphSize)
    (hu : u.val ∈ ip.locs)
    (hv : v.val ∈ ip.locs) :
    ip.SCC u v ↔ (ip.toGraph).SCC u v := by
  unfold SCC TarjanGraph.SCC
  simp only [hu, hv, i_reachable_iff_g_reachable, true_and]

end IntegerProgram
