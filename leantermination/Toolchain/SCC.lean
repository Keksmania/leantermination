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

def previsit (v : Fin n) (T : TarjanState n) : TarjanState n :=
  let ⟨time, low, stack, sccs⟩ := T
  let t := time + 2
  ⟨t, low.setIfInBounds v.val t, stack, sccs⟩

def retreat (v w : Fin n) (T : TarjanState n) : TarjanState n :=
  let ⟨time, low, stack, sccs⟩ := T
  let wLow := low.getD w.val 0
  let vLow := low.getD v.val 0
  if wLow < vLow then
    ⟨time, low.setIfInBounds v.val (wLow ||| 1), stack, sccs⟩
  else
    ⟨time, low, stack, sccs⟩

def popFollowers (vLow : Nat) :
    List (Fin n) → Array Nat → List (Fin n) →
    List (Fin n) × Array Nat × List (Fin n)
  | [], low, comp => ([], low, comp)
  | x :: rest, low, comp =>
    if low.getD x.val 0 ≥ vLow then
      popFollowers vLow rest (low.setIfInBounds x.val (2 * n + 2)) (x :: comp)
    else
      (x :: rest, low, comp)

def postvisit (v : Fin n) (T : TarjanState n) : TarjanState n :=
  let ⟨time, low, stack, sccs⟩ := T
  let vLow := low.getD v.val 0
  if (vLow &&& 1) == 0 then
    let (rest, low_, comp) := popFollowers vLow stack low [v]
    ⟨time, low_.setIfInBounds v.val (2 * n + 2), rest, comp :: sccs⟩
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

def scc_alg (G : TarjanGraph n) (T : TarjanState n) (v : Fin n) : TarjanState n :=
  if T.low.getD v.val 0 == 0 then
    tarjanLoop G v (G.out.getD v.val []) [] (previsit v T)
  else
    T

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

/- turns given integerprogram into graph in O(V + E) -/
def toGraph : TarjanGraph ip.graphSize where
  out := Id.run do
    let mut adj : Array (List (Fin ip.graphSize)) := Array.replicate ip.graphSize []
    for t in ip.edges do
      if h : t.tgt < ip.graphSize then
        let tgtFin : Fin ip.graphSize := ⟨t.tgt, h⟩
        let oldNeighbors := adj.getD t.src []
        adj := adj.setIfInBounds t.src (tgtFin :: oldNeighbors)
    return adj

/- proof that a edge in IP is equal to arc in graph
  after IP is converted using toGraph -/
@[simp] lemma i_Edge_iff_g_Arc {v u : Fin ip.graphSize} :
    ip.Edge u v ↔ (ip.toGraph).Arc u v := by
  unfold toGraph TarjanGraph.Arc
  sorry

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
  simp_all

end IntegerProgram
