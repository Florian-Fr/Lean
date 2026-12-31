import RandomThresholds.PruningMetric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Tree-of-blocks terminal metric estimate. The block incidence graph is
a tree, and crossing edges are unique. We derive that crossing edges are
bridges and extend any internal block forest to an actual spanning tree.
No quotient-space geometric covering theorem is asserted. -/
namespace RandomThresholds.Pruning

open SimpleGraph

variable {V T : Type*} {G H : SimpleGraph V} {A : SimpleGraph T}

/-- Map walks to reachability while allowing edges inside a fiber to
collapse to a vertex. -/
theorem reachable_project (φ : V → T)
    (hmap : ∀ ⦃u v : V⦄, G.Adj u v → φ u = φ v ∨ A.Adj (φ u) (φ v))
    {u v : V} (h : G.Reachable u v) : A.Reachable (φ u) (φ v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨Walk.nil⟩
  | cons e p ih =>
    rcases hmap e with he|he
    · rwa [he]
    · exact he.reachable.trans ih

/-- A genuine crossing edge is a bridge when it is the unique edge
over its unordered pair of adjacent block labels in a tree. -/
theorem crossing_isBridge (φ : V → T) (hA : A.IsTree)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v → A.Adj (φ u) (φ v))
    (hunique : ∀ ⦃u v a b : V⦄, G.Adj u v → G.Adj a b →
      φ u ≠ φ v → φ u = φ a → φ v = φ b → u = a ∧ v = b)
    {u v : V} (huv : G.Adj u v) (hne : φ u ≠ φ v) :
    G.IsBridge s(u,v) := by
  apply isBridge_iff.mpr
  intro h
  have ha : A.IsBridge s(φ u,φ v) :=
    isAcyclic_iff_forall_adj_isBridge.mp hA.isAcyclic (hcross huv hne)
  apply isBridge_iff.mp ha
  apply reachable_project (G := G.deleteEdges {s(u,v)})
    (A := A.deleteEdges {s(φ u,φ v)}) φ _ h
  intro a b hab
  obtain ⟨habG,habne⟩ := deleteEdges_adj.mp hab
  by_cases hφ : φ a = φ b
  · exact Or.inl hφ
  · right
    refine deleteEdges_adj.mpr ⟨hcross habG hφ,?_⟩
    intro hm
    have he : s(φ a,φ b) = s(φ u,φ v) := Set.mem_singleton_iff.mp hm
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
    · obtain ⟨hu,hv⟩ := hunique huv habG hne ha.symm hb.symm
      exact habne (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr (Or.inl ⟨hu.symm,hv.symm⟩)))
    · obtain ⟨hu,hv⟩ := hunique huv habG.symm hne hb.symm ha.symm
      exact habne (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr (Or.inr ⟨hv.symm,hu.symm⟩)))

/-- Every spanning connected subgraph of G must retain all bridges. -/
theorem bridge_mem_spanning (h : H ≤ G) (hc : H.Connected)
    {u v : V} (hb : G.IsBridge s(u,v)) : H.Adj u v := by
  by_contra hnot
  have hle : H ≤ G.deleteEdges {s(u,v)} := by
    intro x y hxy
    refine deleteEdges_adj.mpr ⟨h hxy,?_⟩
    intro hm
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hnot hxy
    · exact hnot hxy.symm
  exact (isBridge_iff.mp hb) ((hc u v).mono hle)

/-- A short walk inside a forest retained by a spanning tree contains
the entire tree interval. Every vertex on the latter lies close to the
first endpoint in the original graph. -/
theorem interval_near_of_short_walk {S : SimpleGraph V} (hS : S.IsTree)
    (hSG : S ≤ G) (hHS : H ≤ S) {u v : V} (p : H.Walk u v)
    {K : ℕ} (hp : p.length ≤ K) {t : V} (ht : t ∈ treeInterval hS u v) :
    G.dist t u ≤ K := by
  let q := p.map (.ofLE hHS)
  have hq : q.length ≤ K := by simpa [q] using hp
  have hm := treeInterval_subset_walk hS q ht
  obtain ⟨q₁,q₂,heq⟩ := Walk.mem_support_iff_exists_append.mp hm
  have hlen : q₁.length + q₂.length ≤ K := by rwa [heq,Walk.length_append] at hq
  have hdist := G.dist_le (q₁.map (.ofLE hSG))
  rw [G.dist_comm]
  exact hdist.trans (by simpa using (show q₁.length ≤ K by omega))

/-- The terminal block graph admits an actual spanning tree with
uniform interval coverage, where the within-block forest has short
paths and all interblock edges lie over distinct tree edges. -/
theorem spanning_tree_interval_coverage (φ : V → T) (hA : A.IsTree)
    (hG : G.Connected) (hH : H.IsAcyclic) (hHG : H ≤ G)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v → A.Adj (φ u) (φ v))
    (hunique : ∀ ⦃u v a b : V⦄, G.Adj u v → G.Adj a b →
      φ u ≠ φ v → φ u = φ a → φ v = φ b → u = a ∧ v = b)
    (K : ℕ) (hshort : ∀ ⦃u v : V⦄, φ u = φ v → ∃ p : H.Walk u v, p.length ≤ K) :
    ∃ S : SimpleGraph V, ∃ hS : S.IsTree, S ≤ G ∧
      CoversIntervals hS id id G K := by
  obtain ⟨S,hHS,hSG,hS⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hHG hH
  refine ⟨S,hS,hSG,?_⟩
  intro u v huv t ht
  by_cases hsame : φ u = φ v
  · obtain ⟨p,hp⟩ := hshort hsame
    exact Or.inl (interval_near_of_short_walk hS hSG hHS p hp ht)
  · have hb := crossing_isBridge φ hA hcross hunique huv hsame
    have hs := bridge_mem_spanning hSG hS.connected hb
    have hm := treeInterval_subset_walk hS (Walk.cons hs Walk.nil) ht
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

/-- Once the terminal graph is supplied with such a spanning tree, any
sequence of inverse parallel collapses or shortcuts has the sharp additive
coverage bound and resulting vertexwise slim geodesic triangles. -/
theorem thin_triangle_after_block_forest_shortcuts
    (φ : V → T) (hA : A.IsTree) (Gseq : ℕ → SimpleGraph V)
    (hbase : Gseq 0 = G)
    (hconn : ∀ n, (Gseq n).Connected)
    (hmono : ∀ n, Gseq n ≤ Gseq (n+1))
    (hadd : ∀ n, ∀ ⦃u v : V⦄, (Gseq (n+1)).Adj u v → (Gseq n).Adj u v ∨
      ∃ z, (Gseq n).Adj u z ∧ (Gseq n).Adj z v)
    (hH : H.IsAcyclic) (hHG : H ≤ G)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v → A.Adj (φ u) (φ v))
    (hunique : ∀ ⦃u v a b : V⦄, G.Adj u v → G.Adj a b →
      φ u ≠ φ v → φ u = φ a → φ v = φ b → u = a ∧ v = b)
    (K D : ℕ) (hshort : ∀ ⦃u v : V⦄, φ u = φ v → ∃ p : H.Walk u v, p.length ≤ K)
    {x y z : V} (p : (Gseq D).Walk x y) (hp : p.length = (Gseq D).dist x y)
    (q : (Gseq D).Walk x z) (r : (Gseq D).Walk z y) {a : V} (ha : a ∈ p.support) :
    ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ (Gseq D).dist a b ≤ 3*(K+D) := by
  have hGc : G.Connected := hbase ▸ hconn 0
  obtain ⟨Sh,hS,_,hc⟩ := spanning_tree_interval_coverage φ hA hGc hH hHG hcross hunique K hshort
  have hcov : CoversIntervals hS id id (Gseq 0) K := hbase ▸ hc
  have hcov' := coversIntervals_iterate hS id id Gseq hconn hmono hadd hcov D
  exact shortcut_thin_triangle hS id id (Gseq D) (hconn D) (fun _ => rfl) hcov' p hp q r ha

section FiberForest

variable (φ : V → T)

abbrev Fiber (t : T) := {v : V // φ v = t}

/-- Union of independently chosen fiber graphs. Fibers are pairwise
disjoint as actual vertices, so this introduces no crossing edges. -/
def fiberUnion (S : ∀ t : T, SimpleGraph (Fiber φ t)) : SimpleGraph V where
  Adj u v := ∃ t : T, ∃ hu : φ u = t, ∃ hv : φ v = t, (S t).Adj ⟨u,hu⟩ ⟨v,hv⟩
  symm := ⟨fun {_u _v} h => by
    obtain ⟨t,hu,hv,h⟩ := h
    exact ⟨t,hv,hu,h.symm⟩⟩
  loopless := ⟨fun _ h => by
    obtain ⟨t,hu,hv,h⟩ := h
    exact (S t).irrefl h⟩

theorem fiberUnion_same (S : ∀ t : T, SimpleGraph (Fiber φ t))
    {u v : V} (h : (fiberUnion φ S).Adj u v) : φ u = φ v := by
  obtain ⟨t,hu,hv,_⟩ := h
  exact hu.trans hv.symm

theorem fiberUnion_adj_iff (S : ∀ t : T, SimpleGraph (Fiber φ t)) {t : T}
    {u v : Fiber φ t} : (fiberUnion φ S).Adj u.1 v.1 ↔ (S t).Adj u v := by
  constructor
  · rintro ⟨s,hu,hv,h⟩
    have hst : s = t := hu.symm.trans u.2
    cases hst
    exact h
  · intro h
    exact ⟨t,u.2,v.2,h⟩

/-- The actual fiber inclusion is a graph homomorphism. -/
abbrev fiberUnion_hom (S : ∀ t : T, SimpleGraph (Fiber φ t)) (t : T) :
    S t →g fiberUnion φ S where
  toFun := Subtype.val
  map_rel' := fun h => (fiberUnion_adj_iff φ S).mpr h

/-- A walk in the union remains in its starting fiber, even after
deleting a specified edge of that fiber; it lifts to the corresponding
edge-deleted fiber graph. -/
theorem fiberUnion_lift_deleted_walk (S : ∀ t : T, SimpleGraph (Fiber φ t)) {t : T}
    (a b : Fiber φ t) {x y : V}
    (w : ((fiberUnion φ S).deleteEdges {s(a.1,b.1)}).Walk x y) (hx : φ x = t) :
    ∃ hy : φ y = t, Nonempty (((S t).deleteEdges {s(a,b)}).Walk ⟨x,hx⟩ ⟨y,hy⟩) := by
  induction w with
  | nil => exact ⟨hx,⟨Walk.nil⟩⟩
  | @cons x z y h p ih =>
    obtain ⟨hG,hne⟩ := deleteEdges_adj.mp h
    have hz : φ z = t := (fiberUnion_same φ S hG).symm.trans hx
    obtain ⟨hy,⟨w⟩⟩ := ih hz
    have hAdj : (S t).Adj ⟨x,hx⟩ ⟨z,hz⟩ := (fiberUnion_adj_iff φ S).mp hG
    have hdel : ((S t).deleteEdges {s(a,b)}).Adj ⟨x,hx⟩ ⟨z,hz⟩ := by
      refine deleteEdges_adj.mpr ⟨hAdj,?_⟩
      intro hm
      have he := Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm)
      apply hne
      apply Set.mem_singleton_iff.mpr
      apply Sym2.eq_iff.mpr
      rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl ⟨congrArg Subtype.val h₁,congrArg Subtype.val h₂⟩
      · exact Or.inr ⟨congrArg Subtype.val h₁,congrArg Subtype.val h₂⟩
    exact ⟨hy,⟨Walk.cons hdel w⟩⟩

/-- Disjoint actual fiber trees form an acyclic graph, independently of
the number of fibers (which can be infinite in a universal cover). -/
theorem fiberUnion_acyclic (S : ∀ t : T, SimpleGraph (Fiber φ t))
    (hS : ∀ t, (S t).IsAcyclic) : (fiberUnion φ S).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  apply isBridge_iff.mpr
  rintro ⟨p⟩
  obtain ⟨t,hu,hv,hs⟩ := huv
  have hb := isAcyclic_iff_forall_adj_isBridge.mp (hS t) hs
  obtain ⟨hv',⟨q⟩⟩ := fiberUnion_lift_deleted_walk φ S ⟨u,hu⟩ ⟨v,hv⟩ p hu
  exact (isBridge_iff.mp hb) ⟨q⟩

/-- A fiber tree included in its induced original graph yields a
subgraph of the actual original graph after disjoint union. -/
theorem fiberUnion_le (S : ∀ t : T, SimpleGraph (Fiber φ t))
    (hS : ∀ t, S t ≤ G.induce {v : V | φ v = t}) : fiberUnion φ S ≤ G := by
  intro u v huv
  obtain ⟨t,hu,hv,h⟩ := huv
  exact hS t h

/-- A connected block with at most K+1 vertices has tree paths of length
at most K. This supplies the within-fiber short-walk assumption. -/
theorem fiberUnion_short (S : ∀ t : T, SimpleGraph (Fiber φ t))
    [∀ t, Finite (Fiber φ t)] (hS : ∀ t, (S t).Connected) (K : ℕ)
    (hK : ∀ t, Nat.card (Fiber φ t) ≤ K+1) :
    ∀ ⦃u v : V⦄, φ u = φ v →
      ∃ p : (fiberUnion φ S).Walk u v, p.length ≤ K := by
  intro u v huv
  let t := φ v
  obtain ⟨p,hp,hd⟩ := (hS t).exists_path_of_dist
    (⟨u,huv⟩ : Fiber φ t) ⟨v,rfl⟩
  have hlt := hp.length_lt_natCard
  let q : (fiberUnion φ S).Walk u v := p.map (fiberUnion_hom φ S t)
  have hq : q.length = p.length := Walk.length_map _ _
  exact ⟨q,by have hh := hK t; omega⟩

/-- Construct the actual internal forest by independently choosing
spanning trees of all finite connected fibers. -/
theorem exists_fiber_forest [∀ t, Finite (Fiber φ t)]
    (hconn : ∀ t, (G.induce {v : V | φ v = t}).Connected) (K : ℕ)
    (hK : ∀ t, Nat.card (Fiber φ t) ≤ K+1) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
      ∀ ⦃u v : V⦄, φ u = φ v → ∃ p : H.Walk u v, p.length ≤ K := by
  classical
  let S (t : T) := ((hconn t).exists_isTree_le).choose
  have hS (t : T) := ((hconn t).exists_isTree_le).choose_spec
  exact ⟨fiberUnion φ S, fiberUnion_le φ S (fun t => (hS t).1),
    fiberUnion_acyclic φ S (fun t => (hS t).2.isAcyclic),
    fiberUnion_short φ S (fun t => (hS t).2.connected) K hK⟩

/-- Spanning tree interval coverage for actual connected finite blocks
with bounded vertex count and unique interblock connector edges over
the incidence tree. -/
theorem spanning_tree_coverage_from_fibers [∀ t, Finite (Fiber φ t)]
    (hA : A.IsTree) (hG : G.Connected)
    (hconn : ∀ t, (G.induce {v : V | φ v = t}).Connected)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v → A.Adj (φ u) (φ v))
    (hunique : ∀ ⦃u v a b : V⦄, G.Adj u v → G.Adj a b →
      φ u ≠ φ v → φ u = φ a → φ v = φ b → u = a ∧ v = b)
    (K : ℕ) (hK : ∀ t, Nat.card (Fiber φ t) ≤ K+1) :
    ∃ S : SimpleGraph V, ∃ hS : S.IsTree, S ≤ G ∧ CoversIntervals hS id id G K := by
  obtain ⟨H,hHG,hH,hshort⟩ := exists_fiber_forest φ hconn K hK
  exact spanning_tree_interval_coverage φ hA hG hH hHG hcross hunique K hshort

end FiberForest

#print axioms reachable_project
#print axioms crossing_isBridge
#print axioms bridge_mem_spanning
#print axioms spanning_tree_interval_coverage
#print axioms thin_triangle_after_block_forest_shortcuts
#print axioms fiberUnion_acyclic
#print axioms exists_fiber_forest
#print axioms spanning_tree_coverage_from_fibers

end RandomThresholds.Pruning
