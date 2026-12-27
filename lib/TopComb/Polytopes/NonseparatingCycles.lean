module

public import TopComb.Planar.DeltaWyeConnectivity
public import TopComb.Polytopes.PolygonTypes
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

/-!
# Chordless cycles that do not separate a graph

* `TopComb.IsNonseparatingInducedCycle G S`: the set `S` of vertices of `G` spans a cycle without
  chords, and the graph without these vertices is connected (or empty). In terms of neighbors:
  `TopComb.isNonseparatingInducedCycle_iff`; invariance under isomorphisms:
  `TopComb.isNonseparatingInducedCycle_image_iff`.
* `TopComb.IsNonseparatingInducedCycle.eq_of_subset`: a set of vertices in which every vertex has
  two neighbors is the whole cycle if it is contained in the cycle.
* `TopComb.forall_disjoint_or_disjoint_of_cycles`: for a family of chordless nonseparating cycles
  like the boundaries of the regions of a convex drawing, no cycle of the family meets both sides of
  a separation of order at most two.
* `TopComb.exists_mulVec_eq_of_card`: an exactness criterion for two matrices over a field with
  product zero. For the incidence matrices of a cell decomposition of the sphere, over the field
  with two elements, it says that every cycle is a sum of boundaries of regions.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932), 150–168.
* G. M. Ziegler, *Lectures on Polytopes*, Section 4.1.
-/

@[expose] public section

open Set Module

namespace TopComb

/-! ### Cycles -/

section Cycles

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}

/-- **Chordless nonseparating cycles**: the subgraph induced by `S` is a cycle with at least three
vertices, and the subgraph induced by the complement of `S` is connected or empty. -/
def IsNonseparatingInducedCycle (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ n, 3 ≤ n ∧ Nonempty (SimpleGraph.cycleGraph n ≃g G.induce S)) ∧ (G.induce Sᶜ).Preconnected

theorem ncard_neighborSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((SimpleGraph.cycleGraph n).neighborSet i).ncard = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  rw [← SimpleGraph.cycleGraph_degree_three_le (v := i), ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem connected_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
  have h (i : Fin (m + 3)) : (SimpleGraph.cycleGraph (m + 3)).Reachable 0 i :=
    ⟨(SimpleGraph.cycleGraph.cycle m).takeUntil i (SimpleGraph.cycleGraph.mem_support_cycle i)⟩
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

/-- The number of the neighbors in an induced subgraph. -/
theorem ncard_neighborSet_induce (v : S) :
    ((G.induce S).neighborSet v).ncard = (G.neighborSet v ∩ S).ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw, w.2⟩
  · rintro ⟨hw, hwS⟩
    exact ⟨⟨w, hwS⟩, hw, rfl⟩

/-- **Chordless nonseparating cycles in terms of neighbors.** -/
theorem isNonseparatingInducedCycle_iff [Finite V] : IsNonseparatingInducedCycle G S ↔
    (G.induce S).Connected ∧ (∀ v ∈ S, (G.neighborSet v ∩ S).ncard = 2) ∧
      (G.induce Sᶜ).Preconnected := by
  rw [IsNonseparatingInducedCycle, ← and_assoc]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, hn, ⟨e⟩⟩
    refine ⟨e.connected_iff.1 (connected_cycleGraph hn), fun v hv => ?_⟩
    rw [← ncard_neighborSet_induce ⟨v, hv⟩, ← ncard_neighborSet_cycleGraph hn (e.symm ⟨v, hv⟩),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.symm.mapNeighborSet ⟨v, hv⟩)
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := Polytopes.nonempty_iso_cycleGraph h1 fun v => by
      rw [ncard_neighborSet_induce]
      exact h2 v v.2
    exact ⟨_, h3, h4⟩

/-- An isomorphism of graphs restricts to induced subgraphs. -/
def induceImageIso (e : G ≃g H) (S : Set V) : G.induce S ≃g H.induce (e '' S) where
  toEquiv := e.toEquiv.image S
  map_rel_iff' := e.map_adj_iff

/-- **Isomorphisms preserve the chordless nonseparating cycles.** -/
theorem isNonseparatingInducedCycle_image_iff (e : G ≃g H) :
    IsNonseparatingInducedCycle H (e '' S) ↔ IsNonseparatingInducedCycle G S := by
  have h1 : (e '' S)ᶜ = e '' Sᶜ := (image_compl_eq e.bijective).symm
  rw [IsNonseparatingInducedCycle, IsNonseparatingInducedCycle, h1,
    ← (induceImageIso e Sᶜ).preconnected_iff]
  refine and_congr_left fun _ => exists_congr fun n => and_congr_right fun _ => ?_
  exact ⟨fun ⟨f⟩ => ⟨f.trans (induceImageIso e S).symm⟩, fun ⟨f⟩ => ⟨f.trans (induceImageIso e S)⟩⟩

/-- **A cycle contains no smaller cycle**: if every vertex of the nonempty set `T ⊆ S` has two
neighbors in `T`, where `S` spans a chordless cycle, then `T = S`. -/
theorem IsNonseparatingInducedCycle.eq_of_subset [Finite V] (h : IsNonseparatingInducedCycle G S)
    {T : Set V} (hTS : T ⊆ S) (hne : T.Nonempty)
    (hT : ∀ v ∈ T, 2 ≤ (G.neighborSet v ∩ T).ncard) : T = S := by
  obtain ⟨h1, h2, -⟩ := isNonseparatingInducedCycle_iff.1 h
  obtain ⟨t, ht⟩ := hne
  refine hTS.antisymm fun s hs => ?_
  have key {u v : S} (p : (G.induce S).Walk u v) : u.1 ∈ T → v.1 ∈ T := by
    induction p with
    | nil => exact id
    | @cons u v w huv _ ih =>
      refine fun hu => ih ?_
      have h3 : G.neighborSet u ∩ T = G.neighborSet u ∩ S :=
        eq_of_subset_of_ncard_le (inter_subset_inter_right _ hTS)
          ((h2 u u.2).trans_le (hT u hu)) (toFinite _)
      exact (h3.symm.subset ⟨huv, v.2⟩).2
  obtain ⟨p⟩ := h1.preconnected ⟨t, hTS ht⟩ ⟨s, hs⟩
  exact key p ht

/-- Cycles are 2-connected. -/
theorem isVertexConnected_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsVertexConnected 2 := by
  have hd := Polytopes.affineDim_regularPolygon hn
  have hP := Polytopes.isPolytope_regularPolygon n
  have hne : (Polytopes.regularPolygon n).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, Convex.affineDim_empty] at hd
    exact absurd hd (by decide)
  obtain ⟨-, ⟨e⟩⟩ := Polytopes.nonempty_graph_iso_cycleGraph hP hd
  have h := Polytopes.isVertexConnected_graph hP hne
  rw [hd] at h
  rw [Polytopes.ncard_extremePoints_regularPolygon] at e
  exact e.isVertexConnected_iff.1 h

variable {𝒦 : Set (Set V)}

/-- Let `𝒦` be a family of chordless cycles such that two of them have at most two common vertices
and every edge lies in two of them. Then every vertex of a cycle of the family has a neighbor
outside of the cycle. -/
theorem exists_adj_notMem_of_cycles [Finite V] (h1 : ∀ K ∈ 𝒦, IsNonseparatingInducedCycle G K)
    (h2 : ∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ≠ L → ∀ a ∈ K ∩ L, ∀ b ∈ K ∩ L, a ≠ b → ∀ x ∈ K ∩ L, x = a ∨ x = b)
    (h3 : ∀ a b, G.Adj a b → ∃ K ∈ 𝒦, ∃ L ∈ 𝒦, K ≠ L ∧ a ∈ K ∧ b ∈ K ∧ a ∈ L ∧ b ∈ L)
    {K : Set V} (hK : K ∈ 𝒦) {v : V} (hv : v ∈ K) : ∃ w ∉ K, G.Adj v w := by
  have hcard {K : Set V} (hK : K ∈ 𝒦) (hv : v ∈ K) :=
    (isNonseparatingInducedCycle_iff.1 (h1 K hK)).2.1 v hv
  obtain ⟨y, hy⟩ : (G.neighborSet v ∩ K).Nonempty := nonempty_of_ncard_ne_zero (by
    rw [hcard hK hv]
    decide)
  -- a second cycle of the family that contains the edge
  obtain ⟨L, hL, hLK, hvL, hyL⟩ : ∃ L ∈ 𝒦, L ≠ K ∧ v ∈ L ∧ y ∈ L := by
    obtain ⟨L, hL, L', hL', hne, h4, h5, h6, h7⟩ := h3 v y hy.1
    by_cases h : L = K
    · exact ⟨L', hL', fun h' => hne (h.trans h'.symm), h6, h7⟩
    · exact ⟨L, hL, h, h4, h5⟩
  obtain ⟨z, hz, hzy⟩ := exists_ne_of_one_lt_ncard
    ((by decide : 1 < 2).trans_eq (hcard hL hvL).symm) y
  refine ⟨z, fun hzK => ?_, hz.1⟩
  rcases h2 L hL K hK hLK v ⟨hvL, hv⟩ y ⟨hyL, hy.2⟩ hy.1.ne z ⟨hz.2, hzK⟩ with h | h
  · exact hz.1.ne h.symm
  · exact hzy h

/-- **Separations and families of cycles.** Let `𝒦` be a family of chordless nonseparating cycles
such that two of them have at most two common vertices and every edge lies in two of them. If at
most two vertices separate the sets `X` and `Y`, then no cycle of the family meets both `X`
and `Y`. -/
theorem forall_disjoint_or_disjoint_of_cycles [Finite V]
    (h1 : ∀ K ∈ 𝒦, IsNonseparatingInducedCycle G K)
    (h2 : ∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ≠ L → ∀ a ∈ K ∩ L, ∀ b ∈ K ∩ L, a ≠ b → ∀ x ∈ K ∩ L, x = a ∨ x = b)
    (h3 : ∀ a b, G.Adj a b → ∃ K ∈ 𝒦, ∃ L ∈ 𝒦, K ≠ L ∧ a ∈ K ∧ b ∈ K ∧ a ∈ L ∧ b ∈ L)
    {X Y : Set V} (hS : S.encard ≤ 2) (hXY : Disjoint X Y) (hXS : Disjoint X S)
    (hYS : Disjoint Y S) (hc : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ S) (hadj : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    {K : Set V} (hK : K ∈ 𝒦) : Disjoint K X ∨ Disjoint K Y := by
  by_contra! hcon
  obtain ⟨x, hxK, hxX⟩ := not_disjoint_iff.1 hcon.1
  obtain ⟨y, hyK, hyY⟩ := not_disjoint_iff.1 hcon.2
  -- the cycle contains the separating vertices
  have h4 : 2 ≤ (S ∩ K).encard := by
    by_contra! h
    obtain ⟨⟨n, hn, ⟨e⟩⟩, -⟩ := h1 K hK
    have h5 := mem_or_mem_of_isVertexConnected
      (e.isVertexConnected_iff.2 (isVertexConnected_cycleGraph hn)) (S := Subtype.val ⁻¹' S)
      (X := Subtype.val ⁻¹' X) (by
        rwa [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe, inter_comm])
      ⟨⟨x, hxK⟩, hxX⟩ (hXS.preimage _) (fun u hu w huw => by
        rcases hc w with h | h | h
        · exact Or.inl h
        · exact (hadj u hu w h huw).elim
        · exact Or.inr h) ⟨y, hyK⟩
    exact h5.elim (fun h => disjoint_left.1 hXY h hyY) fun h => disjoint_left.1 hYS hyY h
  have h5 : S ∩ K = S :=
    ((toFinite S).subset inter_subset_left).eq_of_subset_of_encard_le inter_subset_left
      (hS.trans h4)
  rw [inter_eq_left] at h5
  -- so the graph without the cycle meets both sides
  obtain ⟨u, huK, hxu⟩ := exists_adj_notMem_of_cycles h1 h2 h3 hK hxK
  obtain ⟨w, hwK, hyw⟩ := exists_adj_notMem_of_cycles h1 h2 h3 hK hyK
  have hu : u ∈ X := by
    rcases hc u with h | h | h
    exacts [h, (hadj x hxX u h hxu).elim, (huK (h5 h)).elim]
  have hw : w ∈ Y := by
    rcases hc w with h | h | h
    exacts [(hadj w h y hyY hyw.symm).elim, h, (hwK (h5 h)).elim]
  have h6 := mem_of_reachable ((h1 K hK).2 ⟨u, huK⟩ ⟨w, hwK⟩) (X := Subtype.val ⁻¹' X)
    (fun a ha b hab => by
      rcases hc b with h | h | h
      exacts [h, (hadj a ha b h hab).elim, (b.2 (h5 h)).elim]) hu
  exact disjoint_left.1 hXY h6 hw

end Cycles

/-! ### Exactness -/

private theorem finrank_ker_le_one {K ι X : Type*} [Field K] [Fintype ι] [AddCommGroup X]
    [Module K X] (L : (ι → K) →ₗ[K] X) (hL : ∀ f, L f = 0 → ∀ v w, f v = f w) :
    finrank K (LinearMap.ker L) ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact (Submodule.finrank_le _).trans (by simp)
  | inr h =>
    obtain ⟨i⟩ := h
    have h1 : LinearMap.ker L ≤ Submodule.span K {fun _ => 1} := fun f hf => by
      rw [Submodule.mem_span_singleton]
      exact ⟨f i, funext fun j => by simpa using hL f hf i j⟩
    exact (Submodule.finrank_mono h1).trans ((finrank_span_le_card _).trans (by simp))

/-- **Exactness by dimensions.** Let `M` and `N` be matrices over a field with `M N = 0`, such that
only constant vectors are annihilated by the transpose of `M` and by `N`. If the number of the
columns of `M` is at most the number of the rows of `M` plus the number of the columns of `N`
minus two, then every vector that is annihilated by `M` is a linear combination of the columns
of `N`. -/
theorem exists_mulVec_eq_of_card {K V E T : Type*} [Field K] [Fintype V] [Fintype E] [Fintype T]
    (M : Matrix V E K) (N : Matrix E T K) (hMN : M * N = 0)
    (hM : ∀ f, M.transpose.mulVec f = 0 → ∀ v w, f v = f w)
    (hN : ∀ f, N.mulVec f = 0 → ∀ s t, f s = f t)
    (hc : Fintype.card E + 2 ≤ Fintype.card V + Fintype.card T) {x : E → K}
    (hx : M.mulVec x = 0) : ∃ y, N.mulVec y = x := by
  have h1 := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  have h2 := N.mulVecLin.finrank_range_add_finrank_ker
  have h3 := M.mulVecLin.finrank_range_add_finrank_ker
  have h4 := finrank_ker_le_one M.transpose.mulVecLin hM
  have h5 := finrank_ker_le_one N.mulVecLin hN
  have h6 : finrank K (LinearMap.range M.transpose.mulVecLin) =
      finrank K (LinearMap.range M.mulVecLin) := M.rank_transpose
  rw [finrank_fintype_fun_eq_card] at h1 h2 h3
  have h7 : LinearMap.range N.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hMN, Matrix.zero_mulVec]
  have h8 := Submodule.eq_of_le_of_finrank_le h7 (by omega)
  have h9 : x ∈ LinearMap.ker M.mulVecLin := hx
  rw [← h8] at h9
  exact h9

end TopComb
