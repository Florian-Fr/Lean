module

public import TopComb.Dimension.FiniteOrbit

/-!
# Free covers with small frontiers

For the topological comparison argument of Kushkuley and Balanov, Chapter 2, choose
finitely many open sets whose translates cover a compact free locus. The translates
of each single set are pairwise disjoint. The dimension bound for the union of all
translated frontiers follows from the finite closed sum theorem.
-/

@[expose] public section

open Set Pointwise Topology Filter TopologicalSpace

namespace TopComb

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {K : Set X} {n : ℕ}

/-- A free point has a neighborhood disjoint from its nonidentity translates. -/
theorem exists_free_neighborhood_of_finite {x : X} (hf : ∀ g : G, g • x = x → g = 1) :
    ∃ W ∈ 𝓝 x, ∀ (g : G) y, y ∈ W → g • y ∈ W → g = 1 := by
  let T := {g : G // g ≠ 1}
  choose U V hU hV hd using fun g : T => t2_separation_nhds (fun h => g.2 (hf g h))
  let W := ⋂ g : T, ((g.val • ·) ⁻¹' U g) ∩ V g
  have hw : W ∈ 𝓝 x := iInter_mem.mpr fun g => inter_mem
    ((continuous_const_smul g.val).continuousAt (hU g)) (hV g)
  refine ⟨W, hw, fun g y hy hgy => ?_⟩
  by_contra hg
  exact disjoint_left.mp (hd ⟨g, hg⟩)
    (mem_iInter.mp hy ⟨g, hg⟩).1 (mem_iInter.mp hgy ⟨g, hg⟩).2

/-- Saturating a finite family of closed subsets of dimension at most n under a
finite group action preserves the dimension bound on their union. -/
theorem closed_dim_saturation_iUnion {ι : Type*} [Finite ι] {F : ι → Set X}
    (hc : ∀ i, IsClosed (F i)) (hd : ∀ i, HasCoveringDimLE (F i) n) :
    let B := ⋃ i, (univ : Set G) • F i
    IsClosed B ∧ (∀ g : G, ∀ x ∈ B, g • x ∈ B) ∧ HasCoveringDimLE B n := by
  let B := ⋃ i, (univ : Set G) • F i
  let V (p : ι × G) := (p.2⁻¹ • ·) ⁻¹' F p.1
  have hV (p) : IsClosed (V p) := (hc p.1).preimage (continuous_const_smul _)
  have hB : B = ⋃ p, V p := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, g, -, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(i, g), show g⁻¹ • g • y ∈ F i by simpa using hy⟩
    · intro hx
      obtain ⟨⟨i, g⟩, hy⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, g, mem_univ _, g⁻¹ • x, hy, smul_inv_smul _ _⟩
  have hcB : IsClosed B := by rw [hB]; exact isClosed_iUnion_of_finite hV
  refine ⟨hcB, ?_, ?_⟩
  · intro g x hx
    obtain ⟨i, a, -, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, g * a, mem_univ _, y, hy, mul_smul _ _ _⟩
  let W (p) : Set B := Subtype.val ⁻¹' V p
  have hW : (⋃ p, W p) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, hp⟩ := mem_iUnion.mp (show x.val ∈ ⋃ p, V p from hB ▸ x.2)
    exact mem_iUnion.mpr ⟨p, hp⟩
  refine hasCoveringDimLE_of_finite_closed_cover
    (fun p => (hV p).preimage continuous_subtype_val) hW fun p => ?_
  have he : IsEmbedding (fun x : W p => p.2⁻¹ • (x.val : X)) :=
    (Homeomorph.smul _).isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  exact (he.codRestrict (F p.1) (fun x => x.2)).hasCoveringDimLE (hd p.1)

/-- **Finite free cover with small frontier** (Kushkuley and Balanov, Chapter 2).
It suffices to have the local frontier dimension bound at points of the compact set. -/
theorem exists_free_cover_small_frontier (hk : IsCompact K)
    (hf : ∀ x ∈ K, ∀ g : G, g • x = x → g = 1)
    (hs : ∀ x ∈ K, ∀ W ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ W ∧
      HasCoveringDimLE (frontier U) n) :
    ∃ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) ∧
      (K ⊆ ⋃ i, (univ : Set G) • U i) ∧
      (∀ i (g : G) x, x ∈ U i → g • x ∈ U i → g = 1) ∧
      (let B := ⋃ i, (univ : Set G) • frontier (U i)
       IsClosed B ∧ (∀ g : G, ∀ x ∈ B, g • x ∈ B) ∧ HasCoveringDimLE B n) := by
  classical
  choose W hW hfree using fun x : K => exists_free_neighborhood_of_finite (hf x x.2)
  choose V ho hv hsub hd using fun x : K => hs x x.2 (W x) (hW x)
  obtain ⟨s, hcov⟩ := hk.elim_finite_subcover V ho fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hv _⟩
  let e := (Fintype.equivFin s).symm
  let U (i) := V (e i)
  refine ⟨_, U, fun i => ho _, ?_, ?_,
    closed_dim_saturation_iUnion (G := G) (F := fun i => frontier (U i))
      (fun _ => isClosed_frontier) (fun i => hd (e i))⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    have hm : x ∈ U i := by unfold U; rw [hi]; exact hxy
    exact mem_iUnion.mpr ⟨i, 1, mem_univ _, x, hm, one_smul _ _⟩
  · intro i g x hx hg
    exact hfree _ g x (hsub (e i) (subset_closure hx)) (hsub _ (subset_closure hg))

end TopComb
