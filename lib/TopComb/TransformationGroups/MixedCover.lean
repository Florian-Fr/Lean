module

public import TopComb.Dimension.SimultaneousFrontier
public import TopComb.TransformationGroups.FiniteOrbitSlice
public import TopComb.TransformationGroups.InvariantFrontier
public import TopComb.TransformationGroups.OneOrbitType

/-!
# Slice covers with small frontiers on all fixed sets

For the comparison argument of Kushkuley and Balanov, Chapter 2, the frontier of
a slice must meet every fixed set in small dimension, even after translation.
We impose the bounds on the inverse images of the fixed sets under all group
elements before saturating the slices under their respective stabilizers.
The dimension bounds need not be constant on conjugacy classes.
-/

@[expose] public section

open Set Pointwise Topology TopologicalSpace MulAction

namespace TopComb

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- Control the dimension of a subset of a finite union of translates on a test set
`F` by controlling each original closed piece on the inverse translates of `F`. -/
theorem hasCoveringDimLE_inter_of_subset_saturation {ι : Type*} [Finite ι]
    {A : ι → Set X} {B F : Set X} {n : ℕ} (hc : ∀ i, IsClosed (A i))
    (hs : B ⊆ ⋃ i, (univ : Set G) • A i)
    (hd : ∀ i (g : G), HasCoveringDimLE (A i ∩ (g • ·) ⁻¹' F : Set X) n) :
    HasCoveringDimLE (B ∩ F : Set X) n := by
  let W (p : ι × G) : Set ↥(B ∩ F) := Subtype.val ⁻¹' (p.2 • A p.1)
  have hW : (⋃ p, W p) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, g, -, y, hy, he⟩ := mem_iUnion.mp (hs x.2.1)
    exact mem_iUnion.mpr ⟨(i, g), y, hy, he⟩
  refine hasCoveringDimLE_of_finite_closed_cover (F := W)
    (fun p => ((hc p.1).smul p.2).preimage continuous_subtype_val) hW fun p => ?_
  have he : IsEmbedding (fun x : W p => p.2⁻¹ • (x.val : X)) :=
    (Homeomorph.smul _).isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  refine (he.codRestrict (A p.1 ∩ (p.2 • ·) ⁻¹' F) ?_).hasCoveringDimLE (hd p.1 p.2)
  intro x
  refine ⟨mem_smul_set_iff_inv_smul_mem.mp x.2, ?_⟩
  change p.2 • p.2⁻¹ • (x.val : X) ∈ F
  rw [smul_inv_smul]
  exact x.val.2.2

/-- **Finite slice cover with small frontier on each fixed set** (Kushkuley and
Balanov, Chapter 2). The centers lie in the given compact set, which need not
itself be invariant. -/
theorem exists_mixed_cover_small_frontier [CompactSpace X] {K : Set X} (hk : IsCompact K)
    (n : Subgroup G → ℕ)
    (hd : ∀ H : Subgroup G, HasCoveringDimLE (fixedSubMulAction H X) (n H + 1)) :
    ∃ (k : ℕ) (a : Fin k → X) (U : Fin k → Set X),
      (∀ i, a i ∈ K) ∧ (∀ i, IsOpen (U i)) ∧ (K ⊆ ⋃ i, (univ : Set G) • U i) ∧
      (∀ i (g : G), g ∈ stabilizer G (a i) → ∀ x ∈ U i, g • x ∈ U i) ∧
      (∀ i (g : G) x, x ∈ U i → g • x ∈ U i → g ∈ stabilizer G (a i)) ∧
      (let B := ⋃ i, (univ : Set G) • frontier (U i)
       IsClosed B ∧ (∀ g : G, ∀ x ∈ B, g • x ∈ B) ∧ ∀ H : Subgroup G,
         HasCoveringDimLE (B ∩ (fixedSubMulAction H X : Set X) : Set X) (n H)) := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let F (p : Subgroup G × G) := (p.2 • ·) ⁻¹' (fixedSubMulAction p.1 X : Set X)
  have hc (p) : IsClosed (F p) := isClosed_fixedSubMulAction.preimage (continuous_const_smul _)
  have hf (p) : HasCoveringDimLE (F p) (n p.1 + 1) := by
    have he : IsEmbedding (fun x : F p => p.2 • (x : X)) :=
      (Homeomorph.smul _).isEmbedding.comp IsEmbedding.subtypeVal
    exact (he.codRestrict (fixedSubMulAction p.1 X) fun x => x.2).hasCoveringDimLE (hd p.1)
  choose S ho hS using fun x : K => exists_isSlice_of_finite_orbit
    (show (orbit G (x : X)).Finite from finite_range fun g : G => g • (x : X))
  choose V hv hx hs hdim using fun x : K =>
    exists_open_simultaneous_frontier F hc (fun p => n p.1) hf isClosed_singleton
      (ho x) (singleton_subset_iff.mpr (hS x).mem)
  obtain ⟨s, hcov⟩ := hk.elim_finite_subcover V hv fun x hxK =>
    mem_iUnion.mpr ⟨⟨x, hxK⟩, hx _ (mem_singleton x)⟩
  let e := (Fintype.equivFin s).symm
  let a (i) : X := (e i).val
  let U (i) := (univ : Set (stabilizer G (a i))) • V (e i)
  have hsub (i) : U i ⊆ S (e i) := by
    rintro _ ⟨g, -, y, hy, rfl⟩
    exact (hS _).smul_mem g.2 (hs _ (subset_closure hy))
  refine ⟨_, a, U, fun i => (e i).val.2, fun i => (hv _).smul_left, ?_, ?_, ?_,
    isClosed_iUnion_of_finite (fun _ => isClosed_univ_smul_of_compactSpace isClosed_frontier),
    ?_, ?_⟩
  · intro x hxK
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hxK)
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    have hm : x ∈ V (e i) := by rw [hi]; exact hxy
    exact mem_iUnion.mpr ⟨i, subset_saturation _ (subset_saturation _ hm)⟩
  · intro i g hg x h
    exact (saturation (stabilizer G (a i)) (V (e i))).smul_mem ⟨g, hg⟩ h
  · intro i g x hx hg
    exact (hS _).mem_stabilizer (hsub i hx) (hsub i hg)
  · intro g x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (saturation G (frontier (U i))).smul_mem g hi⟩
  · intro H
    refine hasCoveringDimLE_inter_of_subset_saturation (G := G)
      (A := fun i => frontier (V (e i))) (fun _ => isClosed_frontier) ?_
      (fun i g => hdim (e i) (H, g))
    intro x hx
    obtain ⟨i, g, -, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨h, -, z, hz, rfl⟩ :=
      frontier_saturation_subset (stabilizer G (a i)) (hv (e i)) hy
    exact mem_iUnion.mpr ⟨i, g * h.val, mem_univ _, z, hz, mul_smul _ _ _⟩

end TopComb
