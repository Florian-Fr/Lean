module

public import TopComb.TransformationGroups.StiefelBundle

/-!
# Weyl group actions on equivariant neighborhood retracts

In the setting of Kushkuley and Balanov, Corollary 1.3 (p. 27), the fixed set of a
subgroup H of a G-ENR carries an action of its Weyl group N(H)/H. Restricting the
embedding and retraction to the H-fixed subspace realizes the fixed set as an
equivariant Euclidean neighborhood retract for this action.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped InnerProductSpace

namespace TopComb

variable {G : Type*} [Group G] {n : ℕ}
  (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (H : Subgroup G)

/-- In the coordinates of the fixed subspace the action of the normalizer is given by its
Weyl group representation. -/
theorem fixedBasis_repr_orthogonalOp (g : Subgroup.normalizer (H : Set G))
    (v : orthogonalFixedSubspace ρ H) :
    (fixedBasis ρ H).repr
      ⟨orthogonalOp ρ g v, orthogonalOp_mem_orthogonalFixedSubspace ρ H g.2 v.2⟩ =
      orthogonalOp (normalizerQuotientFixedHom ρ H) (g : NormalizerQuotient H)
        ((fixedBasis ρ H).repr v) := by
  ext i
  rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
  change ⟪(fixedBasis ρ H i : EuclideanSpace ℝ (Fin n)), orthogonalOp ρ g v⟫_ℝ =
    ∑ j, fixedMatrix ρ H g i j * (fixedBasis ρ H).repr v j
  have hs := congrArg
    (fun x => ⟪(fixedBasis ρ H i : EuclideanSpace ℝ (Fin n)), orthogonalOp ρ g x⟫_ℝ)
    (sum_inner_smul_fixedBasis ρ H v.2)
  rw [← hs]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => by
    rw [fixedMatrix_apply, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, mul_comm]

/-- A Euclidean neighborhood retraction in an orthogonal representation restricts to
a Weyl-equivariant neighborhood retraction in the fixed subspace. Neither the space
nor its fixed set needs to be nonempty. -/
theorem exists_fixed_equivariant_retraction {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    {e : Y → EuclideanSpace ℝ (Fin n)} (he : IsEmbedding e)
    (heG : ∀ (g : G) (y : Y), e (g • y) = orthogonalOp ρ g (e y))
    {U : Set (EuclideanSpace ℝ (Fin n))} (ho : IsOpen U) (hU : range e ⊆ U)
    (hi : ∀ g : G, ∀ v ∈ U, orthogonalOp ρ g v ∈ U) (r : C(U, Y))
    (hr : ∀ y, r ⟨e y, hU (mem_range_self y)⟩ = y)
    (hrG : ∀ g : G, ∀ v : U, r ⟨orthogonalOp ρ g v, hi g v v.2⟩ = g • r v) :
    let ρ' := normalizerQuotientFixedHom ρ H
    ∃ (j : fixedSubMulAction H Y → EuclideanSpace ℝ (Fin (fixedDim ρ H))),
      IsEmbedding j ∧ (∀ (k : NormalizerQuotient H) (y : fixedSubMulAction H Y),
        j (k • y) = orthogonalOp ρ' k (j y)) ∧
      ∃ (V : Set (EuclideanSpace ℝ (Fin (fixedDim ρ H)))) (_ : IsOpen V) (hV : range j ⊆ V)
        (hiV : ∀ k : NormalizerQuotient H, ∀ w ∈ V, orthogonalOp ρ' k w ∈ V)
        (R : C(V, fixedSubMulAction H Y)),
        (∀ y, R ⟨j y, hV (mem_range_self y)⟩ = y) ∧
        ∀ k : NormalizerQuotient H, ∀ w : V, R ⟨orthogonalOp ρ' k w, hiV k w w.2⟩ = k • R w := by
  let b := (fixedBasis ρ H).repr
  let ι := fun w => (b.symm w : EuclideanSpace ℝ (Fin n))
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp b.symm.toHomeomorph.isEmbedding
  have hιG (g : Subgroup.normalizer (H : Set G)) (w) :
      ι (orthogonalOp (normalizerQuotientFixedHom ρ H) (g : NormalizerQuotient H) w) =
      orthogonalOp ρ g (ι w) := by
    have hh := fixedBasis_repr_orthogonalOp ρ H g (b.symm w)
    change b _ = orthogonalOp _ _ (b (b.symm w)) at hh
    rw [LinearIsometryEquiv.apply_symm_apply] at hh
    exact congrArg Subtype.val (b.symm_apply_eq.mpr hh.symm)
  let j : fixedSubMulAction H Y → EuclideanSpace ℝ (Fin (fixedDim ρ H)) := fun y =>
    b ⟨e y, fun g hg => by rw [← heG, y.2 g hg]⟩
  have hj (y : fixedSubMulAction H Y) : ι (j y) = e y :=
    congrArg Subtype.val (b.symm_apply_apply _)
  have hj' : IsEmbedding j := by
    apply (IsEmbedding.of_comp_iff hι).1
    rw [show ι ∘ j = e ∘ Subtype.val from funext hj]
    exact he.comp IsEmbedding.subtypeVal
  let V := ι ⁻¹' U
  have hV : range j ⊆ V := by
    rintro _ ⟨y, rfl⟩
    exact hU ⟨y, (hj y).symm⟩
  refine ⟨j, hj', ?_, V, ho.preimage hι.continuous, hV, ?_⟩
  · intro k y
    induction k using QuotientGroup.induction_on with | H g =>
    apply hι.injective
    rw [hj, hιG, hj]
    exact heG g y
  have hiV : ∀ k : NormalizerQuotient H, ∀ w ∈ V,
      orthogonalOp (normalizerQuotientFixedHom ρ H) k w ∈ V := by
    intro k w hw
    induction k using QuotientGroup.induction_on with | H g =>
    change ι _ ∈ U
    rw [hιG]
    exact hi g _ hw
  let p : C(V, U) := ⟨fun w => ⟨ι w, w.2⟩,
    (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfix (w : V) : r (p w) ∈ fixedSubMulAction H Y := by
    intro g hg
    rw [← hrG]
    exact congrArg r (Subtype.ext ((b.symm w).2 g hg))
  refine ⟨hiV, ⟨fun w => ⟨r (p w), hfix w⟩,
    (r.continuous.comp p.continuous).subtype_mk _⟩, fun y => ?_, fun k w => ?_⟩
  · exact Subtype.ext ((congrArg r (Subtype.ext (hj y))).trans (hr y))
  · induction k using QuotientGroup.induction_on with | H g =>
    exact Subtype.ext ((congrArg r (Subtype.ext (hιG g w))).trans (hrG g (p w)))

end TopComb
