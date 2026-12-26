module

public import TopComb.InvolutionSignature.EndForm
public import TopComb.InvolutionSignature.TubeSpaces

@[expose] public section

/-!
# Finite dimension of the relative cohomology of the pieces

The relative cohomology groups on which the forms of the tube of a submanifold `Y` and of a
cylindrical end are defined have finite dimension if the corresponding groups of `Y` and of the open
subset `L` of the end have finite dimension.

* `TopComb.InvolutionSignature.finiteDimensional_pairH_doubleTube`: the tube;
* `TopComb.InvolutionSignature.finiteDimensional_pairH_endLow`: the end;
* `TopComb.InvolutionSignature.Cut.finiteDimensional_part`: the invariant part of cut data that is
  the disjoint union of two open sets.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Module TopologicalSpace
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

/-- **The tube**: `Hᵖ(Y)` and `Hᵖ⁺ʳ(D, U)` have the same dimension, for `U` a lower set of the tube
`D` and `r` the rank of the bundle. -/
theorem finiteDimensional_pairH_doubleTube {Y V : Type} [TopologicalSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : C(Y, V →L[ℝ] V)} {ρ : ℝ} [FiniteDimensional ℝ V]
    (hρ : 0 < ρ) (hQ : ∀ y, IsIdempotentElem (Q y)) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hF : 2 ≤ finrank ℝ F)
    (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
    {Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F)}
    (hΘ : IsNonzeroOnFibres F Θ) {U : Set (doubleTube Q ρ)} (hU : IsLowerSet U) {p m : ℕ}
    (h : p + finrank ℝ F = m) [FiniteDimensional ℝ (AbsH ℝ Y p)] :
    FiniteDimensional ℝ (PairH ℝ (doubleTube Q ρ) U m) :=
  (LinearEquiv.ofBijective (pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst m ∘ₗ
    cupPull (imageBundleCompl Q) (imageBundleProj Q) h Θ)
      ((hU.bijective_pairPull hρ m).comp
        (bijective_cupPull_imageBundle hQ hF hr hΘ h))).finiteDimensional

/-- **The end.** -/
theorem finiteDimensional_pairH_endLow {k : Type} [Field k] {M : Type} [TopologicalSpace M]
    {L : Set M} {R₀ R₁ R : ℝ} (h₀ : R₀ < R₁) (h₁ : R₁ < R) (j : ℕ)
    [FiniteDimensional k (AbsH k L (j + 1))] :
    FiniteDimensional k (PairH k (M × Ioi R₀) (endLow R₀ L R₁ R) (j + 1 + 1)) :=
  (endLift L h₀ h₁ j).finiteDimensional

/-- **The invariant part** of cut data that is the disjoint union of two open sets `U` and `V`. -/
theorem Cut.finiteDimensional_part {X U V : Type} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace V] {k : Type} [Field k] {ι : C(U, X)} {κ : C(V, X)} (c : Cut X)
    (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ) (hc : range ι ∪ range κ = c.part)
    (hd : Disjoint (range ι) (range κ)) (j : ℕ)
    [FiniteDimensional k (PairH k U (ι ⁻¹' c.lowFin) (j + 1))]
    [FiniteDimensional k (PairH k V (κ ⁻¹' c.lowFin) (j + 1))] :
    FiniteDimensional k (PairH k c.part (trace c.part c.lowFin) (j + 1)) := by
  have hp : IsOpenEmbedding (inclMap c.part) := c.isOpen_part.isOpenEmbedding_subtypeVal
  let ι' : C(U, c.part) := ⟨fun x ↦ ⟨ι x, hc.subset (.inl (mem_range_self x))⟩, by fun_prop⟩
  let κ' : C(V, c.part) := ⟨fun x ↦ ⟨κ x, hc.subset (.inr (mem_range_self x))⟩, by fun_prop⟩
  have hι' : IsOpenEmbedding ι' := .of_comp _ hp hι
  have hκ' : IsOpenEmbedding κ' := .of_comp _ hp hκ
  have hc' : range ι' ∪ range κ' = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy⟩ | ⟨y, hy⟩ : (x : X) ∈ range ι ∪ range κ := hc.superset x.2
    · exact .inl ⟨y, Subtype.ext hy⟩
    · exact .inr ⟨y, Subtype.ext hy⟩
  have hd' : Disjoint (range ι') (range κ') := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact disjoint_left.1 hd (mem_range_self y) ⟨z, congrArg Subtype.val hz⟩
  exact (LinearEquiv.ofBijective _ (Piece.bijective_prod (k := k) hι' hκ' hc' hd'
    (c.isOpen_trace_lowFin c.part) j)).symm.finiteDimensional

end TopComb.InvolutionSignature
