module

public import TopComb.InvolutionSignature.TwistedIndex
public import TopComb.OrientationCovers.ManifoldCovers

@[expose] public section

/-!
# The index near the critical points, over a closed submanifold

Let `Y` be a compact subset of a finite-dimensional space with smooth parametrizations near each of
its points, that is, a closed smooth submanifold, and let `ν` be the bundle of the images of a
continuous family of idempotents of even rank `r ≥ 2` over `Y`. The bundle `ν ⊕ ν` has an
orientation, also if `ν` has none: on the double cover of the orientations of `ν` it is the class
`Θ_u ⌣ Θ_w`, and this class comes from a class `Ω` of the tube `N` of `ν ⊕ ν` over `Y`.

The index of the form of a piece on `N` with the involution `(y, u, w) ↦ (y, w, u)` and a lower set
is the index of `Y` with respect to the functional `z ↦ ⟨π^*z ⌣ Ω, [N]⟩`
(`TopComb.InvolutionSignature.exists_quadIndex_form_doubleTube_eq_cupIndex`). A version for a given
double cover is `TopComb.InvolutionSignature.quadIndex_form_doubleTube_eq_cupIndex`.
-/

noncomputable section

open Set Topology TauCeti Module
open TopComb.FramedManifolds TopComb.OddFunctionTubes TopComb.OrientationCovers

namespace TopComb.InvolutionSignature

/-- Double covers in the sense of `TopComb.OrientationCovers.IsFreeDoubleCover` are double covers
for singular simplices. -/
theorem IsDoubleCover.of_isFreeDoubleCover {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    {p : C(Y', Y)} {τ : C(Y', Y')} (h : IsFreeDoubleCover p τ) : IsDoubleCover p τ :=
  .of_isCoveringMap h.isCoveringMap h.surjective h.invol h.proj_invol h.eq_or_eq

variable {A T : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {Y : Set A} [CompactSpace Y]
  (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph T Y, IsSubsetParam Y y P)
  {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : C(Y, V →L[ℝ] V)}
  (hQ : ∀ y, IsIdempotentElem (Q y)) (hF : 2 ≤ finrank ℝ F)
  (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F) (he : Even (finrank ℝ F)) {ρ : ℝ}
  (hρ : 0 < ρ)

section Index

variable {n m j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [T2Space (doubleTube Q ρ)] [ChartedSpace E (doubleTube Q ρ)]
  (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)

include hYs hQ hF hr he in
/-- **The index near the critical points, for a given double cover** `p : Y' → Y` with a class `Θ`
of the pulled-back bundle that is not zero on the fibres and that the involution carries to `-Θ`.
The class `Ω` of the tube has the pull-back `Θ_u ⌣ Θ_w`. -/
theorem quadIndex_form_doubleTube_eq_cupIndex {Y' : Type} [TopologicalSpace Y'] [CompactSpace Y']
    [T2Space Y'] {p : C(Y', Y)} {τ : C(Y', Y')} (h : IsFreeDoubleCover p τ)
    {Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F)}
    (hΘ : IsNonzeroOnFibres F Θ)
    (hτ : pairPull (bundleDeck Q h.proj_invol) (mapsTo_bundleDeck _) _ Θ = -Θ)
    {Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (finrank ℝ F + finrank ℝ F)}
    (hΩ : pairPull (tubeMap Q ρ p) (mapsTo_tubeMap p) _ Ω = tubeClass ρ Θ) (hj : Even (j + 1))
    (P : Piece (doubleTube Q ρ)) (hT : P.T = tubeSwap Q ρ) (hU : IsLowerSet P.low)
    (h₁ : j + 1 + finrank ℝ F = m) (hm : m + m = n + 1)
    (h₂ : (j + 1 + (j + 1)) + (finrank ℝ F + finrank ℝ F) = n + 1) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) =
      cupIndex rfl (orientedFunctional o hn hρ Ω h₂) := by
  obtain ⟨c, hcT, hc, -, hD⟩ := h.exists_cut (isCompact_iff_compactSpace.2 inferInstance) hYs
  have := h.finiteDimensional_absH hYs ℝ (j + 1)
  exact quadIndex_form_doubleTube_of_cover o hn (.of_isFreeDoubleCover h) hQ hF hr hΘ hρ
    h.isCoveringMap.isLocalHomeomorph he hj hτ hΩ c hcT hc (hD ℝ _) P hT hU h₁ hm h₂

end Index

include hYs hQ hF hr he in
/-- **The index near the critical points of a bundle that need not be orientable.** Let `Y` be a
closed smooth submanifold and `ν` the bundle of the images of the idempotents `Q(y)`, of even rank
`r ≥ 2`. There are a double cover `p : Y' → Y` with a free involution, a class `Θ` of `p^*ν` that is
not zero on the fibres and that the involution carries to `-Θ`, and one and only one class `Ω` of
the tube `N` of `ν ⊕ ν` with pull-back `Θ_u ⌣ Θ_w`. For each orientation of `N`, the index of the
form of a piece on `N` with the involution `(y, u, w) ↦ (y, w, u)` and a lower set is the index of
`Y` with respect to the functional `z ↦ ⟨π^*z ⌣ Ω, [N]⟩`. -/
theorem exists_quadIndex_form_doubleTube_eq_cupIndex :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : CompactSpace Y') (_ : T2Space Y') (p : C(Y', Y))
      (τ : C(Y', Y')) (h : IsFreeDoubleCover p τ)
      (Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F))
      (Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (finrank ℝ F + finrank ℝ F)),
      IsNonzeroOnFibres F Θ ∧
      pairPull (bundleDeck Q h.proj_invol) (mapsTo_bundleDeck _) (finrank ℝ F) Θ = -Θ ∧
      pairPull (tubeMap Q ρ p) (mapsTo_tubeMap p) _ Ω = tubeClass ρ Θ ∧
      ∀ {n m j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [T2Space (doubleTube Q ρ)] [ChartedSpace E (doubleTube Q ρ)]
        (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)
        (_ : Even (j + 1)) (P : Piece (doubleTube Q ρ)) (_ : P.T = tubeSwap Q ρ)
        (_ : IsLowerSet P.low) (_ : j + 1 + finrank ℝ F = m) (hm : m + m = n + 1)
        (h₂ : (j + 1 + (j + 1)) + (finrank ℝ F + finrank ℝ F) = n + 1),
        quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) =
          cupIndex rfl (orientedFunctional o hn hρ Ω h₂) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨Y', i₁, i₂, i₃, p, τ, h, Θ, hΘ, hτ⟩ := exists_orientationCover (F := F) Q hQ hr
  obtain ⟨Ω, hΩ, -⟩ := exists_unique_pairPull_eq_tubeClass (ρ := ρ)
    (IsDoubleCover.of_isFreeDoubleCover h) hτ (by omega)
  exact ⟨Y', i₁, i₂, i₃, p, τ, h, Θ, Ω, hΘ, hτ, hΩ, fun o hn hj P hT hU h₁ hm h₂ ↦
    quadIndex_form_doubleTube_eq_cupIndex hYs hQ hF hr he hρ o hn h hΘ hτ hΩ hj P hT hU h₁ hm h₂⟩

end TopComb.InvolutionSignature
