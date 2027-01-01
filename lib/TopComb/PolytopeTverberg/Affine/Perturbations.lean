module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import TopComb.PolytopeTverberg.Affine.TestMaps

/-!
# Perturbation of maps on a join

Let `P` be a polytope of dimension `N` and `Φ` an affine map from the join `P^{*r}`, `r ≥ 2`, to a
space `V` of dimension `N` with the diagonal relation `Φ₁(x) + ⋯ + Φ_r(x) = 0` for `x ∈ P`.
If `Φ` has no zero on a compact set `D`, then there is an affine map `Φ'` with the diagonal relation
and without zeros on `D` such that the affine hull of `Φ'(P^{*r})` is `V`
(`TopComb.PolytopeTverberg.exists_nondegenerate_map`).

For the proof let `A : E → V` be an affine map that is a bijection of the directions of the affine
hull of `P` and `V`. The map with the restrictions `Φ₁ + ε A`, `Φ₂ - ε A` and `Φ_i` for `i ≥ 3` has
the diagonal relation. It has no zeros on `D` for small `ε`, and the linear part of `Φ₁ + ε A` is
surjective on the directions of `P` unless `-ε` is one of finitely many eigenvalues.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 3,
  the first step of the proof of Theorem 2.1.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes

namespace TopComb.PolytopeTverberg

/-- For linear maps `L`, `B` of finite-dimensional spaces, `B` bijective, the map `L + ε B` is
surjective for some positive `ε` below a given bound. -/
theorem exists_surjective_add_smul {W V : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] [AddCommGroup V] [Module ℝ V] (L : W →ₗ[ℝ] V) (B : W ≃ₗ[ℝ] V) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ Function.Surjective (L + ε • B.toLinearMap) := by
  let T : Module.End ℝ W := B.symm.toLinearMap ∘ₗ L
  have hfin : ((fun ε : ℝ => -ε) ⁻¹' spectrum ℝ T).Finite :=
    (Module.End.finite_spectrum T).preimage neg_injective.injOn
  obtain ⟨ε, ⟨h0, h1⟩, hε⟩ := ((Ioo_infinite hδ).sdiff hfin).nonempty
  refine ⟨ε, h0, h1, ?_⟩
  have h2 : IsUnit (algebraMap ℝ (Module.End ℝ W) (-ε) - T) := spectrum.notMem_iff.1 hε
  have h3 := ((Module.End.isUnit_iff _).1 h2).surjective
  intro v
  obtain ⟨w, hw⟩ := h3 (-(B.symm v))
  refine ⟨w, B.symm.injective ?_⟩
  have h4 : -ε • w - B.symm (L w) = -(B.symm v) := hw
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_add, map_smul,
    LinearEquiv.symm_apply_apply]
  rw [← neg_eq_iff_eq_neg] at h4
  rw [← h4]
  module

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A set of the dimension of `V` has an affine map to `V` that is bijective on the directions of
its affine hull. -/
theorem exists_affineMap_domRestrict_eq {P : Set E} (hP : affineDim P = finrank ℝ V) :
    ∃ (A : E →ᵃ[ℝ] V) (B : vectorSpan ℝ P ≃ₗ[ℝ] V),
      A.linear.domRestrict (vectorSpan ℝ P) = B.toLinearMap := by
  let B : vectorSpan ℝ P ≃ₗ[ℝ] V := LinearEquiv.ofFinrankEq _ _ hP
  obtain ⟨A, hA⟩ := LinearMap.exists_extend B.toLinearMap
  exact ⟨A.toAffineMap, B, hA⟩

/-- **The perturbation to a nondegenerate map** (the first step in the proof of Theorem 2.1 of
arXiv:2609.12483). Let `Φ` be an affine map on the join of `r ≥ 2` copies of a nonempty set `P` with
`dim P = dim V` that satisfies the diagonal relation `Φ₁(x) + ⋯ + Φ_r(x) = 0` on `P` and has no zero
on a compact set `D`. Then there is an affine map with the same two properties for which the affine
hull of the image of the join is the whole space. -/
theorem exists_nondegenerate_map [Nontrivial ι] {P : Set E} (hne : P.Nonempty)
    (hP : affineDim P = finrank ℝ V) {D : Set (JoinSpace ι E)} (hD : IsCompact D)
    {Φ : JoinSpace ι E →ᵃ[ℝ] V} (hΦ : ∀ x ∈ P, ∑ i, Φ (joinIncl i x) = 0)
    (h0 : 0 ∉ Φ '' D) :
    ∃ Φ' : JoinSpace ι E →ᵃ[ℝ] V, (∀ x ∈ P, ∑ i, Φ' (joinIncl i x) = 0) ∧ 0 ∉ Φ' '' D ∧
      affineSpan ℝ (Φ' '' joinPower ι P) = ⊤ := by
  obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne ι
  obtain ⟨A, B, hAB⟩ := exists_affineMap_domRestrict_eq (V := V) hP
  let Ψ : JoinSpace ι E →ₗ[ℝ] V := joinMap (Pi.single i₀ A - Pi.single i₁ A)
  have hΨ : ∀ i x, Ψ (joinIncl i x) =
      (Pi.single i₀ (A x) : ι → V) i - (Pi.single i₁ (A x) : ι → V) i := fun i x => by
    have key : ∀ j, (Pi.single j A : ι → E →ᵃ[ℝ] V) i x = (Pi.single j (A x) : ι → V) i :=
      fun j => by
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
    rw [joinMap_joinIncl, ← key, ← key]
    rfl
  have hΦc : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hΨc : Continuous Ψ := Ψ.continuous_of_finiteDimensional
  -- the map has no zeros on `D` for small parameters
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∀ z ∈ D, Φ z + ε • Ψ z ≠ 0 := by
    obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hΨc.continuousOn
    obtain ⟨m, hm, hmD⟩ : ∃ m > 0, ∀ z ∈ D, m ≤ ‖Φ z‖ := by
      rcases D.eq_empty_or_nonempty with rfl | hDne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨z₀, hz₀, hmin⟩ := hD.exists_isMinOn hDne hΦc.norm.continuousOn
        exact ⟨‖Φ z₀‖, norm_pos_iff.2 fun h => h0 ⟨z₀, hz₀, h⟩, fun z hz => hmin hz⟩
    have hC' : 0 < |C| + 1 := by positivity
    refine ⟨m / (|C| + 1), div_pos hm hC', fun ε hε hε' z hz h => ?_⟩
    have h1 : ‖Φ z‖ = ε * ‖Ψ z‖ := by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    have h2 : ε * ‖Ψ z‖ ≤ ε * (|C| + 1) :=
      mul_le_mul_of_nonneg_left ((hC z hz).trans ((le_abs_self C).trans (by linarith))) hε.le
    have h3 := (lt_div_iff₀ hC').1 hε'
    linarith [hmD z hz]
  let L : E →ᵃ[ℝ] V := Φ.comp (joinIncl i₀)
  obtain ⟨ε, hε, hεδ, hsurj⟩ :=
    exists_surjective_add_smul (L.linear.domRestrict (vectorSpan ℝ P)) B hδ
  refine ⟨Φ + ε • Ψ.toAffineMap, fun x hx => ?_, ?_, ?_⟩
  · have h1 : ∀ i, (Φ + ε • Ψ.toAffineMap) (joinIncl i x) =
        Φ (joinIncl i x) + ε • Ψ (joinIncl i x) := fun i => rfl
    simp only [h1, hΨ, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, hΦ x hx]
    simp
  · rintro ⟨z, hz, h⟩
    exact hδ' ε hε hεδ z hz h
  · have h1 : ∀ x, (L + ε • A) x = (Φ + ε • Ψ.toAffineMap) (joinIncl i₀ x) := fun x => by
      change Φ (joinIncl i₀ x) + ε • A x = Φ (joinIncl i₀ x) + ε • Ψ (joinIncl i₀ x)
      rw [hΨ]
      simp [h01]
    have h2 : (L + ε • A) '' P ⊆ (Φ + ε • Ψ.toAffineMap) '' joinPower ι P := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨joinIncl i₀ x, joinIncl_mem_joinHull hx, (h1 x).symm⟩
    have h3 : vectorSpan ℝ ((L + ε • A) '' P) = ⊤ := by
      rw [← AffineMap.map_vectorSpan, ← LinearMap.range_domRestrict, LinearMap.range_eq_top]
      convert hsurj using 2
      rw [← hAB]
      rfl
    refine (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V
      ((joinHull_nonempty_iff.2 ⟨i₀, hne⟩).image _)).2 (top_le_iff.1 ?_)
    rw [← h3]
    exact vectorSpan_mono ℝ h2

end TopComb.PolytopeTverberg
