module

public import TopComb.AlmostSphericalSections.Dvoretzky
public import TopComb.AlmostSphericalSections.DvoretzkyRogers

/-!
# Chapter 14: Dvoretzky's theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.6, pp. 348–350.

A symmetric convex body is a convex compact set with interior points that is symmetric about the
origin, and `gauge K` is the norm with the unit ball `K`. The section of `K` by a linear subspace
`L` is the set `(↑) ⁻¹' K` in `L`.
-/

public section

open Module TopComb

namespace LecturesOnDiscreteGeometry

/-- **Theorem 14.6.1, Dvoretzky's theorem** (p. 348). For every natural number `k` and every `ε > 0`
there is a number `N` such that every symmetric convex body in `ℝⁿ`, `n ≥ N`, has a
`(1 + ε)`-almost spherical section by a `k`-dimensional linear subspace. -/
theorem theorem_14_6_1 (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsSymmetricBody K →
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
        IsAlmostSpherical (1 + ε) ((↑) ⁻¹' K : Set L) := by
  obtain ⟨N, hN⟩ := exists_forall_isAlmostSpherical_section k hε
  exact ⟨N, fun n hn K hK => hN _ K (by rwa [finrank_euclideanSpace_fin]) hK⟩

/-- **Theorem 14.6.1 with an explicit bound** (p. 348). Let `K` be a symmetric convex body in `ℝⁿ`
and `0 < ε ≤ 1`. For every `k` with `k ≤ ε² log n / (2500000 log (17 / ε))` the body `K` has a
`(1 + ε)`-almost spherical section by a `k`-dimensional linear subspace. -/
theorem theorem_14_6_1_explicit {n k : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsSymmetricBody K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : (k : ℝ) ≤ ε ^ 2 * Real.log n / (2500000 * Real.log (17 / ε))) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
      IsAlmostSpherical (1 + ε) ((↑) ⁻¹' K : Set L) := by
  have h1 : 0 < Real.log (17 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  refine hK.exists_isAlmostSpherical_section_of_le_log hε hε1 ?_
  rw [finrank_euclideanSpace_fin, le_div_iff₀ (by norm_num)]
  rw [le_div_iff₀ (by positivity)] at hk
  linarith

/-- **Lemma 14.6.2, the lemma of Dvoretzky and Rogers** (p. 349). Let `K` be a symmetric convex body
in `ℝⁿ`, `n ≥ 2`, and `m = ⌊n / log₂ n⌋`. There are an `m`-dimensional linear subspace `Z`, an
orthonormal basis `u₁, …, u_m` of `Z` and an invertible linear map `T` such that the norm of the
body `T(K) ∩ Z` in `Z` is at most the Euclidean norm and at least `1 / 2` at each `u_i`. -/
theorem lemma_14_6_2 {n : ℕ} (hn : 2 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsSymmetricBody K) :
    ∃ (Z : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis
        (Fin ⌊(n : ℝ) / Real.logb 2 n⌋₊) ℝ Z)
      (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      finrank ℝ Z = ⌊(n : ℝ) / Real.logb 2 n⌋₊ ∧
        (∀ x : Z, gauge ((↑) ⁻¹' (T '' K) : Set Z) x ≤ ‖x‖) ∧
          ∀ i, 1 / 2 ≤ gauge ((↑) ⁻¹' (T '' K) : Set Z) (u i) := by
  have h := hK.exists_orthonormal_gauge_image_ge (by rwa [finrank_euclideanSpace_fin])
  rw [finrank_euclideanSpace_fin] at h
  obtain ⟨T, u, hu, h1, h2⟩ := h
  have ho : Orthonormal ℝ (Basis.span hu.linearIndependent) := by
    convert orthonormal_span hu using 2 with i
    exact Basis.span_apply hu.linearIndependent i
  refine ⟨_, (Basis.span hu.linearIndependent).toOrthonormalBasis ho, T, ?_, fun x => ?_,
    fun i => ?_⟩
  · rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  · rw [gauge_preimage_subtype, ← Submodule.norm_coe]
    exact h1 x x.2
  · rw [gauge_preimage_subtype, Basis.coe_toOrthonormalBasis, Basis.span_apply]
    exact h2 i

end LecturesOnDiscreteGeometry
