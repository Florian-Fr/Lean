module

public import TopComb.AlmostSphericalSections.ConvexBodySections
public import TopComb.AlmostSphericalSections.DvoretzkyRogersBasis

/-!
# Chapter 14: The dependence on `ε` in Dvoretzky's theorem and bodies without symmetry

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.6, pp. 348–349 and 352–353.

`gauge K` is the norm with the unit ball `K`; if `K` is a convex body that contains the origin in
its interior and is not symmetric, then `gauge K` is the Minkowski functional of `K`. The section of
`K` by a linear subspace `L` is the set `(↑) ⁻¹' K` in `L`.
-/

public section

open Metric Module TopComb

namespace LecturesOnDiscreteGeometry

/-- The condition `n ≥ exp (C k / ε²)` in the form of an upper bound for `k`. -/
private theorem le_log_of_exp_le {n k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : Real.exp (40000000 * k / ε ^ 2) ≤ n) :
    (k : ℝ) ≤ ε ^ 2 * Real.log (finrank ℝ (EuclideanSpace ℝ (Fin n))) / 40000000 := by
  have h1 : 40000000 * k / ε ^ 2 ≤ Real.log n := by
    rwa [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hn)]
  rw [div_le_iff₀ (by positivity)] at h1
  rw [finrank_euclideanSpace_fin, le_div_iff₀ (by norm_num)]
  linarith

/-- **Dvoretzky's theorem for convex bodies without symmetry** (pp. 349 and 353). There is a
constant `C` such that for all `k`, all `0 < ε ≤ 1` and all `n ≥ exp (C k / ε²)` the following
holds. Every compact convex set `K` in `ℝⁿ` with the origin in its interior has a section by a
`k`-dimensional linear subspace that contains a ball of some radius `r > 0` around the origin and is
contained in the ball of radius `(1 + ε) r` around the origin. In particular the section is `(1 +
ε)`-almost spherical. -/
theorem page_353_nonsymmetric :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → Real.exp (C * k / ε ^ 2) ≤ n →
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K → 0 ∈ interior K →
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
          (∃ r : ℝ, 0 < r ∧ closedBall 0 r ⊆ ((↑) ⁻¹' K : Set L) ∧
            ((↑) ⁻¹' K : Set L) ⊆ closedBall 0 ((1 + ε) * r)) ∧
          IsAlmostSpherical (1 + ε) ((↑) ⁻¹' K : Set L) := by
  refine ⟨40000000, by norm_num, fun n k ε hε hε1 hn K hK hKc h0 => ?_⟩
  obtain ⟨L, hL, r, hr, h1, h2⟩ :=
    exists_section_closedBall_of_le_log hK hKc h0 hε hε1 (le_log_of_exp_le hε hn)
  exact ⟨L, hL, ⟨r, hr, h1, h2⟩, 0, r, hr, h1, h2⟩

/-- **The dependence on `ε` in Dvoretzky's theorem** (pp. 348 and 353). In Theorem 14.6.1 one can
take `n(k, ε) = exp (C k / ε²)` with a constant `C`: for `0 < ε ≤ 1` and `n ≥ exp (C k / ε²)` every
symmetric convex body in `ℝⁿ` has a `(1 + ε)`-almost spherical section by a `k`-dimensional linear
subspace. -/
theorem page_353_dependence :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → Real.exp (C * k / ε ^ 2) ≤ n →
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsSymmetricBody K →
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
          IsAlmostSpherical (1 + ε) ((↑) ⁻¹' K : Set L) := by
  obtain ⟨C, hC, h⟩ := page_353_nonsymmetric
  refine ⟨C, hC, fun n k ε hε hε1 hn K hK => ?_⟩
  obtain ⟨L, hL, -, h1⟩ := h n k ε hε hε1 hn K hK.convex hK.isCompact
    (mem_interior_iff_mem_nhds.2 hK.mem_nhds)
  exact ⟨L, hL, h1⟩

/-- **The lemma of Dvoretzky and Rogers with dimension `n / 2`** (pp. 349 and 352). Let `K` be a
symmetric convex body in `ℝⁿ` and `m = ⌈n / 2⌉`. There are an `m`-dimensional linear subspace `Z`,
an orthonormal basis `u₁, …, u_m` of `Z` and an invertible linear map `T` such that the norm of the
body `T(K) ∩ Z` in `Z` is at most the Euclidean norm and at least `1 / √2` at each `u_i`. -/
theorem page_352_dvoretzky_rogers {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsSymmetricBody K) :
    ∃ (Z : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin ((n + 1) / 2)) ℝ Z)
      (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      finrank ℝ Z = (n + 1) / 2 ∧ (n : ℝ) / 2 ≤ finrank ℝ Z ∧
        (∀ x : Z, gauge ((↑) ⁻¹' (T '' K) : Set Z) x ≤ ‖x‖) ∧
          ∀ i, 1 / √2 ≤ gauge ((↑) ⁻¹' (T '' K) : Set Z) (u i) := by
  obtain ⟨T, v, h1, h2⟩ := hK.exists_orthonormalBasis_gauge_image_ge
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let f : Fin ((n + 1) / 2) → Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    Fin.castLE (by rw [hn]; omega)
  have hu : Orthonormal ℝ (v ∘ f) := v.orthonormal.comp f (Fin.castLE_injective _)
  have ho : Orthonormal ℝ (Basis.span hu.linearIndependent) := by
    convert orthonormal_span hu using 2 with i
    exact Basis.span_apply hu.linearIndependent i
  have hZ : finrank ℝ (Submodule.span ℝ (Set.range (v ∘ f))) = (n + 1) / 2 := by
    rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  refine ⟨_, (Basis.span hu.linearIndependent).toOrthonormalBasis ho, T, hZ, ?_, fun x => ?_,
    fun i => ?_⟩
  · rw [hZ, div_le_iff₀ two_pos]
    have h3 : n ≤ (n + 1) / 2 * 2 := by omega
    exact_mod_cast h3
  · rw [gauge_preimage_subtype, ← Submodule.norm_coe]
    exact h1 x
  · rw [gauge_preimage_subtype, Basis.coe_toOrthonormalBasis, Basis.span_apply]
    refine le_trans ?_ (h2 (f i))
    rw [show 1 / √2 = √(1 / 2) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    refine Real.sqrt_le_sqrt ?_
    have h3 : 2 * ((f i : ℕ) : ℝ) ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      have h4 : (f i : ℕ) = i := rfl
      have h5 := i.2
      rw [h4, hn]
      exact_mod_cast (by omega : 2 * (i : ℕ) ≤ n)
    have h4 : (0 : ℝ) < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [hn]
      have h5 := i.2
      exact_mod_cast (by omega : 0 < n)
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ h4]
    linarith

end LecturesOnDiscreteGeometry
