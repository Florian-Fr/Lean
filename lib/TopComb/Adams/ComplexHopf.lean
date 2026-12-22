module

public import TopComb.Adams.ComplexCliffordPencil

/-!
# Hopf obstruction on even-dimensional coefficient spheres

The action of an odd family of complex matrices on vectors is odd in each
of its arguments, so Hopf's theorem applies after realification. For a
matrix size twice an odd integer it excludes a family on the four-sphere,
closing the gap between the Clifford construction and the obstruction from
odd-dimensional spheres.
-/

@[expose] public section

noncomputable section

namespace TopComb.Adams

open Examples Matrix Module

variable {a m n : ℕ}

/-- A binary digit obstruction on the dimension of the coefficient sphere.
If `2a = p + q` without binary carries, and `p` is positive, a complex
family of size `a` cannot be defined on a sphere of dimension at least `p`. -/
theorem OddGL.lt_of_disjointBits (M : OddGL ℂ n a) {p q : ℕ}
    (hp : 0 < p) (hs : p + q = 2 * a) (hb : DisjointBits p q) : n < p := by
  by_contra! hn
  obtain ⟨ι, hι⟩ := Products.exists_sphere_embedding hn
  obtain ⟨κ, hκ⟩ := Products.exists_sphere_embedding (m := q) (n := p + q - 1) (by omega)
  let e : (Fin (p + q) → ℝ) ≃ₗ[ℝ] (Fin a → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp [finrank_pi_fintype, Complex.finrank_real_complex, hs, Nat.mul_comm])
  let v := sphereVec (show 0 < p + q by omega)
  have hv : Continuous v := continuous_sphereVec _
  let F : Sphere p × Sphere q → EuclideanSpace ℝ (Fin (p + q)) :=
    fun z => WithLp.toLp 2 (e.symm (M.toFun (ι z.1) *ᵥ e (v (κ z.2))))
  have hc : Continuous F := (PiLp.continuous_toLp 2 _).comp
    (e.symm.continuous_of_finiteDimensional.comp
      ((M.toFun.continuous.comp (ι.continuous.comp continuous_fst)).matrix_mulVec
        (e.continuous_of_finiteDimensional.comp (hv.comp (κ.continuous.comp continuous_snd)))))
  have hl (x y) : F (-x, y) = -F (x, y) := by
    simp only [F, hι, M.map_neg, neg_mulVec, _root_.map_neg, WithLp.toLp_neg]
  have hr (x y) : F (x, -y) = -F (x, y) := by
    simp only [F, v, hκ, sphereVec_neg, mulVec_neg, _root_.map_neg, WithLp.toLp_neg]
  obtain ⟨z, hz⟩ := hopf hb F hc hl hr
  have hz' : e.symm (M.toFun (ι z.1) *ᵥ e (v (κ z.2))) = 0 := by
    simpa [F] using congrArg (WithLp.ofLp (p := 2)) hz
  exact sphereVec_ne_zero _ (κ z.2) (e.map_eq_zero_iff.mp
    (eq_zero_of_mulVec_eq_zero (M.det_ne_zero _) (e.symm.map_eq_zero_iff.mp hz')))

/-- The least nonzero binary place of the realified dimension `2a` bounds
the coefficient sphere dimension strictly from above. -/
theorem OddGL.lt_two_pow_factorization (M : OddGL ℂ n a) (ha : 0 < a) :
    n < 2 ^ (a.factorization 2 + 1) := by
  obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp
    (mt even_iff_two_dvd.mp (Nat.not_dvd_ordCompl Nat.prime_two ha.ne'))
  let k := a.factorization 2 + 1
  have hs : 2 ^ k + 2 ^ (k + 1) * u = 2 * a := by
    have he := Nat.ordProj_mul_ordCompl_eq_self a 2
    rw [hu] at he
    change 2 ^ (a.factorization 2) * (2 * u + 1) = a at he
    unfold k
    rw [pow_succ, pow_succ]
    linear_combination 2 * he
  exact M.lt_of_disjointBits (by positivity) hs
    (disjointBits_of_lt_pow_dvd (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
      (Nat.lt_succ_self k)) (dvd_mul_right _ _))

/-- Sharpness in every parameter dimension for all sizes not divisible by four. -/
theorem hasComplexPencil_iff_of_four_not_dvd (ha : ¬ 4 ∣ a) :
    HasComplexPencil a m ↔ m ≤ 2 * a.factorization 2 + 2 := by
  refine ⟨fun h => ?_, (hasComplexPencil_factorization a).restrict⟩
  have ha' : 0 < a := Nat.pos_of_ne_zero fun e => ha (e ▸ dvd_zero _)
  have hv : a.factorization 2 < 2 := lt_of_not_ge
    (mt (Nat.prime_two.pow_dvd_iff_le_factorization ha'.ne').mpr ha)
  by_contra! hm
  obtain ⟨M⟩ := (h.restrict (show 2 * a.factorization 2 + 2 + 1 ≤ m by omega)).oddGL
  have := M.lt_two_pow_factorization ha'
  interval_cases a.factorization 2 <;> norm_num at this

/-- Exact dimension criterion for subspaces when the matrix size is not divisible by four. -/
theorem four_not_dvd_nonsingular_subspace_iff (ha : ¬ 4 ∣ a) :
    (∃ V : Submodule ℝ (Matrix (Fin a) (Fin a) ℂ), finrank ℝ V = m ∧
      ∀ A ∈ V, A ≠ 0 → A.det ≠ 0) ↔ m ≤ 2 * a.factorization 2 + 2 :=
  (hasComplexPencil_iff_subspace (a := a) (Nat.pos_of_ne_zero fun e =>
    ha (e ▸ dvd_zero _))).symm.trans (hasComplexPencil_iff_of_four_not_dvd ha)

end TopComb.Adams
