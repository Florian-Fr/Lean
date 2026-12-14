module

public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# Hopf's power-of-two theorem for odd families of invertible matrices

H. Hopf, *Ein topologischer Beitrag zur reellen Algebra*, Comment. Math. Helv. 13 (1941),
219–239. If `M : S^{q-1} → GL_q(ℝ)` is a continuous map with `M (-u) = -M u`, then `q` is a power
of two. The map `(u, x) ↦ M u x` sends `S^{q-1} × S^{q-1}` to `ℝ^q ∖ 0` and is odd in each
variable. If `q = 2^t + r` with `0 < r < 2^t`, restricting it to equatorial subspheres
`S^{2^t} × S^r` gives a map to `ℝ^{2^t + r}`, odd in each variable and without zeros, against
Hopf's theorem (`TopComb.hopf`), since `2^t` and `r` have no common binary digit `1`.

This settles every `q` that is not a power of two in the statement `q ∈ {1, 2, 4, 8}`, which
follows from the complex K-theory of `ℝP^{q-1}`.

* `TopComb.Adams.OddGL 𝕜 k a`: odd continuous families of invertible `a × a` matrices on `Sᵏ`;
* `TopComb.Adams.exists_eq_two_pow_of_odd_odd`: a map `S^{q-1} × S^{q-1} → ℝ^q ∖ 0` odd in each
  variable exists only if `q` is a power of two;
* `TopComb.Adams.exists_eq_two_pow_of_oddGL`: the same for odd families `S^{q-1} → GL_q(ℝ)`;
* `TopComb.Adams.exists_eq_two_pow_of_bilinear`: a bilinear map `ℝ^q × ℝ^q → ℝ^q` without zero
  divisors exists only if `q` is a power of two.
-/

noncomputable section

namespace TopComb.Adams

open Examples Matrix

/-- An odd continuous family of invertible `a × a` matrices on `Sᵏ`. -/
structure OddGL (𝕜 : Type*) [Field 𝕜] [TopologicalSpace 𝕜] (k a : ℕ) where
  /-- The family of matrices. -/
  toFun : C(Sphere k, Matrix (Fin a) (Fin a) 𝕜)
  det_ne_zero : ∀ u, (toFun u).det ≠ 0
  map_neg : ∀ u, toFun (-u) = -toFun u

/-- A point of `S^{q-1}` as a vector of `ℝ^q` (for `0 < q`). -/
def sphereVec {q : ℕ} (hq : 0 < q) (x : Sphere (q - 1)) : Fin q → ℝ :=
  fun i => x.1 (Fin.cast (by omega) i)

theorem continuous_sphereVec {q : ℕ} (hq : 0 < q) : Continuous (sphereVec hq) :=
  continuous_pi fun _ => (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

theorem sphereVec_neg {q : ℕ} (hq : 0 < q) (x : Sphere (q - 1)) :
    sphereVec hq (-x) = -sphereVec hq x := by
  funext i
  simp [sphereVec]

theorem sphereVec_ne_zero {q : ℕ} (hq : 0 < q) (x : Sphere (q - 1)) : sphereVec hq x ≠ 0 := by
  intro h
  refine ne_zero_of_mem_unit_sphere x ?_
  ext j
  have hj := congrFun h (Fin.cast (by omega) j)
  simp only [sphereVec, Fin.cast_cast, Fin.cast_eq_self, Pi.zero_apply] at hj
  simpa using hj

/-- **Hopf's power-of-two theorem.** A continuous map `S^{q-1} × S^{q-1} → ℝ^q` that is odd in
each variable and has no zero exists only if `q` is a power of two. -/
theorem exists_eq_two_pow_of_odd_odd {q : ℕ} (hq : 0 < q)
    (F : Sphere (q - 1) × Sphere (q - 1) → EuclideanSpace ℝ (Fin q)) (hF : Continuous F)
    (hl : ∀ x y, F (-x, y) = -F (x, y)) (hr : ∀ x y, F (x, -y) = -F (x, y))
    (hne : ∀ z, F z ≠ 0) : ∃ t, q = 2 ^ t := by
  obtain ⟨t, h1, h2⟩ : ∃ t, 2 ^ t ≤ q ∧ q < 2 ^ (t + 1) :=
    ⟨Nat.log 2 q, Nat.pow_log_le_self 2 hq.ne', Nat.lt_pow_succ_log_self (by norm_num) q⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact ⟨t, rfl⟩
  exfalso
  have hrt : r < 2 ^ t := by rw [pow_succ] at h2; omega
  have hbits : DisjointBits (2 ^ t) r := (disjointBits_of_lt_pow_dvd hrt dvd_rfl).symm
  have ht : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  obtain ⟨ι₁, hι₁⟩ := Products.exists_sphere_embedding (m := 2 ^ t) (n := 2 ^ t + r - 1)
    (by omega)
  obtain ⟨ι₂, hι₂⟩ := Products.exists_sphere_embedding (m := r) (n := 2 ^ t + r - 1) (by omega)
  obtain ⟨z, hz⟩ := hopf hbits (fun z => F (ι₁ z.1, ι₂ z.2))
    (hF.comp ((ι₁.continuous.comp continuous_fst).prodMk (ι₂.continuous.comp continuous_snd)))
    (fun x y => by simp only [hι₁, hl]) (fun x y => by simp only [hι₂, hr])
  exact hne _ hz

/-- **Hopf's theorem for odd families of invertible matrices.** If `M : S^{q-1} → GL_q(ℝ)` is
continuous and odd, then `q` is a power of two. -/
theorem exists_eq_two_pow_of_oddGL {q : ℕ} (hq : 0 < q) (M : OddGL ℝ (q - 1) q) :
    ∃ t, q = 2 ^ t := by
  refine exists_eq_two_pow_of_odd_odd hq
    (fun z => WithLp.toLp 2 (M.toFun z.1 *ᵥ sphereVec hq z.2)) ?_ ?_ ?_ ?_
  · exact (PiLp.continuous_toLp 2 _).comp ((M.toFun.continuous.comp continuous_fst).matrix_mulVec
      ((continuous_sphereVec hq).comp continuous_snd))
  · intro x y
    rw [M.map_neg, neg_mulVec, WithLp.toLp_neg]
  · intro x y
    rw [sphereVec_neg, mulVec_neg, WithLp.toLp_neg]
  · intro z h
    have h0 : M.toFun z.1 *ᵥ sphereVec hq z.2 = 0 := by
      simpa using congrArg (WithLp.ofLp (p := 2)) h
    exact sphereVec_ne_zero hq z.2 (eq_zero_of_mulVec_eq_zero (M.det_ne_zero z.1) h0)

/-- **Real bilinear maps without zero divisors** (Hopf). A bilinear map `ℝ^q × ℝ^q → ℝ^q` with
`μ x y = 0 → x = 0 ∨ y = 0` exists only if `q` is a power of two. -/
theorem exists_eq_two_pow_of_bilinear {q : ℕ} (hq : 0 < q)
    (μ : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hμ : ∀ x y, μ x y = 0 → x = 0 ∨ y = 0) : ∃ t, q = 2 ^ t := by
  let μ' : (Fin q → ℝ) →ₗ[ℝ] ((Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ μ
  have hμ' (x y : Fin q → ℝ) : μ' x y = μ x y := rfl
  refine exists_eq_two_pow_of_odd_odd hq
    (fun z => WithLp.toLp 2 (μ' (sphereVec hq z.1) (sphereVec hq z.2))) ?_ ?_ ?_ ?_
  · exact (PiLp.continuous_toLp 2 _).comp
      (((LinearMap.continuous_of_finiteDimensional μ').comp
        ((continuous_sphereVec hq).comp continuous_fst)).clm_apply
        ((continuous_sphereVec hq).comp continuous_snd))
  · intro x y
    simp only [hμ']
    rw [sphereVec_neg, map_neg, LinearMap.neg_apply, WithLp.toLp_neg]
  · intro x y
    simp only [hμ']
    rw [sphereVec_neg, map_neg, WithLp.toLp_neg]
  · intro z h
    have h0 : μ (sphereVec hq z.1) (sphereVec hq z.2) = 0 := by
      simpa [hμ'] using congrArg (WithLp.ofLp (p := 2)) h
    rcases hμ _ _ h0 with h' | h'
    · exact sphereVec_ne_zero hq z.1 h'
    · exact sphereVec_ne_zero hq z.2 h'

end TopComb.Adams
