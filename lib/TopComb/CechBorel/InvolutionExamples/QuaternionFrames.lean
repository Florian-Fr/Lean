module

public import Mathlib.Analysis.Quaternion

/-!
# Conjugation of the units `i` and `j` by unit quaternions

* `TopComb.exists_conj_i_eq`: every imaginary quaternion of norm one is `g i ḡ` for a unit
  quaternion `g`.
* `TopComb.exists_conj_i_j_eq`: every orthonormal pair of imaginary quaternions is
  `(g i ḡ, g j ḡ)` for a unit quaternion `g`.
* `TopComb.mul_i_eq_iff`: the quaternions which commute with `i` are the complex numbers.
* `TopComb.eq_or_eq_neg_of_conj_eq`: the unit quaternion `g` is determined by `(g i ḡ, g j ḡ)` up
  to its sign.
* `TopComb.imQuat`: the isometry of `ℝ³` with the imaginary quaternions.
-/

@[expose] public section

noncomputable section

open scoped Quaternion

namespace TopComb

/-- The quaternion `i`. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

theorem norm_quatI : ‖quatI‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  simp [quatI]

theorem norm_quatJ : ‖quatJ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  simp [quatJ]

theorem mul_star_eq_one {g : ℍ[ℝ]} (hg : ‖g‖ = 1) : g * star g = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg, mul_one]
  rfl

theorem star_mul_eq_one {g : ℍ[ℝ]} (hg : ‖g‖ = 1) : star g * g = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg, mul_one]
  rfl

theorem re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- `g u ḡ` for a unit quaternion `g = a / |a|` with `a u = v a`. -/
theorem exists_conj_eq_of_mul_eq {a u v : ℍ[ℝ]} (ha : a ≠ 0) (h : a * u = v * a) :
    ∃ r : ℝ, ‖r • a‖ = 1 ∧ (r • a) * u * star (r • a) = v := by
  have h1 : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
  refine ⟨‖a‖⁻¹, h1, ?_⟩
  rw [smul_mul_assoc, h, ← mul_smul_comm, mul_assoc, mul_star_eq_one h1, mul_one]

/-- An imaginary quaternion of norm one has the square `-1`. -/
theorem sq_eq_neg_one_of_re_eq_zero {u : ℍ[ℝ]} (hu : u.re = 0) (h : ‖u‖ = 1) : u * u = -1 := by
  have hs : star u = -u := by
    ext <;> simp [hu]
  have := mul_star_eq_one h
  rw [hs, mul_neg] at this
  rw [← this, neg_neg]

/-- Every imaginary quaternion of norm one is `g i ḡ` for a unit quaternion `g`. -/
theorem exists_conj_i_eq {u : ℍ[ℝ]} (hu : u.re = 0) (h : ‖u‖ = 1) :
    ∃ g : ℍ[ℝ], ‖g‖ = 1 ∧ g * quatI * star g = u := by
  have hI : quatI * quatI = -1 := by ext <;> simp [quatI]
  by_cases ha : 1 - u * quatI = 0
  · have : u = -quatI := by
      have h1 : u * quatI = 1 := (sub_eq_zero.1 ha).symm
      calc u = -(u * quatI * quatI) := by rw [mul_assoc, hI, mul_neg, mul_one, neg_neg]
        _ = -quatI := by rw [h1, one_mul]
    refine ⟨quatJ, ?_, ?_⟩
    · exact norm_quatJ
    · rw [this]
      ext <;> simp [quatI, quatJ]
  · obtain ⟨r, h1, h2⟩ := exists_conj_eq_of_mul_eq (u := quatI) (v := u) ha (by
      rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hI, ← mul_assoc,
        sq_eq_neg_one_of_re_eq_zero hu h, mul_neg, mul_one, neg_mul, one_mul]
      abel)
    exact ⟨_, h1, h2⟩

/-- The quaternions which commute with `i` are the complex numbers `a + b i`. -/
theorem mul_i_eq_iff (g : ℍ[ℝ]) : g * quatI = quatI * g ↔ g.imJ = 0 ∧ g.imK = 0 := by
  simp only [Quaternion.ext_iff, quatI, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

theorem mul_j_eq_iff (g : ℍ[ℝ]) : g * quatJ = quatJ * g ↔ g.imI = 0 ∧ g.imK = 0 := by
  simp only [Quaternion.ext_iff, quatJ, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  constructor
  · rintro ⟨-, h1, -, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- An equation `g u ḡ = g' u ḡ'` for unit quaternions says that `ḡ g'` commutes with `u`. -/
theorem star_mul_mul_eq_of_conj_eq {g g' u : ℍ[ℝ]} (hg : ‖g‖ = 1) (hg' : ‖g'‖ = 1)
    (h : g * u * star g = g' * u * star g') : star g * g' * u = u * (star g * g') := by
  calc star g * g' * u = star g * (g' * u * star g') * g' := by
        rw [mul_assoc (star g) _ g', mul_assoc (g' * u), star_mul_eq_one hg', mul_one, mul_assoc]
    _ = u * (star g * g') := by
        rw [← h, mul_assoc g, ← mul_assoc (star g), star_mul_eq_one hg, one_mul, mul_assoc]

/-- The unit quaternion `g` is determined by `(g i ḡ, g j ḡ)` up to its sign. -/
theorem eq_or_eq_neg_of_conj_eq {g g' : ℍ[ℝ]} (hg : ‖g‖ = 1) (hg' : ‖g'‖ = 1)
    (hI : g * quatI * star g = g' * quatI * star g')
    (hJ : g * quatJ * star g = g' * quatJ * star g') : g' = g ∨ g' = -g := by
  obtain ⟨h1, h2⟩ := (mul_i_eq_iff _).1 (star_mul_mul_eq_of_conj_eq hg hg' hI)
  obtain ⟨h3, -⟩ := (mul_j_eq_iff _).1 (star_mul_mul_eq_of_conj_eq hg hg' hJ)
  set c := star g * g' with hc
  have hc1 : c = (c.re : ℍ[ℝ]) := by ext <;> simp [h1, h2, h3]
  have hn : ‖c‖ = 1 := by rw [hc, norm_mul, norm_star, hg, hg', mul_one]
  have hg2 : g' = g * c := by rw [hc, ← mul_assoc, mul_star_eq_one hg, one_mul]
  rw [hc1, Quaternion.norm_coe, Real.norm_eq_abs] at hn
  rcases eq_or_eq_neg_of_abs_eq hn with h | h <;> rw [h] at hc1
  · exact .inl (by rw [hg2, hc1, Quaternion.coe_one, mul_one])
  · exact .inr (by rw [hg2, hc1, Quaternion.coe_neg, Quaternion.coe_one, mul_neg, mul_one])

open scoped RealInnerProductSpace in
/-- Every orthonormal pair of imaginary quaternions is `(g i ḡ, g j ḡ)` for a unit quaternion
`g`. -/
theorem exists_conj_i_j_eq {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0) (hu1 : ‖u‖ = 1)
    (hv1 : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∃ g : ℍ[ℝ], ‖g‖ = 1 ∧ g * quatI * star g = u ∧ g * quatJ * star g = v := by
  obtain ⟨g, hg, rfl⟩ := exists_conj_i_eq hu hu1
  have hJ : quatJ * quatJ = -1 := by ext <;> simp [quatJ]
  -- `w = ḡ v g` is an imaginary unit orthogonal to `i`
  set w := star g * v * g with hw
  have hvw : v = g * w * star g := by
    rw [hw, ← mul_assoc, ← mul_assoc, mul_star_eq_one hg, one_mul, mul_assoc, mul_star_eq_one hg,
      mul_one]
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_mul, norm_mul, norm_star, hg, hv1, one_mul, one_mul]
  have hw0 : w.re = 0 := by
    rw [hw, re_mul_comm, ← mul_assoc, mul_star_eq_one hg, one_mul, hv]
  have hwI : w.imI = 0 := by
    rw [Quaternion.inner_def, hvw, star_mul, star_mul, star_star, ← mul_assoc, ← mul_assoc,
      mul_assoc (g * quatI), star_mul_eq_one hg, mul_one, re_mul_comm, mul_assoc, ← mul_assoc,
      star_mul_eq_one hg, one_mul] at huv
    simpa [quatI] using huv
  have key : ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ c * quatI = quatI * c ∧ c * quatJ * star c = w := by
    by_cases ha : 1 - w * quatJ = 0
    · have h1 : w * quatJ = 1 := (sub_eq_zero.1 ha).symm
      have : w = -quatJ := by
        calc w = -(w * quatJ * quatJ) := by rw [mul_assoc, hJ, mul_neg, mul_one, neg_neg]
          _ = -quatJ := by rw [h1, one_mul]
      refine ⟨quatI, ?_, rfl, ?_⟩
      · exact norm_quatI
      · rw [this]
        ext <;> simp [quatI, quatJ]
    · obtain ⟨r, h1, h2⟩ := exists_conj_eq_of_mul_eq (u := quatJ) (v := w) ha (by
        rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hJ, ← mul_assoc,
          sq_eq_neg_one_of_re_eq_zero hw0 hw1, mul_neg, mul_one, neg_mul, one_mul]
        abel)
      refine ⟨_, h1, ?_, h2⟩
      rw [mul_i_eq_iff]
      simp [quatJ, hw0, hwI]
  obtain ⟨c, hc, h1, h2⟩ := key
  refine ⟨g * c, by rw [norm_mul, hg, hc, one_mul], ?_, ?_⟩
  · rw [star_mul, mul_assoc g, h1, mul_assoc, mul_assoc, ← mul_assoc c, mul_star_eq_one hc,
      one_mul, mul_assoc]
  · rw [star_mul, mul_assoc g, mul_assoc g, ← mul_assoc _ (star c), h2, ← mul_assoc, ← hvw]

/-! ### Imaginary quaternions as vectors of `ℝ³` -/

/-- The isometry of `ℝ³` with the imaginary quaternions, `x ↦ x₀ i + x₁ j + x₂ k`. -/
def imQuat : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] ℍ[ℝ] where
  toFun x := ⟨0, x 0, x 1, x 2⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
    change (0 : ℝ) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = _
    ring

theorem re_imQuat (x : EuclideanSpace ℝ (Fin 3)) : (imQuat x).re = 0 := rfl

/-- The coordinates of the imaginary part of a quaternion. -/
def imCoord (u : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u.imI, u.imJ, u.imK]

theorem continuous_imCoord : Continuous imCoord := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Quaternion.continuous_imI, Quaternion.continuous_imJ, Quaternion.continuous_imK]

theorem imQuat_imCoord {u : ℍ[ℝ]} (hu : u.re = 0) : imQuat (imCoord u) = u :=
  Quaternion.ext _ _ hu.symm rfl rfl rfl

theorem imCoord_imQuat (x : EuclideanSpace ℝ (Fin 3)) : imCoord (imQuat x) = x := by
  ext i
  fin_cases i <;> rfl

theorem re_conj (g u : ℍ[ℝ]) (hu : u.re = 0) : (g * u * star g).re = 0 := by
  rw [re_mul_comm, ← mul_assoc, Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul,
    Quaternion.re_smul, hu, smul_zero]

theorem norm_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (u : ℍ[ℝ]) : ‖g * u * star g‖ = ‖u‖ := by
  rw [norm_mul, norm_mul, norm_star, hg, one_mul, mul_one]

open scoped RealInnerProductSpace in
theorem inner_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (u v : ℍ[ℝ]) :
    ⟪g * u * star g, g * v * star g⟫ = ⟪u, v⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_mul, star_star, ← mul_assoc,
    mul_assoc (g * u), star_mul_eq_one hg, mul_one, re_mul_comm, mul_assoc (star v),
    ← mul_assoc (star g), star_mul_eq_one hg, one_mul, re_mul_comm]

theorem norm_imCoord {u : ℍ[ℝ]} (hu : u.re = 0) : ‖imCoord u‖ = ‖u‖ := by
  rw [← imQuat.norm_map, imQuat_imCoord hu]

end TopComb
