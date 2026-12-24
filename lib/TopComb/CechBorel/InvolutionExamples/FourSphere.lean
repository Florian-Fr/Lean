module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TopComb.CechBorel.InvolutionExamples.QuaternionFrames
public import TopComb.CechBorel.InvolutionExamples.SkewInvolutions

/-!
# Smooth involutions on `S⁴ × Sᵐ` with fixed point set `ℂP³`

Let `m ≥ 5` and `ℝᵐ⁺¹ = Im ℍ ⊕ Im ℍ ⊕ ℝᵏ`, `k = m - 5`. For a point `x = (a, b)` of `S⁴ ⊂ ℝ ⊕ ℍ` let
`A_x(u₁, u₂) = (1 + a²)⁻¹ (2a u₁ + b̄ u₂ b, b u₁ b̄ - 2a u₂)`. Then
`T(x, (u, t)) = (x, (A_x(u), -t))` is a smooth involution on `S⁴ × Sᵐ`, and its fixed point set is
homeomorphic to `ℂP³` (`TopComb.fixedFourSphereHomeomorph`).

This is an example of Su for case (3) of Theorem VII.8.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 414. The book uses that `ℂP³` is an `S²`-bundle
over `S⁴`. Here the bundle is given by the spaces of the fixed vectors of the maps `A_x`.

**Proof.** The fixed points are the points with `(1 - a)² u₁ = b̄ u₂ b`, `(1 + a)² u₂ = b u₁ b̄` and
`t = 0`. For `h = (h₁, h₂) ∈ S⁷ ⊂ ℍ²` let `x = (|h₁|² - |h₂|², 2 h₂ h̄₁)`, and let `u` be the unit
vector which is a positive multiple of `(h₁ i h̄₁, h₂ i h̄₂)`. These are the fixed points, and `h`
is determined by its image up to the right multiplication by a unit complex number.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti Topology
open scoped Manifold ContDiff RealInnerProductSpace Quaternion

namespace TopComb

/-! ### Conjugations by quaternions -/

theorem conj_conj_eq_smul (b u : ℍ[ℝ]) :
    star b * (b * u * star b) * b = (Quaternion.normSq b ^ 2) • u := by
  rw [mul_assoc b, ← mul_assoc (star b) b, Quaternion.star_mul_self, mul_assoc, mul_assoc u,
    Quaternion.star_mul_self, Quaternion.mul_coe_eq_smul, mul_smul_comm,
    Quaternion.coe_mul_eq_smul, smul_smul, sq]

theorem conj_conj_eq_smul' (b u : ℍ[ℝ]) :
    b * (star b * u * b) * star b = (Quaternion.normSq b ^ 2) • u := by
  have h := conj_conj_eq_smul (star b) u
  rwa [star_star, Quaternion.normSq_star] at h

theorem inner_conj_right (b u v : ℍ[ℝ]) : ⟪u, star b * v * b⟫ = ⟪b * u * star b, v⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_mul, star_star, ← mul_assoc,
    ← mul_assoc, re_mul_comm, ← mul_assoc, ← mul_assoc]

theorem norm_conj_eq (b u : ℍ[ℝ]) : ‖b * u * star b‖ = ‖b‖ ^ 2 * ‖u‖ := by
  rw [norm_mul, norm_mul, norm_star]
  ring

/-- The first component `(1 + a²)⁻¹ (2a u₁ + b̄ u₂ b)` of `A_x(u₁, u₂)`. -/
def twistFst (a : ℝ) (b u v : ℍ[ℝ]) : ℍ[ℝ] := (1 + a ^ 2)⁻¹ • ((2 * a) • u + star b * v * b)

/-- The second component `(1 + a²)⁻¹ (b u₁ b̄ - 2a u₂)` of `A_x(u₁, u₂)`. -/
def twistSnd (a : ℝ) (b u v : ℍ[ℝ]) : ℍ[ℝ] := (1 + a ^ 2)⁻¹ • (b * u * star b - (2 * a) • v)

section Twist

variable {a : ℝ} {b : ℍ[ℝ]}

theorem re_twistFst {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0) : (twistFst a b u v).re = 0 := by
  have h := re_conj (star b) v hv
  rw [star_star] at h
  rw [twistFst, Quaternion.re_smul, Quaternion.re_add, Quaternion.re_smul, hu, h, smul_zero,
    add_zero, smul_zero]

theorem re_twistSnd {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0) : (twistSnd a b u v).re = 0 := by
  rw [twistSnd, Quaternion.re_smul, Quaternion.re_sub, Quaternion.re_smul, hv, re_conj b u hu,
    smul_zero, sub_zero, smul_zero]

variable (h : a ^ 2 + ‖b‖ ^ 2 = 1)

include h

theorem twistFst_twist (u v : ℍ[ℝ]) :
    twistFst a b (twistFst a b u v) (twistSnd a b u v) = u := by
  have hb : Quaternion.normSq b = 1 - a ^ 2 := by
    rw [Quaternion.normSq_eq_norm_mul_self]
    linarith
  have h1 : (1 + a ^ 2) ≠ 0 := by positivity
  rw [twistFst, twistSnd, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, conj_conj_eq_smul, hb,
    mul_smul_comm, smul_mul_assoc, twistFst]
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

theorem twistSnd_twist (u v : ℍ[ℝ]) :
    twistSnd a b (twistFst a b u v) (twistSnd a b u v) = v := by
  have hb : Quaternion.normSq b = 1 - a ^ 2 := by
    rw [Quaternion.normSq_eq_norm_mul_self]
    linarith
  have h1 : (1 + a ^ 2) ≠ 0 := by positivity
  rw [twistSnd, twistFst, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, conj_conj_eq_smul', hb,
    mul_smul_comm, smul_mul_assoc, twistSnd]
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

theorem norm_twist (u v : ℍ[ℝ]) :
    ‖twistFst a b u v‖ ^ 2 + ‖twistSnd a b u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h1 : (1 + a ^ 2) ≠ 0 := by positivity
  have h2 : ‖star b * v * b‖ = ‖b‖ ^ 2 * ‖v‖ := by
    have := norm_conj_eq (star b) v
    rwa [star_star, norm_star] at this
  rw [twistFst, twistSnd, norm_smul, norm_smul, mul_pow, mul_pow, norm_add_sq_real,
    norm_sub_sq_real, h2, norm_conj_eq, real_inner_smul_left, real_inner_smul_right,
    inner_conj_right, show ‖b‖ ^ 2 = 1 - a ^ 2 by linarith]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

omit h in
/-- The fixed vectors of `A_x`. -/
theorem twist_eq_self_iff (u v : ℍ[ℝ]) :
    twistFst a b u v = u ∧ twistSnd a b u v = v ↔
      star b * v * b = ((1 - a) ^ 2) • u ∧ b * u * star b = ((1 + a) ^ 2) • v := by
  have h1 : (1 + a ^ 2) ≠ 0 := by positivity
  rw [twistFst, twistSnd, inv_smul_eq_iff₀ h1, inv_smul_eq_iff₀ h1, ← eq_sub_iff_add_eq',
    sub_eq_iff_eq_add, ← sub_smul, ← add_smul]
  refine and_congr (Eq.congr rfl ?_) (Eq.congr rfl ?_) <;> congr 1 <;> ring

end Twist

/-! ### Pairs of quaternions -/

/-- `h i h̄` for a quaternion `h`. -/
def conjI (h : ℍ[ℝ]) : ℍ[ℝ] := h * quatI * star h

theorem re_conjI (h : ℍ[ℝ]) : (conjI h).re = 0 := re_conj h quatI rfl

theorem norm_conjI (h : ℍ[ℝ]) : ‖conjI h‖ = ‖h‖ ^ 2 := by
  rw [conjI, norm_conj_eq, norm_quatI, mul_one]

theorem conjI_smul (r : ℝ) (h : ℍ[ℝ]) : conjI (r • h) = r ^ 2 • conjI h := by
  rw [conjI, conjI, Quaternion.star_smul, smul_mul_assoc, smul_mul_smul_comm, sq]

theorem conjI_mul (b h : ℍ[ℝ]) : conjI (b * h) = b * conjI h * star b := by
  rw [conjI, conjI, star_mul]
  simp only [mul_assoc]

/-- `(h l) i (h l)⁻ = h i h̄` if and only if `l` commutes with `i`, for `h ≠ 0` and `|l| = 1`. -/
theorem conjI_mul_eq_iff {h l : ℍ[ℝ]} (h0 : h ≠ 0) (hl : ‖l‖ = 1) :
    conjI (h * l) = conjI h ↔ l * quatI = quatI * l := by
  have h1 : conjI (h * l) = h * (l * quatI * star l) * star h := by
    rw [conjI, star_mul]
    simp only [mul_assoc]
  rw [h1, conjI, mul_left_inj' (star_ne_zero.2 h0), mul_right_inj' h0]
  constructor
  · intro h2
    calc l * quatI = l * quatI * (star l * l) := by rw [star_mul_eq_one hl, mul_one]
      _ = quatI * l := by rw [← mul_assoc, h2]
  · intro h2
    rw [h2, mul_assoc, mul_star_eq_one hl, mul_one]

/-- Two pairs of quaternions with the same values of `|h₁|`, `|h₂|`, `h₂ h̄₁`, `h₁ i h̄₁` and
`h₂ i h̄₂` differ by the right multiplication by a unit quaternion which commutes with `i`. -/
theorem exists_mul_eq_of_conjI_eq {h₁ h₂ k₁ k₂ : ℍ[ℝ]} (h : h₁ ≠ 0 ∨ h₂ ≠ 0) (h1 : ‖k₁‖ = ‖h₁‖)
    (h2 : ‖k₂‖ = ‖h₂‖) (h21 : k₂ * star k₁ = h₂ * star h₁) (hI1 : conjI k₁ = conjI h₁)
    (hI2 : conjI k₂ = conjI h₂) :
    ∃ l : ℍ[ℝ], ‖l‖ = 1 ∧ l * quatI = quatI * l ∧ k₁ = h₁ * l ∧ k₂ = h₂ * l := by
  have hinv : ∀ {x y : ℍ[ℝ]}, x ≠ 0 → ‖y‖ = ‖x‖ → ‖x⁻¹ * y‖ = 1 := fun hx hy => by
    rw [norm_mul, norm_inv, hy, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  by_cases h0 : h₁ = 0
  · have hk : k₁ = 0 := norm_eq_zero.1 (by rw [h1, h0, norm_zero])
    have h0' : h₂ ≠ 0 := h.resolve_left (not_not.2 h0)
    have hl : k₂ = h₂ * (h₂⁻¹ * k₂) := by rw [← mul_assoc, mul_inv_cancel₀ h0', one_mul]
    refine ⟨h₂⁻¹ * k₂, hinv h0' h2, (conjI_mul_eq_iff h0' (hinv h0' h2)).1 ?_, ?_, hl⟩
    · rw [← hl, hI2]
    · rw [hk, h0, zero_mul]
  · have hl : k₁ = h₁ * (h₁⁻¹ * k₁) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    have hn := hinv h0 h1
    refine ⟨h₁⁻¹ * k₁, hn, (conjI_mul_eq_iff h0 hn).1 ?_, hl, ?_⟩
    · rw [← hl, hI1]
    · generalize h₁⁻¹ * k₁ = l at hl hn
      rw [hl, star_mul, ← mul_assoc, mul_left_inj' (star_ne_zero.2 h0)] at h21
      rw [← h21, mul_assoc, star_mul_eq_one hn, mul_one]

/-- The values `x = (|h₁|² - |h₂|², 2 h₂ h̄₁)` and `u = (h₁ i h̄₁, h₂ i h̄₂)` for
`|h₁|² + |h₂|² = 1` satisfy `|x| = 1`, `b̄ u₂ b = (1 - a)² u₁` and `b u₁ b̄ = (1 + a)² u₂`. -/
theorem pair_relations {h₁ h₂ : ℍ[ℝ]} (h : ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 = 1) :
    (‖h₁‖ ^ 2 - ‖h₂‖ ^ 2) ^ 2 + ‖(2 : ℝ) • (h₂ * star h₁)‖ ^ 2 = 1 ∧
      star ((2 : ℝ) • (h₂ * star h₁)) * conjI h₂ * ((2 : ℝ) • (h₂ * star h₁)) =
        ((1 - (‖h₁‖ ^ 2 - ‖h₂‖ ^ 2)) ^ 2) • conjI h₁ ∧
      ((2 : ℝ) • (h₂ * star h₁)) * conjI h₁ * star ((2 : ℝ) • (h₂ * star h₁)) =
        ((1 + (‖h₁‖ ^ 2 - ‖h₂‖ ^ 2)) ^ 2) • conjI h₂ := by
  have key : ∀ x y : ℍ[ℝ], (x * star y) * conjI y * star (x * star y) =
      (‖y‖ ^ 2) ^ 2 • conjI x := fun x y => by
    have hy : star y * y = ((‖y‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
    calc (x * star y) * conjI y * star (x * star y) =
          x * (star y * y) * quatI * (star y * y) * star x := by
            rw [conjI, star_mul, star_star]
            simp only [mul_assoc]
      _ = (‖y‖ ^ 2) ^ 2 • conjI x := by
            rw [hy, Quaternion.mul_coe_eq_smul, smul_mul_assoc, Quaternion.mul_coe_eq_smul,
              smul_mul_assoc, smul_mul_assoc, smul_smul, conjI, sq (‖y‖ ^ 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_mul, norm_star, mul_pow, mul_pow, Real.norm_ofNat]
    linear_combination (‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 + 1) * h
  · have h1 := key h₁ h₂
    rw [star_mul, star_star] at h1
    rw [Quaternion.star_smul, star_mul, star_star, smul_mul_assoc, smul_mul_smul_comm, h1,
      smul_smul]
    congr 1
    rw [show ‖h₁‖ ^ 2 = 1 - ‖h₂‖ ^ 2 by linarith]
    ring
  · rw [Quaternion.star_smul, smul_mul_assoc, smul_mul_smul_comm, key h₂ h₁, smul_smul]
    congr 1
    rw [show ‖h₂‖ ^ 2 = 1 - ‖h₁‖ ^ 2 by linarith]
    ring

theorem mul_smul_mul_eq {b b' u v : ℍ[ℝ]} {r : ℝ} (c : ℝ) (h : b * u * b' = r • v) :
    b * (c • u) * b' = r • c • v := by
  rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]

/-- Every solution of the equations of the fixed points is given by a pair of quaternions. -/
theorem exists_pair {a : ℝ} {b u v : ℍ[ℝ]} (h : a ^ 2 + ‖b‖ ^ 2 = 1) (hu : u.re = 0)
    (hv : v.re = 0) (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (h1 : star b * v * b = ((1 - a) ^ 2) • u)
    (h2 : b * u * star b = ((1 + a) ^ 2) • v) :
    ∃ (h₁ h₂ : ℍ[ℝ]) (c : ℝ), ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 = 1 ∧ ‖h₁‖ ^ 2 - ‖h₂‖ ^ 2 = a ∧
      (2 : ℝ) • (h₂ * star h₁) = b ∧ 0 < c ∧ conjI h₁ = c • u ∧ conjI h₂ = c • v := by
  have hb := norm_nonneg b
  rcases eq_or_ne a (-1) with rfl | ha
  · have hb0 : b = 0 := norm_eq_zero.1 (by nlinarith)
    have hu0 : u = 0 := by
      rw [hb0, mul_zero, eq_comm, smul_eq_zero] at h1
      exact h1.resolve_left (by norm_num)
    rw [hu0, norm_zero, zero_pow two_ne_zero, zero_add, ← one_pow 2,
      sq_eq_sq₀ (norm_nonneg v) zero_le_one] at huv
    obtain ⟨g, hg, hgv⟩ := exists_conj_i_eq hv huv
    refine ⟨0, g, 1, ?_, ?_, ?_, one_pos, ?_, ?_⟩
    · rw [hg, norm_zero]
      norm_num
    · rw [hg, norm_zero]
      norm_num
    · rw [star_zero, mul_zero, smul_zero, hb0]
    · rw [hu0, smul_zero, conjI, zero_mul, zero_mul]
    · rw [one_smul, conjI, hgv]
  · have ha0 : 0 < 1 + a := by
      have h3 : -1 ≤ a := by nlinarith
      have := lt_of_le_of_ne h3 ha.symm
      linarith
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero, zero_mul, eq_comm, smul_eq_zero] at h2
      rw [h2.resolve_left (by positivity), norm_zero] at huv
      norm_num at huv
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    obtain ⟨g, hg, hgu⟩ := exists_conj_i_eq (u := ‖u‖⁻¹ • u)
      (by rw [Quaternion.re_smul, hu, smul_zero])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne'])
    set r := √((1 + a) / 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r ^ 2 = (1 + a) / 2 := Real.sq_sqrt (by positivity)
    have hb2 : ‖b‖ ^ 2 = (1 - a) * (1 + a) := by linarith
    have hn1 : ‖r • g‖ ^ 2 = (1 + a) / 2 := by
      rw [norm_smul, hg, mul_one, Real.norm_eq_abs, sq_abs, hr2]
    have hn2 : ‖(2 * r)⁻¹ • (b * g)‖ ^ 2 = (1 - a) / 2 := by
      rw [norm_smul, norm_mul, hg, mul_one, Real.norm_eq_abs, mul_pow, sq_abs, hb2, inv_pow,
        mul_pow, hr2]
      field_simp
    refine ⟨r • g, (2 * r)⁻¹ • (b * g), (1 + a) / (2 * ‖u‖), ?_, ?_, ?_, by positivity, ?_, ?_⟩
    · rw [hn1, hn2]
      ring
    · rw [hn1, hn2]
      ring
    · rw [Quaternion.star_smul, smul_mul_smul_comm, mul_assoc, mul_star_eq_one hg, mul_one,
        smul_smul]
      convert one_smul ℝ b using 2
      field_simp
    · rw [conjI_smul, conjI, hgu, smul_smul, hr2]
      congr 1
      field_simp
    · rw [conjI_smul, conjI_mul, conjI, hgu, mul_smul_comm, smul_mul_assoc, h2, smul_smul,
        smul_smul, inv_pow, mul_pow, hr2]
      congr 1
      field_simp

/-! ### Pairs of complex numbers as quaternions -/

/-- The quaternion `z + j w` for complex numbers `z`, `w`. The scalar multiplication of `(z, w)` by
`c` is the right multiplication of `z + j w` by `c`. -/
def pairQuat (z w : ℂ) : ℍ[ℝ] := ⟨z.re, z.im, w.re, -w.im⟩

theorem pairQuat_mul (c z w : ℂ) : pairQuat (c * z) (c * w) = pairQuat z w * pairQuat c 0 := by
  ext <;> simp [pairQuat] <;> ring

theorem norm_pairQuat_sq (z w : ℂ) : ‖pairQuat z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  change z.re ^ 2 + z.im ^ 2 + w.re ^ 2 + (-w.im) ^ 2 = _
  ring

theorem pairQuat_injective {z w z' w' : ℂ} (h : pairQuat z w = pairQuat z' w') :
    z = z' ∧ w = w' := by
  rw [Quaternion.ext_iff] at h
  exact ⟨Complex.ext h.1 h.2.1, Complex.ext h.2.2.1 (neg_injective h.2.2.2)⟩

theorem pairQuat_eq (q : ℍ[ℝ]) : pairQuat ⟨q.re, q.imI⟩ ⟨q.imJ, -q.imK⟩ = q :=
  Quaternion.ext _ _ rfl rfl rfl (neg_neg _)

theorem pairQuat_comm_i (c : ℂ) : pairQuat c 0 * quatI = quatI * pairQuat c 0 :=
  (mul_i_eq_iff _).2 ⟨rfl, neg_zero⟩

theorem continuous_pairQuat : Continuous fun p : ℂ × ℂ => pairQuat p.1 p.2 := by
  refine Quaternion.linearIsometryEquivTuple.toHomeomorph.isInducing.continuous_iff.2
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact Complex.continuous_re.comp continuous_snd
  · exact (Complex.continuous_im.comp continuous_snd).neg

/-! ### The involution -/

/-- The space `Im ℍ ⊕ Im ℍ ⊕ ℝᵏ`. -/
abbrev TwistSpace (k : ℕ) : Type :=
  WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
    EuclideanSpace ℝ (Fin k))

theorem contDiff_imCoord : ContDiff ℝ ∞ imCoord := by
  let L : ℍ[ℝ] →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := imCoord
      map_add' := fun u v => by ext i; fin_cases i <;> rfl
      map_smul' := fun c u => by ext i; fin_cases i <;> rfl }
  exact L.toContinuousLinearMap.contDiff

theorem contDiff_star_quaternion : ContDiff ℝ ∞ fun q : ℍ[ℝ] => star q := by
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun q => star q
      map_add' := star_add
      map_smul' := fun c u => Quaternion.star_smul c u }
  exact L.toContinuousLinearMap.contDiff

section WithLp

variable {α β : Type*} [NormedAddCommGroup α] [InnerProductSpace ℝ α] [NormedAddCommGroup β]
  [InnerProductSpace ℝ β]

theorem contDiff_withLp_fst : ContDiff ℝ ∞ fun x : WithLp 2 (α × β) => x.fst :=
  (WithLp.fstL 2 ℝ α β).contDiff

theorem contDiff_withLp_snd : ContDiff ℝ ∞ fun x : WithLp 2 (α × β) => x.snd :=
  (WithLp.sndL 2 ℝ α β).contDiff

theorem contDiff_withLp_toLp : ContDiff ℝ ∞ fun x : α × β => WithLp.toLp 2 x :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ α β).symm.contDiff

end WithLp

theorem sq_norm_fst_add {x : WithLp 2 (ℝ × ℍ[ℝ])} (hx : ‖x‖ = 1) :
    x.fst ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  rw [hx, one_pow, Real.norm_eq_abs, sq_abs] at h
  exact h.symm

/-- The involution `(x, (u, t)) ↦ (x, (A_x(u), -t))` on `S(ℝ ⊕ ℍ) × S(Im ℍ ⊕ Im ℍ ⊕ ℝᵏ)`. -/
def fourSphereInvolution (k : ℕ) : SkewInvolution (WithLp 2 (ℝ × ℍ[ℝ])) (TwistSpace k) where
  base := id
  fibre x y := WithLp.toLp 2 (WithLp.toLp 2
    (imCoord (twistFst x.fst x.snd (imQuat y.fst.fst) (imQuat y.fst.snd)),
      imCoord (twistSnd x.fst x.snd (imQuat y.fst.fst) (imQuat y.fst.snd))), -y.snd)
  contDiff_base := contDiff_id
  contDiff_fibre := by
    have ha : ContDiff ℝ ∞ fun p : WithLp 2 (ℝ × ℍ[ℝ]) × TwistSpace k => p.1.fst :=
      contDiff_withLp_fst.comp contDiff_fst
    have hb : ContDiff ℝ ∞ fun p : WithLp 2 (ℝ × ℍ[ℝ]) × TwistSpace k => p.1.snd :=
      contDiff_withLp_snd.comp contDiff_fst
    have hy : ContDiff ℝ ∞ fun p : WithLp 2 (ℝ × ℍ[ℝ]) × TwistSpace k => p.2.fst :=
      contDiff_withLp_fst.comp contDiff_snd
    have hu : ContDiff ℝ ∞ fun p : WithLp 2 (ℝ × ℍ[ℝ]) × TwistSpace k => imQuat p.2.fst.fst :=
      imQuat.contDiff.comp (contDiff_withLp_fst.comp hy)
    have hv : ContDiff ℝ ∞ fun p : WithLp 2 (ℝ × ℍ[ℝ]) × TwistSpace k => imQuat p.2.fst.snd :=
      imQuat.contDiff.comp (contDiff_withLp_snd.comp hy)
    have hbs := contDiff_star_quaternion.comp hb
    have hc : ContDiff ℝ ∞ fun p : WithLp 2 (ℝ × ℍ[ℝ]) × TwistSpace k => (1 + p.1.fst ^ 2)⁻¹ :=
      (contDiff_const.add (ha.pow 2)).inv fun p => by positivity
    have h2a : ContDiff ℝ ∞ fun p : WithLp 2 (ℝ × ℍ[ℝ]) × TwistSpace k => 2 * p.1.fst :=
      contDiff_const.mul ha
    refine contDiff_withLp_toLp.comp (ContDiff.prodMk
      (contDiff_withLp_toLp.comp (ContDiff.prodMk ?_ ?_))
      (contDiff_withLp_snd.comp contDiff_snd).neg)
    · exact contDiff_imCoord.comp (hc.smul ((h2a.smul hu).add ((hbs.mul hv).mul hb)))
    · exact contDiff_imCoord.comp (hc.smul (((hb.mul hu).mul hbs).sub (h2a.smul hv)))
  norm_base _ hx := hx
  norm_fibre x y hx hy := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    have h := WithLp.prod_norm_sq_eq_of_L2 y
    rw [WithLp.prod_norm_sq_eq_of_L2 y.fst] at h
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [norm_imCoord (re_twistFst (re_imQuat _) (re_imQuat _)),
      norm_imCoord (re_twistSnd (re_imQuat _) (re_imQuat _)), norm_twist (sq_norm_fst_add hx),
      imQuat.norm_map, imQuat.norm_map, norm_neg, ← h, hy]
  base_base _ _ := rfl
  fibre_fibre x y hx _ := by
    have h1 := re_twistFst (a := x.fst) (b := x.snd) (re_imQuat y.fst.fst) (re_imQuat y.fst.snd)
    have h2 := re_twistSnd (a := x.fst) (b := x.snd) (re_imQuat y.fst.fst) (re_imQuat y.fst.snd)
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, id, imQuat_imCoord h1, imQuat_imCoord h2,
      twistFst_twist (sq_norm_fst_add hx), twistSnd_twist (sq_norm_fst_add hx), imCoord_imQuat,
      neg_neg]
    rfl

/-- **The equations of the fixed points**: `t = 0`, `b̄ u₂ b = (1 - a)² u₁` and
`b u₁ b̄ = (1 + a)² u₂`. -/
theorem fourSphereInvolution_toMap_eq_self_iff {k : ℕ}
    (p : sphere (0 : WithLp 2 (ℝ × ℍ[ℝ])) 1 × sphere (0 : TwistSpace k) 1) :
    (fourSphereInvolution k).toMap p = p ↔ p.2.1.snd = 0 ∧
      star p.1.1.snd * imQuat p.2.1.fst.snd * p.1.1.snd =
        ((1 - p.1.1.fst) ^ 2) • imQuat p.2.1.fst.fst ∧
      p.1.1.snd * imQuat p.2.1.fst.fst * star p.1.1.snd =
        ((1 + p.1.1.fst) ^ 2) • imQuat p.2.1.fst.snd := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
  rw [SkewInvolution.toMap_eq_self_iff, ← twist_eq_self_iff]
  have h1 := re_twistFst (a := x.fst) (b := x.snd) (re_imQuat y.fst.fst) (re_imQuat y.fst.snd)
  have h2 := re_twistSnd (a := x.fst) (b := x.snd) (re_imQuat y.fst.fst) (re_imQuat y.fst.snd)
  constructor
  · rintro ⟨-, h⟩
    have h3 : -y.snd = y.snd := congrArg WithLp.snd h
    refine ⟨?_, ?_, ?_⟩
    · ext i
      have h4 : -y.snd i = y.snd i := congrArg (· i) h3
      change y.snd i = 0
      linarith
    · exact (imQuat_imCoord h1).symm.trans
        (congrArg (fun z : TwistSpace k => imQuat z.fst.fst) h)
    · exact (imQuat_imCoord h2).symm.trans
        (congrArg (fun z : TwistSpace k => imQuat z.fst.snd) h)
  · rintro ⟨h3, h4, h5⟩
    refine ⟨rfl, ?_⟩
    change WithLp.toLp 2 (WithLp.toLp 2 (imCoord (twistFst x.fst x.snd (imQuat y.fst.fst)
      (imQuat y.fst.snd)), imCoord (twistSnd x.fst x.snd (imQuat y.fst.fst)
      (imQuat y.fst.snd))), -y.snd) = y
    change y.snd = 0 at h3
    change twistFst x.fst x.snd _ _ = _ at h4
    change twistSnd x.fst x.snd _ _ = _ at h5
    rw [h4, h5, imCoord_imQuat, imCoord_imQuat, h3, neg_zero, ← h3]
    rfl

/-! ### The fixed point set is `ℂP³` -/

/-- The quaternion `h₁ = z₀ + j z₁` for a point `z` of `S⁷ ⊂ ℂ⁴`. -/
def quatFst (z : EuclideanSpace ℂ (Fin (3 + 1))) : ℍ[ℝ] := pairQuat (z 0) (z 1)

/-- The quaternion `h₂ = z₂ + j z₃` for a point `z` of `S⁷ ⊂ ℂ⁴`. -/
def quatSnd (z : EuclideanSpace ℂ (Fin (3 + 1))) : ℍ[ℝ] := pairQuat (z 2) (z 3)

theorem norm_quat_add {z : EuclideanSpace ℂ (Fin (3 + 1))} (hz : ‖z‖ = 1) :
    ‖quatFst z‖ ^ 2 + ‖quatSnd z‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq z
  rw [hz, one_pow, Fin.sum_univ_four] at h
  rw [quatFst, quatSnd, norm_pairQuat_sq, norm_pairQuat_sq, h]
  ring

theorem continuous_quatFst : Continuous quatFst :=
  continuous_pairQuat.comp ((PiLp.continuous_apply 2 (fun _ => ℂ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ => ℂ) 1))

theorem continuous_quatSnd : Continuous quatSnd :=
  continuous_pairQuat.comp ((PiLp.continuous_apply 2 (fun _ => ℂ) 2).prodMk
    (PiLp.continuous_apply 2 (fun _ => ℂ) 3))

/-- The norm of `(h₁ i h̄₁, h₂ i h̄₂)`. -/
def pairNorm (h₁ h₂ : ℍ[ℝ]) : ℝ := √(‖conjI h₁‖ ^ 2 + ‖conjI h₂‖ ^ 2)

theorem pairNorm_pos {h₁ h₂ : ℍ[ℝ]} (h : ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 = 1) : 0 < pairNorm h₁ h₂ := by
  refine Real.sqrt_pos.2 ?_
  rw [norm_conjI, norm_conjI]
  nlinarith [sq_nonneg (‖h₁‖ ^ 2 - ‖h₂‖ ^ 2)]

/-- The map `h ↦ ((|h₁|² - |h₂|², 2 h₂ h̄₁), (h₁ i h̄₁, h₂ i h̄₂) / |(h₁ i h̄₁, h₂ i h̄₂)|)` of `S⁷`
to `S⁴ × Sᵐ`. -/
def twistorMap (k : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (3 + 1))) 1) :
    sphere (0 : WithLp 2 (ℝ × ℍ[ℝ])) 1 × sphere (0 : TwistSpace k) 1 :=
  (⟨WithLp.toLp 2 (‖quatFst z.1‖ ^ 2 - ‖quatSnd z.1‖ ^ 2,
      (2 : ℝ) • (quatSnd z.1 * star (quatFst z.1))), mem_sphere_zero_iff_norm.2 (by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2, one_pow,
          Real.norm_eq_abs, sq_abs]
        exact (pair_relations (norm_quat_add (norm_eq_of_mem_sphere z))).1)⟩,
    ⟨WithLp.toLp 2 (WithLp.toLp 2
      (imCoord ((pairNorm (quatFst z.1) (quatSnd z.1))⁻¹ • conjI (quatFst z.1)),
        imCoord ((pairNorm (quatFst z.1) (quatSnd z.1))⁻¹ • conjI (quatSnd z.1))), 0),
      mem_sphere_zero_iff_norm.2 (by
        have h0 := pairNorm_pos (norm_quat_add (norm_eq_of_mem_sphere z))
        have h1 : ∀ q : ℍ[ℝ], ((pairNorm (quatFst z.1) (quatSnd z.1))⁻¹ • conjI q).re = 0 :=
          fun q => by rw [Quaternion.re_smul, re_conjI, smul_zero]
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        rw [norm_imCoord (h1 _), norm_imCoord (h1 _), norm_zero, zero_pow two_ne_zero, add_zero,
          norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, Real.norm_eq_abs, sq_abs, inv_pow,
          pairNorm, Real.sq_sqrt (by positivity), one_pow]
        refine inv_mul_cancel₀ (Real.sqrt_pos.1 h0).ne')⟩)

theorem continuous_twistorMap (k : ℕ) : Continuous (twistorMap k) := by
  have h1 : Continuous fun z : sphere (0 : EuclideanSpace ℂ (Fin (3 + 1))) 1 => quatFst z.1 :=
    continuous_quatFst.comp continuous_subtype_val
  have h2 : Continuous fun z : sphere (0 : EuclideanSpace ℂ (Fin (3 + 1))) 1 => quatSnd z.1 :=
    continuous_quatSnd.comp continuous_subtype_val
  have hc : Continuous conjI :=
    (continuous_id.mul continuous_const).mul continuous_star
  have hn : Continuous fun z : sphere (0 : EuclideanSpace ℂ (Fin (3 + 1))) 1 =>
      (pairNorm (quatFst z.1) (quatSnd z.1))⁻¹ :=
    (Real.continuous_sqrt.comp (((hc.comp h1).norm.pow 2).add ((hc.comp h2).norm.pow 2))).inv₀
      fun z => (pairNorm_pos (norm_quat_add (norm_eq_of_mem_sphere z))).ne'
  refine (((WithLp.prod_continuous_toLp 2 _ _).comp (((h1.norm.pow 2).sub (h2.norm.pow 2)).prodMk
    ((h2.mul (continuous_star.comp h1)).const_smul (2 : ℝ)))).subtype_mk _).prodMk
    (((WithLp.prod_continuous_toLp 2 _ _).comp (((WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_imCoord.comp (hn.smul (hc.comp h1))).prodMk
        (continuous_imCoord.comp (hn.smul (hc.comp h2))))).prodMk continuous_const)).subtype_mk _)

theorem twistorMap_eq_of_mul_eq (k : ℕ) {z w : sphere (0 : EuclideanSpace ℂ (Fin (3 + 1))) 1}
    {l : ℍ[ℝ]} (hl : ‖l‖ = 1) (hlI : l * quatI = quatI * l) (h1 : quatFst z.1 = quatFst w.1 * l)
    (h2 : quatSnd z.1 = quatSnd w.1 * l) : twistorMap k z = twistorMap k w := by
  have hn : ∀ h : ℍ[ℝ], ‖h * l‖ = ‖h‖ := fun h => by rw [norm_mul, hl, mul_one]
  have hI : ∀ h : ℍ[ℝ], conjI (h * l) = conjI h := fun h => by
    by_cases h0 : h = 0
    · rw [h0, zero_mul]
    · exact (conjI_mul_eq_iff h0 hl).2 hlI
  have h21 : quatSnd z.1 * star (quatFst z.1) = quatSnd w.1 * star (quatFst w.1) := by
    rw [h1, h2, star_mul, mul_assoc, ← mul_assoc l, mul_star_eq_one hl, one_mul]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
    rw [h21, h1, h2, hn, hn]
  · change WithLp.toLp 2 (WithLp.toLp 2 (_, _), _) = WithLp.toLp 2 (WithLp.toLp 2 (_, _), _)
    rw [h1, h2, pairNorm, hI, hI]
    rfl

theorem exists_mul_eq_of_twistorMap_eq {k : ℕ}
    {z w : sphere (0 : EuclideanSpace ℂ (Fin (3 + 1))) 1} (h : twistorMap k z = twistorMap k w) :
    ∃ l : ℍ[ℝ], ‖l‖ = 1 ∧ l * quatI = quatI * l ∧ quatFst z.1 = quatFst w.1 * l ∧
      quatSnd z.1 = quatSnd w.1 * l := by
  have hz := norm_quat_add (norm_eq_of_mem_sphere z)
  have hw := norm_quat_add (norm_eq_of_mem_sphere w)
  have h1 : ‖quatFst z.1‖ ^ 2 - ‖quatSnd z.1‖ ^ 2 = ‖quatFst w.1‖ ^ 2 - ‖quatSnd w.1‖ ^ 2 :=
    congrArg (fun p => p.1.1.fst) h
  have h2 : (2 : ℝ) • (quatSnd z.1 * star (quatFst z.1)) =
      (2 : ℝ) • (quatSnd w.1 * star (quatFst w.1)) := congrArg (fun p => p.1.1.snd) h
  have hn1 : ‖quatFst z.1‖ = ‖quatFst w.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hn2 : ‖quatSnd z.1‖ = ‖quatSnd w.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hN : pairNorm (quatFst z.1) (quatSnd z.1) = pairNorm (quatFst w.1) (quatSnd w.1) := by
    simp only [pairNorm, norm_conjI, hn1, hn2]
  have h0 : (pairNorm (quatFst w.1) (quatSnd w.1))⁻¹ ≠ 0 := inv_ne_zero (pairNorm_pos hw).ne'
  have key : ∀ {q q' : ℍ[ℝ]}, imCoord ((pairNorm (quatFst z.1) (quatSnd z.1))⁻¹ • conjI q) =
      imCoord ((pairNorm (quatFst w.1) (quatSnd w.1))⁻¹ • conjI q') → conjI q = conjI q' :=
    fun {q q'} hq => by
      have hr : ∀ (c : ℝ) (q : ℍ[ℝ]), (c • conjI q).re = 0 := fun c q => by
        rw [Quaternion.re_smul, re_conjI, smul_zero]
      have := congrArg imQuat hq
      rw [imQuat_imCoord (hr _ _), imQuat_imCoord (hr _ _), hN] at this
      exact smul_right_injective _ h0 this
  refine exists_mul_eq_of_conjI_eq ?_ hn1 hn2 (smul_right_injective _ (two_ne_zero' ℝ) h2)
    (key (congrArg (fun p => p.2.1.fst.fst) h)) (key (congrArg (fun p => p.2.1.fst.snd) h))
  by_contra! h3
  rw [h3.1, h3.2, norm_zero] at hw
  norm_num at hw

theorem quat_ext {z w : EuclideanSpace ℂ (Fin (3 + 1))} (h1 : quatFst z = quatFst w)
    (h2 : quatSnd z = quatSnd w) : z = w := by
  have h3 := pairQuat_injective h1
  have h4 := pairQuat_injective h2
  ext i
  fin_cases i
  exacts [h3.1, h3.2, h4.1, h4.2]

theorem twistorMap_eq_iff (k : ℕ) (z w : sphere (0 : EuclideanSpace ℂ (Fin (3 + 1))) 1) :
    twistorMap k z = twistorMap k w ↔
      ComplexProjectiveSpace.mk 3 z = ComplexProjectiveSpace.mk 3 w := by
  rw [ComplexProjectiveSpace.mk_eq_mk_iff]
  constructor
  · intro h
    obtain ⟨l, hl, hlI, h1, h2⟩ := exists_mul_eq_of_twistorMap_eq h
    obtain ⟨h3, h4⟩ := (mul_i_eq_iff l).1 hlI
    have hl' : l = pairQuat ⟨l.re, l.imI⟩ 0 :=
      Quaternion.ext _ _ rfl rfl h3 (h4.trans neg_zero.symm)
    refine ⟨⟨⟨l.re, l.imI⟩, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (quat_ext ?_ ?_)⟩
    · have h5 := congrArg (‖·‖ ^ 2) hl'
      simp only [norm_pairQuat_sq, hl, norm_zero] at h5
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h5, zero_pow two_ne_zero, add_zero]
    · exact (pairQuat_mul _ _ _).trans ((congrArg _ hl'.symm).trans h1.symm)
    · exact (pairQuat_mul _ _ _).trans ((congrArg _ hl'.symm).trans h2.symm)
  · rintro ⟨c, rfl⟩
    refine twistorMap_eq_of_mul_eq k (l := pairQuat c 0) ?_ (pairQuat_comm_i _)
      (pairQuat_mul _ _ _) (pairQuat_mul _ _ _)
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_pairQuat_sq, norm_eq_of_mem_sphere c,
      norm_zero]
    norm_num

theorem range_twistorMap (k : ℕ) :
    Set.range (twistorMap k) = {p | (fourSphereInvolution k).toMap p = p} := by
  ext p
  refine Iff.trans ?_ (fourSphereInvolution_toMap_eq_self_iff p).symm
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨-, h1, h2⟩ := pair_relations (norm_quat_add (norm_eq_of_mem_sphere z))
    have hr : ∀ (c : ℝ) (q : ℍ[ℝ]), imQuat (imCoord (c • conjI q)) = c • conjI q := fun c q =>
      imQuat_imCoord (by rw [Quaternion.re_smul, re_conjI, smul_zero])
    refine ⟨rfl, ?_, ?_⟩
    · change star ((2 : ℝ) • _) * imQuat (imCoord _) * ((2 : ℝ) • _) = _ • imQuat (imCoord _)
      rw [hr, hr]
      exact mul_smul_mul_eq _ h1
    · change ((2 : ℝ) • _) * imQuat (imCoord _) * star ((2 : ℝ) • _) = _ • imQuat (imCoord _)
      rw [hr, hr]
      exact mul_smul_mul_eq _ h2
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
    rintro ⟨h0, h1, h2⟩
    change y.snd = 0 at h0
    have hy1 : ‖imQuat y.fst.fst‖ ^ 2 + ‖imQuat y.fst.snd‖ ^ 2 = 1 := by
      have h := WithLp.prod_norm_sq_eq_of_L2 y
      rw [WithLp.prod_norm_sq_eq_of_L2 y.fst, h0, norm_zero, mem_sphere_zero_iff_norm.1 hy] at h
      rw [imQuat.norm_map, imQuat.norm_map]
      linarith
    obtain ⟨q₁, q₂, c, h3, h4, h5, hc, h6, h7⟩ := exists_pair
      (sq_norm_fst_add (mem_sphere_zero_iff_norm.1 hx)) (re_imQuat _) (re_imQuat _) hy1 h1 h2
    have hN : pairNorm q₁ q₂ = c := by
      rw [pairNorm, h6, h7, norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, hy1, mul_one,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq hc.le]
    let z : EuclideanSpace ℂ (Fin (3 + 1)) :=
      WithLp.toLp 2 ![⟨q₁.re, q₁.imI⟩, ⟨q₁.imJ, -q₁.imK⟩, ⟨q₂.re, q₂.imI⟩, ⟨q₂.imJ, -q₂.imK⟩]
    have hz1 : quatFst z = q₁ := pairQuat_eq q₁
    have hz2 : quatSnd z = q₂ := pairQuat_eq q₂
    have hz : ‖z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
        one_pow, ← h3, ← hz1, ← hz2, quatFst, quatSnd, norm_pairQuat_sq, norm_pairQuat_sq]
      ring
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change WithLp.toLp 2 (‖quatFst z‖ ^ 2 - ‖quatSnd z‖ ^ 2,
        (2 : ℝ) • (quatSnd z * star (quatFst z))) = x
      rw [hz1, hz2, h4]
      exact congrArg (fun b => WithLp.toLp 2 (x.fst, b)) h5
    · change WithLp.toLp 2 (WithLp.toLp 2
        (imCoord ((pairNorm (quatFst z) (quatSnd z))⁻¹ • conjI (quatFst z)),
          imCoord ((pairNorm (quatFst z) (quatSnd z))⁻¹ • conjI (quatSnd z))), 0) = y
      rw [hz1, hz2, hN, h6, h7, inv_smul_smul₀ hc.ne', inv_smul_smul₀ hc.ne', imCoord_imQuat,
        imCoord_imQuat, ← h0]
      rfl

/-- **The fixed point set of the involution on `S⁴ × S^{k+5}` is `ℂP³`.** -/
def fixedFourSphereHomeomorph (k : ℕ) :
    ComplexProjectiveSpace 3 ≃ₜ {p | (fourSphereInvolution k).toMap p = p} :=
  quotientHomeomorphRangeEq (ComplexProjectiveSpace.isOpenQuotientMap_mk 3).isQuotientMap
    (twistorMap k) (continuous_twistorMap k) (twistorMap_eq_iff k) (range_twistorMap k)

/-- **Involutions on `S⁴ × Sᵐ` with fixed point set `ℂP³`**, for the unit spheres of `ℝ⁵` and
`ℝᵐ⁺¹`, `m ≥ 5`. The involution preserves the projection to `S⁴`. -/
theorem exists_fourSphereInvolution {m : ℕ} (hm : 5 ≤ m) :
    ∃ D : SkewInvolution (EuclideanSpace ℝ (Fin (4 + 1))) (EuclideanSpace ℝ (Fin (m + 1))),
      (∀ x, D.base x = x) ∧ Nonempty ({p | D.toMap p = p} ≃ₜ ComplexProjectiveSpace 3) := by
  have hE : finrank ℝ (WithLp 2 (ℝ × ℍ[ℝ])) = 4 + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℍ[ℝ])).finrank_eq, finrank_prod, finrank_self,
      Quaternion.finrank_eq_four]
  have hV : finrank ℝ (TwistSpace (m - 5)) = m + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod,
      (WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  let d := ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × ℍ[ℝ]))).reindex (finCongr hE)).repr.symm
  let e := ((stdOrthonormalBasis ℝ (TwistSpace (m - 5))).reindex (finCongr hV)).repr.symm
  exact ⟨(fourSphereInvolution (m - 5)).congr d e, fun x => d.symm_apply_apply x,
    ⟨(SkewInvolution.fixedCongr _ d e).trans (fixedFourSphereHomeomorph (m - 5)).symm⟩⟩

end TopComb
