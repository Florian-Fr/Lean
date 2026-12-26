module

public import TopComb.LengthSpaces.ModelFunctions

/-!
# Comparison triangles in the model planes

A triangle in the plane of constant curvature `κ` is described here by the lengths `a`, `b`, `c` of
its sides (`IsModelTriangle κ a b c`: the triangle inequalities hold and the perimeter is less than
`2π / √κ` if `κ > 0`). Two quantities are attached to it.

* `compAngle κ a b c` is the angle between the sides `a` and `b`, opposite `c`. It is given by the
  half-angle formula
  `sin (θ / 2) ^ 2 = sn ((c + a - b) / 2) * sn ((c - a + b) / 2) / (sn a * sn b)`, whose right side
  is `compHav κ a b c`.
* `cevianDist κ a b p q` is the distance from a vertex to the point that divides the opposite side
  into the parts `p` and `q`, where `p` is adjacent to the side `a` and `q` to the side `b`. For
  `κ = 0`, `p = t d` and `q = (1 - t) d` it is `√((1 - t) a² + t b² - t (1 - t) d²)`
  (`cevianDist_zero_left_sq`).

A number `r` is compared with the length `cevianDist κ a b p q` in three equivalent ways:

* by Stewart's theorem (`le_cevianDist_iff_stewart`),
* by the angles at the end point of the side: `angle(a, p; r) ≤ angle(a, p + q; b)`
  (`le_cevianDist_iff_compAngle_le`),
* by the angles at the dividing point: `angle(r, p; a) + angle(r, q; b) ≥ π`
  (`le_cevianDist_iff_pi_le`).

The equivalence of the last two is Alexandrov's lemma (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 4.3.3 and Remark 4.3.4). Comparison angles and the lengths
`cevianDist` are monotone in the curvature (`compAngle_mono_curvature`,
`cevianDist_mono_curvature`).
-/

@[expose] public section

open Real Set TauCeti

noncomputable section

namespace TopComb.LengthSpaces

variable {κ μ a b c d p q r : ℝ}

/-! ### Triangles in the model planes -/

/-- The numbers `a`, `b`, `c` are the **side lengths of a triangle in the plane of curvature `κ`**:
they satisfy the triangle inequalities, and their sum is less than `2π / √κ` if `κ > 0`. For `κ ≤ 0`
the last condition holds always, because `√κ = 0`. Degenerate triangles are included. -/
structure IsModelTriangle (κ a b c : ℝ) : Prop where
  le₁ : a ≤ b + c
  le₂ : b ≤ a + c
  le₃ : c ≤ a + b
  perimeter_lt : √κ * (a + b + c) < 2 * π

namespace IsModelTriangle

theorem swap (h : IsModelTriangle κ a b c) : IsModelTriangle κ b a c :=
  ⟨h.le₂, h.le₁, by linarith [h.le₃], by rw [add_comm b a]; exact h.perimeter_lt⟩

theorem rotate (h : IsModelTriangle κ a b c) : IsModelTriangle κ b c a :=
  ⟨by linarith [h.le₂], by linarith [h.le₃], h.le₁, by
    rw [show b + c + a = a + b + c by ring]; exact h.perimeter_lt⟩

theorem nonneg₁ (h : IsModelTriangle κ a b c) : 0 ≤ a := by linarith [h.le₂, h.le₃]
theorem nonneg₂ (h : IsModelTriangle κ a b c) : 0 ≤ b := h.swap.nonneg₁
theorem nonneg₃ (h : IsModelTriangle κ a b c) : 0 ≤ c := h.rotate.nonneg₂

theorem lt₁ (h : IsModelTriangle κ a b c) : √κ * a < π := by
  have := mul_le_mul_of_nonneg_left h.le₁ (sqrt_nonneg κ)
  linarith [h.perimeter_lt]

theorem lt₂ (h : IsModelTriangle κ a b c) : √κ * b < π := h.swap.lt₁
theorem lt₃ (h : IsModelTriangle κ a b c) : √κ * c < π := h.rotate.lt₂

theorem mono_curvature (h : IsModelTriangle κ a b c) (hμ : μ ≤ κ) : IsModelTriangle μ a b c :=
  ⟨h.le₁, h.le₂, h.le₃, (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hμ)
    (by linarith [h.nonneg₁, h.nonneg₂, h.nonneg₃])).trans_lt h.perimeter_lt⟩

theorem of_nonpos (hκ : κ ≤ 0) (h₁ : a ≤ b + c) (h₂ : b ≤ a + c) (h₃ : c ≤ a + b) :
    IsModelTriangle κ a b c :=
  ⟨h₁, h₂, h₃, by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity⟩

theorem sn_nonneg₁ (h : IsModelTriangle κ a b c) : 0 ≤ curvatureSine κ a :=
  sn_nonneg h.nonneg₁ h.lt₁.le

theorem sn_nonneg₂ (h : IsModelTriangle κ a b c) : 0 ≤ curvatureSine κ b := h.swap.sn_nonneg₁

theorem sn_pos₁ (h : IsModelTriangle κ a b c) (ha : 0 < a) : 0 < curvatureSine κ a :=
    sn_pos ha h.lt₁

theorem sn_pos₂ (h : IsModelTriangle κ a b c) (hb : 0 < b) : 0 < curvatureSine κ b :=
    sn_pos hb h.lt₂

end IsModelTriangle

/-! ### The half-angle formula -/

/-- The number `sin (θ / 2) ^ 2` for the angle `θ` between the sides `a` and `b`, opposite `c`, of a
triangle in the plane of curvature `κ`. -/
def compHav (κ a b c : ℝ) : ℝ :=
  curvatureSine κ ((c + a - b) / 2) * curvatureSine κ ((c - a + b) / 2) /
    (curvatureSine κ a * curvatureSine κ b)

theorem compHav_comm (κ a b c : ℝ) : compHav κ a b c = compHav κ b a c := by
  simp only [compHav]
  rw [mul_comm (curvatureSine κ b)]
  congr 1
  rw [mul_comm]
  congr 2 <;> ring

/-- The law of cosines: `hav c = hav (a - b) + sn a * sn b * sin (θ / 2) ^ 2`. -/
theorem compHav_mul (ha : curvatureSine κ a ≠ 0) (hb : curvatureSine κ b ≠ 0) :
    compHav κ a b c * (curvatureSine κ a * curvatureSine κ b) = hav κ c - hav κ (a - b) := by
  rw [compHav, div_mul_cancel₀ _ (mul_ne_zero ha hb), hav_sub_hav]
  congr 2 <;> ring

theorem compHav_of_sn_eq_zero_left (ha : curvatureSine κ a = 0) : compHav κ a b c = 0 := by
  simp [compHav, ha]

theorem compHav_of_sn_eq_zero_right (hb : curvatureSine κ b = 0) : compHav κ a b c = 0 := by
  simp [compHav, hb]

namespace IsModelTriangle

theorem compHav_nonneg (h : IsModelTriangle κ a b c) : 0 ≤ compHav κ a b c := by
  have hκ := sqrt_nonneg κ
  have hp := h.perimeter_lt
  refine div_nonneg (mul_nonneg (sn_nonneg (by linarith [h.le₂]) ?_)
    (sn_nonneg (by linarith [h.le₁]) ?_)) (mul_nonneg h.sn_nonneg₁ h.sn_nonneg₂)
  · nlinarith [mul_nonneg hκ h.nonneg₂]
  · nlinarith [mul_nonneg hκ h.nonneg₁]

theorem compHav_le_one (h : IsModelTriangle κ a b c) : compHav κ a b c ≤ 1 := by
  rcases h.sn_nonneg₁.eq_or_lt with ha | ha
  · rw [compHav_of_sn_eq_zero_left ha.symm]; exact zero_le_one
  rcases h.sn_nonneg₂.eq_or_lt with hb | hb
  · rw [compHav_of_sn_eq_zero_right hb.symm]; exact zero_le_one
  have h1 := compHav_mul (c := c) ha.ne' hb.ne'
  have h2 := hav_add_sub_hav_sub κ a b
  have h3 := hav_sub_hav κ (a + b) c
  have h4 : 0 ≤ curvatureSine κ ((a + b + c) / 2) * curvatureSine κ ((a + b - c) / 2) := by
    refine mul_nonneg (sn_nonneg (by linarith [h.nonneg₁, h.nonneg₂, h.nonneg₃]) ?_)
      (sn_nonneg (by linarith [h.le₃]) ?_)
    · nlinarith [h.perimeter_lt]
    · nlinarith [h.perimeter_lt, mul_nonneg (sqrt_nonneg κ) h.nonneg₃]
  refine le_of_mul_le_mul_right ?_ (mul_pos ha hb)
  linarith

end IsModelTriangle

/-- Comparison of two triangles with common sides `a` and `b`: the longer third side is opposite the
larger angle. -/
theorem compHav_le_compHav_iff {c' : ℝ} (ha : 0 < curvatureSine κ a) (hb : 0 < curvatureSine κ b)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (h : √κ * c ≤ π) (h' : √κ * c' ≤ π) :
    compHav κ a b c ≤ compHav κ a b c' ↔ c ≤ c' := by
  rw [← hav_le_hav_iff hc hc' h h', ← mul_le_mul_iff_of_pos_right (mul_pos ha hb),
    compHav_mul ha.ne' hb.ne', compHav_mul ha.ne' hb.ne', sub_le_sub_iff_right]

/-- The number `sin (θ / 2) ^ 2` of a triangle with given sides is monotone in the curvature. -/
theorem compHav_mono_curvature (h : IsModelTriangle κ a b c) (hμ : μ ≤ κ) :
    compHav μ a b c ≤ compHav κ a b c := by
  rcases h.nonneg₁.eq_or_lt with ha | ha
  · rw [← ha, compHav_of_sn_eq_zero_left (by simp), compHav_of_sn_eq_zero_left (by simp)]
  rcases h.nonneg₂.eq_or_lt with hb | hb
  · rw [← hb, compHav_of_sn_eq_zero_right (by simp), compHav_of_sn_eq_zero_right (by simp)]
  have hm := h.mono_curvature hμ
  have h1 := sn_mul_sn_le (u := (c + a - b) / 2) hμ (by linarith [h.le₂]) (by linarith [h.le₃])
    h.lt₁
  have h2 := sn_mul_sn_le (u := (c - a + b) / 2) hμ (by linarith [h.le₁]) (by linarith [h.le₃])
    h.lt₂
  rw [compHav, compHav, div_le_div_iff₀ (mul_pos (hm.sn_pos₁ ha) (hm.sn_pos₂ hb))
    (mul_pos (h.sn_pos₁ ha) (h.sn_pos₂ hb))]
  have hκ := mul_nonneg (sqrt_nonneg κ) h.nonneg₂
  have hκ' := mul_nonneg (sqrt_nonneg κ) h.nonneg₁
  have hμ' := mul_nonneg (sqrt_nonneg μ) h.nonneg₂
  have hμ'' := mul_nonneg (sqrt_nonneg μ) h.nonneg₁
  have h3 : 0 ≤ curvatureSine μ ((c - a + b) / 2) * curvatureSine κ b :=
    mul_nonneg (sn_nonneg (by linarith [h.le₁]) (by nlinarith [hm.perimeter_lt])) h.sn_nonneg₂
  have h4 : 0 ≤ curvatureSine κ ((c + a - b) / 2) * curvatureSine μ a :=
    mul_nonneg (sn_nonneg (by linarith [h.le₂]) (by nlinarith [h.perimeter_lt])) hm.sn_nonneg₁
  have h5 := mul_le_mul h1 h2 h3 h4
  linarith

/-! ### Comparison angles -/

/-- The **comparison angle**: the angle between the sides `a` and `b`, opposite `c`, of a triangle
in the plane of curvature `κ` with sides `a`, `b`, `c`. -/
def compAngle (κ a b c : ℝ) : ℝ := arccos (1 - 2 * compHav κ a b c)

theorem compAngle_nonneg (κ a b c : ℝ) : 0 ≤ compAngle κ a b c := arccos_nonneg _

theorem compAngle_le_pi (κ a b c : ℝ) : compAngle κ a b c ≤ π := arccos_le_pi _

theorem compAngle_comm (κ a b c : ℝ) : compAngle κ a b c = compAngle κ b a c := by
  rw [compAngle, compAngle, compHav_comm]

namespace IsModelTriangle

theorem cos_compAngle (h : IsModelTriangle κ a b c) :
    cos (compAngle κ a b c) = 1 - 2 * compHav κ a b c :=
  cos_arccos (by linarith [h.compHav_le_one]) (by linarith [h.compHav_nonneg])

/-- The law of cosines for `κ = 0`. -/
theorem cos_compAngle_zero (h : IsModelTriangle 0 a b c) (ha : 0 < a) (hb : 0 < b) :
    cos (compAngle 0 a b c) = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
  rw [h.cos_compAngle, compHav]
  simp only [curvatureSine_zero_left]
  field_simp
  ring

/-- The law of cosines for `κ ≠ 0`. -/
theorem cos_compAngle_of_ne_zero (h : IsModelTriangle κ a b c) (hκ : κ ≠ 0) (ha : 0 < a)
    (hb : 0 < b) :
    curvatureCosine κ c = curvatureCosine κ a * curvatureCosine κ b +
      κ * (curvatureSine κ a * curvatureSine κ b) * cos (compAngle κ a b c) := by
  have h1 := compHav_mul (c := c) (h.sn_pos₁ ha).ne' (h.sn_pos₂ hb).ne'
  rw [hav_eq_div hκ, hav_eq_div hκ, cs_sub] at h1
  rw [h.cos_compAngle]
  field_simp at h1
  linear_combination h1

end IsModelTriangle

theorem compAngle_le_compAngle_iff_compHav {κ' a' b' c' : ℝ} (h : IsModelTriangle κ a b c)
    (h' : IsModelTriangle κ' a' b' c') :
    compAngle κ a b c ≤ compAngle κ' a' b' c' ↔ compHav κ a b c ≤ compHav κ' a' b' c' := by
  rw [← strictAntiOn_cos.le_iff_ge ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩, h.cos_compAngle, h'.cos_compAngle]
  constructor <;> intro _ <;> linarith

theorem pi_le_compAngle_add_iff {κ' a' b' c' : ℝ} (h : IsModelTriangle κ a b c)
    (h' : IsModelTriangle κ' a' b' c') :
    π ≤ compAngle κ a b c + compAngle κ' a' b' c' ↔ 1 ≤ compHav κ a b c + compHav κ' a' b' c' := by
  rw [← sub_le_iff_le_add, ← strictAntiOn_cos.le_iff_ge
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
    ⟨sub_nonneg.2 (compAngle_le_pi _ _ _ _), sub_le_self _ (compAngle_nonneg _ _ _ _)⟩, cos_pi_sub,
    h.cos_compAngle, h'.cos_compAngle]
  constructor <;> intro _ <;> linarith

theorem compAngle_add_le_pi_iff {κ' a' b' c' : ℝ} (h : IsModelTriangle κ a b c)
    (h' : IsModelTriangle κ' a' b' c') :
    compAngle κ a b c + compAngle κ' a' b' c' ≤ π ↔ compHav κ a b c + compHav κ' a' b' c' ≤ 1 := by
  rw [← le_sub_iff_add_le, ← strictAntiOn_cos.le_iff_ge
    ⟨sub_nonneg.2 (compAngle_le_pi _ _ _ _), sub_le_self _ (compAngle_nonneg _ _ _ _)⟩
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩, cos_pi_sub, h.cos_compAngle,
    h'.cos_compAngle]
  constructor <;> intro _ <;> linarith

/-- **Comparison angles are monotone in the opposite side.** -/
theorem compAngle_le_compAngle_iff {c' : ℝ} (h : IsModelTriangle κ a b c)
    (h' : IsModelTriangle κ a b c') (ha : 0 < a) (hb : 0 < b) :
    compAngle κ a b c ≤ compAngle κ a b c' ↔ c ≤ c' := by
  rw [compAngle_le_compAngle_iff_compHav h h', compHav_le_compHav_iff (h.sn_pos₁ ha) (h.sn_pos₂ hb)
    h.nonneg₃ h'.nonneg₃ h.lt₃.le h'.lt₃.le]

/-- **Comparison angles are monotone in the curvature.** -/
theorem compAngle_mono_curvature (h : IsModelTriangle κ a b c) (hμ : μ ≤ κ) :
    compAngle μ a b c ≤ compAngle κ a b c :=
  (compAngle_le_compAngle_iff_compHav (h.mono_curvature hμ) h).2 (compHav_mono_curvature h hμ)

/-- The comparison angle is `π` if and only if the triangle is degenerate with the longest side
opposite the angle. -/
theorem compAngle_eq_pi_iff (h : IsModelTriangle κ a b c) (ha : 0 < a) (hb : 0 < b) :
    compAngle κ a b c = π ↔ c = a + b := by
  have h0 := mul_pos (h.sn_pos₁ ha) (h.sn_pos₂ hb)
  have h1 := compHav_mul (c := c) (h.sn_pos₁ ha).ne' (h.sn_pos₂ hb).ne'
  have h2 := hav_add_sub_hav_sub κ a b
  have h3 := hav_sub_hav κ (a + b) c
  have h4 : 0 < curvatureSine κ ((a + b + c) / 2) :=
    sn_pos (by linarith [h.nonneg₃]) (by nlinarith [h.perimeter_lt])
  constructor
  · intro hπ
    have h5 : compHav κ a b c = 1 := by
      have := h.cos_compAngle
      rw [hπ, cos_pi] at this
      linarith
    rw [h5, one_mul] at h1
    have h6 : curvatureSine κ ((a + b - c) / 2) = 0 := by
      refine (mul_eq_zero.1 (?_ : curvatureSine κ ((a + b + c) / 2) *
        curvatureSine κ ((a + b - c) / 2) = 0)).resolve_left h4.ne'
      linarith
    by_contra hne
    have h7 : 0 < (a + b - c) / 2 := by
      have := lt_of_le_of_ne h.le₃ hne
      linarith
    refine (sn_pos h7 ?_).ne' h6
    nlinarith [h.perimeter_lt, mul_nonneg (sqrt_nonneg κ) h.nonneg₃]
  · rintro rfl
    have h5 : compHav κ a b (a + b) = 1 := by
      refine mul_right_cancel₀ h0.ne' ?_
      rw [h1, h2, one_mul]
    rw [compAngle, h5]
    norm_num

/-! ### The distance to a point of the opposite side -/

/-- The **distance from a vertex to a point of the opposite side** in the plane of curvature `κ`:
the triangle has sides `a`, `b` at the vertex, the opposite side has length `p + q`, and the point
has distance `p` from the end point of the side `a` and distance `q` from the end point of the side
`b`. The formula is the law of cosines for the triangle with the sides `a`, `p` and the angle
opposite `b` in the triangle with the sides `a`, `p + q`, `b`. -/
def cevianDist (κ a b p q : ℝ) : ℝ :=
  havInv κ (hav κ (a - p) + curvatureSine κ a * curvatureSine κ p * compHav κ a (p + q) b)

theorem cevianDist_nonneg (κ a b p q : ℝ) : 0 ≤ cevianDist κ a b p q := havInv_nonneg _ _

theorem sqrt_mul_cevianDist_le (κ a b p q : ℝ) : √κ * cevianDist κ a b p q ≤ π :=
  sqrt_mul_havInv_le _ _

namespace IsModelTriangle

theorem lt_left (h : IsModelTriangle κ a (p + q) b) (hq : 0 ≤ q) : √κ * p < π :=
  (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt h.lt₂

theorem lt_right (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) : √κ * q < π :=
  (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt h.lt₂

/-- The law of cosines for the distance to a point of the opposite side. -/
theorem hav_cevianDist (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    hav κ (cevianDist κ a b p q) =
      hav κ (a - p) + curvatureSine κ a * curvatureSine κ p * compHav κ a (p + q) b := by
  have h0 := mul_nonneg h.sn_nonneg₁ (sn_nonneg hp (h.lt_left hq).le)
  refine hav_havInv (add_nonneg (hav_nonneg _ _) (mul_nonneg h0 h.compHav_nonneg)) ?_
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg hκ
      (add_nonneg (hav_nonneg _ _) (mul_nonneg h0 h.compHav_nonneg))).trans zero_le_one
  · have h1 := hav_add_sub_hav_sub κ a p
    have h2 := mul_hav κ (a + p)
    have h3 : -1 ≤ curvatureCosine κ (a + p) := by
      rw [curvatureCosine_of_pos hκ]
      exact neg_one_le_cos _
    calc κ * (hav κ (a - p) + curvatureSine κ a * curvatureSine κ p * compHav κ a (p + q) b)
        ≤ κ * (hav κ (a - p) + curvatureSine κ a * curvatureSine κ p * 1) := by
          have := h.compHav_le_one
          gcongr
      _ = κ * hav κ (a + p) := by rw [mul_one, ← h1]; ring
      _ ≤ 1 := by linarith

/-- **Stewart's theorem in the plane of curvature `κ`.** -/
theorem stewart (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    curvatureSine κ (p + q) * hav κ (cevianDist κ a b p q) =
      curvatureSine κ q * hav κ a + curvatureSine κ p * hav κ b -
        2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) *
        curvatureSine κ (q / 2)) := by
  have h1 := stewart_aux κ a p q
  rw [h.hav_cevianDist hp hq]
  rcases h.nonneg₂.eq_or_lt with h0 | h0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0]
  rcases h.nonneg₁.eq_or_lt with ha | ha
  · -- The vertex is the end point of the side.
    have hb : b = p + q := by linarith [h.le₂, h.le₃]
    subst hb ha
    simp only [curvatureSine_zero_right, zero_mul, add_zero, zero_sub, hav_neg, hav_zero_right,
      mul_zero] at h1 ⊢
    linarith
  have h2 := compHav_mul (c := b) (h.sn_pos₁ ha).ne' (h.sn_pos₂ h0).ne'
  linear_combination curvatureSine κ p * h2 - h1

theorem cevianDist_swap (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    cevianDist κ a b p q = cevianDist κ b a q p := by
  have h' : IsModelTriangle κ b (q + p) a := by
    rw [add_comm]; exact h.rotate.swap
  rcases h.nonneg₂.eq_or_lt with h0 | h0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hp0 hq0
    have : a = b := by linarith [h.le₁, h.le₃]
    rw [this]
  have h1 := h.stewart hp hq
  have h2 := h'.stewart hq hp
  rw [add_comm q p] at h2
  have h3 : hav κ (cevianDist κ a b p q) = hav κ (cevianDist κ b a q p) := by
    refine mul_left_cancel₀ (h.sn_pos₂ h0).ne' ?_
    linarith
  refine le_antisymm ?_ ?_ <;>
    exact (hav_le_hav_iff (cevianDist_nonneg _ _ _ _ _) (cevianDist_nonneg _ _ _ _ _)
      (sqrt_mul_cevianDist_le _ _ _ _ _) (sqrt_mul_cevianDist_le _ _ _ _ _)).1 (by rw [h3])

/-- Stewart's theorem for the cosine `cs`. -/
theorem stewart_cs (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    curvatureSine κ (p + q) * curvatureCosine κ (cevianDist κ a b p q) =
      curvatureSine κ q * curvatureCosine κ a + curvatureSine κ p * curvatureCosine κ b := by
  have h1 := h.stewart hp hq
  have h2 := mul_two_mul_sn_half κ p q
  have h3 := mul_hav κ (cevianDist κ a b p q)
  have h4 := mul_hav κ a
  have h5 := mul_hav κ b
  linear_combination -2 * κ * h1 + 2 * curvatureSine κ (p + q) * h3 - 2 * curvatureSine κ q * h4 -
    2 * curvatureSine κ p * h5 + 2 * h2

/-- The distance of a point of the opposite side to itself is zero. -/
theorem cevianDist_self (h : IsModelTriangle κ p (p + q) q) : cevianDist κ p q p q = 0 := by
  refine le_antisymm ((hav_le_hav_iff (cevianDist_nonneg _ _ _ _ _) le_rfl
    (sqrt_mul_cevianDist_le _ _ _ _ _) (by simp [pi_pos.le])).1 ?_) (cevianDist_nonneg _ _ _ _ _)
  rw [h.hav_cevianDist h.nonneg₁ h.nonneg₃, sub_self, hav_zero_right, zero_add, compHav,
    show (q + p - (p + q)) / 2 = 0 by ring]
  simp

theorem cevianDist_zero_left_part (h : IsModelTriangle κ a (0 + q) b) :
    cevianDist κ a b 0 q = a := by
  simp only [cevianDist, sub_zero, curvatureSine_zero_right, mul_zero, zero_mul, add_zero]
  exact havInv_hav h.nonneg₁ h.lt₁.le

/-- The lengths `a`, `p` and `cevianDist κ a b p q` satisfy the triangle inequalities. -/
theorem abs_sub_le_cevianDist (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |a - p| ≤ cevianDist κ a b p q := by
  have h1 : √κ * |a - p| ≤ π := by
    have h2 := h.lt₁
    have h3 := h.lt_left hq
    have h4 := sqrt_nonneg κ
    rcases abs_cases (a - p) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] <;>
      nlinarith [mul_nonneg h4 hp, mul_nonneg h4 h.nonneg₁]
  refine (hav_le_hav_iff (abs_nonneg _) (cevianDist_nonneg _ _ _ _ _) h1
    (sqrt_mul_cevianDist_le _ _ _ _ _)).1 ?_
  rw [hav_abs, h.hav_cevianDist hp hq]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h.sn_nonneg₁
    (sn_nonneg hp (h.lt_left hq).le)) h.compHav_nonneg)

theorem cevianDist_le_add (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    cevianDist κ a b p q ≤ a + p := by
  rcases le_total π (√κ * (a + p)) with h1 | h1
  · have hκ : 0 < √κ := by
      by_contra h0
      rw [le_antisymm (not_lt.1 h0) (sqrt_nonneg κ), zero_mul] at h1
      exact h1.not_gt pi_pos
    exact le_of_mul_le_mul_left ((sqrt_mul_cevianDist_le κ a b p q).trans h1) hκ
  refine (hav_le_hav_iff (cevianDist_nonneg _ _ _ _ _) (add_nonneg h.nonneg₁ hp)
    (sqrt_mul_cevianDist_le _ _ _ _ _) h1).1 ?_
  rw [h.hav_cevianDist hp hq]
  have h2 := hav_add_sub_hav_sub κ a p
  have h3 := mul_le_mul_of_nonneg_left h.compHav_le_one
    (mul_nonneg h.sn_nonneg₁ (sn_nonneg hp (h.lt_left hq).le))
  linarith

end IsModelTriangle

/-! ### Three forms of the comparison -/

section Compare

theorem le_cevianDist_iff_hav (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    r ≤ cevianDist κ a b p q ↔ hav κ r ≤ hav κ (cevianDist κ a b p q) :=
  (hav_le_hav_iff hr (cevianDist_nonneg _ _ _ _ _) hr' (sqrt_mul_cevianDist_le _ _ _ _ _)).symm

theorem cevianDist_le_iff_hav (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    cevianDist κ a b p q ≤ r ↔ hav κ (cevianDist κ a b p q) ≤ hav κ r :=
  (hav_le_hav_iff (cevianDist_nonneg _ _ _ _ _) hr (sqrt_mul_cevianDist_le _ _ _ _ _) hr').symm

/-- Comparison with the distance to a point of the opposite side, in the form of Stewart's theorem.
-/
theorem le_cevianDist_iff_stewart (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 < p + q) (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    r ≤ cevianDist κ a b p q ↔ curvatureSine κ (p + q) * hav κ r ≤
      curvatureSine κ q * hav κ a + curvatureSine κ p * hav κ b -
        2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) *
        curvatureSine κ (q / 2)) := by
  rw [le_cevianDist_iff_hav hr hr', ← h.stewart hp hq, mul_le_mul_iff_of_pos_left (h.sn_pos₂ hd)]

/-- Comparison with the distance to a point of the opposite side, in the form of Stewart's theorem.
-/
theorem cevianDist_le_iff_stewart (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 < p + q) (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    cevianDist κ a b p q ≤ r ↔ curvatureSine κ q * hav κ a + curvatureSine κ p * hav κ b -
        2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) * curvatureSine κ (q / 2)) ≤
      curvatureSine κ (p + q) * hav κ r := by
  rw [cevianDist_le_iff_hav hr hr', ← h.stewart hp hq, mul_le_mul_iff_of_pos_left (h.sn_pos₂ hd)]

private theorem hav_sub_hav_cevianDist (h : IsModelTriangle κ a (p + q) b) (ha : 0 < a) (hp : 0 < p)
    (hq : 0 ≤ q) : hav κ (cevianDist κ a b p q) - hav κ r =
      curvatureSine κ a * curvatureSine κ p * (compHav κ a (p + q) b - compHav κ a p r) := by
  have h1 := compHav_mul (c := r) (h.sn_pos₁ ha).ne' (sn_pos hp (h.lt_left hq)).ne'
  rw [h.hav_cevianDist hp.le hq]
  linear_combination h1

private theorem hav_sub_hav_cevianDist' (h : IsModelTriangle κ a (p + q) b) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hr' : √κ * r < π) :
    curvatureSine κ (p + q) * (hav κ (cevianDist κ a b p q) - hav κ r) =
      curvatureSine κ r * curvatureSine κ p * curvatureSine κ q *
        (compHav κ r p a + compHav κ r q b - 1) := by
  have hr0 := (sn_pos hr hr').ne'
  have h1 := compHav_mul (c := a) hr0 (sn_pos hp (h.lt_left hq.le)).ne'
  have h2 := compHav_mul (c := b) hr0 (sn_pos hq (h.lt_right hp.le)).ne'
  have h3 := h.stewart hp.le hq.le
  have h4 := stewart_aux' κ r p q
  linear_combination h3 - curvatureSine κ q * h1 - curvatureSine κ p * h2 + h4

/-- Comparison with the distance to a point of the opposite side, in the form of angles at the end
point of the side. This is **Alexandrov's lemma**. -/
theorem le_cevianDist_iff_compAngle_le (h : IsModelTriangle κ a (p + q) b) (ha : 0 < a) (hp : 0 < p)
    (hq : 0 ≤ q) (hr : IsModelTriangle κ a p r) :
    r ≤ cevianDist κ a b p q ↔ compAngle κ a p r ≤ compAngle κ a (p + q) b := by
  have h0 := mul_pos (h.sn_pos₁ ha) (sn_pos hp (h.lt_left hq))
  rw [compAngle_le_compAngle_iff_compHav hr h, le_cevianDist_iff_hav hr.nonneg₃ hr.lt₃.le,
    ← sub_nonneg,
    hav_sub_hav_cevianDist h ha hp hq, mul_nonneg_iff_of_pos_left h0, sub_nonneg]

/-- Comparison with the distance to a point of the opposite side, in the form of angles at the end
point of the side. This is **Alexandrov's lemma**. -/
theorem cevianDist_le_iff_le_compAngle (h : IsModelTriangle κ a (p + q) b) (ha : 0 < a) (hp : 0 < p)
    (hq : 0 ≤ q) (hr : IsModelTriangle κ a p r) :
    cevianDist κ a b p q ≤ r ↔ compAngle κ a (p + q) b ≤ compAngle κ a p r := by
  have h0 := mul_pos (h.sn_pos₁ ha) (sn_pos hp (h.lt_left hq))
  rw [compAngle_le_compAngle_iff_compHav h hr, cevianDist_le_iff_hav hr.nonneg₃ hr.lt₃.le,
    ← sub_nonpos,
    hav_sub_hav_cevianDist h ha hp hq, ← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left h0,
    neg_nonneg,
    sub_nonpos]

/-- Comparison with the distance to a point of the opposite side, in the form of the angles at this
point. This is **Alexandrov's lemma**. -/
theorem le_cevianDist_iff_pi_le (h : IsModelTriangle κ a (p + q) b) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (h₁ : IsModelTriangle κ r p a) (h₂ : IsModelTriangle κ r q b) :
    r ≤ cevianDist κ a b p q ↔ π ≤ compAngle κ r p a + compAngle κ r q b := by
  have h0 := mul_pos (mul_pos (h₁.sn_pos₁ hr) (h₁.sn_pos₂ hp)) (h₂.sn_pos₂ hq)
  rw [pi_le_compAngle_add_iff h₁ h₂, le_cevianDist_iff_hav hr.le h₁.lt₁.le, ← sub_nonneg,
    ← mul_nonneg_iff_of_pos_left (h.sn_pos₂ (add_pos hp hq)),
    hav_sub_hav_cevianDist' h hp hq hr h₁.lt₁,
    mul_nonneg_iff_of_pos_left h0, sub_nonneg]

/-- Comparison with the distance to a point of the opposite side, in the form of the angles at this
point. This is **Alexandrov's lemma**. -/
theorem cevianDist_le_iff_le_pi (h : IsModelTriangle κ a (p + q) b) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (h₁ : IsModelTriangle κ r p a) (h₂ : IsModelTriangle κ r q b) :
    cevianDist κ a b p q ≤ r ↔ compAngle κ r p a + compAngle κ r q b ≤ π := by
  have h0 := mul_pos (mul_pos (h₁.sn_pos₁ hr) (h₁.sn_pos₂ hp)) (h₂.sn_pos₂ hq)
  rw [compAngle_add_le_pi_iff h₁ h₂, cevianDist_le_iff_hav hr.le h₁.lt₁.le, ← sub_nonpos,
    ← neg_nonneg, ← mul_nonneg_iff_of_pos_left (h.sn_pos₂ (add_pos hp hq)), mul_neg,
    hav_sub_hav_cevianDist' h hp hq hr h₁.lt₁, ← mul_neg, mul_nonneg_iff_of_pos_left h0, neg_nonneg,
    sub_nonpos]

end Compare

namespace IsModelTriangle

/-- The part of a triangle cut off by the segment to a point of the opposite side is a triangle. -/
theorem cevian_left (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsModelTriangle κ (cevianDist κ a b p q) p a := by
  have h1 := h.abs_sub_le_cevianDist hp hq
  have h' : IsModelTriangle κ b (q + p) a := by
    rw [add_comm]; exact h.rotate.swap
  have h2 := h'.cevianDist_le_add hq hp
  rw [← h.cevianDist_swap hp hq] at h2
  rw [abs_le] at h1
  refine ⟨by linarith [h.cevianDist_le_add hp hq], by linarith [h1.1], by linarith [h1.2], ?_⟩
  exact (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt h.perimeter_lt

/-- **The distance to a point of the opposite side is monotone in the curvature.** -/
theorem cevianDist_mono_curvature (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hμ : μ ≤ κ) : cevianDist μ a b p q ≤ cevianDist κ a b p q := by
  have hm := h.mono_curvature hμ
  have h' : IsModelTriangle κ b (q + p) a := by
    rw [add_comm]; exact h.rotate.swap
  have hm' := h'.mono_curvature hμ
  rcases hp.eq_or_lt with rfl | hp
  · rw [hm.cevianDist_zero_left_part, h.cevianDist_zero_left_part]
  rcases hq.eq_or_lt with rfl | hq
  · rw [hm.cevianDist_swap hp.le le_rfl, h.cevianDist_swap hp.le le_rfl,
      hm'.cevianDist_zero_left_part, h'.cevianDist_zero_left_part]
  rcases (cevianDist_nonneg μ a b p q).eq_or_lt with h0 | h0
  · rw [← h0]; exact cevianDist_nonneg _ _ _ _ _
  set r := cevianDist μ a b p q with hr
  -- The two parts of the triangle in the plane of curvature `μ` are also triangles for `κ`.
  have h₁ : IsModelTriangle μ r p a := hm.cevian_left hp.le hq.le
  have h₂ : IsModelTriangle μ r q b := by
    rw [hr, hm.cevianDist_swap hp.le hq.le]
    exact hm'.cevian_left hq.le hp.le
  have hκ := sqrt_nonneg κ
  have h₁' : IsModelTriangle κ r p a := ⟨h₁.le₁, h₁.le₂, h₁.le₃,
    (mul_le_mul_of_nonneg_left (by linarith [h₂.le₁]) hκ).trans_lt h.perimeter_lt⟩
  have h₂' : IsModelTriangle κ r q b := ⟨h₂.le₁, h₂.le₂, h₂.le₃,
    (mul_le_mul_of_nonneg_left (by linarith [h₁.le₁]) hκ).trans_lt h.perimeter_lt⟩
  refine (le_cevianDist_iff_pi_le h hp hq h0 h₁' h₂').2 ?_
  refine ((le_cevianDist_iff_pi_le hm hp hq h0 h₁ h₂).1 hr.le).trans ?_
  exact add_le_add (compAngle_mono_curvature h₁' hμ) (compAngle_mono_curvature h₂' hμ)

end IsModelTriangle

/-- For `κ = 0`, the distance to the point that divides the opposite side of length `d` in the ratio
`t : (1 - t)`. -/
theorem cevianDist_zero_left_sq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h₁ : a ≤ d + b) (h₂ : d ≤ a + b)
    (h₃ : b ≤ a + d) : cevianDist 0 a b (t * d) ((1 - t) * d) ^ 2 =
      (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * d ^ 2 := by
  have hd : 0 ≤ d := by linarith
  have e : t * d + (1 - t) * d = d := by ring
  have h : IsModelTriangle 0 a (t * d + (1 - t) * d) b := by
    rw [e]; exact .of_nonpos le_rfl h₁ h₂ h₃
  rcases hd.eq_or_lt with rfl | hd
  · have : a = b := by linarith
    subst this
    simp only [mul_zero, add_zero] at h ⊢
    rw [IsModelTriangle.cevianDist_zero_left_part (q := 0) (by simpa using h)]
    ring
  have h1 := h.stewart (mul_nonneg ht.1 hd.le) (mul_nonneg (sub_nonneg.2 ht.2) hd.le)
  rw [e] at h1
  simp only [curvatureSine_zero_left, hav_zero_left] at h1
  refine mul_left_cancel₀ hd.ne' ?_
  linear_combination 4 * h1

/-! ### Scaling -/

theorem compHav_div_sq_mul {l : ℝ} (hl : l ≠ 0) (κ a b c : ℝ) :
    compHav (κ / l ^ 2) (l * a) (l * b) (l * c) = compHav κ a b c := by
  have e1 : (l * c + l * a - l * b) / 2 = l * ((c + a - b) / 2) := by ring
  have e2 : (l * c - l * a + l * b) / 2 = l * ((c - a + b) / 2) := by ring
  have e3 (x y : ℝ) : l * x * (l * y) = l * l * (x * y) := by ring
  simp only [compHav, e1, e2, curvatureSine_div_sq_mul, e3]
  rw [mul_div_mul_left _ _ (mul_ne_zero hl hl)]

theorem compAngle_div_sq_mul {l : ℝ} (hl : l ≠ 0) (κ a b c : ℝ) :
    compAngle (κ / l ^ 2) (l * a) (l * b) (l * c) = compAngle κ a b c := by
  rw [compAngle, compHav_div_sq_mul hl, compAngle]

theorem isModelTriangle_div_sq_mul_iff {l : ℝ} (hl : 0 < l) :
    IsModelTriangle (κ / l ^ 2) (l * a) (l * b) (l * c) ↔ IsModelTriangle κ a b c := by
  have e : l * a + l * b + l * c = l * (a + b + c) := by ring
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · rw [e, sqrt_div_sq_mul hl] at h4
    rw [← mul_add, mul_le_mul_iff_of_pos_left hl] at h1 h2 h3
    exact ⟨h1, h2, h3, h4⟩
  · refine ⟨?_, ?_, ?_, by rwa [e, sqrt_div_sq_mul hl]⟩ <;>
      rwa [← mul_add, mul_le_mul_iff_of_pos_left hl]

theorem cevianDist_div_sq_mul {l : ℝ} (hl : 0 < l) (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) : cevianDist (κ / l ^ 2) (l * a) (l * b) (l * p) (l * q) =
      l * cevianDist κ a b p q := by
  have h' : IsModelTriangle (κ / l ^ 2) (l * a) (l * p + l * q) (l * b) := by
    rw [← mul_add]; exact (isModelTriangle_div_sq_mul_iff hl).2 h
  have h1 := h'.hav_cevianDist (mul_nonneg hl.le hp) (mul_nonneg hl.le hq)
  have h2 : hav (κ / l ^ 2) (cevianDist (κ / l ^ 2) (l * a) (l * b) (l * p) (l * q)) =
      hav (κ / l ^ 2) (l * cevianDist κ a b p q) := by
    rw [h1, hav_div_sq_mul, h.hav_cevianDist hp hq, ← mul_sub, hav_div_sq_mul, ← mul_add,
      compHav_div_sq_mul hl.ne', curvatureSine_div_sq_mul, curvatureSine_div_sq_mul]
    ring
  have h3 : √(κ / l ^ 2) * (l * cevianDist κ a b p q) ≤ π := by
    rw [sqrt_div_sq_mul hl]; exact sqrt_mul_cevianDist_le _ _ _ _ _
  have h4 := mul_nonneg hl.le (cevianDist_nonneg κ a b p q)
  refine le_antisymm ?_ ?_
  · exact (hav_le_hav_iff (cevianDist_nonneg _ _ _ _ _) h4 (sqrt_mul_cevianDist_le _ _ _ _ _) h3).1
      h2.le
  · exact (hav_le_hav_iff h4 (cevianDist_nonneg _ _ _ _ _) h3 (sqrt_mul_cevianDist_le _ _ _ _ _)).1
      h2.ge

end TopComb.LengthSpaces
