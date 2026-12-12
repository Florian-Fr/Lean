module

public import TopComb.OddMaps.Icosahedron

@[expose] public section

/-!
# The covering radius of the icosahedron

Every point of `S²` lies within angle `arccos √((5 + 2√5)/15)` of one of the twelve vertices
`(0, ±1, ±φ)`, `(±φ, 0, ±1)`, `(±1, ±φ, 0)` of the regular icosahedron (normalized), equivalently
of one of the six icosahedral lines `icosahedronLines`. The bound is attained at the centres of
the faces. The proof reduces, by the sign changes of the coordinates, to the inequality
`(2 + 3φ)(a² + b² + c²) ≤ 3 max(b + φc, φa + c, a + φb)²` for `a, b, c ≥ 0`
(`icosa_quadratic_le`).

From the formalization of arXiv:2301.00246 (`papers/2301.00246`): Remark 5.8. The inequality also
gives the covering radius of the 600-cell (`Hexacosichoron.lean`).

## Main results

* `TopComb.OddMaps.icosa_quadratic_le`: the three-variable inequality.
* `TopComb.OddMaps.exists_icosaRaw_inner_ge`: some icosahedral line makes a small angle with any
  vector of `ℝ³`.
* `TopComb.OddMaps.exists_sep_icosahedronLines_le`: every point of `S²` is within angle
  `arccos √((5 + 2√5)/15)` of one of the six lines.
-/

noncomputable section
namespace TopComb.OddMaps
open Rips
open scoped InnerProductSpace RealInnerProductSpace goldenRatio

private theorem gold_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq

/-- The quadratic inequality behind the covering radius of the icosahedron: for `a, b, c ≥ 0`,
`(2 + 3φ)(a² + b² + c²) ≤ 3 max(b + φc, φa + c, a + φb)²`, with equality at `a = b = c`. -/
theorem icosa_quadratic_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (2 + 3 * φ) * (a ^ 2 + b ^ 2 + c ^ 2) ≤
      3 * max (max (b + φ * c) (φ * a + c)) (a + φ * b) ^ 2 := by
  have hφ := gold_sq
  have p := Real.goldenRatio_pos
  -- the three cases, one for each largest linear form
  have key : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → φ * x + z ≤ y + φ * z →
      x + φ * y ≤ y + φ * z → (2 + 3 * φ) * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 3 * (y + φ * z) ^ 2 := by
    intro x y z hx hy hz g1 g2
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 g2), mul_nonneg hx hy,
      mul_nonneg hy hz, mul_nonneg hx hz, mul_nonneg (sub_nonneg.2 g1) hx,
      mul_nonneg (sub_nonneg.2 g1) hy, mul_nonneg (sub_nonneg.2 g1) hz,
      mul_nonneg (sub_nonneg.2 g2) hx, mul_nonneg (sub_nonneg.2 g2) hy,
      mul_nonneg (sub_nonneg.2 g2) hz]
  have k1 := key a b c ha hb hc
  have k2 := key b c a hb hc ha
  have k3 := key c a b hc ha hb
  rcases le_total (φ * a + c) (b + φ * c) with h1 | h1
  · rw [max_eq_left h1]
    rcases le_total (a + φ * b) (b + φ * c) with h2 | h2
    · rw [max_eq_left h2]; exact k1 h1 h2
    · rw [max_eq_right h2]; linarith [k3 (by linarith) (by linarith)]
  · rw [max_eq_right h1]
    rcases le_total (a + φ * b) (φ * a + c) with h2 | h2
    · rw [max_eq_left h2]; linarith [k2 (by linarith) (by linarith)]
    · rw [max_eq_right h2]; linarith [k3 (by linarith) (by linarith)]

private theorem abs_add_mul_abs_le (x y p : ℝ) :
    |x| + p * |y| ≤ max |x + p * y| |-x + p * y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact le_max_of_le_left (le_abs_self _)
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    exact le_max_of_le_right (by rw [show x + p * -y = -(-x + p * y) by ring]; exact neg_le_abs _)
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    exact le_max_of_le_right (le_abs_self _)
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    exact le_max_of_le_left (by rw [show -x + p * -y = -(x + p * y) by ring]; exact neg_le_abs _)

/-- For every vector `z` of `ℝ³` some icosahedral line makes an angle at most
`arccos √((5 + 2√5)/15)` with `z` or `−z`: `(2 + 3φ) ‖z‖² ≤ 3 ⟪z, v⟫²` for one of the six
unnormalized representatives `v = icosaRaw i`, whose squared norm is `1 + φ²`. -/
theorem exists_icosaRaw_inner_ge (z : EuclideanSpace ℝ (Fin 3)) :
    ∃ i, (2 + 3 * φ) * ‖z‖ ^ 2 ≤ 3 * ⟪z, icosaRaw i⟫ ^ 2 := by
  have p := Real.goldenRatio_pos.le
  have hn : ‖z‖ ^ 2 = |z 0| ^ 2 + |z 1| ^ 2 + |z 2| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
  have inner (i : Fin 6) : ⟪z, icosaRaw i⟫ = ∑ j, z j * icosaRaw i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [mul_comm]
  have i0 : ⟪z, icosaRaw 0⟫ = z 1 + φ * z 2 := by
    rw [inner]; simp [icosaRaw, Fin.sum_univ_three]; ring
  have i1 : ⟪z, icosaRaw 1⟫ = -z 1 + φ * z 2 := by
    rw [inner]; simp [icosaRaw, Fin.sum_univ_three]; ring
  have i2 : ⟪z, icosaRaw 2⟫ = z 2 + φ * z 0 := by
    rw [inner]; simp [icosaRaw, Fin.sum_univ_three]; ring
  have i3 : ⟪z, icosaRaw 3⟫ = -z 2 + φ * z 0 := by
    rw [inner]; simp [icosaRaw, Fin.sum_univ_three]; ring
  have i4 : ⟪z, icosaRaw 4⟫ = z 0 + φ * z 1 := by
    rw [inner]; simp [icosaRaw, Fin.sum_univ_three]; ring
  have i5 : ⟪z, icosaRaw 5⟫ = -z 0 + φ * z 1 := by
    rw [inner]; simp [icosaRaw, Fin.sum_univ_three]; ring
  have q := icosa_quadratic_le (abs_nonneg (z 0)) (abs_nonneg (z 1)) (abs_nonneg (z 2))
  rw [← hn] at q
  -- each of the three forms is bounded by the better of two lines
  have pick : ∀ (u : ℝ) (i j : Fin 6), u ≤ max |⟪z, icosaRaw i⟫| |⟪z, icosaRaw j⟫| → 0 ≤ u →
      (2 + 3 * φ) * ‖z‖ ^ 2 ≤ 3 * u ^ 2 → ∃ i, (2 + 3 * φ) * ‖z‖ ^ 2 ≤ 3 * ⟪z, icosaRaw i⟫ ^ 2 := by
    intro u i j hu h0 hq
    rcases le_total |⟪z, icosaRaw i⟫| |⟪z, icosaRaw j⟫| with h | h
    · rw [max_eq_right h] at hu
      refine ⟨j, hq.trans ?_⟩
      rw [← sq_abs ⟪z, icosaRaw j⟫]
      gcongr
    · rw [max_eq_left h] at hu
      refine ⟨i, hq.trans ?_⟩
      rw [← sq_abs ⟪z, icosaRaw i⟫]
      gcongr
  have b0 := abs_add_mul_abs_le (z 1) (z 2) φ
  have b1 := abs_add_mul_abs_le (z 2) (z 0) φ
  have b2 := abs_add_mul_abs_le (z 0) (z 1) φ
  rw [← i0, ← i1] at b0
  rw [← i2, ← i3] at b1
  rw [← i4, ← i5] at b2
  set A := |z 0|
  set B := |z 1|
  set C := |z 2|
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 ≤ C := abs_nonneg _
  rcases le_total (max (B + φ * C) (φ * A + C)) (A + φ * B) with h | h
  · rw [max_eq_right h] at q
    exact pick _ 4 5 b2 (by positivity) q
  · rw [max_eq_left h] at q
    rcases le_total (B + φ * C) (φ * A + C) with h' | h'
    · rw [max_eq_right h'] at q
      exact pick _ 2 3 (by linarith) (by positivity) q
    · rw [max_eq_left h'] at q
      exact pick _ 0 1 b0 (by positivity) q

/-- The cosine of the angle between the centre of a face of the icosahedron and its vertices. -/
def icosaCoverCos : ℝ := Real.sqrt ((5 + 2 * Real.sqrt 5) / 15)

theorem icosaCoverCos_sq : icosaCoverCos ^ 2 = (3 + 4 * φ) / 15 := by
  rw [icosaCoverCos, Real.sq_sqrt (by positivity), Real.goldenRatio]
  ring

theorem icosaCoverCos_pos : 0 < icosaCoverCos := Real.sqrt_pos.mpr (by positivity)

/-- Every point of `S²` is within angle `arccos √((5 + 2√5)/15)` of one of the six icosahedral
lines, measured in `ℝP²` (Remark 5.8 of arXiv:2301.00246). -/
theorem exists_abs_inner_icosahedronLines_ge (x : S 2) :
    ∃ i, icosaCoverCos ≤ |⟪x.val, (icosahedronLines i).val⟫| := by
  obtain ⟨i, hi⟩ := exists_icosaRaw_inner_ge x.val
  refine ⟨i, ?_⟩
  have hx : ‖x.val‖ = 1 := unit x
  have hs : Real.sqrt (1 + φ ^ 2) ^ 2 = 1 + φ ^ 2 := Real.sq_sqrt (by positivity)
  have hd : 0 < Real.sqrt (1 + φ ^ 2) := by positivity
  have e : |⟪x.val, (icosahedronLines i).val⟫| =
      |⟪x.val, icosaRaw i⟫| / Real.sqrt (1 + φ ^ 2) := by
    simp only [icosahedronLines, real_inner_smul_right, abs_mul,
      abs_of_pos (inv_pos.mpr hd)]
    ring
  rw [e, le_div_iff₀ hd]
  rw [← pow_le_pow_iff_left₀ (mul_nonneg icosaCoverCos_pos.le (Real.sqrt_nonneg _))
    (abs_nonneg _) two_ne_zero, mul_pow,
    icosaCoverCos_sq, hs, sq_abs]
  rw [hx] at hi
  have hφ := gold_sq
  nlinarith [hi]

/-- Every point of `S²` is within angle `arccos √((5 + 2√5)/15)` of one of the six icosahedral
lines in the angular metric of `ℝP²` (Remark 5.8 of arXiv:2301.00246). -/
theorem exists_sep_icosahedronLines_le (x : S 2) :
    ∃ i, sep x (icosahedronLines i) ≤ Real.arccos icosaCoverCos := by
  obtain ⟨i, hi⟩ := exists_abs_inner_icosahedronLines_ge x
  refine ⟨i, ?_⟩
  rcases le_total 0 ⟪x.val, (icosahedronLines i).val⟫ with h | h
  · rw [abs_of_nonneg h] at hi
    refine (min_le_left _ _).trans ?_
    rw [angle_formula]
    exact Real.arccos_le_arccos hi
  · rw [abs_of_nonpos h] at hi
    refine (min_le_right _ _).trans ?_
    rw [angle_formula]
    change Real.arccos ⟪x.val, -(icosahedronLines i).val⟫_ℝ ≤ _
    rw [inner_neg_right]
    exact Real.arccos_le_arccos hi

end TopComb.OddMaps
