module

public import TopComb.MetricThickening.Circle.Cones
public import TopComb.MetricThickening.Circle.FaceDiameter

@[expose] public section

/-!
# Cones over a short arc and over a face of `B_4` (Proposition 28)

Proposition 28 of arXiv:1907.06276: for points `t_1, …, t_n` of an arc `[t_1, t_n]_{S¹}` of length
at most `2π/3`, and points `s_1, …, s_m` such that `conv(sm_4({s_j}))` is a face of `B_4` and some
`s_j` lies outside `[t_1, t_n]_{S¹}`, the cones over `sm_4({s_j})` and over `sm_4({t_i})` meet in
the cone over `sm_4({s_j} ∩ {t_i})`
(`TopComb.CircleThickening.cone_inter_eq_common_vertices_of_arc`).

As in the paper, the proof goes through the face types of Theorem 11
(`isProperFace_orbitope_two_iff`: a vertex, an edge of length at most `2π/3`, a triangle) and
separates the two cones by a raked polynomial of degree at most `3` that is nonnegative at the
`t_i`, nonpositive at the `s_j`, and negative at the `s_j` that are not among the `t_i`
(`hull_inter_hull_subset_of_inner`, a form of Lemma 25). The polynomial is
`(c − cos 2(x − w)) sin(v − x)` (`exists_inner_symTrigMoment_eq_dip`); for `c = cos 2ε` it is
`2 sin(w − ε − x) sin(w + ε − x) sin(v − x)`, the polynomial `∏_l sin(v_l − x)` of the paper's proof
with `v_1 = w − ε`, `v_2 = w + ε`, `v_3 = v`, and it is written down directly instead of being
obtained from Theorem 26. The paper treats the case of disjoint sets `{s_j}`, `{t_i}` first and
reduces the cases of one or two common points to it with Corollary 29; here the common points are
handled directly by the polynomial with `c = 1`, `sin²(w − x) sin(v − x)` up to the factor `2`,
which vanishes at them.
-/

noncomputable section

namespace TopComb.CircleThickening

open Set Real TopComb.Circle

/-! ### Cones separated by a vector -/

section ConeSep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `⟪q, y⟫ ≥ 0` for `q ∈ Q`, `⟪p, y⟫ ≤ 0` for `p ∈ P`, and `⟪p, y⟫ < 0` for `p ∈ P \ Q`,
then `cone(P) ∩ cone(Q) ⊆ cone(P ∩ Q)`. -/
theorem hull_inter_hull_subset_of_inner {P Q : Set E} (y : E)
    (hQ : ∀ q ∈ Q, 0 ≤ inner ℝ q y) (hP : ∀ p ∈ P, inner ℝ p y ≤ 0)
    (hPQ : ∀ p ∈ P, p ∉ Q → inner ℝ p y < 0) :
    (PointedCone.hull ℝ P : Set E) ∩ PointedCone.hull ℝ Q ⊆ PointedCone.hull ℝ (P ∩ Q) := by
  rintro w ⟨hwP, hwQ⟩
  have hQw : 0 ≤ inner ℝ w y := by
    clear hwP
    induction hwQ using Submodule.span_induction with
    | mem x hx => exact hQ x hx
    | zero => simp
    | add x z _ _ hx hz => rw [inner_add_left]; linarith
    | smul c x _ hx =>
      rw [← Nonneg.coe_smul, real_inner_smul_left]
      exact mul_nonneg c.2 hx
  have hsplit : P = (P ∩ Q) ∪ (P \ Q) := (inter_union_sdiff P Q).symm
  have hwP' : w ∈ PointedCone.hull ℝ (P ∩ Q) ⊔ PointedCone.hull ℝ (P \ Q) := by
    rw [← Submodule.span_union, ← hsplit]
    exact hwP
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hwP'
  have h₁ : inner ℝ w₁ y ≤ 0 := by
    clear hwP hwP' hw₂ hQw hwQ
    induction hw₁ using Submodule.span_induction with
    | mem x hx => exact hP x hx.1
    | zero => simp
    | add x z _ _ hx hz => rw [inner_add_left]; linarith
    | smul c x _ hx =>
      rw [← Nonneg.coe_smul, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos c.2 hx
  have h₂ : w₂ = 0 ∨ inner ℝ w₂ y < 0 := by
    clear hwP hwP' hw₁ hQw h₁ hwQ
    induction hw₂ using Submodule.span_induction with
    | mem x hx => exact Or.inr (hPQ x hx.1 hx.2)
    | zero => exact Or.inl rfl
    | add x z _ _ hx hz =>
      rcases hx with rfl | hx
      · simpa using hz
      rcases hz with rfl | hz
      · simpa using Or.inr hx
      exact Or.inr (by rw [inner_add_left]; linarith)
    | smul c x _ hx =>
      rcases hx with rfl | hx
      · simp
      rcases eq_or_lt_of_le c.2 with hc | hc
      · left
        rw [← Nonneg.coe_smul, ← hc, zero_smul]
      · right
        rw [← Nonneg.coe_smul, real_inner_smul_left]
        exact mul_neg_of_pos_of_neg hc hx
  rw [inner_add_left] at hQw
  rcases h₂ with rfl | h₂
  · simpa using hw₁
  · linarith

end ConeSep

/-! ### Separating raked polynomials -/

/-- `x ↦ (c − cos 2(x − w)) sin(v − x)` is a raked polynomial of degree at most `3`: it is
`⟪sm_4(x), y⟫` for some `y ∈ ℝ⁴`. -/
theorem exists_inner_symTrigMoment_eq_dip (c w v : ℝ) :
    ∃ y : EuclideanSpace ℝ (Fin (2 * 2)), ∀ x,
      inner ℝ (symTrigMoment 2 x) y = (c - cos (2 * (x - w))) * sin (v - x) := by
  refine ⟨!₂[c * sin v - sin (v - 2 * w) / 2, -(c * cos v) - cos (v - 2 * w) / 2,
    -sin (v + 2 * w) / 2, cos (v + 2 * w) / 2], fun x => ?_⟩
  rw [real_inner_comm]
  change rakedPoly 2 _ x = _
  rw [rakedPoly_two_eq]
  simp only [cubicTrig]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h1 : cos (2 * (x - w)) * sin (v - x) =
      (sin (2 * (x - w) - (x - v)) - sin (2 * (x - w) + (x - v))) / 2 := by
    rw [show v - x = -(x - v) by ring, sin_neg, sin_sub (2 * (x - w)) (x - v),
      sin_add (2 * (x - w)) (x - v)]
    ring
  rw [show (c - cos (2 * (x - w))) * sin (v - x) =
      c * sin (v - x) - cos (2 * (x - w)) * sin (v - x) by ring, h1,
    show 2 * (x - w) - (x - v) = x + (v - 2 * w) by ring,
    show 2 * (x - w) + (x - v) = 3 * x - (v + 2 * w) by ring, sin_add x (v - 2 * w),
    sin_sub (3 * x) (v + 2 * w), sin_sub v x]
  ring

/-- `cos 2x < 1` when `sin x ≠ 0`. -/
theorem cos_two_mul_lt_one_of_sin_ne_zero {x : ℝ} (h : sin x ≠ 0) : cos (2 * x) < 1 := by
  have h1 := sq_pos_of_ne_zero h
  rw [cos_two_mul]
  nlinarith [sin_sq_add_cos_sq x]

/-- `sin x ≠ 0` for `0 < |x| < π`. -/
theorem sin_ne_zero_of_ne_zero_of_abs_lt {x : ℝ} (h0 : x ≠ 0) (h : |x| < π) : sin x ≠ 0 := by
  rw [abs_lt] at h
  rcases lt_or_gt_of_ne h0 with hx | hx
  · exact (sin_neg_of_neg_of_neg_pi_lt hx h.1).ne
  · exact (sin_pos_of_pos_of_lt_pi hx h.2).ne'

/-- Finitely many reals below `1` lie below some `c < 1`. -/
theorem exists_lt_one_forall_lt_of_finite {ι : Type*} [Finite ι] (g : ι → ℝ)
    (h : ∀ i, g i < 1) : ∃ c < 1, ∀ i, g i < c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max g
    exact ⟨(g i₀ + 1) / 2, by linarith [h i₀], fun i => by linarith [hi₀ i, h i₀]⟩

/-- A half circle `[v − π, v]` that contains `[α, β]` in its interior and whose complement
contains `[γ, δ]`. -/
theorem exists_sin_pos_neg_of_lt {α β γ δ : ℝ} (hβ : β < α + π) (hβγ : β < γ)
    (hδ : δ < α + 2 * π) (hδγ : δ < γ + π) :
    ∃ v, (∀ x ∈ Icc α β, 0 < sin (v - x)) ∧ ∀ x ∈ Icc γ δ, sin (v - x) < 0 := by
  set lo := max β (δ - π)
  set hi := min (α + π) γ
  have hlo : lo < hi := by
    simp only [lo, hi, max_lt_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h1 : β ≤ lo := le_max_left _ _
  have h2 : hi ≤ α + π := min_le_left _ _
  have h3 : δ - π ≤ lo := le_max_right _ _
  have h4 : hi ≤ γ := min_le_right _ _
  refine ⟨(lo + hi) / 2, fun x hx => ?_, fun x hx => ?_⟩
  · exact sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1])
  · exact sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.1]) (by linarith [hx.2])

section Separation

variable {n m : ℕ}

/-- A vector `y ∈ ℝ⁴` as in Lemma 25 of arXiv:1907.06276 for the cones of Proposition 28:
`⟪sm_4(t_i), y⟫ ≥ 0` for all `i`, `⟪sm_4(s_j), y⟫ ≤ 0` for all `j`, and `⟪sm_4(s_j), y⟫ < 0` when
`s_j` is none of the points `t_i`. -/
def IsConeSepVector (t : Fin n → ℝ) (s : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin (2 * 2))) :
    Prop :=
  (∀ i, 0 ≤ inner ℝ (symTrigMoment 2 (t i)) y) ∧
    (∀ j, inner ℝ (symTrigMoment 2 (s j)) y ≤ 0) ∧
    ∀ j, (∀ i, (t i : Real.Angle) ≠ s j) → inner ℝ (symTrigMoment 2 (s j)) y < 0

/-- A separating vector gives the intersection of the cones. -/
theorem hull_inter_eq_of_isConeSepVector {t : Fin n → ℝ} {s : Fin m → ℝ}
    {y : EuclideanSpace ℝ (Fin (2 * 2))} (hy : IsConeSepVector t s y) :
    (PointedCone.hull ℝ (symTrigMoment 2 '' range s) : Set (EuclideanSpace ℝ (Fin (2 * 2)))) ∩
        PointedCone.hull ℝ (symTrigMoment 2 '' range t) =
      PointedCone.hull ℝ (symTrigMoment 2 '' {x ∈ range t | ∃ j, (s j : Real.Angle) = x}) := by
  have hset : symTrigMoment 2 '' {x ∈ range t | ∃ j, (s j : Real.Angle) = x} =
      symTrigMoment 2 '' range s ∩ symTrigMoment 2 '' range t := by
    ext p
    constructor
    · rintro ⟨x, ⟨⟨i, rfl⟩, j, hj⟩, rfl⟩
      exact ⟨⟨s j, ⟨j, rfl⟩, symTrigMoment_congr hj⟩, ⟨t i, ⟨i, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨_, ⟨j, rfl⟩, rfl⟩, ⟨_, ⟨i, rfl⟩, hi⟩⟩
      exact ⟨t i, ⟨⟨i, rfl⟩, j, (angle_eq_of_symTrigMoment_eq (by norm_num) hi).symm⟩, hi⟩
  rw [hset]
  refine subset_antisymm (hull_inter_hull_subset_of_inner y ?_ ?_ ?_) fun x hx =>
    ⟨Submodule.span_mono inter_subset_left hx, Submodule.span_mono inter_subset_right hx⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hy.1 i
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact hy.2.1 j
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩ hj
    refine hy.2.2 j fun i hi => hj ⟨t i, ⟨i, rfl⟩, symTrigMoment_congr hi⟩

variable {t : Fin n → ℝ} {s : Fin m → ℝ} {a b : ℝ}

/-- All points `s_j` lie in an arc `[γ, δ]` of length less than `π` outside the arc `[a, b]` of
the points `t_i`: a half circle separates them. -/
theorem exists_isConeSepVector_far (ht : ∀ i, t i ∈ Icc a b) (hab : b < a + π) {γ δ : ℝ}
    (hbγ : b < γ) (hδ : δ < a + 2 * π) (hδγ : δ < γ + π)
    (hs : ∀ j, ∃ r ∈ Icc γ δ, (s j : Real.Angle) = r) : ∃ y, IsConeSepVector t s y := by
  obtain ⟨v, hv₁, hv₂⟩ := exists_sin_pos_neg_of_lt hab hbγ hδ hδγ
  obtain ⟨y, hy⟩ := exists_inner_symTrigMoment_eq_dip 2 0 v
  have hc : ∀ x, 0 < 2 - cos (2 * (x - 0)) := fun x => by linarith [cos_le_one (2 * (x - 0))]
  have hneg : ∀ j, inner ℝ (symTrigMoment 2 (s j)) y < 0 := fun j => by
    obtain ⟨r, hr, hsr⟩ := hs j
    rw [symTrigMoment_congr hsr, hy]
    exact mul_neg_of_pos_of_neg (hc r) (hv₂ r hr)
  refine ⟨y, fun i => ?_, fun j => (hneg j).le, fun j _ => hneg j⟩
  rw [hy]
  exact (mul_pos (hc _) (hv₁ _ (ht i))).le

/-- The points `s_j` are `r₁` and points of an arc `[γ, δ]` of length less than `π` outside an arc
`[a, max b r₁]` of length less than `π`: a half circle times a dip at `r₁` separates them. -/
theorem exists_isConeSepVector_dip (ht : ∀ i, t i ∈ Icc a b) {r₁ γ δ : ℝ} (hr₁ : a ≤ r₁)
    (hβ : max b r₁ < a + π) (hβγ : max b r₁ < γ) (hδ : δ < a + 2 * π) (hδγ : δ < γ + π)
    (hs : ∀ j, (s j : Real.Angle) = r₁ ∨
      ∃ r ∈ Icc γ δ, (s j : Real.Angle) = r ∧ sin (r - r₁) ≠ 0) :
    ∃ y, IsConeSepVector t s y := by
  obtain ⟨v, hv₁, hv₂⟩ := exists_sin_pos_neg_of_lt hβ hβγ hδ hδγ
  have htv : ∀ i, 0 < sin (v - t i) := fun i =>
    hv₁ _ ⟨(ht i).1, (ht i).2.trans (le_max_left _ _)⟩
  have hr₁v : 0 < sin (v - r₁) := hv₁ _ ⟨hr₁, le_max_right _ _⟩
  by_cases hT : ∃ i, (t i : Real.Angle) = r₁
  · obtain ⟨i₀, hi₀⟩ := hT
    obtain ⟨y, hy⟩ := exists_inner_symTrigMoment_eq_dip 1 r₁ v
    refine ⟨y, fun i => ?_, fun j => ?_, fun j hj => ?_⟩
    · rw [hy]
      exact mul_nonneg (by linarith [cos_le_one (2 * (t i - r₁))]) (htv i).le
    · rcases hs j with hj | ⟨r, hr, hjr, hsin⟩
      · rw [symTrigMoment_congr hj, hy]
        simp
      · rw [symTrigMoment_congr hjr, hy]
        exact (mul_neg_of_pos_of_neg (by linarith [cos_two_mul_lt_one_of_sin_ne_zero hsin])
          (hv₂ r hr)).le
    · rcases hs j with hj' | ⟨r, hr, hjr, hsin⟩
      · exact absurd (hi₀.trans hj'.symm) (hj i₀)
      · rw [symTrigMoment_congr hjr, hy]
        exact mul_neg_of_pos_of_neg (by linarith [cos_two_mul_lt_one_of_sin_ne_zero hsin])
          (hv₂ r hr)
  · push Not at hT
    have hg : ∀ k : Fin n ⊕ {j // (s j : Real.Angle) ≠ r₁},
        Sum.elim (fun i => cos (2 * (t i - r₁))) (fun j => cos (2 * (s j - r₁))) k < 1 := by
      rintro (i | ⟨j, hj⟩)
      · refine cos_two_mul_lt_one_of_sin_ne_zero (sin_ne_zero_of_ne_zero_of_abs_lt ?_ ?_)
        · exact sub_ne_zero.mpr fun h => hT i (by rw [h])
        · rw [abs_lt]
          constructor <;> linarith [(ht i).1, (ht i).2, le_max_left b r₁, le_max_right b r₁]
      · rcases hs j with hj' | ⟨r, -, hjr, hsin⟩
        · exact absurd hj' hj
        · show cos (2 * (s j - r₁)) < 1
          refine cos_two_mul_lt_one_of_sin_ne_zero ?_
          rwa [sin_eq_of_coe_eq (show ((s j - r₁ : ℝ) : Real.Angle) = (r - r₁ : ℝ) by
            rw [Real.Angle.coe_sub, hjr, ← Real.Angle.coe_sub])]
    obtain ⟨c, hc1, hc⟩ := exists_lt_one_forall_lt_of_finite _ hg
    obtain ⟨y, hy⟩ := exists_inner_symTrigMoment_eq_dip c r₁ v
    have hneg : ∀ j, inner ℝ (symTrigMoment 2 (s j)) y < 0 := fun j => by
      by_cases hj : (s j : Real.Angle) = r₁
      · rw [symTrigMoment_congr hj, hy]
        simp only [sub_self, mul_zero, cos_zero]
        exact mul_neg_of_neg_of_pos (by linarith) hr₁v
      · rcases hs j with hj' | ⟨r, hr, hjr, -⟩
        · exact absurd hj' hj
        · have hcj : cos (2 * (s j - r₁)) < c := hc (Sum.inr ⟨j, hj⟩)
          rw [hy, sin_eq_of_coe_eq (by rw [Real.Angle.coe_sub, hjr, ← Real.Angle.coe_sub] :
            ((v - s j : ℝ) : Real.Angle) = (v - r : ℝ))]
          exact mul_neg_of_pos_of_neg (by linarith) (hv₂ r hr)
    refine ⟨y, fun i => ?_, fun j => (hneg j).le, fun j _ => hneg j⟩
    have hci : cos (2 * (t i - r₁)) < c := hc (Sum.inl i)
    rw [hy]
    exact (mul_pos (by linarith) (htv i)).le

/-- The arc `[a, a + 2π/3]` of the points `t_i` has two vertices `a`, `a + 2π/3` of the triangle
of the points `s_j` as its endpoints, and both are points `t_i`. -/
theorem exists_isConeSepVector_two (ht : ∀ i, t i ∈ Icc a (a + 2 * π / 3)) (ha : ∃ i, t i = a)
    (hb : ∃ i, t i = a + 2 * π / 3)
    (hs : ∀ j, (s j : Real.Angle) = a ∨ (s j : Real.Angle) = (a + 2 * π / 3 : ℝ) ∨
      (s j : Real.Angle) = (a + 4 * π / 3 : ℝ)) :
    ∃ y, IsConeSepVector t s y := by
  obtain ⟨y, hy⟩ := exists_inner_symTrigMoment_eq_dip 1 a (a + 2 * π / 3)
  have hthird : inner ℝ (symTrigMoment 2 (a + 4 * π / 3)) y < 0 := by
    rw [hy, show 2 * (a + 4 * π / 3 - a) = 2 * π / 3 + 2 * π by ring, cos_add_two_pi,
      cos_two_pi_div_three]
    refine mul_neg_of_pos_of_neg (by norm_num) (sin_neg_of_neg_of_neg_pi_lt ?_ ?_) <;>
      linarith [pi_pos]
  refine ⟨y, fun i => ?_, fun j => ?_, fun j hj => ?_⟩
  · rw [hy]
    exact mul_nonneg (by linarith [cos_le_one (2 * (t i - a))])
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [(ht i).2]) (by linarith [(ht i).1, pi_pos]))
  · rcases hs j with hj | hj | hj <;> rw [symTrigMoment_congr hj]
    · rw [hy]; simp
    · rw [hy]; simp
    · exact hthird.le
  · obtain ⟨i₁, hi₁⟩ := ha
    obtain ⟨i₂, hi₂⟩ := hb
    rcases hs j with hj' | hj' | hj'
    · exact absurd (by rw [hi₁, hj']) (hj i₁)
    · exact absurd (by rw [hi₂, hj']) (hj i₂)
    · rw [symTrigMoment_congr hj']
      exact hthird

end Separation

section Separation

variable {n m : ℕ} {t : Fin n → ℝ} {s : Fin m → ℝ} {a b : ℝ}

/-- The points `s_j` are the endpoints `r₁ < r₂` of an edge of `B_4` (`r₂ − r₁ ≤ 2π/3` or
`r₂ − r₁ ≥ 4π/3`), and one of them lies outside the arc `[a, b]` of the points `t_i`. -/
theorem exists_isConeSepVector_edge (ht : ∀ i, t i ∈ Icc a b) (hab : b ≤ a + 2 * π / 3)
    {r₁ r₂ : ℝ} (hr₁ : a ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < a + 2 * π)
    (hg : r₂ - r₁ ≤ 2 * π / 3 ∨ 4 * π / 3 ≤ r₂ - r₁)
    (hs : ∀ j, (s j : Real.Angle) = r₁ ∨ (s j : Real.Angle) = r₂)
    (hout : ∃ j, ∀ x ∈ Icc a b, (s j : Real.Angle) ≠ x) : ∃ y, IsConeSepVector t s y := by
  have hsin : sin (r₂ - r₁) ≠ 0 := by
    rcases hg with hg | hg
    · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
    · rw [← sin_sub_two_pi]
      exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  have hbr₂ : b < r₂ := by
    obtain ⟨j, hj⟩ := hout
    by_contra h
    push Not at h
    rcases hs j with h' | h'
    · exact hj r₁ ⟨hr₁, by linarith⟩ h'
    · exact hj r₂ ⟨by linarith, h⟩ h'
  have hπ := pi_pos
  by_cases hr₁b : r₁ ≤ b
  · refine exists_isConeSepVector_dip ht hr₁ (by rw [max_eq_left hr₁b]; linarith)
      (by rw [max_eq_left hr₁b]; exact hbr₂) hr₂ (by linarith) fun j => ?_
    rcases hs j with h | h
    · exact Or.inl h
    · exact Or.inr ⟨r₂, ⟨le_rfl, le_rfl⟩, h, hsin⟩
  push Not at hr₁b
  rcases hg with hg | hg
  · refine exists_isConeSepVector_far ht (by linarith) hr₁b hr₂ (by linarith) fun j => ?_
    rcases hs j with h | h
    · exact ⟨r₁, ⟨le_rfl, hr₁₂.le⟩, h⟩
    · exact ⟨r₂, ⟨hr₁₂.le, le_rfl⟩, h⟩
  · have hmax : max b r₁ = r₁ := max_eq_right hr₁b.le
    refine exists_isConeSepVector_dip ht hr₁ (by rw [hmax]; linarith) (by rw [hmax]; exact hr₁₂)
      hr₂ (by linarith) fun j => ?_
    rcases hs j with h | h
    · exact Or.inl h
    · exact Or.inr ⟨r₂, ⟨le_rfl, le_rfl⟩, h, hsin⟩

/-- The points `s_j` are vertices of a triangle `r₁, r₁ + 2π/3, r₁ + 4π/3` with
`a ≤ r₁ < a + 2π/3`, where `a` and `b` are points `t_i`. -/
theorem exists_isConeSepVector_triangle (ht : ∀ i, t i ∈ Icc a b) (hab : b ≤ a + 2 * π / 3)
    (ha : ∃ i, t i = a) (hb : ∃ i, t i = b) {r₁ : ℝ} (hr₁ : a ≤ r₁) (hr₁' : r₁ < a + 2 * π / 3)
    (hs : ∀ j, (s j : Real.Angle) = r₁ ∨ (s j : Real.Angle) = (r₁ + 2 * π / 3 : ℝ) ∨
      (s j : Real.Angle) = (r₁ + 4 * π / 3 : ℝ)) : ∃ y, IsConeSepVector t s y := by
  have hπ := pi_pos
  by_cases h2 : r₁ + 2 * π / 3 ≤ b
  · have hr₁a : r₁ = a := by linarith
    have hba : b = a + 2 * π / 3 := by linarith
    subst hr₁a hba
    exact exists_isConeSepVector_two ht ha hb hs
  push Not at h2
  have hmax : max b r₁ < r₁ + 2 * π / 3 := max_lt h2 (by linarith)
  refine exists_isConeSepVector_dip ht hr₁ (max_lt (by linarith) (by linarith)) hmax
    (δ := r₁ + 4 * π / 3) (by linarith) (by linarith) fun j => ?_
  rcases hs j with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨_, ⟨le_rfl, by linarith⟩, h, ?_⟩
    rw [add_sub_cancel_left]
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · refine Or.inr ⟨_, ⟨by linarith, le_rfl⟩, h, ?_⟩
    rw [add_sub_cancel_left, show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, neg_ne_zero]
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

end Separation

/-! ### Vertices of the faces of `B_4` -/

/-- A moment point `sm_4(x)` in the convex hull of a set `V` whose convex hull lies in `B_4` is a
point of `V`. -/
theorem symTrigMoment_mem_of_mem_convexHull {V : Set (EuclideanSpace ℝ (Fin (2 * 2)))}
    (hV : convexHull ℝ V ⊆ orbitope 2) {x : ℝ} (h : symTrigMoment 2 x ∈ convexHull ℝ V) :
    symTrigMoment 2 x ∈ V :=
  extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hV
    ⟨h, symTrigMoment_mem_extremePoints (Or.inr rfl) x⟩)

/-- The convex hull of finitely many moment points `sm_4(s_j)` is not `B_4`. -/
theorem convexHull_image_symTrigMoment_ne_orbitope {m : ℕ} (s : Fin m → ℝ) :
    convexHull ℝ (symTrigMoment 2 '' range s) ≠ orbitope 2 := by
  intro h
  have key : Ioc (-π) π ⊆ range fun j => (s j : Real.Angle).toReal := fun x hx => by
    have hx' : symTrigMoment 2 x ∈ convexHull ℝ (symTrigMoment 2 '' range s) :=
      h ▸ symTrigMoment_mem_orbitope 2 x
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := symTrigMoment_mem_of_mem_convexHull h.le hx'
    refine ⟨j, ?_⟩
    show (s j : Real.Angle).toReal = x
    rw [angle_eq_of_symTrigMoment_eq (by norm_num) hj, Real.Angle.toReal_coe_eq_self_iff]
    exact hx
  exact Ioc_infinite (neg_lt_self pi_pos) ((finite_range _).subset key)

/-- **Proposition 28** of arXiv:1907.06276. Let `t_1, …, t_n ∈ S¹` be contained in an arc
`[t_1, t_n]_{S¹}` of length at most `2π/3`. Let `s_1, …, s_m ∈ S¹` be such that
`conv(sm_4({s_1, …, s_m}))` is a face of `B_4` and `{s_1, …, s_m} ⊄ [t_1, t_n]_{S¹}`. Then
`cone(sm_4({s_j})) ∩ cone(sm_4({t_i})) = cone(sm_4({s_j} ∩ {t_i}))`.

The points `t_i` are real representatives with `t_j − t_i ≤ 2π/3` for all `i`, `j`; the arc
`[t_1, t_n]_{S¹}` is the image of the real interval from the least to the largest `t_i`. A face is
a convex extreme subset (`IsExtreme`), and the points of `{s_j} ∩ {t_i}` are the `t_i` that are
the point `s_j` of the circle for some `j`. -/
theorem cone_inter_eq_common_vertices_of_arc {n m : ℕ} (t : Fin n → ℝ)
    (harc : ∀ i j, t j - t i ≤ 2 * π / 3)
    (s : Fin m → ℝ) (hface : IsExtreme ℝ (orbitope 2) (convexHull ℝ (symTrigMoment 2 '' range s)))
    (hout : ∃ j, ∀ i i', ∀ x ∈ Icc (t i) (t i'), (s j : Real.Angle) ≠ x) :
    (PointedCone.hull ℝ (symTrigMoment 2 '' range s) : Set (EuclideanSpace ℝ (Fin (2 * 2)))) ∩
        PointedCone.hull ℝ (symTrigMoment 2 '' range t) =
      PointedCone.hull ℝ (symTrigMoment 2 '' {x ∈ range t | ∃ j, (s j : Real.Angle) = x}) := by
  obtain ⟨j₀, hj₀⟩ := hout
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp [range_eq_empty t]
  obtain ⟨imin, himin⟩ := Finite.exists_min t
  obtain ⟨imax, himax⟩ := Finite.exists_max t
  set a := t imin
  set b := t imax
  have ht : ∀ i, t i ∈ Icc a b := fun i => ⟨himin i, himax i⟩
  have hab : b ≤ a + 2 * π / 3 := by linarith [harc imin imax]
  have ha_b : a ≤ b := himin imax
  have hπ := pi_pos
  have hout : ∃ j, ∀ x ∈ Icc a b, (s j : Real.Angle) ≠ x := ⟨j₀, hj₀ imin imax⟩
  set F := convexHull ℝ (symTrigMoment 2 '' range s)
  have hF : IsProperFace (orbitope 2) F :=
    ⟨⟨_, subset_convexHull ℝ _ ⟨s j₀, ⟨j₀, rfl⟩, rfl⟩⟩, convex_convexHull ℝ _, hface,
      convexHull_image_symTrigMoment_ne_orbitope s⟩
  have hmem : ∀ j, symTrigMoment 2 (s j) ∈ F := fun j =>
    subset_convexHull ℝ _ ⟨s j, ⟨j, rfl⟩, rfl⟩
  have hang : ∀ {x y : ℝ}, symTrigMoment 2 x = symTrigMoment 2 y → (x : Real.Angle) = y :=
    fun h => angle_eq_of_symTrigMoment_eq (by norm_num) h
  have hrep := fun p : ℝ => toIcoMod_mem_Ico two_pi_pos a p
  have hrepc := fun p : ℝ => Real.Angle.coe_toIcoMod p a
  have hcoe2π : ∀ x : ℝ, ((x - 2 * π : ℝ) : Real.Angle) = x := fun x => by
    rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  have hcoeadd : ∀ {x y : ℝ}, (x : Real.Angle) = y → ∀ c : ℝ,
      ((x + c : ℝ) : Real.Angle) = (y + c : ℝ) := fun h c => by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, h]
  obtain ⟨y, hy⟩ : ∃ y, IsConeSepVector t s y := by
    rcases (isProperFace_orbitope_two_iff F).mp hF with ⟨p, hFp⟩ | ⟨p, d, hd0, hd, hFp⟩ | ⟨p, hFp⟩
    · -- a vertex
      set r := toIcoMod two_pi_pos a p
      have hs : ∀ j, (s j : Real.Angle) = r := fun j => by
        have := hmem j
        rw [hFp, mem_singleton_iff] at this
        rw [hang this, hrepc]
      have hrb : b < r := by
        by_contra h
        push Not at h
        exact hj₀ imin imax r ⟨(hrep p).1, h⟩ (hs j₀)
      exact exists_isConeSepVector_far ht (by linarith) hrb (hrep p).2 (by linarith)
        fun j => ⟨r, ⟨le_rfl, le_rfl⟩, hs j⟩
    · -- an edge
      have hV : convexHull ℝ {symTrigMoment 2 p, symTrigMoment 2 (p + d)} ⊆ orbitope 2 :=
        hFp ▸ hface.1
      have hs : ∀ j, (s j : Real.Angle) = p ∨ (s j : Real.Angle) = (p + d : ℝ) := fun j => by
        have := symTrigMoment_mem_of_mem_convexHull hV (hFp ▸ hmem j)
        rcases this with h | h
        · exact Or.inl (hang h)
        · exact Or.inr (hang h)
      set r := toIcoMod two_pi_pos a p
      have hrp : (r : Real.Angle) = p := hrepc p
      by_cases hwrap : r + d < a + 2 * π
      · refine exists_isConeSepVector_edge ht hab (hrep p).1 (by linarith : r < r + d) hwrap
          (Or.inl (by linarith)) (fun j => ?_) hout
        rcases hs j with h | h
        · exact Or.inl (h.trans hrp.symm)
        · exact Or.inr (h.trans (hcoeadd hrp d).symm)
      · push Not at hwrap
        refine exists_isConeSepVector_edge ht hab (r₁ := r + d - 2 * π) (by linarith)
          (by linarith) (hrep p).2 (Or.inr (by linarith)) (fun j => ?_) hout
        rcases hs j with h | h
        · exact Or.inr (h.trans hrp.symm)
        · exact Or.inl (by rw [hcoe2π, h, hcoeadd hrp d])
    · -- a triangle
      have hV : convexHull ℝ {symTrigMoment 2 p, symTrigMoment 2 (p + 2 * π / 3),
          symTrigMoment 2 (p + 4 * π / 3)} ⊆ orbitope 2 := hFp ▸ hface.1
      have hs : ∀ j, (s j : Real.Angle) = p ∨ (s j : Real.Angle) = (p + 2 * π / 3 : ℝ) ∨
          (s j : Real.Angle) = (p + 4 * π / 3 : ℝ) := fun j => by
        have := symTrigMoment_mem_of_mem_convexHull hV (hFp ▸ hmem j)
        rcases this with h | h | h
        · exact Or.inl (hang h)
        · exact Or.inr (Or.inl (hang h))
        · exact Or.inr (Or.inr (hang h))
      set r := toIcoMod two_pi_pos a p
      have hrp : (r : Real.Angle) = p := hrepc p
      have hr : r ∈ Ico a (a + 2 * π) := hrep p
      have ha : ∃ i, t i = a := ⟨imin, rfl⟩
      have hb : ∃ i, t i = b := ⟨imax, rfl⟩
      by_cases h1 : r < a + 2 * π / 3
      · refine exists_isConeSepVector_triangle ht hab ha hb hr.1 h1 fun j => ?_
        rcases hs j with h | h | h
        · exact Or.inl (h.trans hrp.symm)
        · exact Or.inr (Or.inl (h.trans (hcoeadd hrp _).symm))
        · exact Or.inr (Or.inr (h.trans (hcoeadd hrp _).symm))
      push Not at h1
      by_cases h2 : r < a + 4 * π / 3
      · refine exists_isConeSepVector_triangle ht hab ha hb (r₁ := r - 2 * π / 3) (by linarith)
          (by linarith [hr.2]) fun j => ?_
        rcases hs j with h | h | h
        · refine Or.inr (Or.inl ?_)
          rw [h, ← hrp]
          congr 1
          ring
        · refine Or.inr (Or.inr ?_)
          rw [h, ← hcoeadd hrp]
          congr 1
          ring
        · refine Or.inl ?_
          rw [h, ← hcoeadd hrp, ← hcoe2π (r + 4 * π / 3)]
          congr 1
          ring
      push Not at h2
      refine exists_isConeSepVector_triangle ht hab ha hb (r₁ := r - 4 * π / 3) (by linarith)
        (by linarith [hr.2]) fun j => ?_
      rcases hs j with h | h | h
      · refine Or.inr (Or.inr ?_)
        rw [h, ← hrp]
        congr 1
        ring
      · refine Or.inl ?_
        rw [h, ← hcoeadd hrp, ← hcoe2π (r + 2 * π / 3)]
        congr 1
        ring
      · refine Or.inr (Or.inl ?_)
        rw [h, ← hcoeadd hrp, ← hcoe2π (r + 4 * π / 3)]
        congr 1
        ring
  exact hull_inter_eq_of_isConeSepVector hy

end TopComb.CircleThickening
