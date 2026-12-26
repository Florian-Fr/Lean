module

public import Mathlib.Topology.Homotopy.Equiv
public import TopComb.GraphConfiguration.Realization

/-!
# Spreading points on an interval

Let `0 ≤ a < b ≤ 1`. The interval `[a, b]` is mapped by an increasing affine map onto a larger
interval `[a', b']`, such that `a' = 0` or `b' = 1` after one unit of time. A parameter `c ∈ [0, 1]`
controls the ends: for `c = 0` the point `0` is not reached, and for `c = 1` the point `1` is not
reached. If `a = 0` or `b = 1`, nothing is moved. The motion depends continuously on `a`, `b`, `c`
and the time. This motion is used to spread the points of a configuration on an edge of a graph
until one of them reaches a vertex.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace TopComb

/-! ### Deformations into a subset -/

/-- If a set `B` can be deformed into a subset `A` such that `A` is mapped into itself at all times,
then the inclusion of `A` into `B` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_deformation {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) (H : ℝ → X → X)
    (hc : ContinuousOn (fun p : ℝ × X => H p.1 p.2) (Icc 0 1 ×ˢ B)) (h0 : ∀ x ∈ B, H 0 x = x)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, H s x ∈ B) (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, H s x ∈ A)
    (h1 : ∀ x ∈ B, H 1 x ∈ A) :
    ∃ e : A ≃ₕ B, e.toFun = ⟨inclusion hAB, continuous_inclusion hAB⟩ := by
  have key : ∀ C ⊆ B, Continuous fun p : unitInterval × C => H p.1 p.2 := fun C hC =>
    hc.comp_continuous (f := fun p : unitInterval × C => ((p.1 : ℝ), (p.2 : X))) (by fun_prop)
      fun p => ⟨p.1.2, hC p.2.2⟩
  let r : C(B, A) := ⟨fun x => ⟨H 1 x, h1 x x.2⟩,
    ((key B subset_rfl).comp (continuous_const.prodMk continuous_id :
      Continuous fun x : B => ((1 : unitInterval), x))).subtype_mk _⟩
  refine ⟨⟨⟨inclusion hAB, continuous_inclusion hAB⟩, r, ?_, ?_⟩, rfl⟩
  · exact ⟨(⟨⟨fun p => ⟨H p.1 p.2, hA p.1 p.1.2 p.2 p.2.2⟩, (key A hAB).subtype_mk _⟩,
      fun x => Subtype.ext (h0 x (hAB x.2)), fun x => rfl⟩ :
        ContinuousMap.Homotopy (ContinuousMap.id A)
          (r.comp ⟨inclusion hAB, continuous_inclusion hAB⟩)).symm⟩
  · exact ⟨(⟨⟨fun p => ⟨H p.1 p.2, hB p.1 p.1.2 p.2 p.2.2⟩, (key B subset_rfl).subtype_mk _⟩,
      fun x => Subtype.ext (h0 x x.2), fun x => rfl⟩ :
        ContinuousMap.Homotopy (ContinuousMap.id B)
          ((⟨inclusion hAB, continuous_inclusion hAB⟩ : C(A, B)).comp r)).symm⟩

/-! ### The motion of the ends -/

namespace Spread

/-- The way of the left end. -/
def left (a b c : ℝ) : ℝ := 2 * a * (c * (1 - b) / (c * (1 - b) + a * (1 - c)))

/-- The way of the right end. -/
def right (a b c : ℝ) : ℝ := 2 * (1 - b) * (a * (1 - c) / (c * (1 - b) + a * (1 - c)))

/-- The position of the left end at the time `s`. -/
def newLeft (s a b c : ℝ) : ℝ := max 0 (a - s * left a b c)

/-- The position of the right end at the time `s`. -/
def newRight (s a b c : ℝ) : ℝ := min 1 (b + s * right a b c)

/-- The position of the point `t` at the time `s`. -/
def pos (s a b c t : ℝ) : ℝ :=
  newLeft s a b c + (t - a) * ((newRight s a b c - newLeft s a b c) / (b - a))

variable {s a b c t : ℝ}

theorem ratio_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x / (x + y) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hx (add_nonneg hx hy), div_le_one_of_le₀ (by linarith) (add_nonneg hx hy)⟩

theorem ratio_mem' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : y / (x + y) ∈ Icc (0 : ℝ) 1 := by
  rw [add_comm]
  exact ratio_mem hy hx

variable (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ∈ Icc (0 : ℝ) 1)
include ha hb hc

theorem left_mem : left a b c ∈ Icc 0 (2 * a) := by
  have h := ratio_mem (mul_nonneg hc.1 (sub_nonneg.2 hb)) (mul_nonneg ha (sub_nonneg.2 hc.2))
  exact ⟨mul_nonneg (by linarith) h.1, mul_le_of_le_one_right (by linarith) h.2⟩

theorem right_mem : right a b c ∈ Icc 0 (2 * (1 - b)) := by
  have h := ratio_mem' (mul_nonneg hc.1 (sub_nonneg.2 hb)) (mul_nonneg ha (sub_nonneg.2 hc.2))
  exact ⟨mul_nonneg (by linarith) h.1, mul_le_of_le_one_right (by linarith) h.2⟩

theorem newLeft_mem (hs : 0 ≤ s) : newLeft s a b c ∈ Icc 0 a :=
  ⟨le_max_left _ _, max_le ha (sub_le_self _ (mul_nonneg hs (left_mem ha hb hc).1))⟩

theorem newRight_mem (hs : 0 ≤ s) : newRight s a b c ∈ Icc b 1 :=
  ⟨le_min hb (le_add_of_nonneg_right (mul_nonneg hs (right_mem ha hb hc).1)), min_le_left _ _⟩

omit hb hc in
theorem left_eq_zero (h : a = 0 ∨ b = 1) : left a b c = 0 := by
  rcases h with rfl | rfl <;> simp [left]

omit ha hb hc in
theorem right_eq_zero (h : a = 0 ∨ b = 1) : right a b c = 0 := by
  rcases h with rfl | rfl <;> simp [right]

/-- After one unit of time one of the ends is reached. -/
theorem newLeft_one_or (h0 : 0 < a) (h1 : b < 1) : newLeft 1 a b c = 0 ∨ newRight 1 a b c = 1 := by
  have hx : 0 ≤ c * (1 - b) := mul_nonneg hc.1 (sub_nonneg.2 hb)
  have hy : 0 ≤ a * (1 - c) := mul_nonneg ha (sub_nonneg.2 hc.2)
  have hxy : 0 < c * (1 - b) + a * (1 - c) := by
    rcases hc.1.eq_or_lt with rfl | h
    · linarith
    · have := mul_pos h (sub_pos.2 h1)
      linarith
  have h2 : c * (1 - b) / (c * (1 - b) + a * (1 - c)) +
      a * (1 - c) / (c * (1 - b) + a * (1 - c)) = 1 := by
    rw [← add_div, div_self hxy.ne']
  rcases le_total (a * (1 - c) / (c * (1 - b) + a * (1 - c)))
    (c * (1 - b) / (c * (1 - b) + a * (1 - c))) with h | h
  · left
    refine max_eq_left ?_
    rw [one_mul, left]
    nlinarith
  · right
    refine min_eq_left ?_
    rw [one_mul, right]
    nlinarith

omit ha hb hc in
theorem pos_of_ends (hab : a < b) (h : a = 0 ∨ b = 1) (h0 : 0 ≤ a) (h1 : b ≤ 1) (t : ℝ) :
    pos s a b c t = t := by
  have h2 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [pos, newLeft, newRight, left_eq_zero h0 h, right_eq_zero h, mul_zero, sub_zero, add_zero,
    max_eq_right h0, min_eq_right h1, div_self h2]
  ring

omit ha hb hc in
theorem pos_zero (hab : a < b) (h0 : 0 ≤ a) (h1 : b ≤ 1) (t : ℝ) : pos 0 a b c t = t := by
  have h2 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [pos, newLeft, newRight, zero_mul, zero_mul, sub_zero, add_zero,
    max_eq_right h0, min_eq_right h1, div_self h2]
  ring

omit ha hb hc in
theorem pos_left : pos s a b c a = newLeft s a b c := by simp [pos]

omit ha hb hc in
theorem pos_right (hab : a < b) : pos s a b c b = newRight s a b c := by
  have h2 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [pos, mul_div_cancel₀ _ h2]
  ring

theorem strictMono_pos (hs : 0 ≤ s) (hab : a < b) : StrictMono (pos s a b c) := fun x y hxy => by
  have h1 := (newLeft_mem ha hb hc hs).2
  have h2 := (newRight_mem ha hb hc hs).1
  have h3 : 0 < (newRight s a b c - newLeft s a b c) / (b - a) :=
    div_pos (by linarith) (sub_pos.2 hab)
  have h4 := mul_lt_mul_of_pos_right (sub_lt_sub_right hxy a) h3
  unfold pos
  linarith

theorem pos_mem (hs : 0 ≤ s) (hab : a < b) (ht : t ∈ Icc a b) : pos s a b c t ∈ Icc (0 : ℝ) 1 := by
  have h := (strictMono_pos ha hb hc hs hab).monotone
  have h1 := h ht.1
  have h2 := h ht.2
  rw [pos_left] at h1
  rw [pos_right hab] at h2
  exact ⟨(newLeft_mem ha hb hc hs).1.trans h1, h2.trans (newRight_mem ha hb hc hs).2⟩

/-- The end `0` is reached only for `c ≠ 0`. -/
theorem ne_zero_of_pos_eq_zero (hs : 0 ≤ s) (hab : a < b) (h0 : 0 < a) (ht : t ∈ Icc a b)
    (h : pos s a b c t = 0) : c ≠ 0 := by
  rintro rfl
  have h1 := (strictMono_pos ha hb hc hs hab).monotone ht.1
  rw [pos_left, h] at h1
  have h2 : newLeft s a b 0 = a := by
    simp only [newLeft, left, zero_mul, zero_div, mul_zero, sub_zero]
    exact max_eq_right ha
  linarith

/-- The end `1` is reached only for `c ≠ 1`. -/
theorem ne_one_of_pos_eq_one (hs : 0 ≤ s) (hab : a < b) (h1 : b < 1) (ht : t ∈ Icc a b)
    (h : pos s a b c t = 1) : c ≠ 1 := by
  rintro rfl
  have h2 := (strictMono_pos ha hb hc hs hab).monotone ht.2
  rw [pos_right hab, h] at h2
  have h3 : newRight s a b 1 = b := by
    simp only [newRight, right, sub_self, zero_div, mul_zero, add_zero]
    exact min_eq_right hb
  linarith

end Spread

namespace Spread

/-- The triples of parameters for which the motion is continuous. -/
def params : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2.1 ≤ 1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1 ∧
  (p.2.2 = 0 → 0 < p.1) ∧ (p.2.2 = 1 → p.2.1 < 1)}

theorem continuousOn_left_right :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => (left p.1 p.2.1 p.2.2, right p.1 p.2.1 p.2.2)) params := by
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h0, h1⟩
  dsimp only at ha hb hc h0 h1
  by_cases h : c * (1 - b) + a * (1 - c) = 0
  · have h2 := (add_eq_zero_iff_of_nonneg (mul_nonneg hc.1 (sub_nonneg.2 hb))
      (mul_nonneg ha (sub_nonneg.2 hc.2))).1 h
    have h3 : a = 0 ∧ b = 1 := by
      rcases mul_eq_zero.1 h2.1 with h3 | h3
      · rw [h3, sub_zero, mul_one] at h2
        exact absurd h2.2 (h0 h3).ne'
      rcases mul_eq_zero.1 h2.2 with h4 | h4
      · exact ⟨h4, by linarith⟩
      · exact absurd h3 (sub_pos.2 (h1 (by linarith))).ne'
    obtain ⟨rfl, rfl⟩ := h3
    refine ContinuousWithinAt.prodMk ?_ ?_
    · rw [ContinuousWithinAt, left_eq_zero le_rfl (Or.inl rfl)]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun p : ℝ × ℝ × ℝ => 2 * p.1) ?_ ?_ ?_
      · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (left_mem hp.1 hp.2.1 hp.2.2.1).1
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (left_mem hp.1 hp.2.1 hp.2.2.1).2
    · rw [ContinuousWithinAt, right_eq_zero (Or.inl rfl)]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun p : ℝ × ℝ × ℝ => 2 * (1 - p.2.1)) ?_ ?_ ?_
      · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (right_mem hp.1 hp.2.1 hp.2.2.1).1
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (right_mem hp.1 hp.2.1 hp.2.2.1).2
  · refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
    · exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) h)
    · exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) h)

/-- The motion depends continuously on all parameters. -/
theorem continuousOn_pos {Z : Type*} [TopologicalSpace Z] {K : Set Z} {s a b c t : Z → ℝ}
    (hs : ContinuousOn s K) (ha : ContinuousOn a K) (hb : ContinuousOn b K) (hc : ContinuousOn c K)
    (ht : ContinuousOn t K) (hab : ∀ z ∈ K, a z < b z) (h : ∀ z ∈ K, (a z, b z, c z) ∈ params) :
    ContinuousOn (fun z => pos (s z) (a z) (b z) (c z) (t z)) K := by
  have h1 := continuousOn_left_right.comp (ha.prodMk (hb.prodMk hc)) h
  have hl : ContinuousOn (fun z => left (a z) (b z) (c z)) K := continuous_fst.comp_continuousOn h1
  have hr : ContinuousOn (fun z => right (a z) (b z) (c z)) K := continuous_snd.comp_continuousOn h1
  have hl' : ContinuousOn (fun z => newLeft (s z) (a z) (b z) (c z)) K :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk (ha.sub (hs.mul hl)))
  have hr' : ContinuousOn (fun z => newRight (s z) (a z) (b z) (c z)) K :=
    continuous_min.comp_continuousOn (continuousOn_const.prodMk (hb.add (hs.mul hr)))
  exact hl'.add ((ht.sub ha).mul ((hr'.sub hl').div (hb.sub ha)
    fun z hz => (sub_pos.2 (hab z hz)).ne'))

end Spread

end TopComb
