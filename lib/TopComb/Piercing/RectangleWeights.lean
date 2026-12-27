module

public import TopComb.Piercing.RectangleLoads
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Distribution of the weights among the scales

Let `L` be a layered family of rectangles. Every rectangle distributes a unit of weight among the
scales at which it is present. The weights are defined scale by scale, from large to small scales:
the portion of sign `d` at the scale `w` is the rest of the weight times the band of the rectangle
in the direction `d` at the scale `8 * w`, divided by `896 * (8 * w)`; at the scale of removal all
the remaining weight goes to the base portion.

* `TopComb.Piercing.Rectangles.LayeredFamily.IsWeighting`: the properties of the weights. The load
  of `T` at every scale `w` at which `T` is present is at most `448 * w`.
* `TopComb.Piercing.Rectangles.LayeredFamily.exists_isWeighting`: existence.

With `K = 64` for the constant of the depth, the constants are `M = 7 * K` for the loads and
`η = 1 / (14 * K)`; the text uses `K = 128`, `M = 32 * K` and `η = 1 / (256 * K)`.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

/-- A downward recursion on `w ≤ m`: the value at `w` is determined by the values at `u` with
`w < u ≤ m`. -/
def downwardRec {α : Type*} (z : α) (m : ℕ) (Φ : ℕ → (ℕ → α) → α) (w : ℕ) : α :=
  Φ w fun u => if _h : w < u ∧ u ≤ m then downwardRec z m Φ u else z
termination_by m - w
decreasing_by omega

namespace LayeredFamily

variable {ι : Type*} [Fintype ι] (L : LayeredFamily ι)

/-- The weight that is available at the scale `2 ^ w`, before the portions at this scale are
assigned. -/
def rest (wt : ℕ → ι → Option Bool → ℝ) (w : ℕ) (R : ι) : ℝ :=
  1 - ∑ u ∈ Ioc w L.m, ∑ k, wt u R k

/-- The portion of sign `d` that `R` carries at the scale `2 ^ w`. -/
def signedPortion (wt : ℕ → ι → Option Bool → ℝ) (w : ℕ) (R : ι) (d : Bool) : ℝ :=
  if L.scale R ≤ w ∧ w + 3 ≤ L.m then
    L.rest wt w R * L.band (w + 3) d (wt (w + 3)) R / (896 * 2 ^ (w + 3)) else 0

/-- The assignment of the portions at the scale `2 ^ w`, given the portions at larger scales. -/
def assign (w : ℕ) (wt : ℕ → ι → Option Bool → ℝ) (R : ι) : Option Bool → ℝ
  | some d => L.signedPortion wt w R d
  | none => if L.scale R = w then
      L.rest wt w R - L.signedPortion wt w R true - L.signedPortion wt w R false else 0

/-- The weights exist. -/
theorem exists_eq_assign : ∃ wt : ℕ → ι → Option Bool → ℝ, ∀ w, wt w = L.assign w wt := by
  refine ⟨downwardRec 0 L.m L.assign, fun w => ?_⟩
  rw [downwardRec]
  have h1 (R : ι) : L.rest (fun u => if _h : w < u ∧ u ≤ L.m then
      downwardRec 0 L.m L.assign u else 0) w R = L.rest (downwardRec 0 L.m L.assign) w R := by
    unfold rest
    congr 1
    refine sum_congr rfl fun u hu => sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [dite_eq_left (mem_Ioc.1 hu)]
  have h2 (R : ι) (d : Bool) : L.signedPortion (fun u => if _h : w < u ∧ u ≤ L.m then
      downwardRec 0 L.m L.assign u else 0) w R d =
        L.signedPortion (downwardRec 0 L.m L.assign) w R d := by
    unfold signedPortion
    split_ifs with h
    · have h3 : w < w + 3 ∧ w + 3 ≤ L.m := ⟨by omega, h.2⟩
      beta_reduce
      rw [h1, dite_eq_left h3]
    · rfl
  funext R k
  cases k <;> simp only [assign, h1, h2]

/-- The properties of the weights. The portions are nonnegative, only rectangles that are present at
a scale carry portions at this scale, every rectangle has total weight `1`, the loads at the scale
`2 ^ w` are at most `448 * 2 ^ w`, and the bands at the scale `8 * 2 ^ w` determine the portions
`some d` at the scale `2 ^ w`. -/
structure IsWeighting (wt : ℕ → ι → Option Bool → ℝ) : Prop where
  nonneg : ∀ w ≤ L.m, ∀ R k, 0 ≤ wt w R k
  eq_zero : ∀ w R k, w < L.scale R → wt w R k = 0
  sum_eq_one : ∀ R, ∑ w ∈ range (L.m + 1), ∑ k, wt w R k = 1
  load_le : ∀ w ≤ L.m, ∀ d T, L.load w d (wt w) T ≤ 448 * 2 ^ w
  transfer : ∀ w, w + 3 ≤ L.m → ∀ R, L.scale R ≤ w → ∀ d,
    (∑ u ∈ range (w + 1), ∑ k, wt u R k) * L.band (w + 3) d (wt (w + 3)) R =
      896 * 2 ^ (w + 3) * wt w R (some d)

variable {L}

theorem sum_Icc_eq (wt : ℕ → ι → Option Bool → ℝ) {w : ℕ} (hw : w ≤ L.m) (R : ι) :
    ∑ u ∈ Icc w L.m, ∑ k, wt u R k = ∑ k, wt w R k + (1 - L.rest wt w R) := by
  rw [← insert_left_Ioc hw, sum_insert (by simp), rest]
  ring

/-- **Weights.** The construction assigns nonnegative portions of total weight `1` to every
rectangle, with the bound for the loads. -/
theorem exists_isWeighting : ∃ wt, L.IsWeighting wt := by
  classical
  obtain ⟨wt, hwt⟩ := L.exists_eq_assign
  have hsome (w : ℕ) (R : ι) (d : Bool) : wt w R (some d) = L.signedPortion wt w R d := by
    rw [hwt w]
    rfl
  have hnone (w : ℕ) (R : ι) : wt w R none = if L.scale R = w then
      L.rest wt w R - L.signedPortion wt w R true - L.signedPortion wt w R false else 0 := by
    rw [hwt w]
    rfl
  have hzero (w : ℕ) (R : ι) (k : Option Bool) (h : w < L.scale R) : wt w R k = 0 := by
    cases k with
    | none => rw [hnone, ite_eq_right h.ne']
    | some d => rw [hsome, signedPortion, ite_eq_right fun h' => absurd h'.1 (not_le.2 h)]
  have main (n : ℕ) : ∀ w ≤ L.m, L.m - w = n → (∀ R k, 0 ≤ wt w R k) ∧
      (∀ R, ∑ u ∈ Icc w L.m, ∑ k, wt u R k ≤ 1) ∧
      ∀ d T, L.load w d (wt w) T ≤ 448 * 2 ^ w := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro w hw hn
    have IH {u : ℕ} (hwu : w < u) (hu : u ≤ L.m) := ih (L.m - u) (by omega) u hu rfl
    have hrest0 (R : ι) : 0 ≤ L.rest wt w R := by
      rcases hw.eq_or_lt with h | h
      · simp [rest, h]
      · have h1 := (IH (Nat.lt_succ_self w) h).2.1 R
        have h2 : Ioc w L.m = Icc (w + 1) L.m := by
          ext u
          simp only [mem_Ioc, mem_Icc]
          omega
        rw [rest, sub_nonneg, h2]
        exact h1
    have hrest1 (R : ι) : L.rest wt w R ≤ 1 := by
      rw [rest, sub_le_self_iff]
      refine sum_nonneg fun u hu => sum_nonneg fun k _ => ?_
      rw [mem_Ioc] at hu
      exact (IH hu.1 hu.2).1 R k
    have hq0 (R : ι) (d : Bool) : 0 ≤ L.signedPortion wt w R d := by
      rw [signedPortion]
      split_ifs with h
      · exact div_nonneg (mul_nonneg (hrest0 R)
          (band_nonneg (IH (by omega) h.2).1 R)) (by positivity)
      · exact le_rfl
    have hq1 (R : ι) (d : Bool) : L.signedPortion wt w R d ≤ L.rest wt w R / 2 := by
      rw [signedPortion]
      split_ifs with h
      · have h1 := IH (u := w + 3) (by omega) h.2
        have h2 := (band_le_load h1.1 R).trans (h1.2.2 d R)
        rw [div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left h2 (hrest0 R)).trans (le_of_eq (by ring))
      · exact div_nonneg (hrest0 R) zero_le_two
    have hnn : ∀ R k, 0 ≤ wt w R k := by
      intro R k
      cases k with
      | none =>
        rw [hnone]
        split_ifs
        · linarith [hq1 R true, hq1 R false]
        · exact le_rfl
      | some d =>
        rw [hsome]
        exact hq0 R d
    have hsum (R : ι) : ∑ k, wt w R k ≤ L.rest wt w R := by
      rw [Fintype.sum_option, Fintype.sum_bool, hsome, hsome, hnone]
      split_ifs
      · linarith
      · linarith [hq1 R true, hq1 R false]
    refine ⟨hnn, fun R => ?_, fun d T => ?_⟩
    · rw [sum_Icc_eq wt hw]
      linarith [hsum R]
    · refine load_le hw d T hnn (fun S => (hsum S).trans (hrest1 S)) (hzero w)
        (fun S hS => by rw [hnone, ite_eq_right hS]) ?_
      by_cases h3 : w + 3 ≤ L.m
      · have h1 := IH (u := w + 3) (by omega) h3
        have h2 : ∀ R, wt w R (some d) ≤
            1 / (896 * 2 ^ (w + 3)) * L.band (w + 3) d (wt (w + 3)) R := by
          intro R
          rw [hsome, signedPortion]
          have h4 := band_nonneg (L := L) (w := w + 3) (d := d) h1.1 R
          split_ifs
          · rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right (mul_le_of_le_one_left h4 (hrest1 R)) (by positivity)
          · positivity
        refine (sum_le_sum fun R _ => h2 R).trans ?_
        rw [← mul_sum]
        calc _ ≤ 1 / (896 * 2 ^ (w + 3)) * (2 * (64 * 2 ^ w) * (448 * 2 ^ (w + 3))) :=
              mul_le_mul_of_nonneg_left ((sum_band_le hw d T h1.1).trans
                (mul_le_mul_of_nonneg_left (h1.2.2 d T) (by positivity))) (by positivity)
          _ = 64 * 2 ^ w := by
              field_simp
              norm_num
      · rw [sum_eq_zero fun R _ => by rw [hsome, signedPortion, ite_eq_right fun h => h3 h.2]]
        positivity
  have hnn (w : ℕ) (hw : w ≤ L.m) := (main _ w hw rfl).1
  have htotal (R : ι) : ∑ w ∈ range (L.m + 1), ∑ k, wt w R k = 1 := by
    have h1 : ∑ u ∈ Icc (L.scale R) L.m, ∑ k, wt u R k = 1 := by
      rw [sum_Icc_eq wt (L.scale_le R), Fintype.sum_option, Fintype.sum_bool, hsome, hsome, hnone,
        ite_eq_left rfl]
      ring
    rw [← h1]
    refine (sum_subset (fun u hu => ?_) fun u hu hu' => ?_).symm
    · rw [mem_Icc] at hu
      exact mem_range.2 (by omega)
    · rw [mem_range] at hu
      rw [mem_Icc] at hu'
      exact sum_eq_zero fun k _ => hzero u R k (by omega)
  refine ⟨wt, hnn, hzero, htotal, fun w hw => (main _ w hw rfl).2.2, fun w hw R hR d => ?_⟩
  have h1 : ∑ u ∈ range (w + 1), ∑ k, wt u R k = L.rest wt w R := by
    have h2 := htotal R
    rw [← sum_range_add_sum_Ico _ (show w + 1 ≤ L.m + 1 by omega)] at h2
    have h3 : Ico (w + 1) (L.m + 1) = Ioc w L.m := by
      ext u
      simp only [mem_Ico, mem_Ioc]
      omega
    rw [h3] at h2
    rw [rest]
    linarith
  rw [h1, hsome, signedPortion, ite_eq_left ⟨hR, hw⟩]
  field_simp

end LayeredFamily

end TopComb.Piercing.Rectangles
