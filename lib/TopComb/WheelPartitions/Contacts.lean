module

public import TopComb.WheelPartitions.Geometry

/-!
# Sides and extremal contacts of a parabolic wheel

Every point in a radial sublevel set projects onto the horizontal
diameter of the scaled polygon. Equality in a supporting inequality
locates it over the corresponding chord.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.WheelPartitions.Frame

variable {m : ℕ} {F : Frame m} {p : Plane} {l : ℝ}

theorem Valid.top (h : F.Valid) (hp : F.Below p l) :
    p 1 - F.b ≤ l * (F.w ^ 2 - F.H) := h.below_iff.mp hp none

theorem Valid.bottom (h : F.Valid) (hp : F.Below p l) {j : ℕ} (hj : j < m) :
    (F.t j + F.t (j + 1)) * p 0 - (p 1 - F.b) ≤ l * (F.H + F.t j * F.t (j + 1)) :=
  h.below_iff.mp hp (some ⟨j, hj⟩)

theorem Valid.horiz (h : F.Valid) (hp : F.Below p l) :
    l * -F.w ≤ p 0 ∧ p 0 ≤ l * F.w := by
  have hm := h.size
  have ht := h.top hp
  constructor
  · have hv := h.bottom hp (j := 0) (by omega)
    have he := h.inc 1 m (by omega) le_rfl
    rw [h.start] at hv
    rw [h.finish] at he
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    linarith
  · have hv := h.bottom hp (j := m-1) (by omega)
    have he := h.inc 0 (m-1) (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega, h.finish] at hv
    rw [h.start] at he
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    linarith

theorem Valid.contact (h : F.Valid) (hp : F.Below p l) {i : Edge m}
    (he : F.gauge i p = l) :
    l * F.lo i ≤ p 0 ∧ p 0 ≤ l * F.hi i := by
  cases i with
  | none => exact h.horiz hp
  | some j =>
    have he' := (div_eq_iff (h.gap_pos (some j)).ne').mp he
    let k := j.val
    have hk : k < m := j.isLt
    change (F.t k + F.t (k + 1)) * p 0 - (p 1 - F.b) =
      l * (F.H + F.t k * F.t (k + 1)) at he'
    change l * F.t k ≤ p 0 ∧ p 0 ≤ l * F.t (k+1)
    constructor
    · by_cases h0 : k = 0
      · rw [h0, h.start]
        exact (h.horiz hp).1
      have hv := h.bottom hp (j := k-1) (by omega)
      rw [show k - 1 + 1 = k by omega] at hv
      have hd := h.inc (k-1) (k+1) (by omega) hk
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
      linarith
    · by_cases hm : k + 1 = m
      · rw [hm, h.finish]
        exact (h.horiz hp).2
      have hv := h.bottom hp (j := k+1) (by omega)
      have hd := h.inc k (k+1+1) (by omega) (by omega)
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
      linarith

theorem Valid.ordinate (h : F.Valid) {i : Edge m} (he : F.gauge i p = l) :
    p 1 = F.b + (F.lo i + F.hi i) * p 0 - l * (F.H + F.lo i * F.hi i) := by
  have he' := (div_eq_iff (h.gap_pos i).ne').mp he
  cases i <;> simp only [num, gap, lo, hi] at * <;> linarith

theorem gauge_combo (F : Frame m) (i : Edge m) (p q : Plane) (s t : ℝ) :
    F.gauge i (F.hub + s • (p - F.hub) + t • (q - F.hub)) =
      s * F.gauge i p + t * F.gauge i q := by
  cases i <;> simp [gauge, hub, num, div_eq_mul_inv] <;> ring

theorem score_combo (F : Frame m) (i : Label m) (p q : Plane) {s t : ℝ} (hst : s+t=1) :
    F.score i (s • p + t • q) = s * F.score i p + t * F.score i q := by
  cases i with
  | none => simp only [score, ← add_mul, hst, one_mul]
  | some j =>
    have he : s • p + t • q = F.hub + s • (p - F.hub) + t • (q - F.hub) := by
      rw [smul_sub, smul_sub]
      have hc : s • F.hub + t • F.hub = F.hub := by rw [← add_smul, hst, one_smul]
      calc
        _ = F.hub + s • p + t • q - (s • F.hub + t • F.hub) := by rw [hc]; abel
        _ = _ := by abel
    rw [he]
    exact gauge_combo F j p q s t

theorem convex_cell (F : Frame m) (i : Label m) : Convex ℝ (F.cell i) := by
  intro p hp q hq a b ha hb hab j
  rw [score_combo _ _ _ _ hab, score_combo _ _ _ _ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp j) ha) (mul_le_mul_of_nonneg_left (hq j) hb)

theorem continuous_score (F : Frame m) (i : Label m) : Continuous (F.score i) := by
  rw [show F.score i = fun p => F.score i p from rfl]
  rcases i with _ | (_ | j) <;> simp only [score, gauge, num] <;> fun_prop

theorem closed_cell (F : Frame m) (i : Label m) : IsClosed (F.cell i) := by
  unfold cell
  rw [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (F.continuous_score j) (F.continuous_score i)

theorem Valid.hub_interior (h : F.Valid) : F.hub ∈ interior (F.cell none) := by
  have op : IsOpen {p | ∀ i, F.gauge i p < F.r} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_score (some i)) continuous_const
  apply interior_maximal (s := F.cell none)
    (fun _ hp => central_iff.mpr fun i => (hp i).le) op
  rintro (_ | i) <;> simpa [gauge, hub, num] using h.pos

end TopComb.WheelPartitions.Frame
