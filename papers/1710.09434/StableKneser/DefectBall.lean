import StableKneser.Defects
import TopComb.Homotopy.Cube

/-!
# A triangulated ball for the colorability defects

The paragraph after Theorem 4.6 of arXiv:1710.09434 compares `tcd²` and `cd²` on a triangulated
`d`-ball with two disjoint facets. `StableKneser.tcd_two_sub_cd_two` proves the comparison for
every complex of dimension at most `d` with two disjoint faces of size `d + 1` and a continuous map
to `ℝ^d` separating disjoint faces. This file gives such a complex that is a triangulated `d`-ball.

For `d = e + 1` the vertices are the `4d` grid points `(a, ℓ)` with column `a ≤ e` and level
`ℓ ≤ 3`, numbered `4a + ℓ`. A set of vertices is a face when any two of its points are comparable
in the product order and their levels differ by at most one: this is the staircase triangulation of
the prism `Δ^{d-1} × [0, 3]`. The linear map sending `(a, ℓ)` to the point `(ℓ, e_a)` of
`ℝ × Δ^{d-1}`, written in the coordinates `(ℓ, m_1, …, m_e)` of `ℝ^d`, is a homeomorphism of the
realization onto the prism

  `P = {y | 0 ≤ y₀ ≤ 3, yᵢ ≥ 0 for i ≥ 1, ∑_{i ≥ 1} yᵢ ≤ 1}`,

so the realization is homeomorphic to the closed unit ball of the Euclidean space `ℝ^d`
(`StableKneser.StairBall.nonempty_homeomorph_closedBall`). The faces
`{(a, 0) | a ≤ e} ∪ {(e, 1)}` and `{(0, 2)} ∪ {(a, 3) | a ≤ e}` are disjoint of size `d + 1`, and
`StableKneser.exists_ball_tcd_two_sub_cd_two` gives `tcd²(F) ≥ 4d − (d + 1)` and
`cd²(F) = 4d − 2(d + 1)`.

The inverse of the map is explicit. For a point with height `h` and column masses `m_a`, let
`U_c = max 0 (min 1 (h − c + 1))` be the mass at levels `≥ c` and `T_a = ∑_{b > a} m_b`. Then the
mass of column `a` at levels `≥ c` is `max 0 (min m_a (U_c − T_a))`
(`StableKneser.StairBall.upper_eq`), and the coordinate of `(a, ℓ)` is the difference of two of
these.
-/

noncomputable section

open TopComb Finset

namespace StableKneser

namespace StairBall

/-! ### Clamped sums -/

private theorem clamp_add {m S U : ℝ} (hm : 0 ≤ m) (hS : 0 ≤ S) :
    max 0 (min S (U - m)) + max 0 (min m U) = max 0 (min (S + m) U) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Clamping `U` against consecutive intervals of lengths `m a` covers the clamp against their
union. -/
theorem sum_clamp (m : ℕ → ℝ) (hm : ∀ a, 0 ≤ m a) (n : ℕ) (U : ℝ) :
    ∑ a ∈ range n, max 0 (min (m a) (U - ∑ b ∈ Ico (a + 1) n, m b)) =
      max 0 (min (∑ a ∈ range n, m a) U) := by
  induction n generalizing U with
  | zero => rw [sum_range_zero, sum_range_zero, max_eq_left (min_le_left _ _)]
  | succ n ih =>
    have h : ∀ a ∈ range n, max 0 (min (m a) (U - ∑ b ∈ Ico (a + 1) (n + 1), m b)) =
        max 0 (min (m a) (U - m n - ∑ b ∈ Ico (a + 1) n, m b)) := fun a ha => by
      rw [sum_Ico_succ_top (by rw [mem_range] at ha; omega)]
      congr 2
      ring
    rw [sum_range_succ, sum_congr rfl h, ih (U - m n), Ico_self, sum_empty, sub_zero,
      sum_range_succ]
    exact clamp_add (hm n) (sum_nonneg fun a _ => hm a)

private theorem pos_of_clamp_pos {m t : ℝ} (h : 0 < max 0 (min m t)) : 0 < t := by
  by_contra ht
  rw [not_lt] at ht
  rw [max_eq_left (le_trans (min_le_right _ _) ht)] at h
  exact lt_irrefl _ h

private theorem lt_of_clamp_lt {m t : ℝ} (hm : 0 ≤ m) (h : max 0 (min m t) < m) : t < m := by
  by_contra ht
  rw [not_lt] at ht
  rw [min_eq_left ht, max_eq_right hm] at h
  exact lt_irrefl _ h

/-! ### Grids

A point of the realization is recorded as a grid `g a ℓ` of masses, column `a < n`, level
`ℓ < 4`. -/

/-- The mass of column `a`. -/
def mass (g : ℕ → ℕ → ℝ) (a : ℕ) : ℝ := ∑ ℓ ∈ range 4, g a ℓ

/-- The mass of column `a` at levels `≥ c`. -/
def upper (g : ℕ → ℕ → ℝ) (a c : ℕ) : ℝ := ∑ ℓ ∈ range 4, if c ≤ ℓ then g a ℓ else 0

/-- The height `∑ ℓ g a ℓ`. -/
def height (n : ℕ) (g : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ range n, ∑ ℓ ∈ range 4, (ℓ : ℝ) * g a ℓ

/-- The mass at levels `≥ c`. -/
def above (n : ℕ) (g : ℕ → ℕ → ℝ) (c : ℕ) : ℝ := ∑ a ∈ range n, upper g a c

/-- The total of `m` over the columns after `a`. -/
def tail (n : ℕ) (m : ℕ → ℝ) (a : ℕ) : ℝ := ∑ b ∈ Ico (a + 1) n, m b

/-- The support of `g` is a staircase face: of two points in different columns, the one in the
earlier column is not higher, and levels differ by at most one. -/
def Stair (n : ℕ) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ a b ℓ ℓ', a < n → b < n → ℓ < 4 → ℓ' < 4 → g a ℓ ≠ 0 → g b ℓ' ≠ 0 →
    (a < b → ℓ ≤ ℓ') ∧ ℓ ≤ ℓ' + 1

section Grid

variable {n : ℕ} {g : ℕ → ℕ → ℝ}

theorem upper_nonneg (hg : ∀ a ℓ, 0 ≤ g a ℓ) (a c : ℕ) : 0 ≤ upper g a c :=
  sum_nonneg fun ℓ _ => by split_ifs; exacts [hg a ℓ, le_rfl]

theorem upper_le_mass (hg : ∀ a ℓ, 0 ≤ g a ℓ) (a c : ℕ) : upper g a c ≤ mass g a :=
  sum_le_sum fun ℓ _ => by split_ifs; exacts [le_rfl, hg a ℓ]

theorem upper_eq_mass {a c : ℕ} (h : ∀ ℓ < 4, g a ℓ ≠ 0 → c ≤ ℓ) : upper g a c = mass g a :=
  sum_congr rfl fun ℓ hℓ => by
    split_ifs with hc
    · rfl
    · by_contra hne
      exact hc (h ℓ (mem_range.1 hℓ) fun h0 => hne h0.symm)

theorem upper_eq_zero {a c : ℕ} (h : ∀ ℓ < 4, g a ℓ ≠ 0 → ℓ < c) : upper g a c = 0 :=
  sum_eq_zero fun ℓ hℓ => by
    split_ifs with hc
    · by_contra hne
      have := h ℓ (mem_range.1 hℓ) hne
      omega
    · rfl

/-- The mass at levels `≥ c` is `max 0 (min 1 (h − c + 1))`. -/
theorem above_eq (hg : ∀ a ℓ, 0 ≤ g a ℓ) (hs : Stair n g) (ht : ∑ a ∈ range n, mass g a = 1)
    (c : ℕ) : above n g c = max 0 (min 1 (height n g - c + 1)) := by
  by_cases hA : ∃ a < n, ∃ ℓ < 4, c + 1 ≤ ℓ ∧ g a ℓ ≠ 0
  · -- every point is at level `≥ c`
    obtain ⟨a0, ha0, ℓ0, hℓ0, hc0, hne0⟩ := hA
    have hge : ∀ b < n, ∀ ℓ < 4, g b ℓ ≠ 0 → c ≤ ℓ := fun b hb ℓ hℓ hne => by
      have := (hs a0 b ℓ0 ℓ ha0 hb hℓ0 hℓ hne0 hne).2
      omega
    have h1 : above n g c = 1 := by
      rw [← ht]
      exact sum_congr rfl fun b hb => upper_eq_mass (hge b (mem_range.1 hb))
    have h2 : (c : ℝ) ≤ height n g := by
      calc (c : ℝ) = c * ∑ a ∈ range n, mass g a := by rw [ht, mul_one]
        _ = ∑ a ∈ range n, ∑ ℓ ∈ range 4, (c : ℝ) * g a ℓ := by simp only [mass, mul_sum]
        _ ≤ height n g := sum_le_sum fun b hb => sum_le_sum fun ℓ hℓ => by
          by_cases hne : g b ℓ = 0
          · rw [hne, mul_zero, mul_zero]
          · have : c ≤ ℓ := hge b (mem_range.1 hb) ℓ (mem_range.1 hℓ) hne
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (hg b ℓ)
    have h3 : 1 ≤ height n g - c + 1 := by linarith
    rw [h1, min_eq_left h3, max_eq_right zero_le_one]
  by_cases hB : ∃ a < n, ∃ ℓ < 4, ℓ + 2 ≤ c ∧ g a ℓ ≠ 0
  · -- every point is at level `< c`
    obtain ⟨a0, ha0, ℓ0, hℓ0, hc0, hne0⟩ := hB
    have hlt : ∀ b < n, ∀ ℓ < 4, g b ℓ ≠ 0 → ℓ < c := fun b hb ℓ hℓ hne => by
      have := (hs b a0 ℓ ℓ0 hb ha0 hℓ hℓ0 hne hne0).2
      omega
    have h1 : above n g c = 0 := sum_eq_zero fun b hb => upper_eq_zero (hlt b (mem_range.1 hb))
    have h2 : height n g ≤ c - 1 := by
      calc height n g ≤ ∑ a ∈ range n, ∑ ℓ ∈ range 4, ((c : ℝ) - 1) * g a ℓ :=
            sum_le_sum fun b hb => sum_le_sum fun ℓ hℓ => by
              by_cases hne : g b ℓ = 0
              · rw [hne, mul_zero, mul_zero]
              · have : ℓ + 1 ≤ c := hlt b (mem_range.1 hb) ℓ (mem_range.1 hℓ) hne
                have : (ℓ : ℝ) + 1 ≤ c := by exact_mod_cast this
                exact mul_le_mul_of_nonneg_right (by linarith) (hg b ℓ)
        _ = ((c : ℝ) - 1) * ∑ a ∈ range n, mass g a := by simp only [mass, mul_sum]
        _ = c - 1 := by rw [ht, mul_one]
    have h3 : min 1 (height n g - c + 1) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
    rw [h1, max_eq_left h3]
  · -- every point is at level `c - 1` or `c`
    push Not at hA hB
    have hmid : ∀ b < n, ∀ ℓ < 4, g b ℓ ≠ 0 → ℓ ≤ c ∧ c ≤ ℓ + 1 := fun b hb ℓ hℓ hne => by
      by_contra h
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact hne (hA b hb ℓ hℓ (by omega))
      · exact hne (hB b hb ℓ hℓ (by omega))
    have heq : above n g c = height n g - c + 1 := by
      calc above n g c = ∑ a ∈ range n, ∑ ℓ ∈ range 4, ((ℓ : ℝ) - c + 1) * g a ℓ :=
            sum_congr rfl fun b hb => sum_congr rfl fun ℓ hℓ => by
              by_cases hne : g b ℓ = 0
              · simp [hne]
              · obtain ⟨h1, h2⟩ := hmid b (mem_range.1 hb) ℓ (mem_range.1 hℓ) hne
                split_ifs with hc
                · have : (ℓ : ℝ) = c := by exact_mod_cast (show ℓ = c by omega)
                  rw [this]
                  ring
                · have : (c : ℝ) = ℓ + 1 := by exact_mod_cast (show c = ℓ + 1 by omega)
                  rw [this]
                  ring
        _ = height n g - (c - 1) * ∑ a ∈ range n, mass g a := by
          rw [height, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun a _ => ?_
          rw [mass, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun ℓ _ => by ring
        _ = height n g - c + 1 := by rw [ht]; ring
    have h0 : 0 ≤ above n g c := sum_nonneg fun b _ => upper_nonneg hg b c
    have h1 : above n g c ≤ 1 := by
      rw [← ht]
      exact sum_le_sum fun b _ => upper_le_mass hg b c
    rw [← heq, min_eq_right h1, max_eq_right h0]

/-- The mass of column `a` at levels `≥ c` is `max 0 (min m_a (U_c − T_a))`. -/
theorem upper_eq (hg : ∀ a ℓ, 0 ≤ g a ℓ) (hs : Stair n g) {a : ℕ} (ha : a < n) (c : ℕ) :
    upper g a c = max 0 (min (mass g a) (above n g c - tail n (mass g) a)) := by
  have hsplit : above n g c = (∑ b ∈ range a, upper g b c) + upper g a c +
      ∑ b ∈ Ico (a + 1) n, upper g b c := by
    rw [above, ← sum_range_add_sum_Ico _ (show a + 1 ≤ n by omega), sum_range_succ]
  -- the earlier columns are below `c` when column `a` has a point below `c`
  have hL : (∃ ℓ0 < 4, ℓ0 < c ∧ g a ℓ0 ≠ 0) → ∑ b ∈ range a, upper g b c = 0 := by
    rintro ⟨ℓ0, hℓ0, hc0, hne0⟩
    exact sum_eq_zero fun b hb => upper_eq_zero fun ℓ hℓ hne => by
      rw [mem_range] at hb
      have := (hs b a ℓ ℓ0 (by omega) ha hℓ hℓ0 hne hne0).1 hb
      omega
  -- the later columns are at levels `≥ c` when column `a` has a point at level `≥ c`
  have hR : (∃ ℓ0 < 4, c ≤ ℓ0 ∧ g a ℓ0 ≠ 0) →
      ∑ b ∈ Ico (a + 1) n, upper g b c = tail n (mass g) a := by
    rintro ⟨ℓ0, hℓ0, hc0, hne0⟩
    exact sum_congr rfl fun b hb => upper_eq_mass fun ℓ hℓ hne => by
      rw [mem_Ico] at hb
      have := (hs a b ℓ0 ℓ ha (by omega) hℓ0 hℓ hne0 hne).1 (by omega)
      omega
  have hLnn : 0 ≤ ∑ b ∈ range a, upper g b c := sum_nonneg fun b _ => upper_nonneg hg b c
  have hRle : ∑ b ∈ Ico (a + 1) n, upper g b c ≤ tail n (mass g) a :=
    sum_le_sum fun b _ => upper_le_mass hg b c
  have hV0 := upper_nonneg hg a c
  have hVm := upper_le_mass hg a c
  by_cases h1 : ∃ ℓ0 < 4, c ≤ ℓ0 ∧ g a ℓ0 ≠ 0
  · by_cases h2 : ∃ ℓ0 < 4, ℓ0 < c ∧ g a ℓ0 ≠ 0
    · rw [hsplit, hL h2, hR h1, zero_add, add_sub_cancel_right, min_eq_right hVm,
        max_eq_right hV0]
    · have hVeq : upper g a c = mass g a := upper_eq_mass fun ℓ hℓ hne => by
        by_contra hlt
        exact h2 ⟨ℓ, hℓ, by omega, hne⟩
      have hle : mass g a ≤ (∑ b ∈ range a, upper g b c) + mass g a + tail n (mass g) a -
          tail n (mass g) a := by linarith
      rw [hsplit, hR h1, hVeq, min_eq_left hle, max_eq_right (hVeq ▸ hV0)]
  · have hV : upper g a c = 0 := upper_eq_zero fun ℓ hℓ hne => by
      by_contra hle
      exact h1 ⟨ℓ, hℓ, by omega, hne⟩
    rw [hV]
    symm
    apply max_eq_left
    by_cases h2 : ∃ ℓ0 < 4, ℓ0 < c ∧ g a ℓ0 ≠ 0
    · refine le_trans (min_le_right _ _) ?_
      rw [hsplit, hL h2, hV]
      linarith
    · have hm : mass g a = 0 := sum_eq_zero fun ℓ hℓ => by
        by_contra hne
        rcases lt_or_ge ℓ c with h | h
        · exact h2 ⟨ℓ, mem_range.1 hℓ, h, hne⟩
        · exact h1 ⟨ℓ, mem_range.1 hℓ, h, hne⟩
      exact le_trans (min_le_left _ _) hm.le

theorem eq_upper_sub (a : ℕ) {ℓ : ℕ} (hℓ : ℓ < 4) : g a ℓ = upper g a ℓ - upper g a (ℓ + 1) := by
  interval_cases ℓ <;> simp [upper, sum_range_succ]

end Grid

/-- A staircase grid is determined by its height and its column masses. -/
theorem grid_eq {n : ℕ} {g g' : ℕ → ℕ → ℝ} (hg : ∀ a ℓ, 0 ≤ g a ℓ) (hg' : ∀ a ℓ, 0 ≤ g' a ℓ)
    (hs : Stair n g) (hs' : Stair n g') (ht : ∑ a ∈ range n, mass g a = 1)
    (ht' : ∑ a ∈ range n, mass g' a = 1) (hm : ∀ a < n, mass g a = mass g' a)
    (hh : height n g = height n g') {a ℓ : ℕ} (ha : a < n) (hℓ : ℓ < 4) : g a ℓ = g' a ℓ := by
  have hab : ∀ c, above n g c = above n g' c := fun c => by
    rw [above_eq hg hs ht, above_eq hg' hs' ht', hh]
  have htl : tail n (mass g) a = tail n (mass g') a :=
    sum_congr rfl fun b hb => hm b (by rw [mem_Ico] at hb; omega)
  have hu : ∀ c, upper g a c = upper g' a c := fun c => by
    rw [upper_eq hg hs ha, upper_eq hg' hs' ha, hab, htl, hm a ha]
  rw [eq_upper_sub (g := g) a hℓ, eq_upper_sub (g := g') a hℓ, hu, hu]

/-! ### The inverse: from a point of the prism to a grid -/

/-- The mass at levels `≥ c` for height `H`. -/
def lvl (H : ℝ) (c : ℕ) : ℝ := max 0 (min 1 (H - c + 1))

/-- The mass of column `a` at levels `≥ c`. -/
def cut (n : ℕ) (m : ℕ → ℝ) (H : ℝ) (a c : ℕ) : ℝ := max 0 (min (m a) (lvl H c - tail n m a))

/-- The grid of the point with height `H` and column masses `m`. -/
def fill (n : ℕ) (m : ℕ → ℝ) (H : ℝ) (a ℓ : ℕ) : ℝ := cut n m H a ℓ - cut n m H a (ℓ + 1)

section Fill

variable {n : ℕ} {m : ℕ → ℝ} {H : ℝ}

theorem lvl_anti {c c' : ℕ} (h : c ≤ c') : lvl H c' ≤ lvl H c := by
  have : (c : ℝ) ≤ c' := by exact_mod_cast h
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem tail_nonneg (hm : ∀ a, 0 ≤ m a) (a : ℕ) : 0 ≤ tail n m a := sum_nonneg fun b _ => hm b

theorem add_tail_le_tail (hm : ∀ a, 0 ≤ m a) {a b : ℕ} (hab : a < b) (hb : b < n) :
    m b + tail n m b ≤ tail n m a := by
  rw [tail, tail, ← sum_Ico_consecutive _ (show a + 1 ≤ b by omega) hb.le,
    sum_eq_sum_Ico_succ_bot hb]
  linarith [sum_nonneg fun c (_ : c ∈ Ico (a + 1) b) => hm c]

theorem add_tail_le_one (hm : ∀ a, 0 ≤ m a) (hsum : ∑ a ∈ range n, m a = 1) {a : ℕ}
    (ha : a < n) : m a + tail n m a ≤ 1 := by
  rw [← hsum, tail, ← sum_range_add_sum_Ico _ (show a + 1 ≤ n by omega), sum_range_succ]
  linarith [sum_nonneg fun c (_ : c ∈ range a) => hm c]

theorem cut_le (hm : ∀ a, 0 ≤ m a) (a c : ℕ) : cut n m H a c ≤ m a :=
  max_le (hm a) (min_le_left _ _)

theorem cut_succ_le (a c : ℕ) : cut n m H a (c + 1) ≤ cut n m H a c :=
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right (lvl_anti (Nat.le_succ c)) _))

theorem fill_nonneg (a ℓ : ℕ) : 0 ≤ fill n m H a ℓ := sub_nonneg.2 (cut_succ_le a ℓ)

theorem cut_zero (hm : ∀ a, 0 ≤ m a) (hsum : ∑ a ∈ range n, m a = 1) (hH : 0 ≤ H) {a : ℕ}
    (ha : a < n) : cut n m H a 0 = m a := by
  have h1 : 1 ≤ H - ((0 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hl : lvl H 0 = 1 := by rw [lvl, min_eq_left h1, max_eq_right zero_le_one]
  have h2 : m a ≤ lvl H 0 - tail n m a := by
    rw [hl]
    linarith [add_tail_le_one hm hsum ha]
  rw [cut, min_eq_left h2, max_eq_right (hm a)]

theorem cut_four (hm : ∀ a, 0 ≤ m a) (hH : H ≤ 3) (a : ℕ) : cut n m H a 4 = 0 := by
  have h1 : min 1 (H - ((4 : ℕ) : ℝ) + 1) ≤ 0 :=
    le_trans (min_le_right _ _) (by push_cast; linarith)
  have hl : lvl H 4 = 0 := by rw [lvl, max_eq_left h1]
  have h2 : min (m a) (lvl H 4 - tail n m a) ≤ 0 :=
    le_trans (min_le_right _ _) (by rw [hl]; linarith [tail_nonneg (n := n) hm a])
  rw [cut, max_eq_left h2]

theorem mass_fill (hm : ∀ a, 0 ≤ m a) (hsum : ∑ a ∈ range n, m a = 1) (hH : 0 ≤ H)
    (hH3 : H ≤ 3) {a : ℕ} (ha : a < n) : mass (fill n m H) a = m a := by
  rw [mass, show (∑ ℓ ∈ range 4, fill n m H a ℓ) = cut n m H a 0 - cut n m H a 4 from
    sum_range_sub' (fun ℓ => cut n m H a ℓ) 4, cut_zero hm hsum hH ha, cut_four hm hH3, sub_zero]

private theorem lvl_sum (hH : 0 ≤ H) (hH3 : H ≤ 3) : lvl H 1 + lvl H 2 + lvl H 3 = H := by
  simp only [lvl, Nat.cast_ofNat, Nat.cast_one, max_def, min_def]
  split_ifs <;> linarith

theorem height_fill (hm : ∀ a, 0 ≤ m a) (hsum : ∑ a ∈ range n, m a = 1) (hH : 0 ≤ H)
    (hH3 : H ≤ 3) : height n (fill n m H) = H := by
  have hcol : ∀ a ∈ range n, ∑ ℓ ∈ range 4, (ℓ : ℝ) * fill n m H a ℓ =
      cut n m H a 1 + cut n m H a 2 + cut n m H a 3 := fun a _ => by
    simp only [fill, sum_range_succ, sum_range_zero, cut_four hm hH3]
    norm_num
    ring
  have hlvl : ∀ c, ∑ a ∈ range n, cut n m H a c = lvl H c := fun c => by
    have h0 : 0 ≤ lvl H c := le_max_left _ _
    have h1 : lvl H c ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [show (∑ a ∈ range n, cut n m H a c) = max 0 (min (∑ a ∈ range n, m a) (lvl H c)) from
      sum_clamp m hm n (lvl H c), hsum, min_eq_right h1, max_eq_right h0]
  rw [height, sum_congr rfl hcol, sum_add_distrib, sum_add_distrib, hlvl, hlvl, hlvl]
  exact lvl_sum hH hH3

private theorem fill_facts (hm : ∀ a, 0 ≤ m a) (hsum : ∑ a ∈ range n, m a = 1) {a ℓ : ℕ}
    (ha : a < n) (hne : fill n m H a ℓ ≠ 0) :
    tail n m a < lvl H ℓ ∧ lvl H (ℓ + 1) < m a + tail n m a ∧ (ℓ : ℝ) - 1 < H ∧
      H < ℓ + 1 := by
  have hlt : cut n m H a (ℓ + 1) < cut n m H a ℓ :=
    lt_of_le_of_ne (cut_succ_le a ℓ) fun h => hne (by rw [fill, h, sub_self])
  have hpos : 0 < cut n m H a ℓ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hP1 : tail n m a < lvl H ℓ := by
    have := pos_of_clamp_pos hpos
    linarith
  have hP2 : lvl H (ℓ + 1) < m a + tail n m a := by
    have := lt_of_clamp_lt (hm a) (lt_of_lt_of_le hlt (cut_le hm a ℓ))
    linarith
  have htl := tail_nonneg (n := n) hm a
  have hP3 : (ℓ : ℝ) - 1 < H := by
    have := pos_of_clamp_pos (show 0 < lvl H ℓ by linarith)
    linarith
  have hP4 : H < ℓ + 1 := by
    have := lt_of_clamp_lt zero_le_one
      (show lvl H (ℓ + 1) < 1 by linarith [add_tail_le_one hm hsum ha])
    push_cast at this
    linarith
  exact ⟨hP1, hP2, hP3, hP4⟩

theorem stair_fill (hm : ∀ a, 0 ≤ m a) (hsum : ∑ a ∈ range n, m a = 1) :
    Stair n (fill n m H) := by
  intro a b ℓ ℓ' ha hb hℓ hℓ' hne hne'
  obtain ⟨h1, -, h3, h4⟩ := fill_facts hm hsum ha hne
  obtain ⟨-, h2', h3', h4'⟩ := fill_facts hm hsum hb hne'
  refine ⟨fun hab => ?_, ?_⟩
  · by_contra hlt
    have hanti := lvl_anti (H := H) (show ℓ' + 1 ≤ ℓ by omega)
    have := add_tail_le_tail hm hab hb
    linarith
  · have : (ℓ : ℝ) < ℓ' + 2 := by linarith
    have : ℓ < ℓ' + 2 := by exact_mod_cast this
    omega

end Fill

/-! ### Vertices -/

variable {e : ℕ}

/-- The vertex `4a + ℓ` is the grid point `(a, ℓ)`: two vertices span an edge of the staircase
triangulation when they are comparable in the product order and their levels differ by at most
one. -/
def Good (u v : Fin (4 * e + 3 + 1)) : Prop :=
  (u.val / 4 ≤ v.val / 4 ∧ u.val % 4 ≤ v.val % 4 ∨ v.val / 4 ≤ u.val / 4 ∧ v.val % 4 ≤ u.val % 4) ∧
    u.val % 4 ≤ v.val % 4 + 1 ∧ v.val % 4 ≤ u.val % 4 + 1

/-- The missing edges of the staircase triangulation. -/
def stairMissing (e : ℕ) : Set (Finset (Fin (4 * e + 3 + 1))) :=
  {s | ∃ u v, ¬ Good u v ∧ s = {u, v}}

theorem avoid_iff {σ : Finset (Fin (4 * e + 3 + 1))} :
    (∀ υ ∈ stairMissing e, ¬ υ ⊆ σ) ↔ ∀ u ∈ σ, ∀ v ∈ σ, Good u v := by
  constructor
  · intro h u hu v hv
    by_contra hg
    exact h {u, v} ⟨u, v, hg, rfl⟩ (insert_subset hu (singleton_subset_iff.2 hv))
  · rintro h _ ⟨u, v, hg, rfl⟩ hsub
    exact hg (h u (hsub (mem_insert_self _ _)) v (hsub (mem_insert_of_mem (mem_singleton_self _))))

theorem empty_notMem : ∅ ∉ stairMissing e := by
  rintro ⟨u, v, -, h⟩
  exact absurd (h ▸ mem_insert_self u {v}) (notMem_empty u)

/-- The faces have at most `e + 2` vertices: `a + ℓ` is injective on a face and takes at most
`e + 2` values. -/
theorem card_le_of_stair {σ : Finset (Fin (4 * e + 3 + 1))}
    (hσ : ∀ υ ∈ stairMissing e, ¬ υ ⊆ σ) : σ.card ≤ e + 1 + 1 := by
  rw [avoid_iff] at hσ
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨w, hw, hmin⟩ := σ.exists_min_image (fun k => k.val % 4) hne
  calc σ.card ≤ (range (e + 2)).card :=
        card_le_card_of_injOn (fun v => v.val / 4 + v.val % 4 - w.val % 4)
          (fun v hv => by
            have := hσ w hw v hv
            have := hmin v hv
            have := v.2
            simp only [Good, coe_range, Set.mem_Iio] at *
            omega)
          (fun u hu v hv huv => by
            have := hσ u hu v hv
            have := hmin u hu
            have := hmin v hv
            simp only [Good] at *
            exact Fin.ext (by omega))
    _ = e + 2 := card_range _

/-! ### The realization and the map to the prism -/

/-- A function on the vertices, extended by zero to `ℕ`. -/
def ext (x : Fin (4 * e + 3 + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < 4 * e + 3 + 1 then x ⟨j, h⟩ else 0

/-- The grid `(a, ℓ) ↦ x (4a + ℓ)`. -/
def grid (x : Fin (4 * e + 3 + 1) → ℝ) (a ℓ : ℕ) : ℝ := ext x (4 * a + ℓ)

@[simp] theorem ext_val (x : Fin (4 * e + 3 + 1) → ℝ) (v : Fin (4 * e + 3 + 1)) :
    ext x v.val = x v := by
  simp [ext, v.2]

theorem sum_four (ψ : ℕ → ℝ) :
    ∀ k, ∑ j ∈ range (4 * k), ψ j = ∑ a ∈ range k, ∑ ℓ ∈ range 4, ψ (4 * a + ℓ)
  | 0 => by simp
  | k + 1 => by
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, sum_range_add, sum_four ψ k,
      sum_range_succ (fun a => ∑ ℓ ∈ range 4, ψ (4 * a + ℓ)) k]

theorem sum_vertices (ψ : ℕ → ℝ) :
    ∑ v : Fin (4 * e + 3 + 1), ψ v.val = ∑ a ∈ range (e + 1), ∑ ℓ ∈ range 4, ψ (4 * a + ℓ) := by
  rw [Fin.sum_univ_eq_sum_range ψ, show 4 * e + 3 + 1 = 4 * (e + 1) by ring, sum_four]

/-- The height `∑ ℓ x(a, ℓ)`. -/
def vHeight (x : Fin (4 * e + 3 + 1) → ℝ) : ℝ := ∑ v, ((v.val % 4 : ℕ) : ℝ) * x v

/-- The mass of column `j`. -/
def colMass (x : Fin (4 * e + 3 + 1) → ℝ) (j : ℕ) : ℝ := ∑ v, if v.val / 4 = j then x v else 0

/-- The linear map to `ℝ^{e+1}`: the height, then the masses of the columns `1, …, e`. Vertex
`(a, ℓ)` goes to `ℓ e₀ + e_a` for `a ≥ 1` and to `ℓ e₀` for `a = 0`. -/
def ballMap (x : Fin (4 * e + 3 + 1) → ℝ) : Fin (e + 1) → ℝ := fun i =>
  if i.val = 0 then vHeight x else colMass x i.val

theorem continuous_ballMap : Continuous (ballMap (e := e)) := by
  refine continuous_pi fun i => ?_
  unfold ballMap vHeight colMass
  split_ifs
  · fun_prop
  · exact continuous_finsetSum _ fun v _ => by split_ifs <;> fun_prop

theorem sum_eq_grid (x : Fin (4 * e + 3 + 1) → ℝ) :
    ∑ v, x v = ∑ a ∈ range (e + 1), mass (grid x) a := by
  rw [show (∑ v, x v) = ∑ v : Fin (4 * e + 3 + 1), ext x v.val from
    sum_congr rfl fun v _ => (ext_val x v).symm, sum_vertices]
  rfl

theorem vHeight_eq (x : Fin (4 * e + 3 + 1) → ℝ) : vHeight x = height (e + 1) (grid x) := by
  rw [vHeight, show (∑ v, ((v.val % 4 : ℕ) : ℝ) * x v) =
    ∑ v : Fin (4 * e + 3 + 1), ((v.val % 4 : ℕ) : ℝ) * ext x v.val from
    sum_congr rfl fun v _ => by rw [ext_val],
    sum_vertices (fun j => ((j % 4 : ℕ) : ℝ) * ext x j), height]
  refine sum_congr rfl fun a _ => sum_congr rfl fun ℓ hℓ => ?_
  rw [mem_range] at hℓ
  rw [show (4 * a + ℓ) % 4 = ℓ by omega, grid]

theorem colMass_eq (x : Fin (4 * e + 3 + 1) → ℝ) {j : ℕ} (hj : j < e + 1) :
    colMass x j = mass (grid x) j := by
  rw [colMass, show (∑ v : Fin (4 * e + 3 + 1), if v.val / 4 = j then x v else 0) =
    ∑ v : Fin (4 * e + 3 + 1), (if v.val / 4 = j then ext x v.val else 0) from
    sum_congr rfl fun v _ => by rw [ext_val],
    sum_vertices (fun i => if i / 4 = j then ext x i else 0)]
  have h : ∀ a ∈ range (e + 1), ∀ ℓ ∈ range 4,
      (if (4 * a + ℓ) / 4 = j then ext x (4 * a + ℓ) else 0) =
        if a = j then grid x a ℓ else 0 := fun a _ ℓ hℓ => by
    rw [mem_range] at hℓ
    rw [show (4 * a + ℓ) / 4 = a by omega, grid]
  rw [sum_congr rfl fun a ha => sum_congr rfl (h a ha), sum_comm]
  simp only [sum_ite_eq', mem_range, hj, ↓reduceIte, mass]

/-- The prism `{y | 0 ≤ y₀ ≤ 3, yᵢ ≥ 0 for i ≥ 1, ∑_{i ≥ 1} yᵢ ≤ 1}`. -/
def prism (e : ℕ) : Set (Fin (e + 1) → ℝ) :=
  {y | 0 ≤ y 0 ∧ y 0 ≤ 3 ∧ (∀ i : Fin e, 0 ≤ y i.succ) ∧ ∑ i : Fin e, y i.succ ≤ 1}

/-- The realization of the staircase triangulation. -/
abbrev stairSpace (e : ℕ) : Set (Fin (4 * e + 3 + 1) → ℝ) := (Cx.ofMissing (stairMissing e)).space

theorem stair_grid {x : Fin (4 * e + 3 + 1) → ℝ} (hx : x ∈ stairSpace e) :
    Stair (e + 1) (grid x) := by
  obtain ⟨-, -, -, hav⟩ := hx
  rw [avoid_iff] at hav
  intro a b ℓ ℓ' ha hb hℓ hℓ' hne hne'
  have hua : 4 * a + ℓ < 4 * e + 3 + 1 := by omega
  have hvb : 4 * b + ℓ' < 4 * e + 3 + 1 := by omega
  simp only [grid, ext, hua, hvb, ↓reduceDIte] at hne hne'
  have := hav _ (mem_supp.2 hne) _ (mem_supp.2 hne')
  simp only [Good] at this
  omega

theorem grid_nonneg {x : Fin (4 * e + 3 + 1) → ℝ} (hx : x ∈ stairSpace e) (a ℓ : ℕ) :
    0 ≤ grid x a ℓ := by
  unfold grid ext
  split_ifs
  exacts [hx.1 _, le_rfl]

theorem grid_total {x : Fin (4 * e + 3 + 1) → ℝ} (hx : x ∈ stairSpace e) :
    ∑ a ∈ range (e + 1), mass (grid x) a = 1 := by
  rw [← sum_eq_grid, hx.2.1]

theorem mass_zero_eq {x : Fin (4 * e + 3 + 1) → ℝ} (hx : x ∈ stairSpace e) :
    mass (grid x) 0 = 1 - ∑ i : Fin e, ballMap x i.succ := by
  have h := grid_total hx
  rw [sum_range_succ'] at h
  have : ∑ i : Fin e, ballMap x i.succ = ∑ j ∈ range e, mass (grid x) (j + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => mass (grid x) (j + 1))]
    refine sum_congr rfl fun i _ => ?_
    simp only [ballMap, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
    exact colMass_eq x (by omega)
  linarith

theorem ballMap_injOn : Set.InjOn (ballMap (e := e)) (stairSpace e) := by
  intro x hx x' hx' hxx
  have hm : ∀ a < e + 1, mass (grid x) a = mass (grid x') a := by
    intro a ha
    rcases a with _ | j
    · rw [mass_zero_eq hx, mass_zero_eq hx', hxx]
    · have h := congrFun hxx ⟨j + 1, ha⟩
      simp only [ballMap, Nat.add_one_ne_zero, ↓reduceIte] at h
      rwa [colMass_eq x ha, colMass_eq x' ha] at h
  have hh : height (e + 1) (grid x) = height (e + 1) (grid x') := by
    have h := congrFun hxx 0
    simp only [ballMap, Fin.val_zero, ↓reduceIte] at h
    rwa [vHeight_eq, vHeight_eq] at h
  funext v
  have hv := v.2
  have key := grid_eq (grid_nonneg hx) (grid_nonneg hx') (stair_grid hx) (stair_grid hx')
    (grid_total hx) (grid_total hx') hm hh (a := v.val / 4) (ℓ := v.val % 4) (by omega)
    (by omega)
  rwa [grid, grid, show 4 * (v.val / 4) + v.val % 4 = v.val by omega, ext_val, ext_val] at key

/-! ### The inverse map -/

/-- The column masses of a point of the prism. -/
def colOf (y : Fin (e + 1) → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 1 - ∑ i : Fin e, y i.succ else if h : a < e + 1 then y ⟨a, h⟩ else 0

/-- The inverse of `ballMap` on the prism. -/
def invMap (y : Fin (e + 1) → ℝ) : Fin (4 * e + 3 + 1) → ℝ := fun v =>
  fill (e + 1) (colOf y) (y 0) (v.val / 4) (v.val % 4)

theorem continuous_invMap : Continuous (invMap (e := e)) := by
  have hcol : ∀ a, Continuous fun y : Fin (e + 1) → ℝ => colOf y a := fun a => by
    unfold colOf
    split_ifs <;> fun_prop
  have hlvl : ∀ c, Continuous fun y : Fin (e + 1) → ℝ => lvl (y 0) c := fun c => by
    unfold lvl
    fun_prop
  have hcut : ∀ a c, Continuous fun y : Fin (e + 1) → ℝ => cut (e + 1) (colOf y) (y 0) a c :=
    fun a c => by
      unfold cut tail
      exact continuous_const.max ((hcol a).min ((hlvl c).sub
        (continuous_finsetSum _ fun b _ => hcol b)))
  exact continuous_pi fun v => (hcut _ _).sub (hcut _ _)

section Prism

variable {y : Fin (e + 1) → ℝ}

theorem colOf_nonneg (hy : y ∈ prism e) (a : ℕ) : 0 ≤ colOf y a := by
  unfold colOf
  split_ifs with h0 h1
  · linarith [hy.2.2.2]
  · have : (⟨a, h1⟩ : Fin (e + 1)) = (⟨a - 1, by omega⟩ : Fin e).succ := Fin.ext (by simp; omega)
    rw [this]
    exact hy.2.2.1 _
  · exact le_rfl

theorem colOf_sum (y : Fin (e + 1) → ℝ) : ∑ a ∈ range (e + 1), colOf y a = 1 := by
  rw [sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun j => colOf y (j + 1))]
  simp only [colOf, Nat.add_one_ne_zero, ↓reduceIte, show ∀ i : Fin e, i.val + 1 < e + 1 from
    fun i => by omega, ↓reduceDIte]
  rw [show (∑ i : Fin e, y ⟨i.val + 1, by omega⟩) = ∑ i : Fin e, y i.succ from rfl]
  ring

theorem grid_invMap {a ℓ : ℕ} (ha : a < e + 1) (hℓ : ℓ < 4) :
    grid (invMap y) a ℓ = fill (e + 1) (colOf y) (y 0) a ℓ := by
  have h : 4 * a + ℓ < 4 * e + 3 + 1 := by omega
  simp only [grid, ext, h, ↓reduceDIte, invMap]
  rw [show (4 * a + ℓ) / 4 = a by omega, show (4 * a + ℓ) % 4 = ℓ by omega]

theorem invMap_mem (hy : y ∈ prism e) : invMap y ∈ stairSpace e := by
  have hm := colOf_nonneg hy
  have hsum := colOf_sum y
  have hfill : ∀ v : Fin (4 * e + 3 + 1), invMap y v = grid (invMap y) (v.val / 4) (v.val % 4) :=
    fun v => by rw [grid, show 4 * (v.val / 4) + v.val % 4 = v.val by omega, ext_val]
  have htot : ∑ v, invMap y v = 1 := by
    rw [sum_eq_grid, ← hsum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [← mass_fill hm hsum hy.1 hy.2.1 ha]
    exact sum_congr rfl fun ℓ hℓ => grid_invMap ha (mem_range.1 hℓ)
  refine ⟨fun v => fill_nonneg _ _, htot, ?_, ?_⟩
  · change (supp (invMap y)).Nonempty
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∀ v, invMap y v = 0 := fun v => by
      by_contra hv
      have := mem_supp.2 hv
      rw [h] at this
      exact notMem_empty _ this
    rw [sum_eq_zero fun v _ => this v] at htot
    norm_num at htot
  · rw [avoid_iff]
    intro u hu v hv
    rw [mem_supp, hfill, grid_invMap (by omega) (by omega)] at hu hv
    have hs := stair_fill (H := y 0) hm hsum
    have h1 := hs _ _ _ _ (by omega) (by omega) (by omega) (by omega) hu hv
    have h2 := hs _ _ _ _ (by omega) (by omega) (by omega) (by omega) hv hu
    simp only [Good]
    omega

theorem ballMap_invMap (hy : y ∈ prism e) : ballMap (invMap y) = y := by
  have hm := colOf_nonneg hy
  have hsum := colOf_sum y
  have hgrid : ∀ a < e + 1, mass (grid (invMap y)) a = colOf y a := fun a ha => by
    rw [← mass_fill hm hsum hy.1 hy.2.1 ha]
    exact sum_congr rfl fun ℓ hℓ => grid_invMap ha (mem_range.1 hℓ)
  funext i
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    subst this
    simp only [ballMap, Fin.val_zero, ↓reduceIte]
    rw [vHeight_eq, show height (e + 1) (grid (invMap y)) =
      height (e + 1) (fill (e + 1) (colOf y) (y 0)) from
      sum_congr rfl fun a ha => sum_congr rfl fun ℓ hℓ => by
        rw [grid_invMap (mem_range.1 ha) (mem_range.1 hℓ)]]
    exact height_fill hm hsum hy.1 hy.2.1
  · simp only [ballMap, hi, ↓reduceIte]
    rw [colMass_eq _ i.2, hgrid _ i.2]
    simp [colOf, hi, show (i : ℕ) < e + 1 from i.2]

end Prism

theorem ballMap_mem {x : Fin (4 * e + 3 + 1) → ℝ} (hx : x ∈ stairSpace e) :
    ballMap x ∈ prism e := by
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · simp only [ballMap, Fin.val_zero, ↓reduceIte, vHeight]
    exact sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 v)
  · simp only [ballMap, Fin.val_zero, ↓reduceIte, vHeight]
    calc ∑ v, ((v.val % 4 : ℕ) : ℝ) * x v ≤ ∑ v, 3 * x v :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show v.val % 4 ≤ 3 by omega)) (hx.1 v)
      _ = 3 := by rw [← mul_sum, hx.2.1, mul_one]
  · simp only [ballMap, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, colMass]
    exact sum_nonneg fun v _ => by split_ifs; exacts [hx.1 v, le_rfl]
  · have h := mass_zero_eq hx
    have : 0 ≤ mass (grid x) 0 := sum_nonneg fun ℓ _ => grid_nonneg hx 0 ℓ
    linarith

/-- The realization of the staircase triangulation is homeomorphic to the prism. -/
def homeomorphPrism (e : ℕ) : stairSpace e ≃ₜ prism e where
  toFun x := ⟨ballMap x, ballMap_mem x.2⟩
  invFun y := ⟨invMap y, invMap_mem y.2⟩
  left_inv x := Subtype.ext (ballMap_injOn (invMap_mem (ballMap_mem x.2)) x.2
    (ballMap_invMap (ballMap_mem x.2)))
  right_inv y := Subtype.ext (ballMap_invMap y.2)
  continuous_toFun := (continuous_ballMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_invMap.comp continuous_subtype_val).subtype_mk _

theorem convex_prism : Convex ℝ (prism e) := by
  intro y hy z hz s t hs ht hst
  simp only [prism, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  refine ⟨by nlinarith [hy.1, hz.1], by nlinarith [hy.2.1, hz.2.1],
    fun i => by nlinarith [hy.2.2.1 i, hz.2.2.1 i], ?_⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith [hy.2.2.2, hz.2.2.2]

theorem isCompact_prism : IsCompact (prism e) := by
  have c0 : Continuous fun _ : Fin (e + 1) → ℝ => (0 : ℝ) := continuous_const
  have c1 : Continuous fun _ : Fin (e + 1) → ℝ => (1 : ℝ) := continuous_const
  have c3 : Continuous fun _ : Fin (e + 1) → ℝ => (3 : ℝ) := continuous_const
  have h0 : Continuous fun y : Fin (e + 1) → ℝ => y 0 := continuous_apply 0
  have hi : ∀ i : Fin e, Continuous fun y : Fin (e + 1) → ℝ => y i.succ := fun i =>
    continuous_apply _
  have hs : Continuous fun y : Fin (e + 1) → ℝ => ∑ i : Fin e, y i.succ :=
    continuous_finsetSum _ fun i _ => hi i
  have hcl : IsClosed (prism e) := by
    convert (isClosed_le c0 h0).inter ((isClosed_le h0 c3).inter
      ((isClosed_iInter fun i => isClosed_le c0 (hi i)).inter (isClosed_le hs c1))) using 1
    ext y
    simp only [prism, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hbox := isCompact_univ_pi fun _ : Fin (e + 1) => isCompact_Icc (a := (0 : ℝ)) (b := 3)
  refine hbox.of_isClosed_subset hcl fun y hy => ?_
  intro i _
  refine Fin.cases ⟨hy.1, hy.2.1⟩ (fun j => ⟨hy.2.2.1 j, ?_⟩) i
  have := single_le_sum (fun k _ => hy.2.2.1 k) (mem_univ j)
  linarith [hy.2.2.2]

theorem interior_prism_nonempty : (interior (prism e)).Nonempty := by
  let O : Set (Fin (e + 1) → ℝ) :=
    {y | 0 < y 0 ∧ y 0 < 3 ∧ (∀ i : Fin e, 0 < y i.succ) ∧ ∑ i : Fin e, y i.succ < 1}
  have c0 : Continuous fun _ : Fin (e + 1) → ℝ => (0 : ℝ) := continuous_const
  have c1 : Continuous fun _ : Fin (e + 1) → ℝ => (1 : ℝ) := continuous_const
  have c3 : Continuous fun _ : Fin (e + 1) → ℝ => (3 : ℝ) := continuous_const
  have h0 : Continuous fun y : Fin (e + 1) → ℝ => y 0 := continuous_apply 0
  have hi : ∀ i : Fin e, Continuous fun y : Fin (e + 1) → ℝ => y i.succ := fun i =>
    continuous_apply _
  have hs : Continuous fun y : Fin (e + 1) → ℝ => ∑ i : Fin e, y i.succ :=
    continuous_finsetSum _ fun i _ => hi i
  have hO : IsOpen O := by
    convert (isOpen_lt c0 h0).inter ((isOpen_lt h0 c3).inter
      ((isOpen_iInter_of_finite fun i => isOpen_lt c0 (hi i)).inter (isOpen_lt hs c1))) using 1
    ext y
    simp only [O, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hsub : O ⊆ prism e := fun y hy =>
    ⟨hy.1.le, hy.2.1.le, fun i => (hy.2.2.1 i).le, hy.2.2.2.le⟩
  have hpos : (0 : ℝ) < e + 2 := by positivity
  have hpt : (fun i : Fin (e + 1) => if i = 0 then (1 : ℝ) else 1 / (e + 2)) ∈ O := by
    refine ⟨by simp, by norm_num, fun i => by simp [Fin.succ_ne_zero]; positivity, ?_⟩
    simp only [Fin.succ_ne_zero, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_one_div, div_lt_one hpos]
    linarith
  exact ⟨_, hO.subset_interior_iff.2 hsub hpt⟩

/-- The realization of the staircase triangulation of `Δ^e × [0, 3]` is homeomorphic to the closed
unit ball of the Euclidean space `ℝ^{e+1}`. -/
theorem nonempty_homeomorph_closedBall (e : ℕ) :
    Nonempty (stairSpace e ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (e + 1))) 1) := by
  let L := (EuclideanSpace.equiv (Fin (e + 1)) ℝ).toHomeomorph
  let Q : Set (EuclideanSpace ℝ (Fin (e + 1))) := L ⁻¹' prism e
  have hQc : Convex ℝ Q :=
    convex_prism.linear_preimage (EuclideanSpace.equiv (Fin (e + 1)) ℝ).toLinearMap
  have hQk : IsCompact Q := L.isCompact_preimage.2 isCompact_prism
  have hQi : (interior Q).Nonempty := by
    rw [← L.preimage_interior]
    obtain ⟨y, hy⟩ := interior_prism_nonempty (e := e)
    exact ⟨L.symm y, by simpa using hy⟩
  obtain ⟨h, -⟩ := exists_homeomorph_closedBall_of_convex hQc hQk hQi
  exact ⟨(homeomorphPrism e).trans ((L.subtype fun _ => Iff.rfl).symm.trans h)⟩

end StairBall

open StairBall in
/-- **`tcd² − cd²` on a triangulated ball** (the paragraph after Theorem 4.6 of arXiv:1710.09434):
for `d = e + 1 ≥ 1` the staircase triangulation of `Δ^{d-1} × [0, 3]` on `4d` vertices, with
missing faces `F`, is a triangulated `d`-ball with faces of at most `d + 1` vertices and two
disjoint faces of `d + 1` vertices. It has a topological-defect witness `4d − (d + 1)` and
colorability defect `4d − 2(d + 1)`, so `tcd²(F) − cd²(F) ≥ d + 1`. -/
theorem exists_ball_tcd_two_sub_cd_two (e : ℕ) :
    ∃ F : Set (Finset (Fin (4 * e + 3 + 1))), ∅ ∉ F ∧
      Nonempty ((Cx.ofMissing F).space ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (e + 1))) 1) ∧
      (∀ σ ∈ (Cx.ofMissing F).faces, σ.card ≤ e + 1 + 1) ∧
      (∃ σ ∈ (Cx.ofMissing F).faces, ∃ τ ∈ (Cx.ofMissing F).faces,
        Disjoint σ τ ∧ σ.card = e + 1 + 1 ∧ τ.card = e + 1 + 1) ∧
      TcdWitness 2 F (4 * e + 3 + 1 - (e + 1 + 1)) ∧
      colorabilityDefect 2 F = 4 * e + 3 + 1 - 2 * (e + 1 + 1) := by
  classical
  -- the two disjoint faces
  let fσ : Fin (e + 2) → Fin (4 * e + 3 + 1) := fun i =>
    ⟨if i.val ≤ e then 4 * i.val else 4 * e + 1, by have := i.2; split_ifs <;> omega⟩
  let fτ : Fin (e + 2) → Fin (4 * e + 3 + 1) := fun i =>
    ⟨if i.val = 0 then 2 else 4 * (i.val - 1) + 3, by have := i.2; split_ifs <;> omega⟩
  have hfσ : Function.Injective fσ := fun i j h => by
    have h' := congrArg Fin.val h
    have := i.2; have := j.2
    simp only [fσ] at h'
    exact Fin.ext (by split_ifs at h' <;> omega)
  have hfτ : Function.Injective fτ := fun i j h => by
    have h' := congrArg Fin.val h
    have := i.2; have := j.2
    simp only [fτ] at h'
    exact Fin.ext (by split_ifs at h' <;> omega)
  let σ := univ.image fσ
  let τ := univ.image fτ
  have hσ : ∀ υ ∈ stairMissing e, ¬ υ ⊆ σ := by
    rw [avoid_iff]
    intro u hu v hv
    simp only [σ, mem_image, mem_univ, true_and] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    have := i.2; have := j.2
    simp only [Good, fσ]
    split_ifs <;> omega
  have hτ : ∀ υ ∈ stairMissing e, ¬ υ ⊆ τ := by
    rw [avoid_iff]
    intro u hu v hv
    simp only [τ, mem_image, mem_univ, true_and] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    have := i.2; have := j.2
    simp only [Good, fτ]
    split_ifs <;> omega
  have hστ : Disjoint σ τ := by
    rw [disjoint_left]
    intro u hu hu'
    simp only [σ, τ, mem_image, mem_univ, true_and] at hu hu'
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, hj⟩ := hu'
    have h' := congrArg Fin.val hj
    have := i.2; have := j.2
    simp only [fσ, fτ] at h'
    split_ifs at h' <;> omega
  have hcσ : σ.card = e + 1 + 1 := by
    rw [card_image_of_injective _ hfσ, card_univ, Fintype.card_fin]
  have hcτ : τ.card = e + 1 + 1 := by
    rw [card_image_of_injective _ hfτ, card_univ, Fintype.card_fin]
  have hne : ∀ ρ : Finset (Fin (4 * e + 3 + 1)), ρ.card = e + 1 + 1 → ρ.Nonempty := fun ρ h =>
    card_pos.1 (by omega)
  -- the map separates disjoint faces
  have hface : ∀ ρ ∈ (Cx.ofMissing (stairMissing e)).faces, ∀ x ∈ face ρ, x ∈ stairSpace e := by
    intro ρ hρ x ⟨hx, hxρ⟩
    refine ⟨hx.1, hx.2, ?_, fun υ hυ hsub => (Cx.mem_ofMissing.1 hρ).2 υ hυ (hsub.trans hxρ)⟩
    change (supp x).Nonempty
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∀ v, x v = 0 := fun v => by
      by_contra hv
      have := mem_supp.2 hv
      rw [h] at this
      exact notMem_empty _ this
    have h1 := hx.2
    rw [sum_eq_zero fun v _ => this v] at h1
    norm_num at h1
  have hae : ∀ σ' τ', σ' ∈ (Cx.ofMissing (stairMissing e)).faces →
      τ' ∈ (Cx.ofMissing (stairMissing e)).faces → Disjoint σ' τ' →
      Disjoint (ballMap '' face σ') (ballMap '' face τ') := by
    intro σ' τ' h1 h2 h12
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
    have heq := ballMap_injOn (hface _ h2 x' hx') (hface _ h1 x hx) hxx
    subst heq
    have hne' : (supp x').Nonempty := (hface _ h1 x' hx).2.2.1
    obtain ⟨v, hv⟩ := hne'
    exact disjoint_left.1 h12 (hx.2 hv) (hx'.2 hv)
  obtain ⟨hw, hcd⟩ := tcd_two_sub_cd_two empty_notMem (fun ρ hρ => card_le_of_stair hρ) σ τ hσ hτ
    hστ ⟨hcσ, hcτ⟩ ballMap continuous_ballMap.continuousOn hae
  exact ⟨stairMissing e, empty_notMem, nonempty_homeomorph_closedBall e,
    fun ρ hρ => card_le_of_stair (Cx.mem_ofMissing.1 hρ).2,
    ⟨σ, (Cx.mem_ofMissing.2 ⟨hne σ hcσ, hσ⟩), τ, (Cx.mem_ofMissing.2 ⟨hne τ hcτ, hτ⟩), hστ, hcσ,
      hcτ⟩, hw, hcd⟩

end StableKneser
