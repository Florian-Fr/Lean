module

public import ValuedNecklaces.Defs

/-!
# The lower bound for the number of cuts

Theorem 1.4 = 3.3 and Remark 3.4 of arXiv:2612.09956. The necklace `N_{t,k,m}` consists of a block
of `t` beads of the color `c` for each of the first `k - 1` colors, followed by a block of `t * m`
beads of the last color, the last `m` of which have the value `1`; all other beads have the value
`0`. If `m > (t - 1) * c`, then every fair splitting among `t` thieves that is envy-free up to `c`
beads has at least `(t - 1) * (k + 1)` cuts.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

/-! ### Envy-freeness up to `c` beads -/

section EFc

variable {X ι : Type*} {v : X → ℝ}

/-- The sum of the `c` largest values of elements of a finite set (Remark 3.4 of
arXiv:2612.09956), for nonnegative values: the largest value of a subset with at most `c`
elements. -/
def topValue (v : X → ℝ) (c : ℕ) (B : Finset X) : ℝ :=
  (B.powerset.filter fun S => #S ≤ c).sup' ⟨∅, by simp⟩ fun S => ∑ x ∈ S, v x

/-- **Envy-freeness up to `c` elements** (Remark 3.4 of arXiv:2612.09956). -/
def IsEFc (v : X → ℝ) (c : ℕ) (B : ι → Finset X) : Prop :=
  ∀ i j, ∑ x ∈ B j, v x - topValue v c (B j) ≤ ∑ x ∈ B i, v x

theorem topValue_le {c : ℕ} {B : Finset X} (h : ∀ x ∈ B, v x ≤ 1) : topValue v c B ≤ c := by
  refine sup'_le _ _ fun S hS => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hS
  calc ∑ x ∈ S, v x ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum fun x hx => h x (mem_powerset.1 h1 hx)
    _ = #S := by simp
    _ ≤ c := by exact_mod_cast h2

theorem topValue_one (hv : 0 ≤ v) (B : Finset X) : topValue v 1 B = maxValue v B := by
  refine le_antisymm (sup'_le _ _ fun S hS => ?_) (maxValue_le ?_ fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using maxValue_nonneg hv B
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm h2 (card_pos.2 hne))
      rw [sum_singleton]
      exact le_maxValue (mem_powerset.1 h1 (mem_singleton_self x))
  · exact le_sup'_of_le (fun S => ∑ x ∈ S, v x) (b := ∅) (by simp) (by simp)
  · exact le_sup'_of_le (fun S => ∑ x ∈ S, v x) (b := {x}) (by simp [hx]) (by simp)

theorem isEFc_one (hv : 0 ≤ v) (B : ι → Finset X) : IsEFc v 1 B ↔ IsEF1 v B := by
  simp only [IsEFc, IsEF1, lowValue, topValue_one hv]

end EFc

/-! ### The necklaces -/

variable {t k m : ℕ}

/-- The colors of the necklace `N_{t,k,m}` (Remark 3.4 of arXiv:2612.09956) with
`t (k - 1) + t m` beads: blocks of `t` beads of each of the first `k - 1` colors, and `t m` beads of
the last color. -/
def lowerColor (t k m : ℕ) (hk : 1 ≤ k) (i : Fin (t * (k - 1) + t * m)) : Fin k :=
  ⟨min (i / t) (k - 1), by omega⟩

/-- The values of the beads of the necklace `N_{t,k,m}`: the last `m` beads have the value `1`, and
the other ones have the value `0`. -/
def lowerValue (t k m : ℕ) (i : Fin (t * (k - 1) + t * m)) : ℝ :=
  if t * (k - 1) + t * m ≤ i + m then 1 else 0

/-- The `k + 1` segments of the necklace: the blocks of the first `k - 1` colors, the beads of the
last color and value `0`, and the beads of value `1`. -/
def lowerSegment (t k m : ℕ) (i : Fin (t * (k - 1) + t * m)) : Fin (k + 1) :=
  if t * (k - 1) + t * m ≤ i + m then ⟨k, by omega⟩ else ⟨min (i / t) (k - 1), by omega⟩

theorem lowerValue_nonneg : 0 ≤ lowerValue t k m := fun i => by
  rw [lowerValue]; split_ifs <;> simp

theorem lowerValue_eq_zero_or_one (i : Fin (t * (k - 1) + t * m)) :
    lowerValue t k m i = 0 ∨ lowerValue t k m i = 1 := by
  rw [lowerValue]; split_ifs <;> simp

/-- The number of beads of each color. -/
theorem card_lowerColor (ht : 0 < t) (hk : 1 ≤ k) (c : Fin k) :
    #{i | lowerColor t k m hk i = c} = if (c : ℕ) < k - 1 then t else t * m := by
  have h1 : #{i | lowerColor t k m hk i = c} =
      #{i ∈ range (t * (k - 1) + t * m) | min (i / t) (k - 1) = c} := by
    rw [← card_filter_fin]
    simp only [lowerColor, Fin.ext_iff]
  rw [h1]
  split_ifs with hc
  · have h2 : ({i ∈ range (t * (k - 1) + t * m) | min (i / t) (k - 1) = c} : Finset ℕ) =
        Ico (c * t) ((c + 1) * t) := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      have h3 : i / t = c ↔ (c : ℕ) * t ≤ i ∧ i < (c + 1) * t := Nat.div_eq_iff ht |>.trans (by
        rw [add_mul, one_mul]; omega)
      rw [← h3]
      constructor
      · rintro ⟨-, h⟩; omega
      · intro h
        refine ⟨?_, by omega⟩
        have h4 := (h3.1 h).2
        have h5 : ((c : ℕ) + 1) * t ≤ t * (k - 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left t (by omega)
        omega
    rw [h2, Nat.card_Ico, add_mul, one_mul]
    omega
  · have hck : (c : ℕ) = k - 1 := by omega
    have h2 : ({i ∈ range (t * (k - 1) + t * m) | min (i / t) (k - 1) = c} : Finset ℕ) =
        Ico (t * (k - 1)) (t * (k - 1) + t * m) := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico, hck]
      have h3 : k - 1 ≤ i / t ↔ t * (k - 1) ≤ i := by
        rw [Nat.le_div_iff_mul_le ht, mul_comm]
      rw [← h3]
      omega
    rw [h2, Nat.card_Ico]
    omega

/-- The sum of the values of all beads. -/
theorem sum_lowerValue (ht : 0 < t) : ∑ i, lowerValue t k m i = m := by
  have hm : m ≤ t * m := Nat.le_mul_of_pos_left m ht
  have h1 : #{i : Fin (t * (k - 1) + t * m) | t * (k - 1) + t * m ≤ i + m} = m := by
    rw [card_filter_fin fun i => t * (k - 1) + t * m ≤ i + m]
    have : ({i ∈ range (t * (k - 1) + t * m) | t * (k - 1) + t * m ≤ i + m} : Finset ℕ) =
        Ico (t * (k - 1) + t * m - m) (t * (k - 1) + t * m) := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [this, Nat.card_Ico]
    omega
  simp only [lowerValue]
  rw [← sum_filter, sum_const, h1]
  simp

/-- The segments are consecutive. -/
theorem monotone_lowerSegment : Monotone (lowerSegment t k m) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ j := hij
  have h := Nat.div_le_div_right (c := t) hij'
  rw [lowerSegment, lowerSegment]
  split_ifs <;> simp only [Fin.mk_le_mk, le_refl] <;> omega

/-- **Remark 3.4** of arXiv:2612.09956: if `m > (t - 1) c`, then every fair splitting of the
necklace `N_{t,k,m}` among `t` thieves that is envy-free up to `c` beads has at least `(t - 1) (k
+ 1)` cuts. -/
theorem remark_3_4 (ht : 2 ≤ t) (hk : 1 ≤ k) {c : ℕ} (hm : (t - 1) * c < m)
    (p : Fin (t * (k - 1) + t * m) → Fin t) (hfair : IsFair (lowerColor t k m hk) p)
    (hEF : IsEFc (lowerValue t k m) c (bundle p)) : (t - 1) * (k + 1) ≤ numCuts p := by
  have ht0 : 0 < t := by omega
  have hle1 : ∀ i, lowerValue t k m i ≤ 1 := fun i => by
    rcases lowerValue_eq_zero_or_one i with h | h <;> rw [h]
    exact zero_le_one
  have hnn := lowerValue_nonneg (t := t) (k := k) (m := m)
  -- the values of the bundles
  have hsum : ∑ j, ∑ i ∈ bundle p j, lowerValue t k m i = m := by
    rw [← sum_lowerValue (k := k) ht0]
    exact sum_fiberwise _ _ _
  have henvy : ∀ i j, ∑ x ∈ bundle p j, lowerValue t k m x ≤
      ∑ x ∈ bundle p i, lowerValue t k m x + c := fun i j => by
    linarith [hEF i j, topValue_le (c := c) (B := bundle p j) fun x _ => hle1 x]
  -- every bundle contains a bead of value one
  have hone : ∀ j, ∃ i ∈ bundle p j, lowerValue t k m i = 1 := by
    intro j
    by_contra! hno
    have h0 : ∑ x ∈ bundle p j, lowerValue t k m x = 0 := sum_eq_zero fun x hx =>
      (lowerValue_eq_zero_or_one x).resolve_right (hno x hx)
    have h1 : ∑ i, ∑ x ∈ bundle p i, lowerValue t k m x ≤ (t - 1 : ℕ) * c := by
      rw [← add_sum_erase _ _ (mem_univ j), h0, zero_add]
      refine (sum_le_card_nsmul _ _ (c : ℝ) fun i _ => ?_).trans ?_
      · simpa [h0] using henvy j i
      · rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at h1
    have : m ≤ (t - 1) * c := by exact_mod_cast h1
    omega
  have hcolor : ∀ (j : Fin t) (c : Fin k), t * #{x ∈ bundle p j | lowerColor t k m hk x = c} =
      if (c : ℕ) < k - 1 then t else t * m := fun j c => by
    rw [← card_lowerColor ht0 hk c, ← hfair.card_mul c j, Fintype.card_fin]
  have hm0 : 0 < m := by omega
  -- every bundle contains a bead of the last color and value zero
  have hzero : ∀ j, ∃ i ∈ bundle p j, lowerValue t k m i = 0 ∧
      (lowerColor t k m hk i : ℕ) = k - 1 := by
    intro j
    by_contra! hno
    have h1 := hcolor j ⟨k - 1, by omega⟩
    simp only [lt_irrefl, ite_false] at h1
    have h2 := Nat.eq_of_mul_eq_mul_left ht0 h1
    have h3 : (m : ℝ) ≤ ∑ x ∈ bundle p j, lowerValue t k m x := by
      calc (m : ℝ) = ∑ x ∈ bundle p j with lowerColor t k m hk x = ⟨k - 1, by omega⟩, 1 := by
            rw [sum_const, h2]; simp
        _ = ∑ x ∈ bundle p j with lowerColor t k m hk x = ⟨k - 1, by omega⟩,
              lowerValue t k m x := sum_congr rfl fun x hx => by
            obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
            exact ((lowerValue_eq_zero_or_one x).resolve_left fun h =>
              hno x hx1 h (congrArg Fin.val hx2)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hnn x
    obtain ⟨i, hij⟩ : ∃ i : Fin t, i ≠ j := by
      have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.2 ht
      exact exists_ne j
    obtain ⟨x, hx, hx1⟩ := hone i
    have h4 : (1 : ℝ) ≤ ∑ x ∈ bundle p i, lowerValue t k m x :=
      hx1 ▸ single_le_sum (f := lowerValue t k m) (fun y _ => hnn y) hx
    have h5 : ∑ x ∈ bundle p i, lowerValue t k m x + ∑ x ∈ bundle p j, lowerValue t k m x ≤ m := by
      rw [← hsum, ← sum_pair (f := fun j => ∑ x ∈ bundle p j, lowerValue t k m x) hij]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun x _ => hnn x
    linarith
  rw [mul_comm]
  refine le_numCuts_of_ordConnected (lowerSegment t k m) (fun i => ?_) p fun j i => ?_
  · refine ⟨fun x hx y hy z hz => ?_⟩
    have hx' : lowerSegment t k m x = i := hx
    have hy' : lowerSegment t k m y = i := hy
    exact le_antisymm (hy' ▸ monotone_lowerSegment hz.2) (hx' ▸ monotone_lowerSegment hz.1)
  · have hi := i.2
    rcases lt_trichotomy (i : ℕ) (k - 1) with h | h | h
    · have h1 := hcolor j ⟨i, by omega⟩
      simp only [h, ite_true] at h1
      obtain ⟨x, hx⟩ : ({x ∈ bundle p j | lowerColor t k m hk x = ⟨i, by omega⟩}).Nonempty := by
        rw [← card_pos]
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0] at h1
        omega
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      have hx3 : min ((x : ℕ) / t) (k - 1) = i := congrArg Fin.val hx2
      refine ⟨x, mem_bundle.1 hx1, Fin.ext ?_⟩
      have hx4 : (x : ℕ) < t * (k - 1) := by
        by_contra! h'
        have := (Nat.le_div_iff_mul_le ht0).2 ((mul_comm _ _).trans_le h')
        omega
      have hx5 : m ≤ t * m := Nat.le_mul_of_pos_left m ht0
      rw [lowerSegment, ite_eq_right (by omega)]
      exact hx3
    · obtain ⟨x, hx, hx0, hx1⟩ := hzero j
      refine ⟨x, mem_bundle.1 hx, Fin.ext ?_⟩
      have hx2 : ¬ t * (k - 1) + t * m ≤ x + m := fun h' => by
        rw [lowerValue, ite_eq_left h'] at hx0
        exact one_ne_zero hx0
      rw [lowerSegment, ite_eq_right hx2, h]
      exact hx1
    · obtain ⟨x, hx, hx1⟩ := hone j
      refine ⟨x, mem_bundle.1 hx, Fin.ext ?_⟩
      have hx2 : t * (k - 1) + t * m ≤ x + m := by
        by_contra h'
        rw [lowerValue, ite_eq_right h'] at hx1
        exact zero_ne_one hx1
      rw [lowerSegment, ite_eq_left hx2]
      change k = i
      omega

/-- **Theorem 3.3** of arXiv:2612.09956: let `t ≥ 2` and `k ≥ 1`. Every splitting of the necklace
`N_{t,k}` among `t` thieves that is fair and envy-free up to one bead has at least
`(t - 1) (k + 1)` cuts. The necklace consists of a block of `t` beads of each of the first `k - 1`
colors and a block of `t ^ 2` beads of the last color, and the last `t` beads have the value `1`. -/
theorem theorem_3_3 (ht : 2 ≤ t) (hk : 1 ≤ k) (p : Fin (t * (k - 1) + t * t) → Fin t)
    (hfair : IsFair (lowerColor t k t hk) p) (hEF : IsEF1 (lowerValue t k t) (bundle p)) :
    (t - 1) * (k + 1) ≤ numCuts p :=
  remark_3_4 ht hk (c := 1) (by omega) p hfair ((isEFc_one lowerValue_nonneg _).2 hEF)

/-- **Theorem 1.4** of arXiv:2612.09956: for all `t ≥ 2` and `k ≥ 1` there are a necklace with `k`
colors, each of which occurs and has a number of beads divisible by `t`, and values `0` and `1` of
its beads such that every splitting among `t` thieves that is fair and envy-free up to one bead
has at least `(t - 1) (k + 1)` cuts. -/
theorem theorem_1_4 (ht : 2 ≤ t) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (b : Fin n → Fin k) (v : Fin n → ℝ),
      (∀ c, 0 < #{i | b i = c} ∧ t ∣ #{i | b i = c}) ∧ (∀ i, v i = 0 ∨ v i = 1) ∧
      ∀ p : Fin n → Fin t, IsFair b p → IsEF1 v (bundle p) → (t - 1) * (k + 1) ≤ numCuts p := by
  refine ⟨_, lowerColor t k t hk, lowerValue t k t, fun c => ?_, lowerValue_eq_zero_or_one,
    theorem_3_3 ht hk⟩
  rw [card_lowerColor (by omega) hk c]
  split_ifs
  · exact ⟨by omega, dvd_rfl⟩
  · exact ⟨Nat.mul_pos (by omega) (by omega), dvd_mul_right t t⟩

end ValuedNecklaces
