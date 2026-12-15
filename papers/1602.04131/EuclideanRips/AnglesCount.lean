module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.IntervalCases

/-!
# Angular lifts of closed polygons around the origin

The combinatorial part of `EuclideanRips.cycle_le_four`, stated for a real sequence `x` (the
angles of the vertices, lifted to `ℝ`) with steps of size less than `π`, period `m` up to the
winding term `2πw`.

* `even_card_filter_floor_ne_iff`: for an integer sequence `N` with steps in `{-1, 0, 1}`, the
  number of nonzero steps among the first `m` has the parity of `N m - N 0`.
* `false_of_angleLift`: if `w` is even, `m ≥ 5`, and no lift `x j + 2πk` of a vertex angle lies
  between the angles `x i` and `x (i + 1)` of an edge not incident to `j` nor to a neighbor of
  `j`, the configuration does not exist.
-/

@[expose] public section

noncomputable section

open Set Real

namespace EuclideanRips

/-- Natural numbers below `4m` with the same residue mod `m` differ by a multiple `0, m, 2m, 3m`
of `m`. -/
theorem eq_or_eq_add_of_mod_eq {m a b : ℕ} (hm : 0 < m) (h : a % m = b % m) (ha : a < 4 * m)
    (hb : b < 4 * m) : a = b ∨ a = b + m ∨ b = a + m ∨ a = b + 2 * m ∨ b = a + 2 * m ∨
      a = b + 3 * m ∨ b = a + 3 * m := by
  have h₁ := Nat.mod_add_div a m
  have h₂ := Nat.mod_add_div b m
  have hqa : a / m < 4 := Nat.div_lt_of_lt_mul (by linarith)
  have hqb : b / m < 4 := Nat.div_lt_of_lt_mul (by linarith)
  obtain ⟨qa, hqa'⟩ : ∃ q, a / m = q := ⟨_, rfl⟩
  obtain ⟨qb, hqb'⟩ : ∃ q, b / m = q := ⟨_, rfl⟩
  rw [hqa'] at h₁ hqa
  rw [hqb'] at h₂ hqb
  interval_cases qa <;> interval_cases qb <;> omega

/-- A discrete intermediate value property: a value between `f a` and `f b`, `a < b`, lies between
two consecutive values `f c` and `f (c + 1)` with `a ≤ c < b`. -/
theorem exists_mem_uIcc_succ {f : ℕ → ℝ} {t : ℝ} {a b : ℕ} (hab : a < b)
    (ht : t ∈ uIcc (f a) (f b)) : ∃ c, a ≤ c ∧ c < b ∧ t ∈ uIcc (f c) (f (c + 1)) := by
  induction b, (hab : a + 1 ≤ b) using Nat.le_induction with
  | base => exact ⟨a, le_rfl, Nat.lt_succ_self a, ht⟩
  | succ n hn ih =>
    rcases uIcc_subset_uIcc_union_uIcc (b := f n) ht with h | h
    · obtain ⟨c, hc₁, hc₂, hc⟩ := ih h
      exact ⟨c, hc₁, by omega, hc⟩
    · exact ⟨n, by omega, by omega, h⟩

/-- Between two non-integers `p` and `q` there is an integer if and only if their floors
differ. -/
theorem exists_int_mem_uIcc_iff {p q : ℝ} (hp : ∀ k : ℤ, p ≠ k) (hq : ∀ k : ℤ, q ≠ k) :
    (∃ k : ℤ, (k : ℝ) ∈ uIcc p q) ↔ ⌊p⌋ ≠ ⌊q⌋ := by
  wlog hpq : p ≤ q generalizing p q
  · rw [uIcc_comm, ne_comm]; exact this hq hp (le_of_not_ge hpq)
  rw [uIcc_of_le hpq]
  constructor
  · rintro ⟨k, hk₁, hk₂⟩
    have h₁ : ⌊p⌋ < k := Int.floor_lt.mpr (lt_of_le_of_ne hk₁ (hp k))
    have h₂ : k ≤ ⌊q⌋ := Int.le_floor.mpr hk₂
    omega
  · intro h
    have h' : ⌊p⌋ < ⌊q⌋ := lt_of_le_of_ne (Int.floor_mono hpq) h
    exact ⟨⌊q⌋, (Int.floor_lt.mp h').le, Int.floor_le q⟩

/-- Floors of two reals at distance less than `1` differ by at most `1`. -/
theorem floor_sub_floor_eq {a b : ℝ} (h : |b - a| < 1) :
    ⌊b⌋ = ⌊a⌋ + 1 ∨ ⌊b⌋ = ⌊a⌋ ∨ ⌊b⌋ + 1 = ⌊a⌋ := by
  rw [abs_lt] at h
  have h₁ : (⌊b⌋ : ℝ) < ⌊a⌋ + 2 := by
    linarith [Int.floor_le b, Int.lt_floor_add_one a]
  have h₂ : (⌊a⌋ : ℝ) < ⌊b⌋ + 2 := by
    linarith [Int.floor_le a, Int.lt_floor_add_one b]
  have h₁' : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₁
  have h₂' : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₂
  omega

/-- For an integer sequence with steps in `{-1, 0, 1}`, the number of nonzero steps among the
first `m` has the parity of the total change. -/
theorem even_card_filter_floor_ne_iff (N : ℕ → ℤ)
    (hN : ∀ i, N (i + 1) = N i + 1 ∨ N (i + 1) = N i ∨ N (i + 1) + 1 = N i) (m : ℕ) :
    Even ((Finset.range m).filter fun i => N (i + 1) ≠ N i).card ↔ Even (N m - N 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hne
    · rw [Finset.card_insert_of_notMem (by simp), Nat.even_add_one, ih]
      rcases hN m with h | h | h
      · rw [h, show N m + 1 - N 0 = N m - N 0 + 1 by ring, Int.even_add_one]
      · exact absurd h hne
      · rw [show N (m + 1) - N 0 = N m - N 0 - 1 by omega, Int.even_sub_one]
    · push Not at hne
      rw [ih, hne]

/-- The pigeonhole step of `cycle_le_four` for lifted angles: if the winding number `w` is even
and `m ≥ 5`, some vertex angle lies, up to `2πℤ`, between the angles of an edge far from it. -/
theorem false_of_angleLift {m : ℕ} (hm : 5 ≤ m) (x : ℕ → ℝ) (w : ℤ) (hw : Even w)
    (hstep : ∀ i, |x (i + 1) - x i| < π) (hper : ∀ i, x (i + m) = x i + 2 * π * w)
    (hfar : ∀ i j, j % m ≠ (i + m - 1) % m → j % m ≠ i % m → j % m ≠ (i + 1) % m →
      j % m ≠ (i + 2) % m → ∀ k : ℤ, x j + 2 * π * k ∉ uIcc (x i) (x (i + 1))) : False := by
  have hm0 : 0 < m := by omega
  have hst : ∀ i, x i - π < x (i + 1) ∧ x (i + 1) < x i + π := fun i => by
    have := abs_lt.mp (hstep i); constructor <;> linarith
  have hπ := pi_pos
  -- the residue conditions of `hfar` for indices below `4m`
  have hne : ∀ a b : ℕ, a < 4 * m → b < 4 * m → a ≠ b → a ≠ b + m → b ≠ a + m →
      a ≠ b + 2 * m → b ≠ a + 2 * m → a ≠ b + 3 * m → b ≠ a + 3 * m → a % m ≠ b % m := by
    intro a b ha hb h₀ h₁ h₂ h₃ h₄ h₅ h₆ h
    rcases eq_or_eq_add_of_mod_eq hm0 h ha hb with h | h | h | h | h | h | h <;> contradiction
  have far : ∀ i j : ℕ, j + 1 < 4 * m → i + m + 2 < 4 * m →
      (∀ q, q ≤ 3 → j ≠ i + m - 1 + q * m ∧ i + m - 1 ≠ j + q * m ∧ j ≠ i + q * m ∧
        i ≠ j + q * m ∧ j ≠ i + 1 + q * m ∧ i + 1 ≠ j + q * m ∧ j ≠ i + 2 + q * m ∧
        i + 2 ≠ j + q * m) →
      ∀ k : ℤ, x j + 2 * π * k ∉ uIcc (x i) (x (i + 1)) := by
    intro i j hj hi hq
    have h0 := hq 0 (by omega); have h1 := hq 1 (by omega)
    have h2 := hq 2 (by omega); have h3 := hq 3 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1 h2 h3
    exact hfar i j (hne _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))
  obtain ⟨r, hr⟩ := hw
  have hxm : x m = x 0 + 2 * π * w := by simpa using hper 0
  rcases lt_trichotomy r 0 with hr0 | hr0 | hr0
  · -- winding number at most `-2`
    have hw' : (w : ℝ) ≤ -2 := by exact_mod_cast (show w ≤ -2 by omega)
    obtain ⟨c, hc₁, hc₂, hc⟩ := exists_mem_uIcc_succ (f := x) (t := x 2 + 2 * π * (-1 : ℤ))
      (show 4 < m by omega) (by
        rw [mem_uIcc]; right
        refine ⟨?_, ?_⟩ <;> push_cast <;>
          nlinarith [hst 0, hst 1, hst 2, hst 3])
    exact far c 2 (by omega) (by omega) (fun q hq => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> interval_cases q <;> omega) (-1) hc
  · -- winding number `0`: a maximal vertex angle
    subst hr0
    have hw0 : w = 0 := by omega
    subst hw0
    have hper' : ∀ q i, x (i + q * m) = x i := by
      intro q; induction q with
      | zero => simp
      | succ q ih => intro i; rw [add_mul, one_mul, ← add_assoc, hper, ih]; simp
    obtain ⟨M, hMm, hM⟩ := Finset.exists_max_image (Finset.range m) x ⟨0, by simp; omega⟩
    rw [Finset.mem_range] at hMm
    have hmax : ∀ n, x n ≤ x M := fun n => by
      rw [← Nat.mod_add_div' n m, hper']
      exact hM _ (Finset.mem_range.mpr (Nat.mod_lt _ hm0))
    set a := M + m - 2 with ha
    have hxa : x (a + 2) = x M := by
      rw [show a + 2 = M + 1 * m by omega, hper']
    have k0 : ∀ i j, x j ∈ uIcc (x i) (x (i + 1)) → x j + 2 * π * ((0 : ℤ) : ℝ) ∈
        uIcc (x i) (x (i + 1)) := fun i j h => by simpa using h
    rcases le_total (x (a + 1)) (x (a + 3)) with h13 | h31
    · have h4 : x (a + 4) < x (a + 1) := by
        by_contra hcon
        push Not at hcon
        refine far (a + 1) (a + 4) (by omega) (by omega) (fun q hq => ?_) 0
          (k0 _ _ (mem_uIcc.mpr (Or.inl ⟨hcon, ?_⟩)))
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> interval_cases q <;> omega
        · rw [hxa]; exact hmax _
      refine far (a + 3) (a + 1) (by omega) (by omega) (fun q hq => ?_) 0
        (k0 _ _ (mem_uIcc.mpr (Or.inr ⟨h4.le, h13⟩)))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> interval_cases q <;> omega
    · have h0 : x a < x (a + 3) := by
        by_contra hcon
        push Not at hcon
        refine far (a + 2) a (by omega) (by omega) (fun q hq => ?_) 0
          (k0 _ _ (mem_uIcc.mpr (Or.inr ⟨hcon, ?_⟩)))
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> interval_cases q <;> omega
        · rw [hxa]; exact hmax _
      refine far a (a + 3) (by omega) (by omega) (fun q hq => ?_) 0
        (k0 _ _ (mem_uIcc.mpr (Or.inl ⟨h0.le, h31⟩)))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> interval_cases q <;> omega
  · -- winding number at least `2`
    have hw' : (2 : ℝ) ≤ w := by exact_mod_cast (show 2 ≤ w by omega)
    obtain ⟨c, hc₁, hc₂, hc⟩ := exists_mem_uIcc_succ (f := x) (t := x 2 + 2 * π * (1 : ℤ))
      (show 4 < m by omega) (by
        rw [mem_uIcc]; left
        refine ⟨?_, ?_⟩ <;> push_cast <;>
          nlinarith [hst 0, hst 1, hst 2, hst 3])
    exact far c 2 (by omega) (by omega) (fun q hq => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> interval_cases q <;> omega) 1 hc

end EuclideanRips
