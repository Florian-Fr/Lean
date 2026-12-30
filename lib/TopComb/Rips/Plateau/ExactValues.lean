module

public import TopComb.Rips.Plateau.FirstPlateau
public import TopComb.Rips.Plateau.JoinCoindexValues
public import TopComb.Rips.Plateau.SimplexCoindexUpper

/-!
# The coindex of the space of inscribed regular simplices, and exact widths of the first plateau

For `m ≥ 1` let `F_m` be the space of regular `(m+1)`-simplices inscribed in `S^m`, and
`J_m = S^m ∗ F_m`. Let `q_m` be the last index of the first plateau (`cutoff m`), so that
`c_{m,n} = ζ_m` if and only if `m + 1 ≤ n ≤ q_m`.

* `coind_simplexSpace`: `coind F_m = R_m - 1`, where `R_m` is the largest Hurwitz–Radon number of
  `1, …, m + 1`, and `coind_simplexSpace_of_log`: the value `8u + 2^v - 1` for
  `⌊log₂ (m + 1)⌋ = 4u + v`, `v < 4`; `coind_simplexSpace_values` is the table of the first values;
* `add_radonNumber_le_cutoff`, `add_four_le_cutoff`, `add_max_le_cutoff`: `q_m ≥ m + R_m`, and
  `q_m ≥ m + max 4 R_m` for `m ≥ 2`;
* `tendsto_cutoff_sub`: `q_m - m → ∞`;
* `cutoff_one`, `cutoff_two`, `cutoff_three`, `cutoff_seven`: `q_1 = 3`, `q_2 = 6`, `q_3 = 7` and
  `q_7 = 15`;
* `low_dimensional_values`: for `m = 1, 2, 3, 7` the coindices and the Stiefel–Whitney heights of
  `F_m` and `J_m`.

These are Main Theorem B and results of Section 5 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau
for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace TopComb.Rips.Plateau

/-! ### The coindex of `F_m` -/

/-- **Main Theorem B of arXiv:2612.10355**: `coind F_m = R_m - 1` for all `m ≥ 1`. -/
theorem coind_simplexSpace {m : ℕ} (hm : 1 ≤ m) :
    Z2.coind (SimplexSpace m) = ((radonNumber m - 1 : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm (Z2.le_of_forall_natCast_le fun n hn => ?_)
    (Z2.le_coind_iff.2 (coindexGE_simplexSpace hm))
  have h : n < radonNumber m := by
    by_contra! h
    exact not_coindexGE_simplexSpace hm ((Z2.le_coind_iff.1 hn).mono h)
  exact Nat.cast_le.2 (by omega)

/-- An odd map `Sⁿ → F_m` exists if and only if `n < R_m`, for `m ≥ 1`. -/
theorem coindexGE_simplexSpace_iff {m n : ℕ} (hm : 1 ≤ m) :
    Z2.CoindexGE (SimplexSpace m) n ↔ n < radonNumber m := by
  have := radonNumber_pos m
  rw [← Z2.le_coind_iff, coind_simplexSpace hm, Nat.cast_le]
  omega

/-- The values of `coind F_m`: if `⌊log₂ (m + 1)⌋ = 4u + v` with `v < 4`, then
`coind F_m = 8u + 2^v - 1`. -/
theorem coind_simplexSpace_of_log {m u v : ℕ} (hm : 1 ≤ m) (hv : v < 4)
    (h : Nat.log 2 (m + 1) = 4 * u + v) :
    Z2.coind (SimplexSpace m) = ((8 * u + 2 ^ v - 1 : ℕ) : WithBot ℕ∞) := by
  rw [coind_simplexSpace hm, radonNumber_eq hv h]

/-- **The first values of `coind F_m`**, the table of Theorem 3.1 of arXiv:2612.10355. -/
theorem coind_simplexSpace_values (m : ℕ) :
    (m ∈ Set.Icc 1 2 → Z2.coind (SimplexSpace m) = ((1 : ℕ) : WithBot ℕ∞)) ∧
    (m ∈ Set.Icc 3 6 → Z2.coind (SimplexSpace m) = ((3 : ℕ) : WithBot ℕ∞)) ∧
    (m ∈ Set.Icc 7 14 → Z2.coind (SimplexSpace m) = ((7 : ℕ) : WithBot ℕ∞)) ∧
    (m ∈ Set.Icc 15 30 → Z2.coind (SimplexSpace m) = ((8 : ℕ) : WithBot ℕ∞)) ∧
    (m ∈ Set.Icc 31 62 → Z2.coind (SimplexSpace m) = ((9 : ℕ) : WithBot ℕ∞)) ∧
    (m ∈ Set.Icc 63 126 → Z2.coind (SimplexSpace m) = ((11 : ℕ) : WithBot ℕ∞)) := by
  have key {k : ℕ} (u v : ℕ) (hv : v < 4) (hk : k = 4 * u + v) (hk0 : 0 < k)
      (h : m ∈ Set.Icc (2 ^ k - 1) (2 ^ (k + 1) - 2)) :
      Z2.coind (SimplexSpace m) = ((8 * u + 2 ^ v - 1 : ℕ) : WithBot ℕ∞) := by
    have h1 : 2 ≤ 2 ^ k := Nat.le_self_pow hk0.ne' 2
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    obtain ⟨h3, h4⟩ := h
    exact coind_simplexSpace_of_log (by omega) hv
      ((Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)).trans hk)
  exact ⟨key (k := 1) 0 1 (by norm_num) rfl one_pos, key (k := 2) 0 2 (by norm_num) rfl two_pos,
    key (k := 3) 0 3 (by norm_num) rfl three_pos, key (k := 4) 1 0 (by norm_num) rfl four_pos,
    key (k := 5) 1 1 (by norm_num) rfl (by norm_num),
    key (k := 6) 1 2 (by norm_num) rfl (by norm_num)⟩

/-! ### Lower bounds for `q_m` -/

/-- `q_m ≥ m + R_m` for `m ≥ 1`. -/
theorem add_radonNumber_le_cutoff {m : ℕ} (hm : 1 ≤ m) : m + radonNumber m ≤ cutoff m :=
  (coindexGE_simplexJoin_iff hm).1 (coindexGE_simplexJoin hm)

/-- **`q_m ≥ m + 4`** for `m ≥ 2`. -/
theorem add_four_le_cutoff {m : ℕ} (hm : 2 ≤ m) : m + 4 ≤ cutoff m :=
  (coindexGE_simplexJoin_iff (by omega)).1 (coindexGE_simplexJoin_add_four hm)

/-- `q_m ≥ m + max 4 R_m` for `m ≥ 2`. -/
theorem add_max_le_cutoff {m : ℕ} (hm : 2 ≤ m) : m + max 4 (radonNumber m) ≤ cutoff m := by
  have h1 := add_radonNumber_le_cutoff (m := m) (by omega)
  have h2 := add_four_le_cutoff hm
  rcases max_choice 4 (radonNumber m) with h | h <;> rwa [h]

/-- The width `q_m - m` of the first plateau is larger than `2 log₂ (m + 1) - 2`. -/
theorem two_mul_logb_sub_two_lt_cutoff_sub {m : ℕ} (hm : 1 ≤ m) :
    2 * Real.logb 2 ((m : ℝ) + 1) - 2 < ((cutoff m - m : ℕ) : ℝ) :=
  (two_mul_logb_sub_lt_radonNumber m).trans_le
    (Nat.cast_le.2 (Nat.le_sub_of_add_le' (add_radonNumber_le_cutoff hm)))

/-- The width of the first plateau tends to infinity. -/
theorem tendsto_cutoff_sub : Tendsto (fun m => cutoff m - m) atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact Nat.le_sub_of_add_le' (add_radonNumber_le_cutoff hm)) tendsto_radonNumber

/-- `q_m ≤ m + 1 + ht F_m`. -/
theorem cutoff_le_ht {m : ℕ} (hm : 1 ≤ m) :
    (cutoff m : WithBot ℕ∞) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) + Z2.ht (SimplexSpace m) :=
  (coind_simplexJoin hm).symm.trans_le (coind_simplexJoin_le hm)

/-! ### Exact values -/

theorem cutoff_eq_of_coind {m q : ℕ} (hm : 1 ≤ m)
    (h : Z2.coind (SimplexJoin m) = (q : WithBot ℕ∞)) : cutoff m = q :=
  Nat.cast_injective ((coind_simplexJoin hm).symm.trans h)

/-- **`q_1 = 3`.** -/
theorem cutoff_one : cutoff 1 = 3 := cutoff_eq_of_coind le_rfl coind_simplexJoin_one

/-- **`q_2 = 6`.** -/
theorem cutoff_two : cutoff 2 = 6 := cutoff_eq_of_coind one_le_two coind_simplexJoin_two

/-- **`q_3 = 7`.** -/
theorem cutoff_three : cutoff 3 = 7 := cutoff_eq_of_coind (by norm_num) coind_simplexJoin_three

/-- **`q_7 = 15`.** -/
theorem cutoff_seven : cutoff 7 = 15 := cutoff_eq_of_coind (by norm_num) coind_simplexJoin_seven

/-- `c_{1,n} = ζ_1` if and only if `n = 2, 3`. -/
theorem threshold_one_eq_iff (n : ℕ) : threshold 1 n = simplexAngle 1 ↔ 2 ≤ n ∧ n ≤ 3 := by
  rw [threshold_eq_simplexAngle_iff le_rfl, cutoff_one]

/-- `c_{2,n} = ζ_2` if and only if `n = 3, 4, 5, 6`. -/
theorem threshold_two_eq_iff (n : ℕ) : threshold 2 n = simplexAngle 2 ↔ 3 ≤ n ∧ n ≤ 6 := by
  rw [threshold_eq_simplexAngle_iff one_le_two, cutoff_two]

/-- `c_{3,n} = ζ_3` if and only if `4 ≤ n ≤ 7`. -/
theorem threshold_three_eq_iff (n : ℕ) : threshold 3 n = simplexAngle 3 ↔ 4 ≤ n ∧ n ≤ 7 := by
  rw [threshold_eq_simplexAngle_iff (by norm_num), cutoff_three]

/-- `c_{7,n} = ζ_7` if and only if `8 ≤ n ≤ 15`. -/
theorem threshold_seven_eq_iff (n : ℕ) : threshold 7 n = simplexAngle 7 ↔ 8 ≤ n ∧ n ≤ 15 := by
  rw [threshold_eq_simplexAngle_iff (by norm_num), cutoff_seven]

/-- `coind F_2 = 1`. The Stiefel–Whitney height of `F_2` is three (`ht_simplexSpace_two`). -/
theorem coind_simplexSpace_two : Z2.coind (SimplexSpace 2) = ((1 : ℕ) : WithBot ℕ∞) := by
  rw [coind_simplexSpace one_le_two, radonNumber_two]

/-- **The invariants for `m = 1, 2, 3, 7`**, in the order `coind F_m`, `ht F_m`, `coind J_m`,
`ht J_m`. -/
theorem low_dimensional_values :
    (Z2.coind (SimplexSpace 1) = ((1 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexSpace 1) = ((1 : ℕ) : WithBot ℕ∞) ∧
      Z2.coind (SimplexJoin 1) = ((3 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexJoin 1) = ((3 : ℕ) : WithBot ℕ∞)) ∧
    (Z2.coind (SimplexSpace 2) = ((1 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexSpace 2) = ((3 : ℕ) : WithBot ℕ∞) ∧
      Z2.coind (SimplexJoin 2) = ((6 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexJoin 2) = ((6 : ℕ) : WithBot ℕ∞)) ∧
    (Z2.coind (SimplexSpace 3) = ((3 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexSpace 3) = ((3 : ℕ) : WithBot ℕ∞) ∧
      Z2.coind (SimplexJoin 3) = ((7 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexJoin 3) = ((7 : ℕ) : WithBot ℕ∞)) ∧
    (Z2.coind (SimplexSpace 7) = ((7 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexSpace 7) = ((7 : ℕ) : WithBot ℕ∞) ∧
      Z2.coind (SimplexJoin 7) = ((15 : ℕ) : WithBot ℕ∞) ∧
      Z2.ht (SimplexJoin 7) = ((15 : ℕ) : WithBot ℕ∞)) :=
  ⟨coind_eq_ht_of_odd (by decide) radonNumber_one,
    ⟨coind_simplexSpace_two, ht_simplexSpace_two, coind_simplexJoin_two, ht_simplexJoin_two⟩,
    coind_eq_ht_of_odd (by decide) radonNumber_three,
    coind_eq_ht_of_odd (by decide) radonNumber_seven⟩

end TopComb.Rips.Plateau
