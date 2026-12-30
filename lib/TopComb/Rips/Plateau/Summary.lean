module

public import TopComb.Rips.Plateau.ExactValues
public import TopComb.Rips.Plateau.FiveSimplexHeightValue
public import TopComb.Rips.Plateau.JoinedGap
public import TopComb.Rips.Plateau.PlateauWidth
public import TopComb.Rips.Plateau.SimplexHeightUpper

/-!
# Bounds and values for the last index of the first plateau

For `m ≥ 1` let `F_m` be the space of regular `(m+1)`-simplices inscribed in `S^m`, let
`J_m = S^m ∗ F_m`, and let `q_m` be the last index of the first plateau (`cutoff m`). This file
collects the bounds and values of Section 5 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for
the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355, in their printed form. The height is the
Stiefel–Whitney height `Z2.ht`.

* `ht_simplexSpace_bounds` (Proposition 5.2): `R_m - 1 ≤ ht F_m ≤ κ_bin(m + 2) - 1`, and
  `ht F_m = m` for `m = 1, 3, 7`;
* `cutoff_bounds` (Corollary 5.3):
  `m + R_m ≤ q_m ≤ ht J_m = m + 1 + ht F_m ≤ m + κ_bin(m + 2)`, and for `m ≥ 2` the bound
  `m + max 4 R_m ≤ q_m` and `c_{m,m+ℓ} = ζ_m` for `1 ≤ ℓ ≤ max 4 R_m`;
* `coind_lt_ht_simplexJoin_four` (Theorem 5.6): `q_4 = coind J_4 = 8` and `ht J_4 = 9`;
* `exact_cutoffs` (Main Theorem D): `q_1 = 3`, `q_2 = 6`, `q_3 = 7`, `q_4 = 8`, `q_7 = 15`, and
  `coind J_4 = 8 < 9 = ht J_4`;
* `low_dimensional_summary` (Corollary 5.10): the table of the invariants for `m = 1, 2, 3, 4, 7`.
-/

@[expose] public section

noncomputable section

namespace TopComb.Rips.Plateau

variable {m : ℕ}

/-! ### General bounds -/

/-- **Proposition 5.2 of arXiv:2612.10355, lower bound**: `R_m - 1 ≤ ht F_m`. -/
theorem radonNumber_sub_one_le_ht (hm : 1 ≤ m) :
    ((radonNumber m - 1 : ℕ) : WithBot ℕ∞) ≤ Z2.ht (SimplexSpace m) := by
  have := isCancelSMul_simplexSpace hm
  exact (coind_simplexSpace hm).ge.trans Z2.coind_le_ht

/-- **Proposition 5.2 of arXiv:2612.10355**: `R_m - 1 ≤ ht F_m ≤ κ_bin(m + 2) - 1` for `m ≥ 1`, and
`ht F_1 = 1`, `ht F_3 = 3`, `ht F_7 = 7`. -/
theorem ht_simplexSpace_bounds :
    (∀ m, 1 ≤ m → ((radonNumber m - 1 : ℕ) : WithBot ℕ∞) ≤ Z2.ht (SimplexSpace m) ∧
      Z2.ht (SimplexSpace m) ≤ ((kappaBin (m + 2) - 1 : ℕ) : WithBot ℕ∞)) ∧
    Z2.ht (SimplexSpace 1) = ((1 : ℕ) : WithBot ℕ∞) ∧
    Z2.ht (SimplexSpace 3) = ((3 : ℕ) : WithBot ℕ∞) ∧
    Z2.ht (SimplexSpace 7) = ((7 : ℕ) : WithBot ℕ∞) := by
  refine ⟨fun m hm => ⟨radonNumber_sub_one_le_ht hm, ?_⟩, low_dimensional_values.1.2.1,
    low_dimensional_values.2.2.1.2.1, low_dimensional_values.2.2.2.2.1⟩
  have := isCancelSMul_simplexSpace hm
  exact Z2.ht_le_iff.2 (heightLE_simplexSpace_kappaBin hm)

/-- **Corollary 5.3 of arXiv:2612.10355**: for `m ≥ 1`,
`m + R_m ≤ q_m ≤ ht J_m = m + 1 + ht F_m ≤ m + κ_bin(m + 2)`. For `m ≥ 2` also
`m + max 4 R_m ≤ q_m`, and `c_{m,m+ℓ} = ζ_m` for `1 ≤ ℓ ≤ max 4 R_m`. -/
theorem cutoff_bounds (hm : 1 ≤ m) :
    m + radonNumber m ≤ cutoff m ∧
    (cutoff m : WithBot ℕ∞) ≤ Z2.ht (SimplexJoin m) ∧
    Z2.ht (SimplexJoin m) = ((m + 1 : ℕ) : WithBot ℕ∞) + Z2.ht (SimplexSpace m) ∧
    ((m + 1 : ℕ) : WithBot ℕ∞) + Z2.ht (SimplexSpace m) ≤
      ((m + kappaBin (m + 2) : ℕ) : WithBot ℕ∞) ∧
    (2 ≤ m → m + max 4 (radonNumber m) ≤ cutoff m ∧
      ∀ l, 1 ≤ l → l ≤ max 4 (radonNumber m) → threshold m (m + l) = simplexAngle m) := by
  refine ⟨add_radonNumber_le_cutoff hm, (cutoff_le_ht hm).trans (ht_simplexJoin hm).ge,
    ht_simplexJoin hm, ?_, fun h => ⟨add_max_le_cutoff h, fun l h1 h2 =>
      threshold_eq_simplexAngle_of_le_max h h1 h2⟩⟩
  have := isCancelSMul_simplexJoin hm
  rw [← ht_simplexJoin hm, Z2.ht_le_iff]
  have h := heightLE_simplexJoin hm (heightLE_simplexSpace_kappaBin hm)
  have h1 := kappaBin_pos (N := m + 2) (by omega)
  rwa [show m + 1 + (kappaBin (m + 2) - 1) = m + kappaBin (m + 2) by omega] at h

/-- The last inequality of Corollary 5.3 for the last index: `q_m ≤ m + κ_bin(m + 2)`. -/
theorem cutoff_le_add_kappaBin (hm : 1 ≤ m) : cutoff m ≤ m + kappaBin (m + 2) := by
  obtain ⟨-, h1, h2, h3, -⟩ := cutoff_bounds hm
  exact_mod_cast h1.trans (h2.trans_le h3)

/-! ### Exact values -/

/-- **Theorem 5.6 of arXiv:2612.10355**: `q_4 = coind J_4 = 8` and `ht J_4 = 9`. So
`c_{4,n} = ζ_4` for `5 ≤ n ≤ 8`, and there is `ε > 0` with `c_{4,n} ≥ ζ_4 + ε` for all `n ≥ 9`. -/
theorem coind_lt_ht_simplexJoin_four :
    cutoff 4 = 8 ∧ Z2.coind (SimplexJoin 4) = ((8 : ℕ) : WithBot ℕ∞) ∧
    Z2.ht (SimplexJoin 4) = ((9 : ℕ) : WithBot ℕ∞) ∧
    Z2.coind (SimplexJoin 4) < Z2.ht (SimplexJoin 4) ∧
    (∀ n, 5 ≤ n → n ≤ 8 → threshold 4 n = simplexAngle 4) ∧
    ∃ ε > 0, ∀ n, 9 ≤ n → simplexAngle 4 + ε ≤ threshold 4 n := by
  have h8 : Z2.coind (SimplexJoin 4) = ((8 : ℕ) : WithBot ℕ∞) := coind_simplexJoin_four
  refine ⟨cutoff_four, h8, ht_simplexJoin_four, ?_,
    fun n h h' => (threshold_four_eq_simplexAngle_iff n).2 ⟨h, h'⟩, exists_add_le_threshold_four⟩
  rw [h8, ht_simplexJoin_four]
  exact_mod_cast Nat.lt_succ_self 8

/-- **Main Theorem D of arXiv:2612.10355**: the first plateau ends at `q_1 = 3`, `q_2 = 6`,
`q_3 = 7`, `q_4 = 8` and `q_7 = 15`, and `coind J_4 = 8 < 9 = ht J_4`. -/
theorem exact_cutoffs :
    (cutoff 1 = 3 ∧ cutoff 2 = 6 ∧ cutoff 3 = 7 ∧ cutoff 4 = 8 ∧ cutoff 7 = 15) ∧
    Z2.coind (SimplexJoin 4) = ((8 : ℕ) : WithBot ℕ∞) ∧
    Z2.ht (SimplexJoin 4) = ((9 : ℕ) : WithBot ℕ∞) ∧
    Z2.coind (SimplexJoin 4) < Z2.ht (SimplexJoin 4) :=
  ⟨⟨cutoff_one, cutoff_two, cutoff_three, cutoff_four, cutoff_seven⟩,
    coind_lt_ht_simplexJoin_four.2.1, coind_lt_ht_simplexJoin_four.2.2.1,
    coind_lt_ht_simplexJoin_four.2.2.2.1⟩

/-- `R_4 = 4`. -/
theorem radonNumber_four : radonNumber 4 = 4 := by
  have h : Nat.log 2 (4 + 1) = Nat.log 2 (3 + 1) := by decide +kernel
  exact (congrArg (fun k => TauCeti.radonHurwitz (2 ^ k)) h).trans radonNumber_three

/-- A row of the table in Corollary 5.10 of arXiv:2612.10355: the numbers `R_m`, `coind F_m`,
`ht F_m`, `q_m` and `ht J_m`, and `c_{m,n} = ζ_m` exactly for `m + 1 ≤ n ≤ q_m`, with
`c_{m,n} > ζ_m` for `n > q_m`. -/
structure LowDimensionalRow (m R coindF htF q htJ : ℕ) : Prop where
  radonNumber_eq : radonNumber m = R
  coind_simplexSpace_eq : Z2.coind (SimplexSpace m) = (coindF : WithBot ℕ∞)
  ht_simplexSpace_eq : Z2.ht (SimplexSpace m) = (htF : WithBot ℕ∞)
  cutoff_eq : cutoff m = q
  ht_simplexJoin_eq : Z2.ht (SimplexJoin m) = (htJ : WithBot ℕ∞)
  threshold_eq_iff : ∀ n, threshold m n = simplexAngle m ↔ m + 1 ≤ n ∧ n ≤ q
  lt_threshold : ∀ n, q + 1 ≤ n → simplexAngle m < threshold m n

/-- The statements on the thresholds in a row of the table follow from the value of `q_m`. -/
theorem LowDimensionalRow.of_values {R coindF htF q htJ : ℕ} (hm : 1 ≤ m) (h1 : radonNumber m = R)
    (h2 : Z2.coind (SimplexSpace m) = (coindF : WithBot ℕ∞))
    (h3 : Z2.ht (SimplexSpace m) = (htF : WithBot ℕ∞)) (h4 : cutoff m = q)
    (h5 : Z2.ht (SimplexJoin m) = (htJ : WithBot ℕ∞)) :
    LowDimensionalRow m R coindF htF q htJ := by
  subst h4
  obtain ⟨ε, hε, -, -, -, -, -, -, h⟩ := first_plateau hm
  exact ⟨h1, h2, h3, rfl, h5, threshold_eq_simplexAngle_iff hm,
    fun n hn => (lt_add_of_pos_right _ hε).trans_le (h n hn)⟩

/-- **Corollary 5.10 of arXiv:2612.10355**, the table for `m = 1, 2, 3, 4, 7`. The columns are `m`,
`R_m`, `coind F_m`, `ht F_m`, `q_m` and `ht J_m`. -/
theorem low_dimensional_summary :
    LowDimensionalRow 1 2 1 1 3 3 ∧ LowDimensionalRow 2 2 1 3 6 6 ∧
    LowDimensionalRow 3 4 3 3 7 7 ∧ LowDimensionalRow 4 4 3 4 8 9 ∧
    LowDimensionalRow 7 8 7 7 15 15 := by
  obtain ⟨h1, h2, h3, h7⟩ := low_dimensional_values
  exact ⟨.of_values le_rfl radonNumber_one h1.1 h1.2.1 cutoff_one h1.2.2.2,
    .of_values one_le_two radonNumber_two h2.1 h2.2.1 cutoff_two h2.2.2.2,
    .of_values (by norm_num) radonNumber_three h3.1 h3.2.1 cutoff_three h3.2.2.2,
    .of_values (by norm_num) radonNumber_four
      ((coind_simplexSpace_values 4).2.1 ⟨by norm_num, by norm_num⟩)
      ht_simplexSpace_four cutoff_four ht_simplexJoin_four,
    .of_values (by norm_num) radonNumber_seven h7.1 h7.2.1 cutoff_seven h7.2.2.2⟩

end TopComb.Rips.Plateau
