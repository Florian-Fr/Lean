module

public import TopComb.Combinatorics.GrayCodeValues
public import TopComb.Combinatorics.GrayCodeFour
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section

/-!
# arXiv:1509.02959: Gray codes and equiparting matrices

Definition 1.1 and Example 1.2 (`ℓ`-equiparting matrices), Lemma 4.4 (the two `2`-bit Gray codes),
Lemma 4.5 (the number of equiparting matrices for `k = 2`), Lemma 4.6 (Kummer), Lemma 4.7 (the
`18` three-bit Gray codes from a vertex and their three classes), Proposition 4.8
(`N(2, 3, 5) = 13`), Enumeration 4.9 (`N(4, 3, 10) = 2015`) and the rows `k = 3` and `k = 4` of
Table 1 (Remark 4.10).

A binary matrix with `k` rows and `n` columns is `Fin n → Fin k → ZMod 2` (column, row); a
`k × j 2^k` matrix `(A_1, …, A_j)` is `A : Fin j → Fin (2^k) → Fin k → ZMod 2` (block, column,
row). Two matrices are equivalent if they lie in one orbit of the hyperoctahedral group
`W_k = (ℤ/2)^k ⋊ 𝔖_k` (`TopComb.MassPartition.Wk k`) acting by permuting the rows and inverting
the bits of rows. `numEquiparting j k d ℓ` is the number of non-equivalent `ℓ`-equiparting
matrices of size `k × j 2^k`, `N(j, k, d)` in Remark 4.10. The counts are computed from `k! · N(j, k, d) = #{(G_1, …, G_j) Gray codes from 0 with the right transition counts}`
(`TopComb.GrayCode.numEquiparting_mul_factorial`) by kernel computations (`decide +kernel`). For
`k = 4` the library first reduces to tuples whose first code is canonical, with rows first
becoming `1` in the order `0, 1, 2, 3` (`TopComb.GrayCode.numEquiparting_eq_card_canonical`), and
lists the `238` canonical codes from `0` by a depth-first search. The values of Proposition 4.8
and Enumeration 4.9 are in the library (`numEquiparting_two_three`, `numEquiparting_four_three`,
used for Theorem 1.6); the other values of Table 1 are computed here
(`numEquiparting_three_three`, …, `numEquiparting_two_four`).
-/

namespace HyperplaneEOT

open TopComb.GrayCode TopComb.MassPartition Finset
open scoped Nat

/-- Definition 1.1 of arXiv:1509.02959: `A = (A_1, …, A_j)` is an `ℓ`-equiparting matrix if the
blocks are Gray codes, the last column of `A_i` is the first column of `A_{i+1}`, and one row has
transition count `d − ℓ` while all other rows have transition count `d`. -/
theorem definition_1_1 {j k d ℓ : ℕ} (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) :
    IsEquipartingMatrix d ℓ A ↔
      (∀ i, IsGrayCode (A i)) ∧
      (∀ i : Fin j, ∀ h : i.1 + 1 < j,
        A i ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩ =
          A ⟨i.1 + 1, h⟩ ⟨0, Nat.two_pow_pos k⟩) ∧
      ∃ r, transitionCount A r = d - ℓ ∧ ∀ r', r' ≠ r → transitionCount A r' = d :=
  Iff.rfl

/-- The rows of the matrix of Example 1.2. -/
def exampleRows : Fin 3 → Fin 16 → ZMod 2 :=
  ![![0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1],
    ![0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1]]

/-- The matrix `(A_1, A_2)` of Example 1.2. -/
def exampleMatrix : Fin 2 → Fin (2 ^ 3) → Fin 3 → ZMod 2 :=
  fun i p r => exampleRows r ⟨8 * i.1 + p.1, by omega⟩

/-- Example 1.2 of arXiv:1509.02959: for `d = 5`, `j = 2`, `ℓ = 1`, `k = 3` the matrix
`exampleMatrix` is a `1`-equiparting matrix; its rows have transition counts `4, 5, 5`. -/
theorem example_1_2 :
    IsEquipartingMatrix 5 1 exampleMatrix ∧ transitionCount exampleMatrix = ![4, 5, 5] := by
  decide

/-- Lemma 4.4 of arXiv:1509.02959: the `2`-bit Gray codes starting with the column `c` are
`c + (0 1 1 0 / 0 0 1 1)` and `c + (0 0 1 1 / 0 1 1 0)`. -/
theorem lemma_4_4 (c : Fin 2 → ZMod 2) (g : Fin (2 ^ 2) → Fin 2 → ZMod 2) :
    (IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos 2⟩ = c) ↔
      g = (fun i => c + ![![0, 0], ![1, 0], ![1, 1], ![0, 1]] i) ∨
        g = (fun i => c + ![![0, 0], ![0, 1], ![1, 1], ![1, 0]] i) :=
  isGrayCode_two_iff c g

/-- Lemma 4.5(1) of arXiv:1509.02959: for `j ≥ 1` and `2d = 3j` (`ℓ = 0`) the number of
non-equivalent `0`-equiparting matrices is `½ C(j, j/2)`. -/
theorem lemma_4_5_i {j d : ℕ} (hj : 1 ≤ j) (hd : 2 * d = 3 * j) :
    numEquiparting j 2 d 0 = j.choose (j / 2) / 2 :=
  numEquiparting_two_zero hj hd

/-- Lemma 4.5(2) of arXiv:1509.02959: for `2d = 3j + 1` (`ℓ = 1`) the number of non-equivalent
`1`-equiparting matrices is `C(j, (j+1)/2)`. -/
theorem lemma_4_5_ii {j d : ℕ} (hd : 2 * d = 3 * j + 1) :
    numEquiparting j 2 d 1 = j.choose ((j + 1) / 2) :=
  numEquiparting_two_one hd

/-- The number of carries when `a` and `b` are added in base `p`: the places `i ≥ 1` into which a
carry occurs, that is, where the last `i` digits of `a` and `b` add up to at least `p^i`. -/
def numCarries (p a b : ℕ) : ℕ :=
  #{i ∈ Ico 1 (Nat.log p (a + b) + 1) | p ^ i ≤ a % p ^ i + b % p ^ i}

/-- Lemma 4.6 of arXiv:1509.02959 (Kummer): the exponent of the prime `p` in `C(n, m)` is the
number of carries when `m` and `n − m` are added in base `p`. -/
theorem lemma_4_6 {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) :
    emultiplicity p (n.choose m) = numCarries p m (n - m) := by
  rw [hp.emultiplicity_choose hmn (Nat.lt_succ_self _), numCarries, Nat.add_sub_cancel' hmn]

/-- Lemma 4.7(i) of arXiv:1509.02959: there are `18` three-bit Gray codes starting with a given
column `c`; their transition counts are `(3,2,2)`, `(3,3,1)` or `(4,2,1)` up to the order of the
rows. -/
theorem lemma_4_7_i (c : Fin 3 → ZMod 2) :
    Fintype.card {g : Fin (2 ^ 3) → Fin 3 → ZMod 2 //
        IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos 3⟩ = c} = 18 ∧
      ∀ g : Fin (2 ^ 3) → Fin 3 → ZMod 2, IsGrayCode g → ∃ σ : Equiv.Perm (Fin 3),
        transitions g ∘ σ = ![3, 2, 2] ∨ transitions g ∘ σ = ![3, 3, 1] ∨
          transitions g ∘ σ = ![4, 2, 1] :=
  ⟨card_grayCodes_three_from c, fun _ hg => exists_perm_transitions_three hg⟩

/-- Lemma 4.7(ii) of arXiv:1509.02959: there are `3` equivalence classes of `3`-bit Gray codes
(orbits of `W_3`), and two Gray codes are equivalent if and only if their transition counts agree
up to the order of the rows. -/
theorem lemma_4_7_ii :
    Nat.card (MulAction.orbitRel.Quotient (Wk 3) (grayCodes 3)) = 3 ∧
      ∀ g g' : Fin (2 ^ 3) → Fin 3 → ZMod 2, IsGrayCode g → IsGrayCode g' →
        ((∃ w : Wk 3, w • g = g') ↔ ∃ σ : Equiv.Perm (Fin 3), transitions g' = transitions g ∘ σ) :=
  ⟨card_grayCodes_three_quotient, fun _ _ hg hg' => exists_smul_eq_iff_three hg hg'⟩

/-- Proposition 4.8 of arXiv:1509.02959: there are `13` non-equivalent `1`-equiparting matrices
of size `3 × (2 · 2^3)` (`d = 5`). -/
theorem proposition_4_8 : numEquiparting 2 3 5 1 = 13 := numEquiparting_two_three

/-- Enumeration 4.9 of arXiv:1509.02959: there are `2015` non-equivalent `2`-equiparting matrices
of size `3 × (4 · 2^3)` (`d = 10`). -/
theorem enumeration_4_9 : numEquiparting 4 3 10 2 = 2015 := numEquiparting_four_three

/-! ### The values of Table 1 -/

/-- Table 1 of arXiv:1509.02959: `N(3, 3, 7) = 60` (`ℓ = 0`). -/
theorem numEquiparting_three_three : numEquiparting 3 3 7 0 = 60 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel)

/-- Table 1 of arXiv:1509.02959: `N(5, 3, 12) = 35040` (`ℓ = 1`). -/
theorem numEquiparting_five_three : numEquiparting 5 3 12 1 = 35040 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 1 (by norm_num) (by norm_num)
    (by decide +kernel)

/-- Table 1 of arXiv:1509.02959: `N(6, 3, 14) = 185130` (`ℓ = 0`). -/
theorem numEquiparting_six_three : numEquiparting 6 3 14 0 = 185130 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel)

/-- Table 1 of arXiv:1509.02959: `N(7, 3, 17) = 7572908` (`ℓ = 2`). -/
theorem numEquiparting_seven_three : numEquiparting 7 3 17 2 = 7572908 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 2 (by norm_num) (by norm_num)
    (by decide +kernel)

/-- Table 1 of arXiv:1509.02959: `N(8, 3, 19) = 132909840` (`ℓ = 1`). -/
theorem numEquiparting_eight_three : numEquiparting 8 3 19 1 = 132909840 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 1 (by norm_num) (by norm_num)
    (by decide +kernel)

/-- Table 1 of arXiv:1509.02959: `N(9, 3, 21) = 732952248` (`ℓ = 0`). -/
theorem numEquiparting_nine_three : numEquiparting 9 3 21 0 = 732952248 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 0 (by norm_num) (by norm_num)
    (by decide +kernel)


set_option maxRecDepth 100000 in
/-- Table 1 (Remark 4.10), `j = 1`, `k = 4`: `N(1, 4, 4) = 16` (`ℓ = 1`). -/
theorem numEquiparting_one_four : numEquiparting 1 4 4 1 = 16 := by
  rw [numEquiparting_succ_eq_tableSum (n := 0) (B := 64) 1 (tableSum_canonHist 4 64)
    (tableSum_fullHist (by norm_num)) (by norm_num) (by norm_num)]
  simp only [tableSum_powT_zero]
  simp only [add_zero, eqIndicator_eq_indicator, ← RecList.tableSum_eq]
  decide +kernel

set_option maxRecDepth 100000 in
/-- Table 1 (Remark 4.10), `j = 2`, `k = 4`: `N(2, 4, 8) = 37964` (`ℓ = 2`). -/
theorem numEquiparting_two_four : numEquiparting 2 4 8 2 = 37964 := by
  rw [numEquiparting_succ_eq_tableSum (n := 1) (B := 64) 2 (tableSum_canonHist 4 64)
    (tableSum_fullHist (by norm_num)) (by norm_num) (by norm_num)]
  simp only [tableSum_powT_one]
  simp only [eqIndicator_eq_indicator, ← RecList.tableSum_eq]
  decide +kernel

/-- Remark 4.10 of arXiv:1509.02959, Table 1 for `k = 3`: `N(j, 3, d)` for `j = 2, …, 9`, with
`d = ⌈7j/3⌉` and `ℓ = 3d − 7j`. -/
theorem remark_4_10 :
    numEquiparting 2 3 5 1 = 13 ∧ numEquiparting 3 3 7 0 = 60 ∧
      numEquiparting 4 3 10 2 = 2015 ∧ numEquiparting 5 3 12 1 = 35040 ∧
      numEquiparting 6 3 14 0 = 185130 ∧ numEquiparting 7 3 17 2 = 7572908 ∧
      numEquiparting 8 3 19 1 = 132909840 ∧ numEquiparting 9 3 21 0 = 732952248 :=
  ⟨numEquiparting_two_three, numEquiparting_three_three, numEquiparting_four_three,
    numEquiparting_five_three, numEquiparting_six_three, numEquiparting_seven_three,
    numEquiparting_eight_three, numEquiparting_nine_three⟩

/-- Remark 4.10 of arXiv:1509.02959, Table 1 for `k = 4`: `N(1, 4, 4) = 16` and
`N(2, 4, 8) = 37964`, with `d = ⌈15j/4⌉` and `ℓ = 4d − 15j`. -/
theorem remark_4_10_four : numEquiparting 1 4 4 1 = 16 ∧ numEquiparting 2 4 8 2 = 37964 :=
  ⟨numEquiparting_one_four, numEquiparting_two_four⟩

end HyperplaneEOT
