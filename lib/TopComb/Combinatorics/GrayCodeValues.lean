module

public import TopComb.Combinatorics.GrayCodeTable

/-!
# Two- and three-bit Gray codes and the numbers of equiparting matrices

Section 4 of arXiv:1509.02959 (P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler,
*Hyperplane mass partitions via relative equivariant obstruction theory*). The counts are kernel
computations (`decide +kernel`) through `numEquiparting_eq_of_tableSum`.

* `isGrayCode_two_iff` (Lemma 4.4): the two `2`-bit Gray codes starting with a given column `c`
  are `c + grayCodeTwoA` and `c + grayCodeTwoB`.
* `numEquiparting_two_zero`, `numEquiparting_two_one` (Lemma 4.5): for `k = 2`,
  `N(j, 2, d) = ½ C(j, j/2)` if `2d = 3j` (`ℓ = 0`) and `N(j, 2, d) = C(j, (j+1)/2)` if
  `2d = 3j + 1` (`ℓ = 1`).
* `card_grayCodes_three_from` and `exists_perm_transitions_three` (Lemma 4.7(i)): there are `18`
  three-bit Gray codes starting with any given column, with transition counts `(3,2,2)`,
  `(3,3,1)` or `(4,2,1)` up to the order of the rows; `card_grayCodes_three_class`: six codes
  from `0` of each kind.
* `card_grayCodes_three_quotient` and `exists_smul_eq_iff_three` (Lemma 4.7(ii)): there are `3`
  classes of `3`-bit Gray codes up to equivalence, distinguished by their transition counts.
* `numEquiparting_two_three` (Proposition 4.8): `N(2, 3, 5) = 13` (`ℓ = 1`);
  `numEquiparting_four_three` (Enumeration 4.9): `N(4, 3, 10) = 2015` (`ℓ = 2`). The other values
  of Table 1 (Remark 4.10) are computed the same way in the formalization of arXiv:1509.02959.
-/

@[expose] public section

open Finset Function
open scoped Nat

namespace TopComb.GrayCode

open TopComb.MassPartition

variable {k : ℕ}

/-! ### Gray codes from a given first column -/

theorem isGrayCode_from_iff (c : Fin k → ZMod 2) (g : Fin (2 ^ k) → Fin k → ZMod 2) :
    (IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos k⟩ = c) ↔
      (IsGrayCode (fun i => c + g i) ∧ c + g ⟨0, Nat.two_pow_pos k⟩ = 0) := by
  constructor
  · rintro ⟨hg, rfl⟩; exact ⟨hg.add_left _, bits_add_self _⟩
  · rintro ⟨hg, h0⟩
    have := hg.add_left c
    simp only [bits_add_cancel_left] at this
    refine ⟨this, ?_⟩
    have h := congrArg (c + ·) h0
    simpa [bits_add_cancel_left] using h

/-- The Gray codes with first column `c` are the translates by `c` of the codes from `0`. -/
def grayCodesFromEquiv (c : Fin k → ZMod 2) :
    {g : Fin (2 ^ k) → Fin k → ZMod 2 // IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos k⟩ = c} ≃
      GrayCodeFromZero k where
  toFun g := ⟨fun i => c + g.1 i, (isGrayCode_from_iff c g.1).1 g.2⟩
  invFun g := ⟨fun i => c + g.1 i, by
    rw [isGrayCode_from_iff]
    simp only [bits_add_cancel_left]
    exact g.2⟩
  left_inv g := Subtype.ext (funext fun i => bits_add_cancel_left _ _)
  right_inv g := Subtype.ext (funext fun i => bits_add_cancel_left _ _)

/-! ### Two-bit Gray codes (Lemma 4.4) -/

/-- The `2`-bit Gray code with rows `(0 1 1 0)` and `(0 0 1 1)`. -/
def grayCodeTwoA : Fin (2 ^ 2) → Fin 2 → ZMod 2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

/-- The `2`-bit Gray code with rows `(0 0 1 1)` and `(0 1 1 0)`. -/
def grayCodeTwoB : Fin (2 ^ 2) → Fin 2 → ZMod 2 := ![![0, 0], ![0, 1], ![1, 1], ![1, 0]]

theorem grayPaths_two : grayPaths 2 = [[0, 1, 3, 2], [0, 2, 3, 1]] := by decide +kernel

theorem isGrayCode_zero_two_iff (g : Fin (2 ^ 2) → Fin 2 → ZMod 2) :
    (IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos 2⟩ = 0) ↔ g = grayCodeTwoA ∨ g = grayCodeTwoB := by
  constructor
  · intro hg
    have hmem := (grayCodeEquivPaths 2 ⟨g, hg⟩).2
    have hg' : g = codeOfPath 2 (pathOfCode g) := (codeOfPath_pathOfCode g).symm
    change pathOfCode g ∈ (grayPaths 2).toFinset at hmem
    rw [List.mem_toFinset, grayPaths_two] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> rw [h] at hg' <;> rw [hg']
    · left; decide
    · right; decide
  · rintro (rfl | rfl) <;> decide

/-- Lemma 4.4 of arXiv:1509.02959: the two `2`-bit Gray codes with first column `c`. -/
theorem isGrayCode_two_iff (c : Fin 2 → ZMod 2) (g : Fin (2 ^ 2) → Fin 2 → ZMod 2) :
    (IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos 2⟩ = c) ↔
      g = (fun i => c + grayCodeTwoA i) ∨ g = (fun i => c + grayCodeTwoB i) := by
  rw [isGrayCode_from_iff, isGrayCode_zero_two_iff]
  constructor
  · rintro (h | h)
    · left; funext i; rw [← h, bits_add_cancel_left]
    · right; funext i; rw [← h, bits_add_cancel_left]
  · rintro (rfl | rfl)
    · left; funext i; exact bits_add_cancel_left _ _
    · right; funext i; exact bits_add_cancel_left _ _

/-! ### Three-bit Gray codes (Lemma 4.7) -/

theorem length_grayPaths_three : (grayPaths 3).length = 18 := by decide +kernel

/-- Lemma 4.7(i) of arXiv:1509.02959: `18` three-bit Gray codes start with any given column. -/
theorem card_grayCodes_three_from (c : Fin 3 → ZMod 2) :
    Fintype.card {g : Fin (2 ^ 3) → Fin 3 → ZMod 2 //
      IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos 3⟩ = c} = 18 := by
  rw [Fintype.card_congr (grayCodesFromEquiv c), card_grayCodeFromZero, length_grayPaths_three]

/-- The transition counts of a `3`-bit Gray code, up to the order of the rows. -/
def IsThreeBitCount (v : Fin 3 → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), v ∘ σ = ![3, 2, 2] ∨ v ∘ σ = ![3, 3, 1] ∨ v ∘ σ = ![4, 2, 1]

instance (v : Fin 3 → ℕ) : Decidable (IsThreeBitCount v) := by
  unfold IsThreeBitCount; infer_instance

theorem all_grayPaths_three :
    ∀ L ∈ grayPaths 3, IsThreeBitCount fun r => pathTransitions L r := by decide +kernel

theorem transitions_grayCodeFromZero (g : GrayCodeFromZero k) :
    transitions g.1 = fun r : Fin k => pathTransitions (pathOfCode g.1) r := by
  funext r
  conv_lhs => rw [← codeOfPath_pathOfCode g.1]
  exact transitions_codeOfPath (by simp [pathOfCode]) r

/-- Lemma 4.7(i) of arXiv:1509.02959: every `3`-bit Gray code has transition counts `(3,2,2)`,
`(3,3,1)` or `(4,2,1)` up to the order of the rows. -/
theorem exists_perm_transitions_three {g : Fin (2 ^ 3) → Fin 3 → ZMod 2} (hg : IsGrayCode g) :
    IsThreeBitCount (transitions g) := by
  set c := g ⟨0, Nat.two_pow_pos 3⟩
  let g₀ : GrayCodeFromZero 3 := grayCodesFromEquiv c ⟨g, hg, rfl⟩
  have h := all_grayPaths_three (pathOfCode g₀.1)
    ((mem_grayPaths_iff _).2 ⟨by simp [pathOfCode],
      isCubePath_pathOfCode g₀.2.1 g₀.2.2⟩)
  rw [← transitions_grayCodeFromZero] at h
  have : transitions g₀.1 = transitions g := funext fun r => transitions_add_left c g r
  rwa [this] at h

theorem card_grayCodeFromZero_filter (P : (Fin k → ℕ) → Prop) [DecidablePred P] :
    Fintype.card {g : GrayCodeFromZero k // P (transitions g.1)} =
      ((grayPaths k).map fun L =>
        if P (fun r : Fin k => pathTransitions L r) then 1 else 0).sum := by
  rw [Fintype.card_subtype, Finset.card_filter,
    sum_grayCodeFromZero (fun g => if P (transitions g) then 1 else 0)]
  congr 1
  refine List.map_congr_left fun L hL => ?_
  have hlen := ((mem_grayPaths_iff L).1 hL).1
  have : transitions (codeOfPath k L) = fun r : Fin k => pathTransitions L r :=
    funext fun r => transitions_codeOfPath hlen r
  rw [this]

/-- Six `3`-bit Gray codes from `0` of each kind. -/
theorem card_grayCodes_three_class :
    Fintype.card {g : GrayCodeFromZero 3 //
        ∃ σ : Equiv.Perm (Fin 3), transitions g.1 ∘ σ = ![3, 2, 2]} = 6 ∧
      Fintype.card {g : GrayCodeFromZero 3 //
        ∃ σ : Equiv.Perm (Fin 3), transitions g.1 ∘ σ = ![3, 3, 1]} = 6 ∧
      Fintype.card {g : GrayCodeFromZero 3 //
        ∃ σ : Equiv.Perm (Fin 3), transitions g.1 ∘ σ = ![4, 2, 1]} = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [card_grayCodeFromZero_filter (fun v => ∃ σ : Equiv.Perm (Fin 3), v ∘ σ = _)]
    decide +kernel

/-- Lemma 4.7(ii) of arXiv:1509.02959: there are `3` classes of `3`-bit Gray codes up to
equivalence (permuting and inverting rows). -/
theorem card_grayCodes_three_quotient :
    Nat.card (MulAction.orbitRel.Quotient (Wk 3) (grayCodes 3)) = 3 := by
  have h := card_grayCodes_quotient_mul_factorial 3
  rw [card_grayCodeFromZero, length_grayPaths_three] at h
  rw [show (3 : ℕ)! = 6 from rfl] at h
  omega

theorem grayPaths_three_perm :
    ∀ L ∈ grayPaths 3, ∀ L' ∈ grayPaths 3,
      (∃ σ : Equiv.Perm (Fin 3), (fun r : Fin 3 => pathTransitions L' r) =
        (fun r : Fin 3 => pathTransitions L r) ∘ σ) →
      ∃ τ : Equiv.Perm (Fin 3), codeOfPath 3 L' = Wk.perm τ • codeOfPath 3 L := by
  decide +kernel

/-- Lemma 4.7(ii) of arXiv:1509.02959: two `3`-bit Gray codes are equivalent if and only if
their transition counts agree up to the order of the rows. -/
theorem exists_smul_eq_iff_three {g g' : Fin (2 ^ 3) → Fin 3 → ZMod 2} (hg : IsGrayCode g)
    (hg' : IsGrayCode g') :
    (∃ w : Wk 3, w • g = g') ↔
      ∃ σ : Equiv.Perm (Fin 3), transitions g' = transitions g ∘ σ := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.right.symm, funext fun r => transitions_smul w g r⟩
  · rintro ⟨σ, hσ⟩
    set c := g ⟨0, Nat.two_pow_pos 3⟩
    set c' := g' ⟨0, Nat.two_pow_pos 3⟩
    let g₀ : GrayCodeFromZero 3 := grayCodesFromEquiv c ⟨g, hg, rfl⟩
    let g₀' : GrayCodeFromZero 3 := grayCodesFromEquiv c' ⟨g', hg', rfl⟩
    have hmem : ∀ h : GrayCodeFromZero 3, pathOfCode h.1 ∈ grayPaths 3 := fun h =>
      (mem_grayPaths_iff _).2 ⟨by simp [pathOfCode], isCubePath_pathOfCode h.2.1 h.2.2⟩
    have ht : ∀ h : GrayCodeFromZero 3, (fun r : Fin 3 => pathTransitions (pathOfCode h.1) r) =
        transitions h.1 := fun h => (transitions_grayCodeFromZero h).symm
    have h0 : transitions g₀.1 = transitions g := funext fun r => transitions_add_left c g r
    have h0' : transitions g₀'.1 = transitions g' := funext fun r => transitions_add_left c' g' r
    obtain ⟨τ, hτ⟩ := grayPaths_three_perm _ (hmem g₀) _ (hmem g₀')
      ⟨σ, by rw [ht, ht, h0, h0', hσ]⟩
    rw [codeOfPath_pathOfCode, codeOfPath_pathOfCode] at hτ
    refine ⟨wkShift c' * Wk.perm τ * wkShift c, ?_⟩
    rw [mul_smul, mul_smul]
    have e1 : wkShift c • g = g₀.1 := funext fun i => wkShift_smul c (g i)
    rw [e1, ← hτ]
    funext i
    change wkShift c' • (c' + g' i) = g' i
    rw [wkShift_smul, bits_add_cancel_left]

/-! ### Proposition 4.8 and Enumeration 4.9 -/

/-- Proposition 4.8 of arXiv:1509.02959: there are `13` non-equivalent `1`-equiparting matrices of
size `3 × 2 · 2^3` (`d = 5`). -/
theorem numEquiparting_two_three : numEquiparting 2 3 5 1 = 13 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 1 (by norm_num) (by norm_num)
    (by decide +kernel)

/-- Enumeration 4.9 of arXiv:1509.02959: there are `2015` non-equivalent `2`-equiparting matrices
of size `3 × 4 · 2^3` (`d = 10`). -/
theorem numEquiparting_four_three : numEquiparting 4 3 10 2 = 2015 :=
  numEquiparting_eq_of_tableSum (B := 256) (by norm_num) 2 (by norm_num) (by norm_num)
    (by decide +kernel)

/-! ### Two hyperplanes (Lemma 4.5) -/

/-- The Gray code `grayCodeTwoA` as a code from `0`. -/
def grayTwoA : GrayCodeFromZero 2 := ⟨grayCodeTwoA, (isGrayCode_zero_two_iff _).2 (Or.inl rfl)⟩

/-- The Gray code `grayCodeTwoB` as a code from `0`. -/
def grayTwoB : GrayCodeFromZero 2 := ⟨grayCodeTwoB, (isGrayCode_zero_two_iff _).2 (Or.inr rfl)⟩

theorem grayTwo_cases (g : GrayCodeFromZero 2) : g = grayTwoA ∨ g = grayTwoB := by
  rcases (isGrayCode_zero_two_iff g.1).1 g.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

theorem grayTwoA_ne_grayTwoB : grayTwoA ≠ grayTwoB := fun h => by
  have := congrArg Subtype.val h
  revert this
  decide

theorem transitions_grayTwo (g : GrayCodeFromZero 2) :
    transitions g.1 0 = (if g = grayTwoA then 1 else 0) + 1 ∧
      transitions g.1 1 + (if g = grayTwoA then 1 else 0) = 2 := by
  rcases grayTwo_cases g with rfl | rfl
  · simp only [↓reduceIte]; exact ⟨by decide, by decide⟩
  · simp only [grayTwoA_ne_grayTwoB.symm, ↓reduceIte]; exact ⟨by decide, by decide⟩

/-- A tuple of `2`-bit Gray codes from `0` is the set of the places of `grayCodeTwoA`. -/
def grayTwoTupleEquiv (j : ℕ) : (Fin j → GrayCodeFromZero 2) ≃ Finset (Fin j) where
  toFun t := {i | t i = grayTwoA}
  invFun S i := if i ∈ S then grayTwoA else grayTwoB
  left_inv t := funext fun i => by
    rcases grayTwo_cases (t i) with h | h
    · simp [h]
    · simp [h, grayTwoA_ne_grayTwoB.symm]
  right_inv S := by
    ext i
    by_cases h : i ∈ S <;> simp [h, grayTwoA_ne_grayTwoB.symm]

theorem sum_transitions_grayTwo {j : ℕ} (t : Fin j → GrayCodeFromZero 2) :
    (∑ i, transitions (t i).1 0) = j + (grayTwoTupleEquiv j t).card ∧
      (∑ i, transitions (t i).1 1) + (grayTwoTupleEquiv j t).card = 2 * j := by
  have hcard : (grayTwoTupleEquiv j t).card = ∑ i, if t i = grayTwoA then 1 else 0 := by
    simp only [grayTwoTupleEquiv, Equiv.coe_fn_mk]
    exact Finset.card_filter _ _
  rw [hcard]
  constructor
  · rw [Finset.sum_congr rfl fun i _ => (transitions_grayTwo (t i)).1, Finset.sum_add_distrib]
    simp [add_comm]
  · rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => (transitions_grayTwo (t i)).2]
    simp [mul_comm]

theorem numEquiparting_two_mul_two {j d ℓ : ℕ} (hj : 0 < j) :
    numEquiparting j 2 d ℓ * 2 = Fintype.card {S : Finset (Fin j) //
      (j + S.card = d - ℓ ∧ 2 * j - S.card = d) ∨ (2 * j - S.card = d - ℓ ∧ j + S.card = d)} := by
  have h := numEquiparting_mul_factorial (k := 2) hj d ℓ
  rw [show (2 : ℕ)! = 2 from rfl] at h
  rw [h]
  refine Fintype.card_congr ((grayTwoTupleEquiv j).subtypeEquiv fun t => ?_)
  obtain ⟨h0, h1⟩ := sum_transitions_grayTwo t
  have hle : (grayTwoTupleEquiv j t).card ≤ j := by
    simpa using Finset.card_le_univ (grayTwoTupleEquiv j t)
  have h1' : (∑ i, transitions (t i).1 1) = 2 * j - (grayTwoTupleEquiv j t).card := by omega
  unfold IsEquipartingCount
  rw [Fin.exists_fin_two]
  simp only [Fin.forall_fin_two, ne_eq, not_true_eq_false, false_implies, true_and,
    Fin.zero_eta, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true, forall_const,
    and_true, h0, h1']

/-- Lemma 4.5(1) of arXiv:1509.02959: for `2d = 3j` (`j ≥ 1`) there are `½ C(j, j/2)`
non-equivalent `0`-equiparting matrices of size `2 × 4j`. -/
theorem numEquiparting_two_zero {j d : ℕ} (hj : 0 < j) (hd : 2 * d = 3 * j) :
    numEquiparting j 2 d 0 = j.choose (j / 2) / 2 := by
  have h := numEquiparting_two_mul_two (d := d) (ℓ := 0) hj
  have e : ∀ S : Finset (Fin j), ((j + S.card = d - 0 ∧ 2 * j - S.card = d) ∨
      (2 * j - S.card = d - 0 ∧ j + S.card = d)) ↔ S.card = j / 2 := by
    intro S
    have : S.card ≤ j := by simpa using Finset.card_le_univ S
    omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight e), Fintype.card_finset_len,
    Fintype.card_fin] at h
  omega

/-- Lemma 4.5(2) of arXiv:1509.02959: for `2d = 3j + 1` there are `C(j, (j+1)/2)`
non-equivalent `1`-equiparting matrices of size `2 × 4j`. -/
theorem numEquiparting_two_one {j d : ℕ} (hd : 2 * d = 3 * j + 1) :
    numEquiparting j 2 d 1 = j.choose ((j + 1) / 2) := by
  have hj : 0 < j := by omega
  have h := numEquiparting_two_mul_two (d := d) (ℓ := 1) hj
  have e : ∀ S : Finset (Fin j), ((j + S.card = d - 1 ∧ 2 * j - S.card = d) ∨
      (2 * j - S.card = d - 1 ∧ j + S.card = d)) ↔
      (S.card = (j - 1) / 2 ∨ S.card = (j + 1) / 2) := by
    intro S
    have : S.card ≤ j := by simpa using Finset.card_le_univ S
    omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight e),
    Fintype.card_subtype_or_disjoint _ _ (fun S h1 h2 x hx => by
      have a := h1 x hx; have b := h2 x hx; dsimp only at a b
      exact absurd (a.symm.trans b) (by omega)),
    Fintype.card_finset_len, Fintype.card_finset_len, Fintype.card_fin] at h
  have hs : j.choose ((j - 1) / 2) = j.choose ((j + 1) / 2) := by
    rw [← Nat.choose_symm (by omega : (j + 1) / 2 ≤ j)]
    congr 1; omega
  omega

end TopComb.GrayCode
