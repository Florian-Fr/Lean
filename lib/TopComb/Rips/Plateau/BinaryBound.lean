module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The number `κ_bin(N)`

For `N ≥ 1` let `s₂(N)` be the number of ones in the binary expansion of `N`. The bound for the
Stiefel–Whitney height of the space of inscribed regular simplices in Proposition 5.2 of S. Lim,
F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355,
uses the number

`κ_bin(N) = min ({N} ∪ {j : N - s₂(N) < j < N, C(N - 1, j) ≡ 1 mod 2})`.

* `binaryOnes`, `kappaBin`: the definitions; `kappaBin_spec`, `kappaBin_le`;
* `kappaBin_two_pow`: `κ_bin(2ᵃ) = 2ᵃ`, and `kappaBin_eq_self_iff`: `κ_bin(N) = N` if and only if
  `N` is a power of two;
* `binaryOnes_le_card_orbits`: a Sylow 2-subgroup of the group of the permutations of `N` points
  has at least `s₂(N)` orbits, since `N` is the sum of the lengths of the orbits, which are powers
  of two.
-/

@[expose] public section

open MulAction

namespace TopComb.Rips.Plateau

/-- The number `s₂(N)` of ones in the binary expansion of `N`. -/
def binaryOnes (N : ℕ) : ℕ := (Nat.digits 2 N).count 1

/-- The number `κ_bin(N) = min ({N} ∪ {j : N - s₂(N) < j < N, C(N - 1, j) ≡ 1 mod 2})` of
arXiv:2612.10355, Section 5. -/
noncomputable def kappaBin (N : ℕ) : ℕ :=
  sInf ({N} ∪ {j | N - binaryOnes N < j ∧ j < N ∧ (N - 1).choose j ≡ 1 [MOD 2]})

/-! ### Sums of binary digits -/

theorem binaryOnes_eq_sum (N : ℕ) : binaryOnes N = (Nat.digits 2 N).sum := by
  have h : ∀ l : List ℕ, (∀ d ∈ l, d < 2) → l.count 1 = l.sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      have ha := hl a List.mem_cons_self
      rw [List.count_cons, List.sum_cons, ih fun d hd => hl d (List.mem_cons_of_mem a hd)]
      interval_cases a <;> simp [add_comm]
  exact h _ fun d hd => Nat.digits_lt_base one_lt_two hd

theorem binaryOnes_le (n : ℕ) : binaryOnes n ≤ n :=
  (binaryOnes_eq_sum n).trans_le (Nat.digit_sum_le 2 n)

@[simp] theorem binaryOnes_zero : binaryOnes 0 = 0 := by simp [binaryOnes]

/-- The recursion for the last binary digit. -/
theorem binaryOnes_eq (n : ℕ) : binaryOnes n = n % 2 + binaryOnes (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [binaryOnes_eq_sum, binaryOnes_eq_sum, Nat.digits_def' one_lt_two hn, List.sum_cons]

private theorem binaryOnes_add_aux (a b : ℕ) :
    binaryOnes (a + b) ≤ binaryOnes a + binaryOnes b ∧
      binaryOnes (a + b + 1) ≤ binaryOnes a + binaryOnes b + 1 := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · refine ⟨by simp, ?_⟩
      rw [zero_add, binaryOnes_zero, zero_add]
      induction b using Nat.strong_induction_on with
      | _ b ihb =>
        have h1 := binaryOnes_eq b
        have h2 := binaryOnes_eq (b + 1)
        rcases Nat.mod_two_eq_zero_or_one b with h | h
        · rw [show (b + 1) / 2 = b / 2 by omega] at h2
          omega
        · rw [show (b + 1) / 2 = b / 2 + 1 by omega] at h2
          have := ihb (b / 2) (by omega)
          omega
    · obtain ⟨h1, h2⟩ := ih (a / 2) (by omega) (b / 2)
      have ha' := binaryOnes_eq a
      have hb' := binaryOnes_eq b
      have h3 := binaryOnes_eq (a + b)
      have h4 := binaryOnes_eq (a + b + 1)
      rcases Nat.mod_two_eq_zero_or_one a with h5 | h5 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h6 | h6
      · rw [show (a + b) / 2 = a / 2 + b / 2 by omega] at h3
        rw [show (a + b + 1) / 2 = a / 2 + b / 2 by omega] at h4
        omega
      · rw [show (a + b) / 2 = a / 2 + b / 2 by omega] at h3
        rw [show (a + b + 1) / 2 = a / 2 + b / 2 + 1 by omega] at h4
        omega
      · rw [show (a + b) / 2 = a / 2 + b / 2 by omega] at h3
        rw [show (a + b + 1) / 2 = a / 2 + b / 2 + 1 by omega] at h4
        omega
      · rw [show (a + b) / 2 = a / 2 + b / 2 + 1 by omega] at h3
        rw [show (a + b + 1) / 2 = a / 2 + b / 2 + 1 by omega] at h4
        omega

/-- The number of ones is subadditive. -/
theorem binaryOnes_add_le (a b : ℕ) : binaryOnes (a + b) ≤ binaryOnes a + binaryOnes b :=
  (binaryOnes_add_aux a b).1

@[simp] theorem binaryOnes_two_pow (a : ℕ) : binaryOnes (2 ^ a) = 1 := by
  induction a with
  | zero => simp [binaryOnes]
  | succ a ih => rw [binaryOnes_eq, pow_succ, Nat.mul_mod_left, Nat.mul_div_left _ two_pos, ih]

theorem binaryOnes_pos {n : ℕ} (hn : 0 < n) : 0 < binaryOnes n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hd := binaryOnes_eq n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := ih (n / 2) (by omega) (by omega)
      omega
    · omega

theorem binaryOnes_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    binaryOnes (∑ i ∈ s, f i) ≤ ∑ i ∈ s, binaryOnes (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (binaryOnes_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A sum of `t` powers of two has at most `t` ones in its binary expansion. -/
theorem binaryOnes_sum_two_pow_le {α : Type*} [Fintype α] (f : α → ℕ) (hf : ∀ i, ∃ k, f i = 2 ^ k) :
    binaryOnes (∑ i, f i) ≤ Fintype.card α := by
  refine (binaryOnes_sum_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun i _ => by obtain ⟨k, hk⟩ := hf i; rw [hk, binaryOnes_two_pow],
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- The only numbers with one binary digit equal to one are the powers of two. -/
theorem binaryOnes_eq_one_iff {n : ℕ} : binaryOnes n = 1 ↔ ∃ a, n = 2 ^ a := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ha ▸ binaryOnes_two_pow a⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h
    have hd := binaryOnes_eq n
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · obtain ⟨a, ha⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨a + 1, by rw [pow_succ]; omega⟩
    · rcases Nat.eq_zero_or_pos (n / 2) with h1 | h1
      · exact ⟨0, by rw [pow_zero]; omega⟩
      · have := binaryOnes_pos h1
        omega

/-! ### The number `κ_bin` -/

theorem kappaBin_mem (N : ℕ) :
    kappaBin N ∈
      ({N} ∪ {j | N - binaryOnes N < j ∧ j < N ∧ (N - 1).choose j ≡ 1 [MOD 2]} : Set ℕ) :=
  Nat.sInf_mem ⟨N, Or.inl rfl⟩

theorem kappaBin_le_self (N : ℕ) : kappaBin N ≤ N := Nat.sInf_le (Or.inl rfl)

theorem kappaBin_le {N j : ℕ} (h1 : N - binaryOnes N < j) (h2 : j < N)
    (h3 : (N - 1).choose j ≡ 1 [MOD 2]) : kappaBin N ≤ j := Nat.sInf_le (Or.inr ⟨h1, h2, h3⟩)

/-- Either `κ_bin(N) = N`, or `κ_bin(N)` is a number `j` with `N - s₂(N) < j < N` and odd
`C(N - 1, j)`. -/
theorem kappaBin_spec (N : ℕ) : kappaBin N = N ∨
    N - binaryOnes N < kappaBin N ∧ kappaBin N < N ∧ Odd ((N - 1).choose (kappaBin N)) :=
  (kappaBin_mem N).imp id fun h => ⟨h.1, h.2.1, Nat.odd_iff.2 h.2.2⟩

theorem lt_kappaBin {N : ℕ} (hN : 0 < N) : N - binaryOnes N < kappaBin N := by
  rcases kappaBin_spec N with h | h
  · rw [h]
    exact Nat.sub_lt hN (binaryOnes_pos hN)
  · exact h.1

theorem kappaBin_pos {N : ℕ} (hN : 0 < N) : 0 < kappaBin N :=
  (Nat.zero_le _).trans_lt (lt_kappaBin hN)

/-- `κ_bin(2ᵃ) = 2ᵃ`. -/
theorem kappaBin_two_pow (a : ℕ) : kappaBin (2 ^ a) = 2 ^ a := by
  have h1 := lt_kappaBin (N := 2 ^ a) (by positivity)
  rw [binaryOnes_two_pow] at h1
  exact le_antisymm (kappaBin_le_self _) (by omega)

/-- `κ_bin(N) = N` if and only if `N` is a power of two. -/
theorem kappaBin_eq_self_iff {N : ℕ} (hN : 0 < N) : kappaBin N = N ↔ ∃ a, N = 2 ^ a := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ha ▸ kappaBin_two_pow a⟩
  by_contra hc
  have h1 := binaryOnes_pos hN
  have h0 := binaryOnes_le N
  have h2 : binaryOnes N ≠ 1 := fun h => hc (binaryOnes_eq_one_iff.1 h)
  have h3 := kappaBin_le (N := N) (j := N - 1) (by omega) (by omega) (by rw [Nat.choose_self])
  omega

/-! ### Orbits of a Sylow 2-subgroup -/

/-- **The number of orbits of a 2-group on `N` points is at least `s₂(N)`.** -/
theorem binaryOnes_le_card_orbits {G α : Type*} [Group G] (hG : IsPGroup 2 G)
    [MulAction G α] [Fintype α] [Fintype (orbitRel.Quotient G α)] :
    binaryOnes (Fintype.card α) ≤ Fintype.card (orbitRel.Quotient G α) := by
  classical
  have h : Fintype.card α = ∑ ω : orbitRel.Quotient G α, Nat.card ω.orbit := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (selfEquivSigmaOrbits' G α), Nat.card_sigma]
  rw [h]
  refine binaryOnes_sum_two_pow_le _ fun ω => ?_
  induction ω using Quotient.inductionOn with
  | h x =>
    obtain ⟨n, hn⟩ := hG.card_orbit x
    exact ⟨n, (congrArg (fun s : Set α => Nat.card s) (orbitRel.Quotient.orbit_mk x)).trans hn⟩

/-! ### Values -/

/-- A value of `κ_bin` from the two conditions on the minimum. -/
theorem kappaBin_eq {N j : ℕ} (h1 : N - binaryOnes N < j) (h2 : j < N) (h3 : Odd ((N - 1).choose j))
    (h4 : ∀ i, N - binaryOnes N < i → i < j → ¬ Odd ((N - 1).choose i)) : kappaBin N = j := by
  refine le_antisymm (kappaBin_le h1 h2 (Nat.odd_iff.1 h3)) (not_lt.1 fun h => ?_)
  rcases kappaBin_spec N with h5 | h5
  · omega
  · exact h4 _ h5.1 h h5.2.2

theorem kappaBin_three : kappaBin 3 = 2 :=
  kappaBin_eq (by decide +kernel) (by decide) (by decide) fun i h1 h2 =>
    absurd h1 (by have : binaryOnes 3 = 2 := by decide +kernel
                  omega)

theorem kappaBin_four : kappaBin 4 = 4 := kappaBin_two_pow 2

theorem kappaBin_five : kappaBin 5 = 4 :=
  kappaBin_eq (by decide +kernel) (by decide) (by decide) fun i h1 h2 =>
    absurd h1 (by have : binaryOnes 5 = 2 := by decide +kernel
                  omega)

theorem kappaBin_six : kappaBin 6 = 5 :=
  kappaBin_eq (by decide +kernel) (by decide) (by decide) fun i h1 h2 =>
    absurd h1 (by have : binaryOnes 6 = 2 := by decide +kernel
                  omega)

theorem kappaBin_nine : kappaBin 9 = 8 :=
  kappaBin_eq (by decide +kernel) (by decide) (by decide) fun i h1 h2 =>
    absurd h1 (by have : binaryOnes 9 = 2 := by decide +kernel
                  omega)

end TopComb.Rips.Plateau
