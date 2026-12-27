module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section

/-!
# Families of `2k`-sets without an intersection of size `k`

Let `k` be a prime power and `F` a family of `2k`-subsets of a finite set with `n` elements such
that no two members have exactly `k` common elements.

* `TopComb.BorsukPartition.card_le_choose_of_forall_mem`: if all members contain a fixed element,
  then `F` has at most `(n - 1).choose (k - 1)` members.
* `TopComb.BorsukPartition.card_le_two_mul_choose`: if `n = 4k`, then `F` has at most
  `2 * (4k - 1).choose (k - 1)` members. This is the case of the theorem of P. Frankl and
  R. M. Wilson, *Intersection theorems with geometric consequences*, Combinatorica 1 (1981),
  that is stated in arXiv:math/9307229.

The proof of the first statement considers the incidence matrix `N` of the members of `F` and the
`(k - 1)`-subsets of the ground set without the fixed element. The entry of `N * Nᵀ` at `(A, B)` is
the binomial coefficient `(|A ∩ B| - 1).choose (k - 1)`. For `k = p ^ a` it is divisible by `p`
unless `k` divides `|A ∩ B|`, so `N * Nᵀ` is a nonzero multiple of the identity matrix modulo `p`.
-/

open Finset

namespace TopComb.BorsukPartition

/-! ### Binomial coefficients modulo a prime -/

/-- If the prime power `p ^ a` does not divide `m`, then `p` divides
`(m - 1).choose (p ^ a - 1)`. -/
theorem prime_dvd_choose_pred {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ^ a ∣ m) :
    p ∣ (m - 1).choose (p ^ a - 1) := by
  by_contra h
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have hq : 0 < p ^ a := pow_pos hp.pos a
  have key : m * (m - 1).choose (p ^ a - 1) = m.choose (p ^ a) * p ^ a := by
    have := Nat.add_one_mul_choose_eq (m - 1) (p ^ a - 1)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0), Nat.sub_add_cancel hq] at this
  have hcop : Nat.Coprime (p ^ a) ((m - 1).choose (p ^ a - 1)) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  exact hm (hcop.dvd_of_dvd_mul_right ⟨m.choose (p ^ a), by rw [key, mul_comm]⟩)

/-- For a prime power `p ^ a`, the binomial coefficient `(2 * p ^ a - 1).choose (p ^ a - 1)` is
not divisible by `p`. -/
theorem not_prime_dvd_choose_two_mul_pred {p : ℕ} (a : ℕ) (hp : p.Prime) :
    ¬ p ∣ (2 * p ^ a - 1).choose (p ^ a - 1) := by
  have hq : 0 < p ^ a := pow_pos hp.pos a
  have h2 : 2 * p ^ a - 1 = p ^ a + (p ^ a - 1) := by omega
  rw [h2, Nat.add_choose_eq, ← Finset.add_sum_erase _ _
    (show ((0 : ℕ), p ^ a - 1) ∈ antidiagonal (p ^ a - 1) by simp)]
  simp only [Nat.choose_zero_right, Nat.choose_self, mul_one]
  have hdvd : p ∣ ∑ x ∈ (antidiagonal (p ^ a - 1)).erase (0, p ^ a - 1),
      (p ^ a).choose x.1 * (p ^ a - 1).choose x.2 := by
    refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right (hp.dvd_choose_pow ?_ ?_) _
    · rintro h0
      refine (Finset.mem_erase.1 hx).1 (Prod.ext h0 ?_)
      have := mem_antidiagonal.1 (Finset.mem_erase.1 hx).2
      simp only at this ⊢
      omega
    · have := mem_antidiagonal.1 (Finset.mem_erase.1 hx).2
      omega
  intro h
  exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_left hdvd).1 h))

/-! ### The bound for families -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Families through a point.** Let `k` be a prime power, and let `F` be a family of
`2k`-subsets of a finite set `V` which contain a fixed element `e`. If no two members of `F` have
exactly `k` common elements, then `F` has at most `(|V| - 1).choose (k - 1)` members. This is the
form of the theorem of P. Frankl and R. M. Wilson that gives the dimensions in Remark 1 of
arXiv:math/9307229. -/
theorem card_le_choose_of_forall_mem {k : ℕ} (hk : IsPrimePow k) (e : V) (F : Finset (Finset V))
    (he : ∀ A ∈ F, e ∈ A) (hcard : ∀ A ∈ F, #A = 2 * k)
    (hF : ∀ A ∈ F, ∀ B ∈ F, #(A ∩ B) ≠ k) :
    #F ≤ (Fintype.card V - 1).choose (k - 1) := by
  obtain ⟨p, a, hp, -, rfl⟩ := (isPrimePow_nat_iff k).1 hk
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset (Finset V) := powersetCard (p ^ a - 1) (univ.erase e)
  let N : Matrix F S (ZMod p) := .of fun A T => if (T : Finset V) ⊆ A then 1 else 0
  set c : ZMod p := (((2 * p ^ a - 1).choose (p ^ a - 1) : ℕ) : ZMod p) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, ZMod.natCast_eq_zero_iff]
    exact not_prime_dvd_choose_two_mul_pred a hp
  have hN : N * N.transpose = c • (1 : Matrix F F (ZMod p)) := by
    ext A B
    have hz : (N * N.transpose) A B =
        (((#((A : Finset V) ∩ B) - 1).choose (p ^ a - 1) : ℕ) : ZMod p) := by
      have h1 : #((A : Finset V) ∩ B) - 1 = #(((A : Finset V) ∩ B).erase e) :=
        (card_erase_of_mem (mem_inter.2 ⟨he A A.2, he B B.2⟩)).symm
      rw [h1, ← card_powersetCard, Matrix.mul_apply]
      simp only [N, Matrix.of_apply, Matrix.transpose_apply, ← ite_and, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_coe_sort S
        (fun T => if T ⊆ (B : Finset V) ∧ T ⊆ (A : Finset V) then (1 : ZMod p) else 0),
        Finset.sum_boole]
      congr 2
      ext T
      simp only [S, mem_filter, mem_powersetCard, subset_erase, subset_inter_iff, subset_univ,
        true_and]
      tauto
    rw [hz, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hAB
    · rw [← hAB, inter_self, hcard A A.2, mul_one]
    · rw [mul_zero, ZMod.natCast_eq_zero_iff]
      refine prime_dvd_choose_pred hp ?_
      rintro ⟨m, hm⟩
      have hpos : 0 < #((A : Finset V) ∩ B) :=
        card_pos.2 ⟨e, mem_inter.2 ⟨he A A.2, he B B.2⟩⟩
      have hlt : #((A : Finset V) ∩ B) < 2 * p ^ a := by
        rw [← hcard A A.2]
        refine card_lt_card ⟨inter_subset_left, fun h => hAB (Subtype.ext ?_)⟩
        exact eq_of_subset_of_card_le (fun x hx => (mem_inter.1 (h hx)).2)
          (by rw [hcard A A.2, hcard B B.2])
      have hm1 : m = 1 := by
        rw [hm] at hpos hlt
        have h0 : 0 < m := Nat.pos_of_mul_pos_left hpos
        have h2 : m < 2 := by
          rw [mul_comm 2] at hlt
          exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        omega
      exact hF A A.2 B B.2 (by rw [hm, hm1, mul_one])
  have hrank : (N * N.transpose).rank = #F := by
    rw [hN, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc0),
      Matrix.rank_one, Fintype.card_coe]
  calc #F = (N * N.transpose).rank := hrank.symm
    _ ≤ N.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card S := Matrix.rank_le_card_width N
    _ = (Fintype.card V - 1).choose (p ^ a - 1) := by
      rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ e), card_univ]

/-- **The theorem of Frankl and Wilson for `2k`-subsets of a set with `4k` elements**, as stated
in arXiv:math/9307229: if `k` is a prime power and no two members of a family `F` of `2k`-subsets
of a set with `4k` elements have exactly `k` common elements, then `F` has at most
`2 * (4 * k - 1).choose (k - 1)` members. -/
theorem card_le_two_mul_choose {k : ℕ} (hk : IsPrimePow k) (hV : Fintype.card V = 4 * k)
    (F : Finset (Finset V)) (hcard : ∀ A ∈ F, #A = 2 * k)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ≠ k) :
    #F ≤ 2 * (4 * k - 1).choose (k - 1) := by
  have hk0 : 0 < k := hk.pos
  have hF' : ∀ A ∈ F, ∀ B ∈ F, #(A ∩ B) ≠ k := by
    intro A hA B hB
    by_cases hAB : A = B
    · rw [← hAB, inter_self, hcard A hA]; omega
    · exact hF A hA B hB hAB
  obtain ⟨e⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 := card_le_choose_of_forall_mem hk e (F.filter (e ∈ ·))
    (fun A hA => (mem_filter.1 hA).2) (fun A hA => hcard A (mem_filter.1 hA).1)
    (fun A hA B hB => hF' A (mem_filter.1 hA).1 B (mem_filter.1 hB).1)
  have h2 := card_le_choose_of_forall_mem hk e ((F.filter (e ∉ ·)).image compl)
    (by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      exact mem_compl.2 (mem_filter.1 hB).2)
    (by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      rw [card_compl, hV, hcard B (mem_filter.1 hB).1]; omega)
    (by
      intro A hA B hB
      obtain ⟨A, hA₁, rfl⟩ := mem_image.1 hA
      obtain ⟨B, hB₁, rfl⟩ := mem_image.1 hB
      have hA' := (mem_filter.1 hA₁).1
      have hB' := (mem_filter.1 hB₁).1
      have := hF' A hA' B hB'
      have hu := card_union_add_card_inter A B
      rw [hcard A hA', hcard B hB'] at hu
      have hle := card_le_univ (A ∪ B)
      rw [← compl_union, card_compl, hV]
      omega)
  rw [card_image_of_injective _ compl_injective] at h2
  rw [hV] at h1 h2
  have := card_filter_add_card_filter_not (s := F) (e ∈ ·)
  omega

end TopComb.BorsukPartition
