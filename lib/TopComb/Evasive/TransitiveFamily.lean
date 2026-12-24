module

public import TopComb.Evasive.DecisionTree
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# Families of sets with a transitive group of symmetries

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.2, p. 231.

Let a group act transitively on a finite set `ι`, and let `𝒜` be an invariant family of subsets of
`ι` that contains the empty set but not `ι`. If the number of elements of `ι` is a prime power, then
`𝒜` is evasive (`TopComb.isEvasiveFamily_of_isPretransitive`). The proof is that of the book: by
double counting, the number of members of size `k` is divisible by the prime for `0 < k < |ι|`
(`TopComb.dvd_card_filter_card_eq`), so that the sum of `(-1) ^ |S|` over all members `S` is `1`
modulo the prime, whereas this sum is `0` if `𝒜` is not evasive.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace TopComb

variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Group Γ] [MulAction Γ ι]
  {𝒜 : Finset (Finset ι)}

/-- **Double counting.** If a family of sets of size `k` is invariant under a transitive group
action on `ι`, then the number of its members times `k` is a multiple of the number of elements of
`ι`. -/
theorem card_dvd_card_mul_of_isPretransitive [MulAction.IsPretransitive Γ ι]
    (h𝒜 : ∀ (g : Γ), ∀ S ∈ 𝒜, g • S ∈ 𝒜) {k : ℕ} (hk : ∀ S ∈ 𝒜, S.card = k) :
    Fintype.card ι ∣ 𝒜.card * k := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨x₀⟩⟩
  · rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
    · simp
    · rw [← hk S hS, S.eq_empty_of_isEmpty, card_empty, mul_zero]
      exact dvd_zero _
  have hdeg : ∀ x : ι, #{S ∈ 𝒜 | x ∈ S} = #{S ∈ 𝒜 | x₀ ∈ S} := by
    intro x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x₀ x
    refine (card_nbij' (fun S => g • S) (fun S => g⁻¹ • S) ?_ ?_ ?_ ?_).symm
    · intro S hS
      rw [mem_coe, mem_filter] at hS ⊢
      exact ⟨h𝒜 g S hS.1, smul_mem_smul_finset hS.2⟩
    · intro S hS
      rw [mem_coe, mem_filter] at hS ⊢
      refine ⟨h𝒜 g⁻¹ S hS.1, ?_⟩
      rw [← inv_smul_smul g x₀]
      exact smul_mem_smul_finset hS.2
    · exact fun S _ => inv_smul_smul g S
    · exact fun S _ => smul_inv_smul g S
  refine ⟨#{S ∈ 𝒜 | x₀ ∈ S}, ?_⟩
  rw [← sum_card hdeg, sum_congr rfl hk, sum_const, smul_eq_mul]

/-- For a prime power `|ι| = p ^ t` and `0 < k < p ^ t`, the number of members of size `k` of an
invariant family is divisible by `p`. -/
theorem dvd_card_filter_card_eq [MulAction.IsPretransitive Γ ι]
    (h𝒜 : ∀ (g : Γ), ∀ S ∈ 𝒜, g • S ∈ 𝒜) {p t : ℕ} (hp : p.Prime)
    (hι : Fintype.card ι = p ^ t) {k : ℕ} (hk₀ : k ≠ 0) (hk : k < p ^ t) :
    p ∣ #{S ∈ 𝒜 | S.card = k} := by
  have h := card_dvd_card_mul_of_isPretransitive (Γ := Γ) (𝒜 := {S ∈ 𝒜 | S.card = k})
    (fun g S hS => by
      rw [mem_filter] at hS ⊢
      exact ⟨h𝒜 g S hS.1, by rw [card_smul_finset, hS.2]⟩) (fun S hS => (mem_filter.1 hS).2)
  rw [hι] at h
  by_contra hdvd
  have hco : Nat.Coprime (p ^ t) #{S ∈ 𝒜 | S.card = k} :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hdvd).pow_left t
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk₀) (hco.dvd_of_dvd_mul_left h)) (not_le.2 hk)

/-- For a prime power `|ι| = p ^ t`, the sum of `(-1) ^ |S|` over the members of an invariant family
that contains the empty set but not `ι` is `1` modulo `p`. -/
theorem dvd_sum_neg_one_pow_card_sub_one [MulAction.IsPretransitive Γ ι]
    (h𝒜 : ∀ (g : Γ), ∀ S ∈ 𝒜, g • S ∈ 𝒜) {p t : ℕ} (hp : p.Prime)
    (hι : Fintype.card ι = p ^ t) (hempty : ∅ ∈ 𝒜) (huniv : univ ∉ 𝒜) :
    (p : ℤ) ∣ ∑ S ∈ 𝒜, (-1 : ℤ) ^ S.card - 1 := by
  rw [← add_sum_erase 𝒜 _ hempty, card_empty, pow_zero, add_sub_cancel_left]
  have hmaps : ∀ S ∈ 𝒜.erase ∅, S.card ∈ Ioo 0 (p ^ t) := by
    intro S hS
    obtain ⟨hne, hS⟩ := mem_erase.1 hS
    refine mem_Ioo.2 ⟨card_pos.2 (nonempty_iff_ne_empty.2 hne), hι ▸ ?_⟩
    exact (card_lt_iff_ne_univ S).2 fun e => huniv (e ▸ hS)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine dvd_sum fun k hk => ?_
  obtain ⟨hk₀, hk⟩ := mem_Ioo.1 hk
  have e : {S ∈ 𝒜.erase ∅ | S.card = k} = {S ∈ 𝒜 | S.card = k} := by
    ext S
    rw [mem_filter, mem_filter, mem_erase]
    refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
    rintro rfl
    exact hk₀.ne' (h.2 ▸ card_empty)
  rw [sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2], sum_const, e, nsmul_eq_mul]
  exact Dvd.dvd.mul_right
    (Int.natCast_dvd_natCast.2 (dvd_card_filter_card_eq h𝒜 hp hι hk₀.ne' hk)) _

/-- **Invariant families on a set whose size is a prime power are evasive.** Let a group act
transitively on `ι`, where the number of elements of `ι` is a power of a prime. Then every invariant
family of subsets of `ι` that contains the empty set but not `ι` is evasive. -/
theorem isEvasiveFamily_of_isPretransitive [MulAction.IsPretransitive Γ ι]
    (h𝒜 : ∀ (g : Γ), ∀ S ∈ 𝒜, g • S ∈ 𝒜) {p t : ℕ} (hp : p.Prime)
    (hι : Fintype.card ι = p ^ t) (hempty : ∅ ∈ 𝒜) (huniv : univ ∉ 𝒜) :
    IsEvasiveFamily (𝒜 : Set (Finset ι)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hι ▸ pow_pos hp.pos t)
  by_contra h
  have h₁ := dvd_sum_neg_one_pow_card_sub_one h𝒜 hp hι hempty huniv
  rw [sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily h, zero_sub, Int.dvd_neg] at h₁
  exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h₁))

end TopComb
