module

public import TopComb.SupersolvableGroups.NormalPComplement
public import TopComb.SupersolvableGroups.PrimeIndices
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.GroupTheory.IndexNormal

/-!
# Iwasawa's theorem on supersolvable groups

The lattice of the subgroups of a finite group `G` is *graded* if there is a function `r` on it with
`r B = r A + 1` whenever `B` covers `A`; this holds if and only if all maximal chains of subgroups
have the same length. K. Iwasawa proved that this property characterizes supersolvable groups.

## Main results

* `TopComb.isSupersolvable_iff_exists_rank`: **Iwasawa's theorem**.
* `TopComb.rank_eq_cardFactors`: the rank of a subgroup `A` is the number of the prime factors of
  its order, counted with multiplicity.

For the proof of the harder direction let `G` be a finite group with a graded subgroup lattice. By
induction the proper subgroups and the quotients of `G` by nontrivial normal subgroups are
supersolvable. Then the number of the prime factors of the index is the same for all maximal
subgroups. If `G` has a normal subgroup different from `1` and `G`, there is a maximal subgroup of
prime index, so all of them have prime index, and `TopComb.isSupersolvable_iff_prime_relIndex`
applies. If `G` is simple, the theorem of Frobenius on normal `p`-complements, for the smallest
prime number `p` that divides the order, shows that `G` has order `p`.

## References

* K. Iwasawa, *Über die endlichen Gruppen und die Verbände ihrer Untergruppen*, J. Fac. Sci. Imp.
  Univ. Tokyo 4 (1941), 171–199.
* R. Schmidt, *Subgroup Lattices of Groups*, de Gruyter, 1994.
-/

@[expose] public section

open Subgroup
open scoped ArithmeticFunction.Omega

namespace TopComb

variable {G : Type*} [Group G]

/-- Let `r` be a rank function on the lattice of the subgroups of `G`. If all covering relations
below the subgroup `B` have prime index, then `r B - r ⊥` is the number of the prime factors of the
order of `B`. -/
theorem rank_eq_of_prime_relIndex [Finite G] {r : Subgroup G → ℕ}
    (hr : ∀ A B, A ⋖ B → r B = r A + 1) (B : Subgroup G)
    (h : ∀ A C : Subgroup G, C ≤ B → A ⋖ C → (A.relIndex C).Prime) :
    r B = r ⊥ + Ω (Nat.card B) := by
  induction B using WellFoundedLT.induction with
  | ind B ih =>
    rcases eq_or_ne B ⊥ with rfl | hB
    · simp
    obtain ⟨A, -, hA⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hB)
    have hp := h A B le_rfl hA
    have hcard := relIndex_mul_relIndex ⊥ A B bot_le hA.le
    rw [relIndex_bot_left, relIndex_bot_left] at hcard
    rw [hr A B hA, ih A hA.lt fun C D hD => h C D (hD.trans hA.le), ← hcard,
      ArithmeticFunction.cardFactors_mul Nat.card_pos.ne' hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp, add_assoc]

/-- **The rank of a subgroup of a supersolvable group**: if `r` is a rank function on the lattice of
the subgroups with `r ⊥ = 0`, then `r A` is the number of the prime factors of the order of `A`,
counted with multiplicity. -/
theorem rank_eq_cardFactors [Finite G] (h : IsSupersolvable G) {r : Subgroup G → ℕ}
    (hr : ∀ A B, A ⋖ B → r B = r A + 1) (h₀ : r ⊥ = 0) (A : Subgroup G) :
    r A = Ω (Nat.card A) := by
  rw [rank_eq_of_prime_relIndex hr A fun _ _ _ => h.prime_relIndex, h₀, zero_add]

/-- In a finite supersolvable group, the number of the prime factors of the order is a rank function
on the lattice of the subgroups. -/
theorem IsSupersolvable.cardFactors_covBy [Finite G] (h : IsSupersolvable G) {A B : Subgroup G}
    (hAB : A ⋖ B) : Ω (Nat.card B) = Ω (Nat.card A) + 1 := by
  have hp := h.prime_relIndex hAB
  have hcard := relIndex_mul_relIndex ⊥ A B bot_le hAB.le
  rw [relIndex_bot_left, relIndex_bot_left] at hcard
  rw [← hcard, ArithmeticFunction.cardFactors_mul Nat.card_pos.ne' hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]

/-- A finite simple group whose proper subgroups are supersolvable is supersolvable. -/
theorem isSupersolvable_of_isSimpleGroup [Finite G] [IsSimpleGroup G]
    (h : ∀ K : Subgroup G, K ≠ ⊤ → IsSupersolvable K) : IsSupersolvable G := by
  have hne : Nat.card G ≠ 1 := Finite.one_lt_card.ne'
  let p := (Nat.card G).minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime hne⟩
  -- a simple `p`-group has order `p`
  have hpG : IsPGroup p G → IsSupersolvable G := fun hG => by
    have := isCyclic_of_prime_card (hG.isSimpleGroup_iff_card_eq.1 inferInstance)
    exact isSupersolvable_of_isCyclic
  by_cases hG : IsPGroup p G
  · exact hpG hG
  obtain ⟨U, hU, hUp, n, hn⟩ : HasNormalPComplement p G := by
    refine hasNormalPComplement_of_normalizers fun X hX hX₀ => ?_
    have hX₁ : normalizer (X : Set G) ≠ ⊤ := fun e => by
      rcases (normalizer_eq_top_iff.1 e).eq_bot_or_eq_top with e' | e'
      · exact hX₀ e'
      · rw [e'] at hX
        exact hG (hX.of_equiv topEquiv)
    exact (h _ hX₁).hasNormalPComplement fun q hq hd =>
      Nat.minFac_le_of_dvd hq.two_le (hd.trans (card_subgroup_dvd_card _))
  rcases hU.eq_bot_or_eq_top with rfl | rfl
  · exact absurd (IsPGroup.of_card (n := n) (by rw [← index_bot, hn])) hG
  · exact absurd (Nat.minFac_dvd _) (by rwa [card_top] at hUp)

/-- **Iwasawa's theorem, the harder direction**: if the lattice of the subgroups of a finite group
is graded, then the group is supersolvable. -/
theorem isSupersolvable_of_rank [Finite G] {r : Subgroup G → ℕ}
    (hr : ∀ A B, A ⋖ B → r B = r A + 1) : IsSupersolvable G := by
  induction hk : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    subst hk
    rcases subsingleton_or_nontrivial G with hs | hnt
    · exact isSupersolvable_of_subsingleton
    have hsub : ∀ K : Subgroup G, K ≠ ⊤ → IsSupersolvable K := fun K hK =>
      ih _ (lt_of_le_of_ne (card_le_card_group K) fun e => hK ((card_eq_iff_eq_top K).1 e))
        (G := K) (r := fun A => r (A.map K.subtype)) (fun A B hAB => hr _ _
          (covBy_map_subtype hAB)) rfl
    by_cases hsimple : IsSimpleGroup G
    · exact isSupersolvable_of_isSimpleGroup hsub
    -- a maximal subgroup of prime index
    obtain ⟨M₀, hM₀, hp₀⟩ : ∃ M₀ : Subgroup G, IsCoatom M₀ ∧ M₀.index.Prime := by
      obtain ⟨N, hN, h₀, h₁⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! H
        exact hsimple ⟨fun N hN => or_iff_not_imp_left.2 (H N hN)⟩
      have hs := QuotientGroup.mk'_surjective N
      have hQ : IsSupersolvable (G ⧸ N) := by
        refine ih _ ?_ (r := fun A => r (A.comap (QuotientGroup.mk' N))) (fun A B hAB => hr _ _
          (covBy_comap hs hAB)) rfl
        rw [← index_eq_card, ← card_mul_index N]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          ((one_lt_card_iff_ne_bot N).2 h₀)
      have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.2 h₁
      obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (G ⧸ N))).resolve_left
        bot_ne_top
      have hp := hQ.prime_index_of_isCoatom hM
      rw [← index_comap_of_surjective M hs] at hp
      exact ⟨_, isCoatom_of_index_prime hp, hp⟩
    -- all maximal subgroups have prime index
    have hrank : ∀ M : Subgroup G, IsCoatom M → r ⊤ = r ⊥ + Ω (Nat.card M) + 1 := fun M hM => by
      rw [hr M ⊤ hM.covBy_top, rank_eq_of_prime_relIndex hr M fun A C hC hAC => ?_]
      exact (hsub C (ne_top_of_le_ne_top hM.1 hC)).prime_index_of_isCoatom
        hAC.isCoatom_subgroupOf
    have hindex : ∀ M : Subgroup G, IsCoatom M → M.index.Prime := fun M hM => by
      rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]
      have e : ∀ X : Subgroup G, Ω (Nat.card X) + Ω X.index = Ω (Nat.card G) := fun X => by
        rw [← card_mul_index X, ArithmeticFunction.cardFactors_mul Nat.card_pos.ne'
          index_ne_zero_of_finite]
      have e₁ := e M
      have e₂ := e M₀
      rw [ArithmeticFunction.cardFactors_apply_prime hp₀] at e₂
      have e₃ := hrank M hM
      have e₄ := hrank M₀ hM₀
      omega
    refine isSupersolvable_of_prime_relIndex fun A B hAB => ?_
    rcases eq_or_ne B ⊤ with rfl | hB
    · rw [relIndex_top_right]
      exact hindex A (covBy_top_iff.1 hAB)
    · exact (hsub B hB).prime_index_of_isCoatom hAB.isCoatom_subgroupOf

/-- **Iwasawa's theorem.** A finite group is supersolvable if and only if the lattice of its
subgroups is graded: there is a function `r` with `r B = r A + 1` for all subgroups `A < B` without
a subgroup strictly between them. -/
theorem isSupersolvable_iff_exists_rank [Finite G] :
    IsSupersolvable G ↔ ∃ r : Subgroup G → ℕ, ∀ A B, A ⋖ B → r B = r A + 1 :=
  ⟨fun h => ⟨fun A => Ω (Nat.card A), fun _ _ => h.cardFactors_covBy⟩,
    fun ⟨_, hr⟩ => isSupersolvable_of_rank hr⟩

end TopComb
