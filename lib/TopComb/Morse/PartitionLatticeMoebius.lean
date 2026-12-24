module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.Morse.PartitionLattice

/-!
# The Möbius function of the partition lattice

For a finite set `V` with `n ≥ 1` points, the value of the Möbius function of the lattice of the
partitions of `V` at the pair `(⊥, ⊤)` is `(-1) ^ (n - 1) * (n - 1)!`
(`TopComb.mu_bot_top_setoid`). By Hall's theorem this value is the reduced Euler characteristic of
the order complex of the proper part, and the Euler characteristic is the sum of the signs of the
critical chains of the matching of `TopComb.Morse.PartitionLattice`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.18, pp. 195–197, and
  Section 10.4 for Hall's theorem.
-/

@[expose] public section

open Set TauCeti.SetLike TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Nat

namespace TopComb

variable {V : Type*} [Finite V] {m : ℕ}

/-- The Euler characteristic of the order complex of the proper part of the partition lattice of a
set with `n = m + 3` points is `1 + (-1) ^ (n - 1) * (n - 1)!`. -/
theorem eulerChar_orderComplex_properPartition (hV : Nat.card V = m + 3) :
    (orderComplex (ProperPartition V)).eulerChar = 1 + (-1) ^ m * ((m + 2)! : ℤ) := by
  classical
  obtain ⟨v⟩ : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  let v₀ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex :=
    ⟨{splitVertex hV v}, mem_orderComplex_iff.2 ⟨Finset.singleton_nonempty _, by
      rw [Finset.coe_singleton]
      exact Set.subsingleton_singleton.isChain⟩⟩
  let M := partitionChainMatching v
  have hv₀ : v₀ ∈ M.critical := (mem_critical_partitionChainMatching hV).2 (.inl rfl)
  let e := criticalChainEquiv hV v (v₀ := v₀) rfl
  have := Fintype.ofFinite (Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex)
  rw [AbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def,
    finsum_eq_sum_of_fintype, M.sum_eq_sum_critical _ fun σ hσ => ?_]
  · have h : (Finset.univ.filter (· ∈ M.critical)) = insert v₀
        (Finset.univ.filter fun σ => σ ∈ M.critical ∧ σ ≠ v₀) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hσ : σ = v₀
      · simp only [hσ, hv₀, true_or]
      · simp only [hσ, false_or, ne_eq, not_false_iff, and_true]
    have hcard : (Finset.univ.filter fun σ => σ ∈ M.critical ∧ σ ≠ v₀).card = (m + 2)! := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← natCard_pointedWords hV v]
      exact (Nat.card_congr e).symm
    rw [h, Finset.sum_insert (by simp), Finset.sum_congr rfl (g := fun _ => (-1 : ℤ) ^ m)
      fun σ hσ => ?_, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
    · exact congrArg (· + _) (by rw [Finset.card_singleton]; norm_num)
    · obtain ⟨w, hw⟩ := e.surjective ⟨σ, (Finset.mem_filter.1 hσ).2⟩
      have : flagChain w.1 = σ.1 := congrArg (fun σ => σ.1.1) hw
      rw [← this, card_flagChain]
      ring
  · obtain ⟨x, hx, hxσ⟩ := mem_lower_partitionChainMatching.1 hσ
    rw [coe_up_partitionChainMatching hx hxσ, Finset.card_insert_of_notMem hxσ]
    ring

/-- A set with three points has three partitions different from `⊥` and `⊤`. No two of them are
comparable, so that the order complex consists of three points. -/
theorem natCard_properPartition_of_card_eq_three (hV : Nat.card V = 3) :
    Nat.card (ProperPartition V) = 3 := by
  have hsub : ∀ σ : Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex,
      σ.1.card = 1 := fun σ => le_antisymm
    (card_le_of_isChain_properPartition hV (mem_orderComplex_iff.1 σ.2).2)
    (Finset.card_pos.2 (mem_orderComplex_iff.1 σ.2).1)
  have h := eulerChar_orderComplex_properPartition (m := 0) hV
  have := Fintype.ofFinite (Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex)
  rw [AbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def,
    finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun σ _ => by rw [hsub σ]] at h
  have h₃ : Nat.card (Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex) =
      3 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have h : ((Fintype.card (Face
        (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex) : ℕ) : ℤ) = 3 := by
      simpa using h
    exact_mod_cast h
  let f : ProperPartition V →
      Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex := fun r =>
    ⟨{r}, mem_orderComplex_iff.2 ⟨Finset.singleton_nonempty r, by
      rw [Finset.coe_singleton]
      exact Set.subsingleton_singleton.isChain⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun r s h => ?_, fun σ => ?_⟩)).trans h₃
  · exact Finset.singleton_injective (congrArg Subtype.val h)
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (hsub σ)
    exact ⟨r, Subtype.ext hr.symm⟩

/-- **The Möbius function of the partition lattice**: for a set `V` with `n ≥ 1` points,
`μ ⊥ ⊤ = (-1) ^ (n - 1) * (n - 1)!`. -/
theorem mu_bot_top_setoid (k : Type*) [Ring k] [LocallyFiniteOrder (Setoid V)]
    [DecidableEq (Setoid V)] : IncidenceAlgebra.mu k (⊥ : Setoid V) ⊤ =
      (-1) ^ (Nat.card V - 1) * ((Nat.card V - 1)! : k) := by
  rcases Nat.lt_or_ge (Nat.card V) 2 with h | h
  · have : Subsingleton V := Finite.card_le_one_iff_subsingleton.1 (by omega)
    have e : (⊥ : Setoid V) = ⊤ := Setoid.ext fun x y => iff_of_true (Subsingleton.elim x y) trivial
    rw [e, IncidenceAlgebra.mu_self, show Nat.card V - 1 = 0 by omega]
    simp
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 h
  have : Nontrivial (Setoid V) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    refine ⟨⊥, ⊤, fun e => hxy ?_⟩
    have : (⊥ : Setoid V) x y := e ▸ trivial
    exact this
  rw [AcyclicCat.mu_bot_top_eq_reducedEulerChar,
    AbstractSimplicialComplex.reducedEulerChar_eq_sub_one]
  rcases h.eq_or_lt with h | h
  · have : IsEmpty (ProperPartition V) := isEmpty_properPartition_iff.2 h.ge
    have : IsEmpty (Face (orderComplex (ProperPartition V)).toPreAbstractSimplicialComplex) :=
      ⟨fun σ => by
        obtain ⟨x, -⟩ := (mem_orderComplex_iff.1 σ.2).1
        exact isEmptyElim x⟩
    have h₀ : (orderComplex (ProperPartition V)).eulerChar = 0 := by
      rw [AbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def,
        finsum_of_isEmpty]
    rw [h₀, ← h]
    simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h
    rw [eulerChar_orderComplex_properPartition hm, hm, add_sub_cancel_left]
    push_cast
    rw [pow_add]
    simp

end TopComb
