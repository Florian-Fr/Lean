module

public import TopComb.CoxeterCatalan.AbsolutePoset
public import TopComb.NoncrossingPartitions.AbsoluteOrder
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Noncrossing partitions of type A

The symmetric group on `Fin n` is a Coxeter group whose simple reflections are the transpositions of
adjacent elements. Its reflections are all transpositions. Hence the absolute order of this Coxeter
group is the absolute order of the symmetric group, and the noncrossing partitions of type `A` are
the noncrossing partitions of an `n`-element set.

* `TopComb.CoxeterCatalan.isReflection_permCoxeterSystem_iff`: the reflections are the
  transpositions.
* `TopComb.CoxeterCatalan.reflectionLength_permCoxeterSystem`: the reflection length is `n` minus
  the number of the cycles.
* `TopComb.CoxeterCatalan.absolutePosetPermOrderIso`: the comparison of the absolute orders.
* `TopComb.CoxeterCatalan.nonempty_orderIso_noncrossingPartition`: **the interval `[1, c]` for the
  product `c` of all adjacent transpositions in any order is isomorphic to the lattice of the
  noncrossing partitions of `n` elements** (P. Biane; T. Brady).
* `TopComb.CoxeterCatalan.card_Iic_permCoxeterSystem`: it has `catalan n` elements.

## References

* P. Biane, *Some properties of crossings and partitions*, Discrete Math. 175 (1997), 41–53.
* T. Brady, *A partial order on the symmetric group and new K(π, 1)'s for the braid groups*,
  Adv. Math. 161 (2001), 20–40.
-/

@[expose] public section

open Set TauCeti TauCeti.BraidGroup Equiv

namespace TopComb.CoxeterCatalan

variable {n : ℕ}

/-- **The reflections of the symmetric group** are the transpositions. -/
theorem isReflection_permCoxeterSystem_iff {t : Perm (Fin n)} :
    (permCoxeterSystem n).IsReflection t ↔ t.IsSwap := by
  have hs (i : Fin (n - 1)) : strand i ≠ strandSucc i := fun h => by
    have := congrArg Fin.val h
    rw [val_strand, val_strandSucc] at this
    omega
  constructor
  · rintro ⟨w, i, rfl⟩
    rw [permCoxeterSystem_simple, transposition_eq_swap, Equiv.mul_swap_eq_swap_mul,
      mul_inv_cancel_right]
    exact ⟨_, _, w.injective.ne (hs i), rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    have hn : 0 < n - 1 := by
      have := Fin.val_ne_of_ne hxy
      omega
    obtain ⟨w, hw⟩ := isConj_iff.1 (Perm.isConj_swap (hs ⟨0, hn⟩) hxy)
    exact ⟨w, ⟨0, hn⟩, by rw [permCoxeterSystem_simple, transposition_eq_swap, hw]⟩

/-- **The reflection length of a permutation** is the number of the elements minus the number of the
cycles. -/
theorem reflectionLength_permCoxeterSystem (σ : Perm (Fin n)) :
    reflectionLength (permCoxeterSystem n) σ = absoluteLength σ := by
  rw [reflectionLength, Monoid.setWordLength_def]
  refine Eq.trans (congrArg sInf (Set.ext fun m => ?_)) (isLeast_absoluteLength σ).csInf_eq
  simp only [Monoid.IsWordOver, mem_ofPred_eq, isReflection_permCoxeterSystem_iff, and_assoc]

/-- The absolute order of the Coxeter group of type `A` is the absolute order of the symmetric
group. -/
noncomputable def absolutePosetPermOrderIso (n : ℕ) :
    AbsolutePoset (permCoxeterSystem n) ≃o AbsoluteOrder (Fin n) where
  toEquiv := AbsolutePoset.val.trans AbsoluteOrder.of
  map_rel_iff' {σ τ} := by
    rw [AbsolutePoset.le_iff, reflectionLength_permCoxeterSystem,
      reflectionLength_permCoxeterSystem, reflectionLength_permCoxeterSystem]
    exact AbsoluteOrder.le_iff

/-- The comparison of the intervals `[1, c]`. -/
noncomputable def iicPermOrderIso (c : Perm (Fin n)) :
    Iic (AbsolutePoset.of (permCoxeterSystem n) c) ≃o Iic (AbsoluteOrder.of c) :=
  RelIso.mk ((absolutePosetPermOrderIso n).toEquiv.subtypeEquiv fun _ =>
      (absolutePosetPermOrderIso n).map_rel_iff.symm)
    fun {a b} => (absolutePosetPermOrderIso n).map_rel_iff (a := a.1) (b := b.1)

section

variable {ω : List (Fin (n - 1))}

/-- Every two elements are in the same cycle of the product of all adjacent transpositions. -/
theorem sameCycle_wordProd (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) (x y : Fin n) :
    ((permCoxeterSystem n).wordProd ω).SameCycle x y :=
  sameCycle_wordProd_permCoxeterSystem ((List.perm_ext_iff_of_nodup hω (List.nodup_finRange _)).2
    fun i => ⟨fun _ => List.mem_finRange i, fun _ => hω' i⟩) x y

/-- **The noncrossing partitions of type `A`.** Let `c` be the product of all adjacent
transpositions of `Fin n` in any order. The interval `[1, c]` of the absolute order is isomorphic to
the lattice of the noncrossing partitions of `n` elements. (P. Biane; T. Brady.) -/
theorem nonempty_orderIso_noncrossingPartition (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) :
    Nonempty (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)) ≃o
      Iic (AbsolutePoset.of (permCoxeterSystem n) ((permCoxeterSystem n).wordProd ω))) :=
  let ⟨φ⟩ := AbsoluteOrder.nonempty_orderIso_Iic (Nat.card_fin n) (sameCycle_wordProd hω hω')
  ⟨φ.trans (iicPermOrderIso _).symm⟩

/-- **The Catalan numbers** count the noncrossing partitions of type `A`. -/
theorem card_Iic_permCoxeterSystem (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) :
    Nat.card (Iic (AbsolutePoset.of (permCoxeterSystem n) ((permCoxeterSystem n).wordProd ω))) =
      catalan n := by
  rw [Nat.card_congr (iicPermOrderIso _).toEquiv]
  exact AbsoluteOrder.card_Iic_eq_catalan (Nat.card_fin n) (sameCycle_wordProd hω hω')

end

end TopComb.CoxeterCatalan
