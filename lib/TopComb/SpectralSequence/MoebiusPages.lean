module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.SpectralSequence.NerveCells

/-!
# The Möbius function and the pages of a spectral sequence

Let `C` be a finite acyclic category with an initial object `s` and a terminal object `t ≠ s`. If a
spectral sequence converges to the cohomology of the nerve of `C ∖ {s, t}`, then the Euler
characteristic of each of its pages gives the value of the Möbius function of `C` at the arrow
`s ⟶ t`.

* `TopComb.trispEulerChar_nerve_eq_finsum`: the Euler characteristic of the nerve of a finite
  acyclic category as an alternating sum over the dimensions.
* `TopComb.moebius_eq_bigradedEulerChar_page`: `μ(s ⟶ t) = ∑ (-1)^{p+q} rk E_n^{p,q} - 1`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Proposition 16.5.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Simplicial SSet

universe u v w

namespace TopComb

open AcyclicCat

/-- The Euler characteristic of the nerve of a finite acyclic category is the alternating sum of the
numbers of nondegenerate simplices. -/
theorem trispEulerChar_nerve_eq_finsum (C : Type u) [Category.{v} C] [IsAcyclicCat C] [Finite C]
    [∀ x y : C, Finite (x ⟶ y)] : trispEulerChar (nerve C) =
      ∑ᶠ m : ℕ, ((m : ℤ).negOnePow : ℤ) * Nat.card ((nerve C).nonDegenerate m) := by
  let _ (n) := Fintype.ofFinite ((nerve C).nonDegenerate n)
  refine (finsum_bd_eq fun σ : Bd C ↦ (-1 : ℤ) ^ σ.dim).trans ?_
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (Nat.card C))]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    refine (Finset.sum_const ((-1 : ℤ) ^ n)).trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm, Int.negOnePow_def]
    simp
  · refine Function.support_subset_iff'.2 fun n hn ↦ ?_
    have : IsEmpty ((nerve C).nonDegenerate n) := ⟨fun s ↦
      hn (Finset.mem_coe.2 (Finset.mem_range.2 (lt_card_of_nonDegenerate s)))⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]

/-- **The Möbius function from a page of a spectral sequence.** Let `C` be a finite acyclic category
with an initial object `s` and a terminal object `t ≠ s`. If a spectral sequence converges to the
cohomology of the nerve of `C ∖ {s, t}`, then `μ(s ⟶ t) = ∑ (-1)^{p+q} rk E_n^{p,q} - 1` for every
page `E_n` with finitely generated entries, only finitely many of which have positive rank. -/
theorem moebius_eq_bigradedEulerChar_page {C : Type u} [Category.{v} C] [IsAcyclicCat C] [Finite C]
    [∀ x y : C, Finite (x ⟶ y)] {s t : C} (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t)
    (hst : s ≠ t) (R : Type w) [Ring R] [Nontrivial R] [IsNoetherianRing R]
    [HasRankNullity.{max u v w} R] {r₀ : ℤ}
    {E : CohomologicalSpectralSequence (ModuleCat.{max u v w} R) r₀} {a b : ℤ}
    (h : SpectralSequence.Convergence E
      (fun d ↦ cellCohomology R (nerve (Deletion C {s, t})) d) a b) (n : ℤ) (hn : r₀ ≤ n)
    (hE : ∀ i, Module.Finite R ((E.page n hn).X i))
    (hE' : (GradedObject.finrankSupport (E.page n hn).X).Finite) :
    moebius ℤ C (ht.from s) = SpectralSequence.bigradedEulerChar (E.page n hn).X - 1 := by
  have : Finite (Deletion C {s, t}) := Finite.of_injective (fun a ↦ a.obj) fun _ _ h ↦
    ObjectProperty.FullSubcategory.ext h
  have (x y : Deletion C {s, t}) : Finite (x ⟶ y) :=
    Finite.of_injective (fun f ↦ f.hom) fun _ _ h ↦ ObjectProperty.hom_ext _ h
  have := finite_nerve_of_isAcyclicCat (Deletion C {s, t})
  rw [moebius_eq_reducedTrispEulerChar hs ht hst, reducedTrispEulerChar,
    trispEulerChar_nerve_eq_finsum, bigradedEulerChar_page_of_convergence R h n hn hE hE']

end TopComb
