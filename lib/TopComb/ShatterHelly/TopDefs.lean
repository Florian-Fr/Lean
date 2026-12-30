module

public import TopComb.ShatterHelly.TopThin
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.Data.Fintype.Powerset

/-!
# Families of sets and their Betti numbers

Definitions for the statements about finite families `A : Fin n → Set X` of subsets of a space:
the intersections `A_S`, the family of the intersecting sets of indices, the largest size `t` of an
intersecting subfamily, the number `f_d` of intersecting `(d + 1)`-element subfamilies, the Betti
numbers `b_q(S)`, and the reduced Betti numbers of a space.

## Main definitions

* `TopComb.ShatterHelly.inter`, `TopComb.ShatterHelly.intersectingSets`,
  `TopComb.ShatterHelly.maxIntersecting`, `TopComb.ShatterHelly.intersectingCount`,
  `TopComb.ShatterHelly.bettiInter`, `TopComb.ShatterHelly.reducedBetti`.

## Main results

* `TopComb.ShatterHelly.finite_of_finite_reduced`,
  `TopComb.ShatterHelly.betti_le_reducedBetti_add_one`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace

universe u

namespace TopComb.ShatterHelly

section Family

variable {X : Type u} {n : ℕ}

/-- The intersection `A_S` of the members of a family with indices in `S`. -/
def inter (A : Fin n → Set X) (S : Finset (Fin n)) : Set X := ⋂ i ∈ S, A i

theorem mem_inter {A : Fin n → Set X} {S : Finset (Fin n)} {x : X} :
    x ∈ inter A S ↔ ∀ i ∈ S, x ∈ A i := Set.mem_iInter₂

theorem inter_anti (A : Fin n → Set X) {S T : Finset (Fin n)} (h : S ⊆ T) :
    inter A T ⊆ inter A S :=
  fun _ hx => mem_inter.2 fun i hi => mem_inter.1 hx i (h hi)

open Classical in
/-- The nonempty sets of indices whose members have a common point. -/
def intersectingSets (A : Fin n → Set X) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => S.Nonempty ∧ (inter A S).Nonempty

theorem mem_intersectingSets {A : Fin n → Set X} {S : Finset (Fin n)} :
    S ∈ intersectingSets A ↔ S.Nonempty ∧ (inter A S).Nonempty := by
  simp [intersectingSets]

/-- The largest number of members of the family with a common point, zero if all members are
empty. -/
def maxIntersecting (A : Fin n → Set X) : ℕ := (intersectingSets A).sup Finset.card

theorem card_le_maxIntersecting {A : Fin n → Set X} {S : Finset (Fin n)}
    (h : (inter A S).Nonempty) : S.card ≤ maxIntersecting A := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · exact Finset.le_sup (f := Finset.card) (mem_intersectingSets.2 ⟨hS, h⟩)

/-- If some member of the family is not empty, then the largest number of members with a common
point is attained. -/
theorem exists_card_eq_maxIntersecting {A : Fin n → Set X} (h : (intersectingSets A).Nonempty) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧ S.card = maxIntersecting A := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  exact ⟨S, (mem_intersectingSets.1 hS).1, (mem_intersectingSets.1 hS).2, h.symm⟩

open Classical in
/-- The number `f_d` of the sets of `d + 1` indices whose members have a common point. -/
def intersectingCount (A : Fin n → Set X) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) => S.card = d + 1 ∧ (inter A S).Nonempty).card

theorem intersectingCount_eq (A : Fin n → Set X) (d : ℕ) :
    intersectingCount A d = ((intersectingSets A).filter fun S => S.card = d + 1).card := by
  classical
  unfold intersectingCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_intersectingSets]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Finset.card_pos.1 (by omega), h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩
    exact ⟨h1, h2⟩

end Family

section Betti

variable (K : Type u) [Field K] {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The number `b_q(S)`, the dimension of the singular homology `H_q(A_S; K)`. -/
abbrev bettiInter (A : Fin n → Set X) (S : Finset (Fin n)) (q : ℕ) : ℕ := betti K (inter A S) q

/-- The finiteness of the numbers `b_q(S)` with `S ≠ ∅` and `|S| + q ≤ d`. -/
def FiniteLowBetti (A : Fin n → Set X) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∀ q, S.card + q ≤ d →
    Module.Finite K (fieldHomology K (inter A S) q)

variable (X)

/-- The reduced singular homology of a space with coefficients in a field. For the empty space it is
zero in all degrees. -/
abbrev reducedFieldHomology (q : ℕ) : ModuleCat.{u} K :=
  (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (TopCat.of X)

/-- The reduced Betti number of a space in degree `q`. -/
abbrev reducedBetti (q : ℕ) : ℕ := finrank K (reducedFieldHomology K X q)

/-- The homology is finite-dimensional if the reduced homology is. -/
theorem finite_of_finite_reduced (q : ℕ) [Module.Finite K (reducedFieldHomology K X q)] :
    Module.Finite K (fieldHomology K X q) :=
  ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology _ q

/-- An unreduced Betti number exceeds the reduced one by at most one. -/
theorem betti_le_reducedBetti_add_one (q : ℕ) [Module.Finite K (reducedFieldHomology K X 0)] :
    betti K X q ≤ reducedBetti K X q + 1 := by
  rcases isEmpty_or_nonempty X with h | h
  · cases q with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of K K) (TopCat.of X))
      rw [betti, Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    | succ q =>
      have e := ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of K K) q).app
        (TopCat.of X)).toLinearEquiv
      rw [show betti K X (q + 1) = reducedBetti K X (q + 1) from e.finrank_eq.symm]
      omega
  · have : Nonempty (TopCat.of X) := h
    rw [show betti K X q = reducedBetti K X q + if q = 0 then Module.finrank K K else 0 from
      ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add
        (X := TopCat.of X) (ModuleCat.of K K) q, Module.finrank_self]
    split <;> omega

end Betti

end TopComb.ShatterHelly
