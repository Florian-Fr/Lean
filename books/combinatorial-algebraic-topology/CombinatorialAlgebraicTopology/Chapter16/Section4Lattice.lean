module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
public import TopComb.SpectralSequence.Lattice

/-!
# Chapter 16, Section 4: lattices

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 16.4, pp. 285–288.

This file contains Weisner's theorem (16.15) and the inequalities for the Betti numbers of lattices,
Theorem 16.7.

For elements `u`, `v` of a poset, `intervalBetti k u v d` is the *reduced* Betti number `β_d(u, v)`,
`d ∈ ℤ`: the dimension of the reduced cohomology `H̃^d` of the order complex of the open interval
`(u, v)` with coefficients in the field `k`. For an empty interval `β_{-1} = 1`, and all other
numbers `β_d` are `0`. The sums over `y ∨ x = 1̂` are sums over the elements `y ≠ 1̂` with this
property.
-/

@[expose] public section

open TopComb TopComb.SpectralSequence CategoryTheory Module Simplicial SSet

namespace CombinatorialAlgebraicTopology

universe u w

/-- **Weisner's theorem**, display (16.15) (p. 285): for an element `x ≠ 0̂` of a finite lattice,
`μ(0̂, 1̂) = -∑ μ(0̂, a)`, with the sum over the elements `a ≠ 1̂` with `a ∨ x = 1̂`. -/
theorem display_16_15 (R : Type*) [Ring R] {P : Type*} [Lattice P] [BoundedOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] {x : P} (hx : x ≠ ⊥) :
    IncidenceAlgebra.mu R (⊥ : P) ⊤ =
      -∑ a : P with a ≠ ⊤ ∧ a ⊔ x = ⊤, IncidenceAlgebra.mu R ⊥ a := by
  have h := IncidenceAlgebra.sum_filter_sup_eq_top_mu_bot_eq_zero (𝕜 := R) hx
  rw [← Finset.add_sum_erase _ _ (a := ⊤) (by simp)] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  congr 2
  ext a
  simp

section Betti

variable (k : Type w) [Field k]

/-- **The Betti numbers of open intervals**: `β_d(u, v)` is the dimension of the reduced cohomology
of the order complex of `(u, v)`. It vanishes for `d < -1`. For an empty interval it is `1` for
`d = -1` and `0` otherwise. -/
theorem interval_betti_numbers {P : Type u} [PartialOrder P] (u v : P) :
    (∀ d, intervalBetti k u v d =
      finrank k (augCellCohomology k k (nerve (Set.Ioo u v)) d)) ∧
    (∀ d < -1, intervalBetti k u v d = 0) ∧
    (IsEmpty (Set.Ioo u v) → ∀ d, intervalBetti k u v d = if d = -1 then 1 else 0) :=
  ⟨fun _ ↦ rfl, fun _ hd ↦ intervalBetti_of_lt k u v hd, fun _ ↦ intervalBetti_of_isEmpty k u v⟩

/-- **Betti numbers and homology**: for a nonempty finite open interval the dimension of the
homology group `H_n(Δ((u, v)); k)` is `β_n(u, v)` for `n ≥ 1`, and `β_0(u, v) + 1` for `n = 0`. -/
theorem interval_betti_homology (k : Type u) [Field k] {P : Type u} [PartialOrder P] (u v : P)
    [Finite (Set.Ioo u v)] [Nonempty (Set.Ioo u v)] (n : ℕ) :
    finrank k ((nerve (Set.Ioo u v)).homology (ModuleCat.of k k) n : ModuleCat.{u} k) =
      intervalBetti k u v n + if n = 0 then 1 else 0 :=
  finrank_homology_interval k u v n

variable {P : Type u} [Lattice P] [BoundedOrder P] [Fintype P] [DecidableEq P] {x : P}

/-- **The first tableau in the proof of Theorem 16.7** (p. 288). Let `J` be the set of the elements
`a` of `P̄ = P ∖ {0̂, 1̂}` with `a ≱ x`, and let `f(a)` be the number of the elements of `P̄` less
than or equal to `a`. For `p ≥ 1` the dimension of `E_1^{p,q}` is the sum of the numbers
`β_{p+q-1}(0̂, a)` over the `a ∈ J` with `f(a) = p` and `a ∨ x = 1̂`: the other elements do not
contribute, because their links are cones with the apex `a ∨ x`. The dimension of `E_1^{0,q}` is `1`
for `q = 0` and `0` otherwise, because `P̄_{≥ x}` is a cone with the apex `x`. -/
theorem theorem_16_7_first_tableau (h₀ : x ≠ ⊥) (h₁ : x ≠ ⊤)
    [Fintype ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤))] (q : ℤ) :
    (∀ p, 1 ≤ p → finrank k (((cellFiltration k k
        (latticePivot x).filtration).spectralSequence.page 1).X (p, q)) =
      ∑ a : ↥(notAbove x : Set (Set.Ioo (⊥ : P) ⊤)) with (Nat.card (Set.Iic a.1) : ℤ) = p,
        if a.1.1 ⊔ x = ⊤ then intervalBetti k ⊥ a.1.1 (p + q - 1) else 0) ∧
    finrank k (((cellFiltration k k (latticePivot x).filtration).spectralSequence.page 1).X
      (0, q)) = if q = 0 then 1 else 0 :=
  ⟨fun _ hp ↦ finrank_latticePage_pos k x (by lia) q, finrank_latticePage_zero k x h₀ h₁ q⟩

/-- **Theorem 16.7** (pp. 287–288). Let `P` be a finite lattice and `x` an element of `P` different
from `0̂` and `1̂`, for example an atom `x ≠ 1̂`. For all `d ∈ ℤ` one has, with sums over the
elements `y ≠ 1̂` with `y ∨ x = 1̂`,

* `β_d(0̂, 1̂) ≤ ∑ β_{d-1}(0̂, y)`, display (16.22);
* display (16.23):
  `∑ (β_{d-1}(0̂, y) - β_{d-2}(0̂, y) - β_d(0̂, y))` is at most
  `β_d(0̂, 1̂) - β_{d-1}(0̂, 1̂) - β_{d+1}(0̂, 1̂)`;
* `β_d(0̂, 1̂) = ∑ β_{d-1}(0̂, y)`, if `β_{d-2}(0̂, y) = β_d(0̂, y) = 0` for all these `y`. -/
theorem theorem_16_7 (h₀ : x ≠ ⊥) (h₁ : x ≠ ⊤) (d : ℤ) :
    (intervalBetti k (⊥ : P) ⊤ d ≤
      ∑ y : P with y ≠ ⊤ ∧ y ⊔ x = ⊤, intervalBetti k ⊥ y (d - 1)) ∧
    (∑ y : P with y ≠ ⊤ ∧ y ⊔ x = ⊤, ((intervalBetti k ⊥ y (d - 1) : ℤ) -
        intervalBetti k ⊥ y (d - 2) - intervalBetti k ⊥ y d) ≤
      (intervalBetti k (⊥ : P) ⊤ d : ℤ) - intervalBetti k (⊥ : P) ⊤ (d - 1) -
        intervalBetti k (⊥ : P) ⊤ (d + 1)) ∧
    ((∀ y : P, y ≠ ⊤ → y ⊔ x = ⊤ →
        intervalBetti k ⊥ y (d - 2) = 0 ∧ intervalBetti k ⊥ y d = 0) →
      intervalBetti k (⊥ : P) ⊤ d =
        ∑ y : P with y ≠ ⊤ ∧ y ⊔ x = ⊤, intervalBetti k ⊥ y (d - 1)) :=
  ⟨intervalBetti_le_sum k h₀ h₁ d, sum_sub_le_intervalBetti_sub k h₀ h₁ d,
    intervalBetti_eq_sum k h₀ h₁ d⟩

/-- **The summand `y = 1̂` in (16.23)** (p. 288). In the Boolean lattice with two atoms let `x` be
an atom and `d = 1`. The sum over all `y` with `y ∨ x = 1̂`, including `y = 1̂`, on the left-hand
side of (16.23) is `0`, and the right-hand side is `-1`. This is the reason for the condition
`y ≠ 1̂` in `theorem_16_7`. -/
theorem display_16_23_summand_top :
    ∑ y : Bool × Bool with y ⊔ (true, false) = ⊤, ((intervalBetti k ⊥ y (1 - 1) : ℤ) -
        intervalBetti k ⊥ y (1 - 2) - intervalBetti k ⊥ y 1) = 0 ∧
    (intervalBetti k (⊥ : Bool × Bool) ⊤ 1 : ℤ) - intervalBetti k (⊥ : Bool × Bool) ⊤ (1 - 1) -
        intervalBetti k (⊥ : Bool × Bool) ⊤ (1 + 1) = -1 := by
  have hz : ∀ z : Bool × Bool, ¬ (⊥ < z ∧ z < (false, true)) := by
    simp only [lt_iff_le_not_ge]
    decide
  have hy : IsEmpty (Set.Ioo (⊥ : Bool × Bool) (false, true)) := ⟨fun z ↦ hz z.1 z.2⟩
  have hs : (Finset.univ.filter fun y : Bool × Bool ↦ y ≠ ⊤ ∧ y ⊔ (true, false) = ⊤) =
      {(false, true)} := by decide
  have hs' : (Finset.univ.filter fun y : Bool × Bool ↦ y ⊔ (true, false) = ⊤) =
      {(false, true), ⊤} := by decide
  have hy' := intervalBetti_of_isEmpty k (⊥ : Bool × Bool) (false, true)
  have hx₀ : ((true, false) : Bool × Bool) ≠ ⊥ := by decide
  have hx₁ : ((true, false) : Bool × Bool) ≠ ⊤ := by decide
  have h₀ : intervalBetti k (⊥ : Bool × Bool) ⊤ 0 = 1 := by
    rw [intervalBetti_eq_sum k hx₀ hx₁, hs, Finset.sum_singleton, hy']
    · simp
    · intro y h h'
      obtain rfl : y = (false, true) := Finset.mem_singleton.1
        (hs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩)
      rw [hy', hy']
      simp
  have hd (d : ℤ) (hd : d ≠ 0) : intervalBetti k (⊥ : Bool × Bool) ⊤ d = 0 := by
    have h := intervalBetti_le_sum k hx₀ hx₁ d
    rw [hs, Finset.sum_singleton, hy', ite_eq_right (by lia)] at h
    exact Nat.le_zero.1 h
  rw [hs', Finset.sum_pair (by decide)]
  simp only [hy', sub_self, h₀, hd 1 (by decide), hd (1 - 2) (by decide), hd (1 + 1) (by decide)]
  simp

end Betti

end CombinatorialAlgebraicTopology
