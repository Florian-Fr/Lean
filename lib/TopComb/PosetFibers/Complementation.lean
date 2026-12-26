module

public import TopComb.Evasive.Lattice
public import TopComb.Nerve.FiniteSubcomplexes
public import TopComb.PosetFibers.WedgeSuspension

/-!
# The homotopy complementation formula for lattices

Let `L` be a finite lattice, `z` an element different from `0` and `1`, and `Co(z)` the set of the
complements of `z`. Let `L̄ = L ∖ {0, 1}`.

* `TopComb.contractibleSpace_fullSub_diff_isCompl`: the order complex of `L̄ ∖ Co(z)` is
  contractible.
* `TopComb.nonempty_homotopyEquiv_wedge_isCompl`: if `Co(z)` is an antichain, then `Δ(L̄)` is
  homotopy equivalent to the wedge, over `y ∈ Co(z)`, of the suspensions of the joins
  `Δ(0, y) * Δ(y, 1)`.
* `TopComb.contractibleSpace_fullSub_of_forall_not_isCompl`: if `z` has no complement, then `Δ(L̄)`
  is contractible.

The corresponding formula for the Möbius function is Crapo's complementation theorem, see
`TopComb.mu_bot_top_eq_sum_isCompl`.

## References

* A. Björner, J. W. Walker, *A homotopy complementation formula for partially ordered sets*,
  European J. Combin. 4 (1983), 11–19.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

universe u

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

variable {L : Type u} [Lattice L] [BoundedOrder L] [Finite L] {z : L}

/-- **Removing the complements of an element** (A. Björner, J. W. Walker, *A homotopy
complementation formula for partially ordered sets*). Let `z` be an element of a finite lattice,
different from `0` and `1`. The order complex of the elements that are different from `0` and `1`
and are no complements of `z` is contractible. -/
theorem contractibleSpace_fullSub_diff_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤) :
    ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]) := by
  classical
  have h := isNonevasive_fullSub_of_sup_eq_top (B := {y | IsCompl z y}) hbot htop
    (fun _ hy => hy) fun _ hy => hy.sup_eq_top
  rw [show {y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y} =
    {y | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ {y | IsCompl z y}} from Set.ext fun y => and_assoc]
  exact contractibleSpace_poly_of_collapsible h.collapsible

/-- **Lattices with an element without complements** (A. Björner, J. W. Walker). If an element of
a finite lattice, different from `0` and `1`, has no complement, then the order complex of the
lattice without `0` and `1` is contractible. -/
theorem contractibleSpace_fullSub_of_forall_not_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (h : ∀ y, ¬ IsCompl z y) : ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}]) := by
  classical
  exact contractibleSpace_poly_of_collapsible
    (isNonevasive_fullSub_of_forall_not_isCompl hbot htop h).collapsible

/-- **The homotopy complementation formula** (A. Björner, J. W. Walker, *A homotopy complementation
formula for partially ordered sets*). Let `z` be an element of a finite lattice, different from `0`
and `1`, such that the complements of `z` form an antichain. The order complex of the lattice
without `0` and `1` is homotopy equivalent to the wedge, over all complements `y` of `z`, of the
suspensions of the joins of the order complexes of the open intervals `(0, y)` and `(y, 1)`. -/
theorem nonempty_homotopyEquiv_wedge_isCompl [DecidableEq L] (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (hanti : IsAntichain (· ≤ ·) {y | IsCompl z y}) :
    Nonempty (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}] ≃ₕ Poly (onePointWedge.{u}
      (fun y : {y | IsCompl z y} => suspension ((Δ[Set.Ioo ⊥ y.1]).join Δ[Set.Ioo y.1 ⊤]))
        fun _ => Sum.inr true)) := by
  have hc := contractibleSpace_fullSub_diff_isCompl hbot htop
  have hne (y : L) (hy : IsCompl z y) : y ≠ ⊥ ∧ y ≠ ⊤ :=
    ⟨fun h => htop (eq_top_of_isCompl_bot (h ▸ hy)), fun h => hbot (eq_bot_of_isCompl_top (h ▸ hy))⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_onePointWedge_of_isAntichain
    (S := {y : L | y ≠ ⊥ ∧ y ≠ ⊤}) (F := {y | IsCompl z y}) (fun y hy => hne y hy) hanti
  have h : (fun y : {y | IsCompl z y} => suspension ((Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Set.Iio y.1]).join
      Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Set.Ioi y.1])) =
      fun y : {y | IsCompl z y} => suspension ((Δ[Set.Ioo ⊥ y.1]).join Δ[Set.Ioo y.1 ⊤]) := by
    funext y
    have h₁ : {y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Set.Iio y.1 = Set.Ioo ⊥ y.1 := by
      ext x
      exact ⟨fun h => ⟨bot_lt_iff_ne_bot.2 h.1.1, h.2⟩,
        fun h => ⟨⟨bot_lt_iff_ne_bot.1 h.1, (h.2.trans_le le_top).ne⟩, h.2⟩⟩
    have h₂ : {y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Set.Ioi y.1 = Set.Ioo y.1 ⊤ := by
      ext x
      exact ⟨fun h => ⟨h.2, lt_top_iff_ne_top.2 h.1.2⟩,
        fun h => ⟨⟨(bot_le.trans_lt h.1).ne', lt_top_iff_ne_top.1 h.2⟩, h.1⟩⟩
    rw [h₁, h₂]
  rw [h] at e
  exact ⟨e⟩

end TopComb
