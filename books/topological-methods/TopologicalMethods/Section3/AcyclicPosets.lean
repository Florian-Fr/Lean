module

public import TopComb.FixedPointTheorems.Overview

/-!
# Section 3: fixed point sets in acyclic posets

A. Björner, *Topological methods*, Section 3, p. 1824.

A finite poset `P` is `ℚ`-acyclic if the reduced rational homology of its order complex vanishes in
all degrees: `IsAcyclicBelow ℚ Δ(P) m` for all `m`. For a finite poset `Q` the number `μ(Q)` is the
value `μ(⊥, ⊤)` of the Möbius function of `WithBot (WithTop Q)`.
-/

public section

open TauCeti.AbstractSimplicialComplex TopComb

namespace TopologicalMethods

variable {P : Type*} [PartialOrder P] [Finite P]
  (h : ∀ m, IsAcyclicBelow ℚ (orderComplex P).toPreAbstractSimplicialComplex m)

include h

/-- **Section 3, acyclic posets** (p. 1824): a finite `ℚ`-acyclic poset has the fixed point
property. -/
theorem section_3_acyclic {f : P → P} (hf : Monotone f) : ∃ p, f p = p :=
  exists_apply_eq_of_monotone h hf

/-- **Section 3, the Möbius number of a fixed point set** (p. 1824): if `f` is an order-preserving
map of a finite `ℚ`-acyclic poset, then `μ(P^f) = 0` for the poset `P^f` of the fixed points. -/
theorem section_3_mobius_fixed_points {f : P → P} (hf : Monotone f)
    [LocallyFiniteOrder (WithBot (WithTop {p : P // f p = p}))]
    [DecidableEq (WithBot (WithTop {p : P // f p = p}))] :
    IncidenceAlgebra.mu ℤ (⊥ : WithBot (WithTop {p : P // f p = p})) ⊤ = 0 :=
  mu_fixedPoints_of_monotone h hf ℤ

/-- **Section 3, incomparable points** (p. 1824): two or more pairwise incomparable points are not
the set of the fixed points of an order-preserving map of a finite `ℚ`-acyclic poset. -/
theorem section_3_incomparable_points {S : Set P} (hS : IsAntichain (· ≤ ·) S) (h2 : S.Nontrivial)
    {f : P → P} (hf : Monotone f) : {p | f p = p} ≠ S := by
  rintro rfl
  obtain ⟨p, -, hp⟩ := existsUnique_apply_eq_of_monotone_of_isAntichain h hf hS
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  exact hab ((hp a ha).trans (hp b hb).symm)

/-- **Section 3, order-reversing maps** (p. 1824): if `g` is an order-reversing map of a finite
`ℚ`-acyclic poset, then `μ(P_g) = 0` for the poset `P_g` of the elements `x` with
`x = g(g(x)) ≤ g(x)`. -/
theorem section_3_mobius_order_reversing {g : P → P} (hg : Antitone g)
    [LocallyFiniteOrder (WithBot (WithTop ↥{x : P | g (g x) = x ∧ x ≤ g x}))]
    [DecidableEq (WithBot (WithTop ↥{x : P | g (g x) = x ∧ x ≤ g x}))] :
    IncidenceAlgebra.mu ℤ (⊥ : WithBot (WithTop ↥{x : P | g (g x) = x ∧ x ≤ g x})) ⊤ = 0 :=
  (mu_withBot_withTop_eq_reducedEulerChar ℤ).trans
    (congrArg Int.cast (reducedEulerChar_lowerTwoCycles_of_antitone h hg))

/-- **Section 3, the fixed point of an order-reversing map** (p. 1824): if `g` is an order-reversing
map of a finite `ℚ`-acyclic poset and there is no `x` with `x = g(g(x)) < g(x)`, then `g` has a
unique fixed point. -/
theorem section_3_unique_fixed_point {g : P → P} (hg : Antitone g)
    (hlt : ∀ x, ¬ (x = g (g x) ∧ x < g x)) : ∃! p, g p = p :=
  existsUnique_apply_eq_of_antitone h hg fun x hx hlt' => hlt x ⟨hx.symm, hlt'⟩

end TopologicalMethods
