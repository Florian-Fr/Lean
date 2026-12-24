module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The rank of the reduced homology in degree `0` for finitely many components

Let `c : X → ι` be a continuous surjective map to a finite discrete space such that points with the
same value are joined by a path. Then the path components of `X` are the fibres of `c`, and
`H̃₀(X; K)` has rank `|ι| - 1` (`TopComb.finrank_reducedHomology_zero`), for example over a field
`K`.
-/

@[expose] public section

open CategoryTheory TauCeti

universe u

namespace TopComb

variable {X ι : Type u} [TopologicalSpace X] [TopologicalSpace ι] [DiscreteTopology ι]

/-- If the fibres of a continuous surjective map to a discrete space are path-connected, they are
the path components. -/
noncomputable def zerothHomotopyEquivOfFibres (c : C(X, ι)) (hc : Function.Surjective c)
    (h : ∀ x y, c x = c y → Joined x y) : ZerothHomotopy X ≃ ι :=
  Equiv.ofBijective (Quotient.lift c fun _ _ ⟨γ⟩ => by
      have := (isPreconnected_range (γ.map c.continuous).continuous).subsingleton
      exact this ⟨0, by simp⟩ ⟨1, by simp⟩)
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b hab => Quotient.sound (h a b hab),
      fun i => let ⟨x, hx⟩ := hc i; ⟨Quotient.mk _ x, hx⟩⟩

/-- **The rank of `H̃₀` for finitely many components.** If `X` has the path components `c⁻¹(i)`,
`i ∈ ι`, for a continuous map `c` to a finite discrete space, then the rank of `H̃₀(X; K)`
is `|ι| - 1`. -/
theorem finrank_reducedHomology_zero [Fintype ι] (K : Type u) [Ring K] [StrongRankCondition K]
    (c : C(X, ι)) (hc : Function.Surjective c) (h : ∀ x y, c x = c y → Joined x y) [Nonempty X] :
    Module.finrank K ((reducedSingularHomologyFunctor (ModuleCat.of K K) 0).obj (TopCat.of X)) =
      Fintype.card ι - 1 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  let e := zerothHomotopyEquivOfFibres c hc h
  rw [Module.finrank, rank_reducedSingularHomologyFunctor_zero (X := TopCat.of X) x,
    Cardinal.mk_congr (e.subtypeEquiv (q := (· ≠ e (ZerothHomotopy.mk x))) fun y =>
      e.injective.ne_iff.symm), Cardinal.mk_fintype, Cardinal.toNat_natCast,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end TopComb
