module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced

@[expose] public section

/-!
# Two path-connected open sets with disconnected intersection

If a space `X` is the union of two path-connected open sets `A` and `B` whose intersection is
nonempty and not path-connected, then `H̃₁(X; K) ≠ 0` for every nontrivial ring `K`
(`TopComb.not_isZero_reducedHomology_one_of_isOpen_cover`). This is the part
`H̃₁(X) ⟶ H̃₀(A ∩ B) ⟶ H̃₀(A) ⊞ H̃₀(B)` of the reduced Mayer–Vietoris sequence.

`TopComb.isZero_reducedHomology_zero_iff`: for nonempty `X`, the group `H̃₀(X; K)` vanishes if and
only if `X` is path-connected.

Reference: A. Hatcher, *Algebraic Topology*, Section 2.2.
-/

namespace TopComb

open CategoryTheory CategoryTheory.Limits TauCeti

variable {X : Type} [TopologicalSpace X] (K : Type) [Ring K] [Nontrivial K]

/-- For a nonempty space `X`, the reduced homology `H̃₀(X; K)` vanishes if and only if `X` is
path-connected. -/
theorem isZero_reducedHomology_zero_iff [Nonempty X] :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of K K) 0).obj (TopCat.of X)) ↔
      PathConnectedSpace X :=
  ⟨pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (X := TopCat.of X),
    fun _ => isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of X)⟩

/-- **A cycle through a disconnected intersection.** If `X` is the union of two path-connected open
sets whose intersection is nonempty and not path-connected, then `H̃₁(X; K) ≠ 0`. -/
theorem not_isZero_reducedHomology_one_of_isOpen_cover {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = Set.univ) (hA' : IsPathConnected A) (hB' : IsPathConnected B)
    (hne : (A ∩ B).Nonempty) (hd : ¬ IsPathConnected (A ∩ B)) :
    ¬ IsZero ((reducedSingularHomologyFunctor (ModuleCat.of K K) 1).obj (TopCat.of X)) := by
  intro hz
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA'
  have : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp hB'
  have : Nonempty ↥(A ∩ B) := hne.to_subtype
  have h₁ := isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of K K) (TopCat.of A)
  have h₂ := isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of K K) (TopCat.of B)
  have h := TopCat.eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion_of_union_eq_univ
    (X := TopCat.of X) (ModuleCat.of K K) hA hB hAB hz (𝟙 _) (h₁.eq_of_tgt _ _) (h₂.eq_of_tgt _ _)
  have := (isZero_reducedHomology_zero_iff (X := ↥(A ∩ B)) K).mp ((IsZero.iff_id_eq_zero _).mpr h)
  exact hd (isPathConnected_iff_pathConnectedSpace.mpr this)

end TopComb
