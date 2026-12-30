module

public import TopComb.ThinBands.Retraction
public import TauCeti.AlgebraicTopology.Cellular.Dimension

/-!
# Positive homology of an elementary slab

The inclusion of the central fiber gives a homotopy model with
only zero-cells when this fiber is finite. The coefficients may
be any module over any ring.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ}
variable {a b c : ℝ}

open CategoryTheory.Limits

variable {R : Type u} [Ring R] (M : ModuleCat.{u} R)

/-- Vanishing from a finite discrete model, including the empty model. -/
theorem finite_model [T2Space X] [Finite X] {Y : Type u} [TopologicalSpace Y] (e : Y ≃ₕ X)
    {p : ℕ} (hp : 0 < p) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) p).obj M).obj (TopCat.of Y)) := by
  have : DiscreteTopology X := inferInstance
  let h := e.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv
  apply h.isZero_singularHomology_of_isEmpty_cell_gt M _ hp
  intro m hm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  infer_instance

theorem Split.vanish [T2Space X] (S : Split f a b c) (hc : {x | f x = c}.Finite)
    {p : ℕ} (hp : 0 < p) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) p).obj M).obj
      (TopCat.of (Slab f a b))) := by
  have : Finite (Level f c) := hc.to_subtype
  exact finite_model M S.equivalence.symm hp

end TopComb.ThinBands
