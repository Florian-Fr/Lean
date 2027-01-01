module

public import TopComb.PairWinding.Read
public import TauCeti.Topology.UnitInterval.Contractible
public import TopComb.HomologyInference.HomologyMaps
public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Integral pairwise winding numbers

Apply integral singular homology to the circular motions and their
pair projections. The off-diagonal composites factor through a square
with trivial first homology.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability
open scoped Classical

namespace TopComb.PairWinding

open CategoryTheory AlgebraicTopology TopComb.TwoTileBraid

variable {n w h : ℕ}

/-- First singular homology with integral coefficients. -/
abbrev H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)

/-- Underlying integral homology module. -/
abbrev First (X : Type) [TopologicalSpace X] := H.obj (TopCat.of X)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Linear map on first homology. -/
def induced (f : C(X,Y)) : First X →ₗ[ℤ] First Y :=
  (H.map (TopCat.ofHom f)).hom

theorem composition (f : C(Y,Z)) (g : C(X,Y)) (x : First X) :
    induced (f.comp g) x = induced f (induced g x) := by
  have he := H.map_comp (TopCat.ofHom g) (TopCat.ofHom f)
  exact congrArg (fun e => ModuleCat.Hom.hom e x) he

theorem identity (x : First X) : induced (ContinuousMap.id X) x = x := by
  exact congrArg (fun e => ModuleCat.Hom.hom e x) (H.map_id (TopCat.of X))

/-- The oriented fundamental class identifies the winding coordinate. -/
def degree : First Rim ≅ ModuleCat.of ℤ ℤ :=
  HomologyInference.singularHomologyIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1
    circle.toHomotopyEquiv ≪≫ Circle.singularHomologyOneIso _

/-- Canonical generator of the oriented square boundary. -/
def generator : First Rim := degree.inv.hom 1

theorem degree_one : degree.hom.hom generator = 1 :=
  congrArg (fun e : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => e.hom 1) degree.inv_hom_id

theorem disk_zero (x : First Disk) : x = 0 := by
  have he : Limits.IsZero (First Disk) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of ℤ ℤ) (TopCat.of Disk) (by decide : 1 ≠ 0)
  exact (ModuleCat.isZero_iff_subsingleton.mp he).elim x _

variable {a b : Pair n} (f : Others a ↪ Outside w h) (hw : 2 ≤ w) (hh : 2 ≤ h)

/-- Pairwise winding number on point configurations. -/
def number (a : Pair n) : First (Points n) →ₗ[ℤ] ℤ := degree.hom.hom.comp (induced (observe a))

theorem own :
    number a (induced (inclusion n w h) (induced (turn f hw hh) generator)) = 1 := by
  rw [number,LinearMap.comp_apply,← composition (inclusion n w h),
    ← composition,diagonal,identity,degree_one]

theorem others (hb : b ≠ a) :
    number b (induced (inclusion n w h) (induced (turn f hw hh) generator)) = 0 := by
  rw [number,LinearMap.comp_apply,← composition (inclusion n w h),
    ← composition,off_diagonal f hw hh hb,
    composition,disk_zero (induced rim generator),map_zero,map_zero]

end TopComb.PairWinding
