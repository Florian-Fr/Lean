module

public import TopComb.MarkedPuzzle.Point
public import TopComb.MarkedPuzzle.Main

/-!
# Stability when the free labels fit on the left board

It suffices to accommodate the free labels on the left board
and the marks in a single column. Forgetting the marks on the
point space transfers the equivalence to the inclusion itself.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

open unitInterval ContinuousMap

variable (l : Fin m ↪ Fin n)

/-- The marked inclusion is a homotopy equivalence in this range. -/
def shelfInclusionEquiv (hw : n-m+1 ≤ w) (hf : n-m ≤ h) (hm : m ≤ h) :
    MarkedBoard l w h ≃ₕ MarkedPoints l where
  toFun := marked l w h
  invFun := (fillShelf l hw hf hm).comp (forget l)
  left_inv := (shelfEquiv l hw hf hm).left_inv
  right_inv := by
    let e := (shelfEquiv l hw hf hm).trans (forgetEquiv l).symm
    have he : e.toFun.Homotopic (marked l w h) :=
      (forgetEquiv l).left_inv.comp (.refl (marked l w h))
    exact (he.symm.comp (.refl e.invFun)).trans e.right_inv

open CategoryTheory AlgebraicTopology

universe u v

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{0} A] [Preadditive A]
    [CategoryWithHomology A] (R : A)

/-- All-degree stability using the free label count on the left board. -/
theorem shelf_stable (hw : n-m+1 ≤ w) (hf : n-m ≤ h) (hm : m ≤ h) (k : ℕ) :
    IsIso (((singularHomologyFunctor A k).obj R).map (TopCat.ofHom (marked l w h))) :=
  HomologyInference.isIso_singularHomologyMap A R k ⟨shelfInclusionEquiv l hw hf hm,rfl⟩

/-- Integral homology in all degrees in the range `n-m ≤ min (w-1) h` on positive boards. -/
theorem integral_shelf (hw : 0 < w) (hf : n-m ≤ min (w-1) h) (hm : m ≤ h) (k : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (marked l w h))) :=
  shelf_stable l (ModuleCat.of ℤ ℤ) (by omega) (by omega) hm k

end TopComb.MarkedPuzzle
