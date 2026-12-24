module

public import TopComb.Homotopy.FiniteGeneration.ChainResolution
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicTopology.CechNerve
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# The singular chains of the Čech nerve of a map

Let `r : E → B` be a map such that every singular simplex of `B` lifts to `E`, for instance a
surjective Serre fibration. The singular chains of the fibre products
`E ×_B ⋯ ×_B E` (`p + 1` factors) resolve the singular chains of `B`: in each singular degree the
simplices form the Čech nerve of a surjective map of sets.

* `TopComb.ChainResolution.ofAugmented`: an augmented simplicial chain complex with an extra
  degeneracy in each chain degree is a resolution of its augmentation.
* `TopComb.cechResolution`: the resolution of the singular chains of `B`.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicTopology SimplicialObject
open scoped Simplicial

universe u v

namespace TopComb

namespace ChainResolution

variable {R : Type u} [Ring R]

section

variable {A : SimplicialObject.Augmented (ModuleCat.{v} R)} (ed : A.ExtraDegeneracy)
include ed

theorem exact_zero_of_extraDegeneracy {f : A.left _⦋1⦌ ⟶ A.left _⦋0⦌}
    {g : A.left _⦋0⦌ ⟶ A.right} (hf : (AlternatingFaceMapComplex.obj A.left).d 1 0 = f)
    (hg : A.hom.app (op ⦋0⦌) = g) (w : f ≫ g = 0) : (ShortComplex.mk f g w).Exact := by
  subst hf hg
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨ed.s 0 x, ?_⟩
  have h : ed.s 0 ≫ (AlternatingFaceMapComplex.obj A.left).d 1 0 =
      𝟙 _ - A.hom.app (op ⦋0⦌) ≫ ed.s' := by
    rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      ← sub_eq_add_neg]
    exact congrArg₂ (· - ·) (ed.s_comp_δ₀ 0) ed.s₀_comp_δ₁
  have h' : (AlternatingFaceMapComplex.obj A.left).d 1 0 (ed.s 0 x) =
      (show A.left _⦋0⦌ from x) - ed.s' (A.hom.app (op ⦋0⦌) x) := ConcreteCategory.congr_hom h x
  exact h'.trans ((congrArg (fun y ↦ (show A.left _⦋0⦌ from x) - ed.s' y) hx).trans
    (by rw [map_zero, sub_zero]))

theorem exact_succ_of_extraDegeneracy {p : ℕ} {f : A.left _⦋p + 2⦌ ⟶ A.left _⦋p + 1⦌}
    {g : A.left _⦋p + 1⦌ ⟶ A.left _⦋p⦌}
    (hf : (AlternatingFaceMapComplex.obj A.left).d (p + 2) (p + 1) = f)
    (hg : (AlternatingFaceMapComplex.obj A.left).d (p + 1) p = g) (w : f ≫ g = 0) :
    (ShortComplex.mk f g w).Exact := by
  subst hf hg
  have h : (AlternatingFaceMapComplex.obj A.left).ExactAt (p + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by simp))
      (ed.homotopyEquiv.toHomologyIso (p + 1))
  exact (HomologicalComplex.exactAt_iff' _ (p + 2) (p + 1) p (by simp) (by simp)).1 h

end

/-- The alternating sum of the face maps, in one chain degree. -/
theorem alternatingFaceMap_f (X : SimplicialObject (ChainComplex (ModuleCat.{v} R) ℕ))
    (p q : ℕ) :
    ((AlternatingFaceMapComplex.obj X).d (p + 1) p).f q =
      (AlternatingFaceMapComplex.obj (((SimplicialObject.whiskering _ _).obj
        (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) q)).obj X)).d
          (p + 1) p := by
  rw [AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq]
  exact (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) q).map_sum _ _ |>.trans
    (Finset.sum_congr rfl fun i _ ↦
      (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) q).map_zsmul ..)

theorem alternatingFaceMap_comp_hom {C : Type*} [Category C] [Preadditive C]
    (A : SimplicialObject.Augmented C) :
    (AlternatingFaceMapComplex.obj A.left).d 1 0 ≫ A.hom.app (op ⦋0⦌) = 0 := by
  have h (i : Fin 2) : A.left.δ i ≫ A.hom.app (op ⦋0⦌) = A.hom.app (op ⦋1⦌) := by
    have := A.hom.naturality (SimplexCategory.δ i).op
    exact this.trans (Category.comp_id _)
  rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two, Preadditive.add_comp]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Preadditive.neg_comp]
  rw [← sub_eq_add_neg, sub_eq_zero]
  exact (h 0).trans (h 1).symm

/-- **An augmented simplicial chain complex with an extra degeneracy in each chain degree is a
resolution** of its augmentation, by the alternating sums of the face maps. -/
noncomputable def ofAugmented (A : SimplicialObject.Augmented (ChainComplex (ModuleCat.{v} R) ℕ))
    (ed : ∀ q, Nonempty (((Augmented.whiskering _ _).obj
      (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.down ℕ) q)).obj A).ExtraDegeneracy) :
    ChainResolution A.right where
  K p := A.left _⦋p⦌
  d p := (AlternatingFaceMapComplex.obj A.left).d (p + 1) p
  ε := A.hom.app (op ⦋0⦌)
  d_comp_ε := alternatingFaceMap_comp_hom A
  d_comp_d p := HomologicalComplex.d_comp_d _ _ _ _
  epi_ε := by
    refine HomologicalComplex.epi_of_epi_f _ fun q ↦ ?_
    have h := (ed q).some.s'_comp_ε
    exact @epi_of_epi_fac _ _ _ _ _ _ _ (𝟙 (A.right.X q)) (inferInstanceAs (Epi (𝟙 _))) h
  exact_zero := HomologicalComplex.exact_of_degreewise_exact _ fun q ↦
    exact_zero_of_extraDegeneracy (ed q).some (alternatingFaceMap_f A.left 0 q).symm rfl _
  exact_succ p := HomologicalComplex.exact_of_degreewise_exact _ fun q ↦
    exact_succ_of_extraDegeneracy (ed q).some (alternatingFaceMap_f A.left (p + 1) q).symm
      (alternatingFaceMap_f A.left p q).symm _

end ChainResolution

section Nerve

variable {E B : TopCat.{u}} (r : E ⟶ B)

/-- The singular `q`-simplices of the augmented Čech nerve of `r`, if every singular `q`-simplex
of `B` lifts to `E`. -/
noncomputable def cechNerveSimplicesIso (q : ℕ)
    (hr : ∀ g : SimplexCategory.toTop.obj ⦋q⦌ ⟶ B, ∃ l, l ≫ r = g) :
    (Arrow.mk r).augmentedCechNerveMapsFrom (SimplexCategory.toTop.obj ⦋q⦌) ≅
      ((Augmented.whiskering TopCat.{u} (Type u)).obj
        (TopCat.toSSet ⋙ (evaluation _ _).obj (op ⦋q⦌))).obj (Arrow.mk r).augmentedCechNerve :=
  Comma.isoMk
    (NatIso.ofComponents (fun n ↦ Equiv.toIso Equiv.ulift.symm) (by
        intro n m θ
        rfl))
    (Equiv.toIso
      { toFun g := Equiv.ulift.symm g.1
        invFun σ := ⟨Equiv.ulift σ, hr _⟩
        left_inv g := rfl
        right_inv σ := rfl })
    (by
      ext n σ
      rfl)

variable (R : Type u) [Ring R]

/-- **The Čech resolution of the singular chains.** If every singular simplex of `B` lifts along
`r : E → B`, then the singular chains of the fibre products `E ×_B ⋯ ×_B E` resolve those of `B`. -/
noncomputable def cechResolution
    (hr : ∀ q, ∀ g : SimplexCategory.toTop.obj ⦋q⦌ ⟶ B, ∃ l, l ≫ r = g) :
    ChainResolution ((TauCeti.singularChains R).obj B) :=
  ChainResolution.ofAugmented (((Augmented.whiskering _ _).obj (TauCeti.singularChains R)).obj
    (Arrow.mk r).augmentedCechNerve) fun q ↦
      ⟨(Augmented.ExtraDegeneracy.ofIso (cechNerveSimplicesIso r q (hr q))
        (Arrow.AugmentedCechNerveMapsFrom.extraDegeneracy (Arrow.mk r) _)).map
          (sigmaConst.obj (ModuleCat.of R R))⟩

theorem cechResolution_K (hr : ∀ q, ∀ g : SimplexCategory.toTop.obj ⦋q⦌ ⟶ B, ∃ l, l ≫ r = g)
    (p : ℕ) : (cechResolution r R hr).K p =
      (TauCeti.singularChains R).obj ((Arrow.mk r).cechNerve _⦋p⦌) :=
  rfl

/-- The first differential is the difference of the two projections of `E ×_B E`. -/
theorem cechResolution_d_zero
    (hr : ∀ q, ∀ g : SimplexCategory.toTop.obj ⦋q⦌ ⟶ B, ∃ l, l ≫ r = g) :
    (cechResolution r R hr).d 0 = (TauCeti.singularChains R).map ((Arrow.mk r).cechNerve.δ 0) -
      (TauCeti.singularChains R).map ((Arrow.mk r).cechNerve.δ 1) := by
  refine (AlternatingFaceMapComplex.obj_d_eq (((SimplicialObject.whiskering _ _).obj
    (TauCeti.singularChains R)).obj (Arrow.mk r).cechNerve) 0).trans ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg]
  rfl

end Nerve

end TopComb
