module

public import TopComb.SerreSecondPage.CocycleClasses
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Normalized cochains of a cosimplicial module

Let `X` be a cosimplicial object of a preadditive category. The Dold–Kan projection of the
simplicial object of the opposite category gives endomorphisms `N` of the objects `X^n`
(`TopComb.conormalization`) that commute with the alternating sum of the cofaces, take values in
the common kernel of the codegeneracies, are the identity there, and are homotopic to the identity.

For a cosimplicial module this yields: every cocycle is cohomologous to a cocycle in the kernel of
the codegeneracies (`TopComb.exists_normalized_sub_eq`), and a coboundary in the kernel of the
codegeneracies is the coboundary of an element in the kernel of the codegeneracies
(`TopComb.exists_normalized_objD_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicTopology.DoldKan
  AlgebraicTopology.AlternatingCofaceMapComplex

universe u

namespace TopComb

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] (X : CosimplicialObject C)

/-- The simplicial object of the opposite category given by a cosimplicial object. -/
abbrev opSimplicial : SimplicialObject Cᵒᵖ :=
  (cosimplicialSimplicialEquiv C).functor.obj (op X)

/-- The projection of `X^n` onto the common kernel of the codegeneracies. -/
def conormalization (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := opSimplicial X)).f n).unop

theorem conormalization_zero : conormalization X 0 = 𝟙 _ := rfl

theorem conormalization_σ {n : ℕ} (i : Fin (n + 1)) :
    conormalization X (n + 1) ≫ X.σ i = 0 :=
  congrArg Quiver.Hom.unop (σ_comp_PInfty (opSimplicial X) i)

theorem conormalization_objD (n : ℕ) :
    conormalization X n ≫ objD X n = objD X n ≫ conormalization X (n + 1) := by
  have h := (PInfty (X := opSimplicial X)).comm (n + 1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at h
  rw [d_eq_unop_d]
  exact (congrArg Quiver.Hom.unop h).symm

/-- The projection is the identity on the common kernel of the codegeneracies. -/
theorem comp_conormalization {T : C} {n : ℕ} (f : T ⟶ X.obj ⦋n + 1⦌)
    (hf : ∀ i : Fin (n + 1), f ≫ X.σ i = 0) : f ≫ conormalization X (n + 1) = f := by
  have h₁ : DegeneraciesVanish (X := opSimplicial X) (n := n + 1) f.op :=
    (degeneraciesVanish_succ_iff _).2 fun i ↦ congrArg Quiver.Hom.op (hf i)
  have h₂ := (degeneraciesVanish_iff_QInfty_f_comp (X := opSimplicial X) (n := n + 1) f.op).1 h₁
  have h₃ : ((PInfty (X := opSimplicial X)).f (n + 1) + QInfty.f (n + 1)) ≫ f.op = 𝟙 _ ≫ f.op :=
    congrArg (· ≫ f.op) (PInfty_f_add_QInfty_f (X := opSimplicial X) (n + 1))
  have h₄ : (PInfty (X := opSimplicial X)).f (n + 1) ≫ f.op = f.op :=
    ((add_zero _).symm.trans (congrArg (_ + ·) h₂.symm)).trans
      ((Preadditive.add_comp _ _ _ _ _ _).symm.trans (h₃.trans (Category.id_comp _)))
  exact congrArg Quiver.Hom.unop h₄

/-- The projection is homotopic to the identity. -/
theorem exists_conormalization_homotopy :
    ∃ h : ∀ n, X.obj ⦋n + 1⦌ ⟶ X.obj ⦋n⦌, ∀ n, conormalization X (n + 1) =
      h n ≫ objD X n + objD X (n + 1) ≫ h (n + 1) + 𝟙 _ := by
  let H := homotopyPInftyToId (opSimplicial X)
  refine ⟨fun n ↦ (H.hom n (n + 1)).unop, fun n ↦ ?_⟩
  have h := H.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq] at h
  rw [d_eq_unop_d, d_eq_unop_d]
  exact congrArg Quiver.Hom.unop h

end Preadditive

section Module

variable {k : Type u} [CommRing k] (X : CosimplicialObject (ModuleCat.{u} k))

/-- An element of `X^n` in the kernel of the codegeneracies. -/
def IsConormal : ∀ {n : ℕ}, X.obj ⦋n⦌ → Prop
  | 0, _ => True
  | n + 1, x => ∀ i : Fin (n + 1), X.σ i x = 0

theorem isConormal_succ {n : ℕ} {x : X.obj ⦋n + 1⦌} :
    IsConormal X x ↔ ∀ i : Fin (n + 1), X.σ i x = 0 := Iff.rfl

theorem isConormal_conormalization {n : ℕ} (x : X.obj ⦋n⦌) :
    IsConormal X (conormalization X n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    exact (isConormal_succ X).2 fun i ↦ ConcreteCategory.congr_hom (conormalization_σ X i) x

theorem conormalization_eq {n : ℕ} {x : X.obj ⦋n⦌} (hx : IsConormal X x) :
    conormalization X n x = x := by
  cases n with
  | zero => rfl
  | succ n =>
    let g : ModuleCat.of k k ⟶ X.obj ⦋n + 1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
    have h := comp_conormalization X g fun i ↦ ModuleCat.hom_ext (LinearMap.ext_ring
      ((congrArg (X.σ i) (one_smul k x)).trans ((isConormal_succ X).1 hx i)))
    have h' := ConcreteCategory.congr_hom h (1 : k)
    exact ((congrArg (conormalization X (n + 1)) (one_smul k x)).symm.trans h').trans (one_smul k x)

theorem objD_conormalization {n : ℕ} (x : X.obj ⦋n⦌) :
    objD X n (conormalization X n x) = conormalization X (n + 1) (objD X n x) :=
  ConcreteCategory.congr_hom (conormalization_objD X n) x

/-- **Normalized cocycles.** Every cocycle of positive degree is cohomologous to a cocycle in the
kernel of the codegeneracies. -/
theorem exists_normalized_sub_eq {n : ℕ} {x : X.obj ⦋n + 1⦌} (hx : objD X (n + 1) x = 0) :
    ∃ y : X.obj ⦋n + 1⦌, IsConormal X y ∧ objD X (n + 1) y = 0 ∧ ∃ w, objD X n w = y - x := by
  obtain ⟨h, hh⟩ := exists_conormalization_homotopy X
  refine ⟨_, isConormal_conormalization X x, ?_, h n x, ?_⟩
  · rw [objD_conormalization, hx, map_zero]
  · have h₁ := ConcreteCategory.congr_hom (hh n) x
    have h₂ : conormalization X (n + 1) x =
        objD X n (h n x) + h (n + 1) (objD X (n + 1) x) + x := h₁
    rw [h₂, hx, map_zero, add_zero, add_sub_cancel_right]

/-- **Normalized coboundaries.** A coboundary in the kernel of the codegeneracies is the coboundary
of an element in the kernel of the codegeneracies. -/
theorem exists_normalized_objD_eq {n : ℕ} {x : X.obj ⦋n + 1⦌} (hx : IsConormal X x)
    {w : X.obj ⦋n⦌} (hw : objD X n w = x) : ∃ v, IsConormal X v ∧ objD X n v = x :=
  ⟨_, isConormal_conormalization X w, by
    rw [objD_conormalization, hw, conormalization_eq X hx]⟩

end Module

end TopComb
