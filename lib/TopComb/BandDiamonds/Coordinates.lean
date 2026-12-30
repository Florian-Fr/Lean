module

public import TopComb.BandDiamonds.Interface
public import TopComb.Homology.ExcisiveCouple
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Coordinates of the two Mayer–Vietoris maps

The categorical biproduct is identified with an ordinary product of
modules. This puts both Mayer–Vietoris arrows in the linear coordinates
of the band diagram.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

open CategoryTheory.Limits

section Module

variable {k : Type u} [Field k] {M N D : ModuleCat.{u} k}

/-- Coordinates given by the two projections of the biproduct. -/
abbrev coords (M N : ModuleCat.{u} k) : (M ⊞ N : ModuleCat.{u} k) ≃ₗ[k] M × N :=
  (ModuleCat.biprodIsoProd M N).toLinearEquiv

theorem first (x : (M ⊞ N : ModuleCat.{u} k)) :
    (coords M N x).1 = (biprod.fst : M ⊞ N ⟶ M) x := by
  obtain ⟨y,rfl⟩ := (coords M N).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  exact (ModuleCat.biprodIsoProd_inv_comp_fst_apply M N y).symm

theorem second (x : (M ⊞ N : ModuleCat.{u} k)) :
    (coords M N x).2 = (biprod.snd : M ⊞ N ⟶ N) x := by
  obtain ⟨y,rfl⟩ := (coords M N).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  exact (ModuleCat.biprodIsoProd_inv_comp_snd_apply M N y).symm

theorem total (g : M ⊞ N ⟶ D) (x : (M ⊞ N : ModuleCat.{u} k)) :
    g x = (biprod.inl ≫ g) (coords M N x).1 + (biprod.inr ≫ g) (coords M N x).2 := by
  rw [first,second]
  have h : g = biprod.fst ≫ (biprod.inl ≫ g) + biprod.snd ≫ (biprod.inr ≫ g) := by
    rw [← Category.assoc,← Category.assoc,← Preadditive.add_comp,biprod.total,Category.id_comp]
  exact congrArg (fun u : M ⊞ N ⟶ D => u x) h

theorem exact_linear {f : M ⟶ N} {g : N ⟶ D} {h : f ≫ g = 0}
    (he : (ShortComplex.mk f g h).Exact) : Function.Exact f g :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he

end Module

variable (k : Type u) [Field k] (p : ℕ)

/-- Degreewise homology functor with field coefficients. -/
abbrev hom := (singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)

variable {Z : TopCat.{u}} (A B : Set Z)

/-- Signed arrow of the excisive couple. -/
abbrev incoming := IsExcisiveCouple.toBiprod (C := ModuleCat.{u} k) (ModuleCat.of k k) A B p

/-- Arrow of the excisive couple into the ambient homology. -/
abbrev outgoing := IsExcisiveCouple.fromBiprod (C := ModuleCat.{u} k) (ModuleCat.of k k) A B p

theorem incoming_apply (x : (hom k p).obj (TopCat.of (A ∩ B : Set Z))) :
    coords _ _ (incoming k p A B x) =
      ((hom k p).map (TopCat.ofHom (ContinuousMap.inclusion
        (inter_subset_left (s := A) (t := B)))) x,
        -((hom k p).map (TopCat.ofHom (ContinuousMap.inclusion
          (inter_subset_right (s := A) (t := B)))) x)) := by
  apply Prod.ext
  · erw [first,← ModuleCat.comp_apply,incoming,IsExcisiveCouple.toBiprod,
      SSet.mayerVietorisToBiprod_fst]
    rfl
  erw [second,← ModuleCat.comp_apply,incoming,IsExcisiveCouple.toBiprod,
    SSet.mayerVietorisToBiprod_snd]
  rfl

theorem outgoing_apply (x : ((hom k p).obj (TopCat.of A) ⊞ (hom k p).obj (TopCat.of B) :
      ModuleCat.{u} k)) :
    outgoing k p A B x =
      (hom k p).map (TopCat.ofHom (ContinuousMap.subtypeVal A)) (coords _ _ x).1 +
      (hom k p).map (TopCat.ofHom (ContinuousMap.subtypeVal B)) (coords _ _ x).2 := by
  erw [total,outgoing,IsExcisiveCouple.fromBiprod,SSet.inl_mayerVietorisFromBiprod,
    SSet.inr_mayerVietorisFromBiprod]
  rfl

end TopComb.BandDiamonds
