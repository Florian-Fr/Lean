module

public import MetricReconstruction.RotationQuotientRationalFour

import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.LinearAlgebra.Exact

@[expose] public section

/-!
# Mayer–Vietoris ranks for matching surjective inclusion maps

If the two inclusion maps from the intersection agree under identifications
of the homology of the two opens, their signed pairing has the rank of either
component. The long exact sequence then determines the Betti numbers.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set TauCeti

namespace MetricReconstruction

private theorem finrank_range_biprod_lift_neg_of_iso
    {k : Type} [Field k] {I A B F : ModuleCat k} {iU : I ⟶ A} {iV : I ⟶ B}
    (eU : A ≅ F) (eV : B ≅ F) (he : iU ≫ eU.hom = iV ≫ eV.hom) [Epi iU] :
    finrank k ((biprod.lift iU (-iV)).hom.range) = finrank k F := by
  let g : A ⟶ B := eU.hom ≫ eV.inv
  have hg : iU ≫ g = iV := by
    dsimp only [g]
    rw [← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let p : A ⟶ A ⊞ B := biprod.lift (𝟙 A) (-g)
  let : Mono p := mono_of_mono_fac (biprod.lift_fst (𝟙 A) (-g))
  have hcomp : biprod.lift iU (-iV) = iU ≫ p := by
    apply biprod.hom_ext
    · simp [p]
    · simp [p, Preadditive.comp_neg, hg]
  have hsurj := (ModuleCat.epi_iff_surjective iU).mp inferInstance
  rw [hcomp, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top p.hom
    (LinearMap.range_eq_top.mpr hsurj)]
  exact (LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective p).mp inferInstance)).trans
    eU.toLinearEquiv.finrank_eq

set_option maxHeartbeats 550000 in
/-- An open cover whose two intersection maps agree and are surjective after identifying the
targets has a Mayer–Vietoris rank formula in each positive degree. -/
theorem finite_finrank_fieldHomology_mayerVietoris_of_equal_inclusions
    (k : Type) [Field k] {X : TopCat.{0}} {U V : Set X}
    (F : TopCat.{0}) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (eU : ∀ j, fieldHomology k (TopCat.of U) j ≅ fieldHomology k F j)
    (eV : ∀ j, fieldHomology k (TopCat.of V) j ≅ fieldHomology k F j)
    (he : ∀ j,
      SSet.homologyMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
          (ModuleCat.of k k) j ≫ (eU j).hom =
      SSet.homologyMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
          (ModuleCat.of k k) j ≫ (eV j).hom)
    (hEpi : ∀ j, Epi (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
        (ModuleCat.of k k) j))
    (hfinF : ∀ j, Module.Finite k (fieldHomology k F j))
    (hfinI : ∀ j, Module.Finite k (fieldHomology k (TopCat.of (U ∩ V : Set X)) j))
    (j : ℕ) : Module.Finite k (fieldHomology k X (j + 1)) ∧
      finrank k (fieldHomology k X (j + 1)) + finrank k (fieldHomology k F j) =
        finrank k (fieldHomology k F (j + 1)) +
          finrank k (fieldHomology k (TopCat.of (U ∩ V : Set X)) j) := by
  let R := ModuleCat.of k k
  let I (i : ℕ) := fieldHomology k (TopCat.of (U ∩ V : Set X)) i
  let A (i : ℕ) := fieldHomology k (TopCat.of U) i
  let B (i : ℕ) := fieldHomology k (TopCat.of V) i
  let u := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
  let v := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))
  let f (i : ℕ) : I i ⟶ A i ⊞ B i := SSet.mayerVietorisToBiprod R u v i
  let g (i : ℕ) : A i ⊞ B i ⟶ fieldHomology k X i := SSet.mayerVietorisFromBiprod R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) i
  let δ : fieldHomology k X (j + 1) ⟶ I j := TopCat.mayerVietorisδ R hU hV hUV (j + 1) j rfl
  let (i : ℕ) : Module.Finite k (fieldHomology k F i) := hfinF i
  let (i : ℕ) : Module.Finite k (I i) := hfinI i
  let (i : ℕ) : Module.Finite k (A i) := Module.Finite.equiv (eU i).toLinearEquiv.symm
  let (i : ℕ) : Module.Finite k (B i) := Module.Finite.equiv (eV i).toLinearEquiv.symm
  let (i : ℕ) : Module.Finite k ((A i ⊞ B i : ModuleCat k)) :=
    Module.Finite.equiv (ModuleCat.biprodIsoProd (A i) (B i)).toLinearEquiv.symm
  have hfg : Function.Exact (f (j + 1)).hom (g (j + 1)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.mayerVietoris_exact₂ R hU hV hUV (j + 1))
  have hgδ : Function.Exact (g (j + 1)).hom δ.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.mayerVietoris_exact₃ R hU hV hUV (j + 1) j rfl)
  have hδf : Function.Exact δ.hom (f j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.mayerVietoris_exact₁ R hU hV hUV (j + 1) j rfl)
  have hf (i : ℕ) : finrank k ((f i).hom.range) = finrank k (fieldHomology k F i) := by
    have h : SSet.homologyMap u R i ≫ (eU i).hom = SSet.homologyMap v R i ≫ (eV i).hom :=
      he i
    have hf' : f i = biprod.lift (SSet.homologyMap u R i) (-SSet.homologyMap v R i) := by
      apply biprod.hom_ext
      · exact (SSet.mayerVietorisToBiprod_fst R u v i).trans
          (biprod.lift_fst (SSet.homologyMap u R i) (-SSet.homologyMap v R i)).symm
      · exact (SSet.mayerVietorisToBiprod_snd R u v i).trans
          (biprod.lift_snd (SSet.homologyMap u R i) (-SSet.homologyMap v R i)).symm
    rw [hf']
    exact @finrank_range_biprod_lift_neg_of_iso k _ (I i) (A i) (B i) (fieldHomology k F i)
      (SSet.homologyMap u R i) (SSet.homologyMap v R i) (eU i) (eV i) h (hEpi i)
  let hfinite : Module.Finite k (fieldHomology k X (j + 1)) :=
    TauCeti.finiteDimensional_of_exact hgδ
  let : Module.Finite k (fieldHomology k X (j + 1)) := hfinite
  have h₁ := (f (j + 1)).hom.finrank_eq_finrank_range_add_finrank_range_of_exact
    (g (j + 1)).hom hfg
  have h₂ := (g (j + 1)).hom.finrank_eq_finrank_range_add_finrank_range_of_exact δ.hom hgδ
  have h₃ := δ.hom.finrank_eq_finrank_range_add_finrank_range_of_exact (f j).hom hδf
  rw [ModuleCat.finrank_biprod, (eU (j + 1)).toLinearEquiv.finrank_eq,
    (eV (j + 1)).toLinearEquiv.finrank_eq, hf] at h₁
  rw [hf] at h₃
  exact ⟨hfinite, by change finrank k _ + finrank k _ = finrank k _ + finrank k (I j); omega⟩

end MetricReconstruction
