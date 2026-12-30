module

public import TopComb.Hedetniemi.Gysin.RelativeBorelGysin
public import TopComb.Hedetniemi.Height.ActualConeTransfer
public import TopComb.Index.FadellHusseini.Spheres
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# The Gysin sequence for eight sign lines

For eight sign lines over the Borel construction of a cone, restriction to the complement of the
zero section is computed through the unit sphere `S⁷`, giving the Gysin statement used in the
octonionic height argument (`sign8_cone_gysin`).
-/

@[expose] public section

noncomputable section
open CategoryTheory MonoidalCategory Set Topology TauCeti AlgebraicTopology
open TopComb
open TopComb.RelativeDouble
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.Hedetniemi.SignEightGysin

open TopComb.Hedetniemi.RelativeGysin
open TopComb.Hedetniemi.Height
open TopComb.BorelDimension (Cone coneBase conePairBorel)
open TopComb.CyclicCohomologyRing (Coh sPow)
open TopComb.Volovikov.Periodicity (Fp)

/-- The complex coordinate space `ℂ⁴`, carrying the sign representation. -/
abbrev SignV := EuclideanSpace ℂ (Fin 4)
/-- The real coordinate space `ℝ⁸`. -/
abbrev RealV := EuclideanSpace ℝ (Fin 8)

/-- The sign action of the group of order two on `ℂ⁴`. -/
local instance signVAction : DistribMulAction C2 SignV :=
  DistribMulAction.compHom (M:=ℤˣ) _ TopComb.FadellHusseini.toUnits

lemma signV_smul (g : C2) (v : SignV) :
    g • v=TopComb.FadellHusseini.toUnits g • v := rfl

local instance signVComm : SMulCommClass C2 ℂ SignV where
  smul_comm g c v := by
    rw [signV_smul,signV_smul]
    rcases Int.units_eq_one_or (TopComb.FadellHusseini.toUnits g) with h|h
    · simp [h]
    · rw [h,Units.neg_smul,Units.neg_smul,one_smul,one_smul,smul_neg]

attribute [local instance] borelContinuousConstSMul

lemma sign_rank : Module.finrank ℝ SignV=8 := by
  rw [TauCeti.finrank_real_eq_two_mul_finrank_complex,finrank_euclideanSpace,Fintype.card_fin]

/-- Realification of the complex rank-four sign representation. -/
def realify (v : SignV) : RealV :=
  TauCeti.complexEuclideanRealLinearIsometryEquiv 4 v

lemma continuous_realify : Continuous realify :=
  (TauCeti.complexEuclideanRealLinearIsometryEquiv 4).continuous

lemma realify_neg (v : SignV) : realify (-v) = -realify v :=
  map_neg _ v

lemma realify_ne_zero {v : SignV} (hv : v≠0) : realify v≠0 := by
  intro h
  apply hv
  exact (TauCeti.complexEuclideanRealLinearIsometryEquiv 4).injective (h.trans (map_zero _).symm)

/-- Normalize the realification to the actual antipodal sphere S⁷. -/
def normSphere (v : {v : SignV // v≠0}) : TopComb.Examples.Sphere 7 :=
  ⟨‖realify v.val‖⁻¹ • realify v.val, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (realify_ne_zero v.property))⟩

lemma continuous_normSphere : Continuous normSphere := by
  refine Continuous.subtype_mk ?_ _
  refine (((continuous_realify.comp continuous_subtype_val).norm.inv₀
    fun v => norm_ne_zero_iff.mpr (realify_ne_zero v.property))).smul
      (continuous_realify.comp continuous_subtype_val)

lemma normSphere_smul (g : C2) (v : {v : SignV // v≠0}) :
    normSphere ⟨g • v.val,(smul_ne_zero_iff_ne g).2 v.property⟩=g • normSphere v := by
  apply Subtype.ext
  rw [TopComb.FadellHusseini.smul_sphere,TauCeti.Sphere.coe_intUnits_smul]
  change ‖realify (g • v.val)‖⁻¹ • realify (g • v.val) =
    (((TopComb.FadellHusseini.toUnits g : ℤ)) : ℝ) •
      (‖realify v.val‖⁻¹ • realify v.val)
  rw [signV_smul]
  rcases Int.units_eq_one_or (TopComb.FadellHusseini.toUnits g) with h|h
  · simp [h]
  · rw [h,Units.neg_smul,one_smul,realify_neg,norm_neg,smul_neg]
    simp

variable (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]

/-- The punctured complex sign representation maps equivariantly to S⁷;
this compares the punctured-vector restriction with the spherical one. -/
def normalizedProjection : EquivariantMap C2
    (NZ C2 (BorelDimension.Cone X) SignV) (TopComb.Examples.Sphere 7 × BorelDimension.Cone X) where
  toFun p := (normSphere ⟨p.val.1,p.property⟩,p.val.2)
  continuous_toFun := (continuous_normSphere.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
    (continuous_snd.comp continuous_subtype_val)
  map_smul' g p := Prod.ext (normSphere_smul g ⟨p.val.1,p.property⟩) rfl

lemma signNZ_restriction (n : ℕ) (z : ActualRel X n)
    (hz : restrictionPull (TopComb.Examples.Sphere 7) X n z=0) :
    restrictNZ (V:=SignV) (coneBase C2 X) n z=0 := by
  let f := normalizedProjection X
  have hh : liftPair (A:=nzSub (V:=SignV) (coneBase C2 X))
      (B:=restrictSub (TopComb.Examples.Sphere 7) X) f (fun _ h=>h) ≫
      restrictionMap (TopComb.Examples.Sphere 7) X =
      liftPair (nzProj (G:=C2) (X:=BorelDimension.Cone X) (V:=SignV)) (fun _ h=>h) := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    obtain ⟨⟨e,v⟩,rfl⟩ := borelMk_surjective z
    change borelMap (projectionMap (TopComb.Examples.Sphere 7) X) (borelMap f (borelMk C2 e v)) =
      borelMap (nzProj (G:=C2) (X:=BorelDimension.Cone X) (V:=SignV)) (borelMk C2 e v)
    simp only [borelMap_mk]
    rfl
  have he := congrArg
    (fun φ => TopPair.singularCohomologyMap (R:=Fp 2) (k:=ZMod 2) (M:=Fp 2) φ n z) hh
  rw [TopPair.singularCohomologyMap_comp_apply] at he
  change TopPair.singularCohomologyMap _ n (restrictionPull (TopComb.Examples.Sphere 7) X n z) =
    restrictNZ (V:=SignV) (coneBase C2 X) n z at he
  rw [hz,map_zero] at he
  exact he.symm

set_option maxHeartbeats 2000000 in
/-- On an actual cone, every absolute Euler class in degree b is a pullback
from BG. If a fixed class w spans that degree, relative Gysin factors
through multiplication by w. -/
theorem cone_gysin_of_span (b : ℕ) (hb : Module.finrank ℝ SignV=b) (w : Coh 2 b)
    (hspan : ∀ x : Coh 2 b, ∃ c : ZMod 2, c • w=x) (i : ℕ)
    (z : ActualRel X (b+i))
    (hz : restrictionPull (TopComb.Examples.Sphere 7) X (b+i) z=0) :
    ∃ y : ActualRel X i, actualCup b i w y=z := by
  subst b
  obtain ⟨t,ht⟩ := goodThom_exists (G:=C2) (X:=BorelDimension.Cone X) (V:=SignV) (k:=ZMod 2)
  obtain ⟨y,hy⟩ := relative_gysin_kernel (coneBase C2 X) t ht rfl z
    (signNZ_restriction X _ z hz)
  let e : Coh 2 (Module.finrank ℝ SignV) :=
    TopCat.singularCohomologyMap (R:=Fp 2) (k:=ZMod 2) (M:=Fp 2)
      (TopComb.BorelDimension.apexSection C2 X) _ (borelEuler t)
  have he : actualBase X _ e = borelEuler t := TopComb.BorelDimension.map_proj_apexSection
    (Fp 2) _ _
  obtain ⟨c,hc⟩ := hspan e
  let U := conePairBorel C2 X
  let d := Module.finrank ℝ SignV
  let L := U.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom d i (d+i) rfl
  let a := actualBase X d w
  have hE : c • a = borelEuler t :=
    (map_smul (actualBase X d) c w).symm.trans ((congrArg (actualBase X d) hc).trans he)
  refine ⟨c • y,?_⟩
  calc
    actualCup d i w (c • y) = L a (c • y) := by
      have h := TopPair.pullbackCup_apply (M:=Fp 2) (conePairBorel C2 X)
        (borelProjHom C2 (BorelDimension.Cone X)) rfl (c • y) w
      have hu : (ρ_ (Fp 2)).hom = (λ_ (Fp 2)).hom :=
        (unitors_equal (C:=ModuleCat (ZMod 2))).symm
      rw [hu] at h
      exact h
    _ = c • L a y := map_smul (L a) c y
    _ = L (c • a) y := (map_smul (L.flip y) c a).symm
    _ = L (borelEuler t) y := congrArg (fun a => L a y) hE
    _ = z := hy

/-- Exact Gysin kernel on the genuine Borel cone for eight sign lines, expressed
as the eighth power of any nonzero class of H¹(BC₂; F₂), as required by the
height-transfer proof. No orientation or Euler-class calculation is assumed. -/
theorem sign8_cone_gysin (s : Coh 2 1) (hs : s≠0) (i : ℕ)
    (z : ActualRel X (8+i))
    (hz : restrictionPull (TopComb.Examples.Sphere 7) X (8+i) z=0) :
    ∃ y : ActualRel X i, actualCup 8 i (sPow 2 s 8) y=z :=
  cone_gysin_of_span X 8 sign_rank (sPow 2 s 8)
      (TopComb.CyclicCohomologyRing.exists_smul_sPow hs 8) i z hz

end TopComb.Hedetniemi.SignEightGysin
