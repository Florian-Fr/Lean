module

public import TopComb.Hedetniemi.Gysin.RelativeBorelGysin
public import TopComb.Hedetniemi.Height.ActualConeTransfer
public import TopComb.Index.FadellHusseini.Spheres

/-!
# The Gysin sequence for four sign lines

For four sign lines over the Borel construction of a cone, restriction to the complement of the
zero section is computed through the unit sphere `S³` (`sign4_cone_gysin`).
-/

@[expose] public section

noncomputable section
open CategoryTheory MonoidalCategory Set Topology TauCeti AlgebraicTopology
open TopComb
open TopComb.RelativeDouble
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.Hedetniemi.RelativeGysin

open TopComb.Hedetniemi.Height
open TopComb.BorelDimension (Cone coneBase conePairBorel)
open TopComb.CyclicCohomologyRing (Coh sPow)
open TopComb.Volovikov.Periodicity (Fp)

/-- The complex coordinate space `ℂ²`, carrying the sign representation. -/
abbrev SignV := EuclideanSpace ℂ (Fin 2)
/-- The real coordinate space `ℝ⁴`. -/
abbrev RealV := EuclideanSpace ℝ (Fin 4)

/-- The sign action of the group of order two on `ℂ²`. -/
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

lemma sign_rank : Module.finrank ℝ SignV=4 := by
  rw [TauCeti.finrank_real_eq_two_mul_finrank_complex,finrank_euclideanSpace,Fintype.card_fin]

/-- Real coordinates of the complex rank-two sign representation. -/
def realify (v : SignV) : RealV :=
  WithLp.toLp 2 ![((WithLp.ofLp v) 0).re,((WithLp.ofLp v) 0).im,
    ((WithLp.ofLp v) 1).re,((WithLp.ofLp v) 1).im]

lemma continuous_realify : Continuous realify := by
  unfold realify
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>?_)
  fin_cases i
  · exact Complex.continuous_re.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
  · exact Complex.continuous_im.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
  · exact Complex.continuous_re.comp ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  · exact Complex.continuous_im.comp ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))

lemma realify_neg (v : SignV) : realify (-v) = -realify v := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [realify]

lemma realify_ne_zero {v : SignV} (hv : v≠0) : realify v≠0 := by
  intro hz
  apply hv
  have h0 := congrArg (fun x : RealV => WithLp.ofLp x 0) hz
  have h1 := congrArg (fun x : RealV => WithLp.ofLp x 1) hz
  have h2 := congrArg (fun x : RealV => WithLp.ofLp x 2) hz
  have h3 := congrArg (fun x : RealV => WithLp.ofLp x 3) hz
  simp [realify] at h0 h1 h2 h3
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact Complex.ext h0 h1
  · exact Complex.ext h2 h3

/-- Normalize the realification to the actual antipodal sphere S³. -/
def normSphere (v : {v : SignV // v≠0}) : TopComb.Examples.Sphere 3 :=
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

/-- The punctured complex sign representation maps equivariantly to S³;
this compares the punctured-vector restriction with the spherical one. -/
def normalizedProjection : EquivariantMap C2
    (NZ C2 (BorelDimension.Cone X) SignV) (TopComb.Examples.Sphere 3 × BorelDimension.Cone X) where
  toFun p := (normSphere ⟨p.val.1,p.property⟩,p.val.2)
  continuous_toFun := (continuous_normSphere.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
    (continuous_snd.comp continuous_subtype_val)
  map_smul' g p := Prod.ext (normSphere_smul g ⟨p.val.1,p.property⟩) rfl

lemma signNZ_restriction (n : ℕ) (z : ActualRel X n)
    (hz : restrictionPull (TopComb.Examples.Sphere 3) X n z=0) :
    restrictNZ (V:=SignV) (coneBase C2 X) n z=0 := by
  let f := normalizedProjection X
  have hh : liftPair (A:=nzSub (V:=SignV) (coneBase C2 X))
      (B:=restrictSub (TopComb.Examples.Sphere 3) X) f (fun _ h=>h) ≫
      restrictionMap (TopComb.Examples.Sphere 3) X =
      liftPair (nzProj (G:=C2) (X:=BorelDimension.Cone X) (V:=SignV)) (fun _ h=>h) := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    obtain ⟨⟨e,v⟩,rfl⟩ := borelMk_surjective z
    change borelMap (projectionMap (TopComb.Examples.Sphere 3) X) (borelMap f (borelMk C2 e v)) =
      borelMap (nzProj (G:=C2) (X:=BorelDimension.Cone X) (V:=SignV)) (borelMk C2 e v)
    simp only [borelMap_mk]
    rfl
  have he := congrArg
    (fun φ => TopPair.singularCohomologyMap (R:=Fp 2) (k:=ZMod 2) (M:=Fp 2) φ n z) hh
  rw [TopPair.singularCohomologyMap_comp_apply] at he
  change TopPair.singularCohomologyMap _ n (restrictionPull (TopComb.Examples.Sphere 3) X n z) =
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
    (hz : restrictionPull (TopComb.Examples.Sphere 3) X (b+i) z=0) :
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

/-- Exact Gysin kernel on the genuine Borel cone for four sign lines, expressed
as the fourth power of any nonzero class of H¹(BC₂; F₂), as required by the
height-transfer proof. No orientation or Euler-class calculation is assumed. -/
theorem sign4_cone_gysin (s : Coh 2 1) (hs : s≠0) (i : ℕ)
    (z : ActualRel X (4+i))
    (hz : restrictionPull (TopComb.Examples.Sphere 3) X (4+i) z=0) :
    ∃ y : ActualRel X i, actualCup 4 i (sPow 2 s 4) y=z :=
  cone_gysin_of_span X 4 sign_rank (sPow 2 s 4)
      (TopComb.CyclicCohomologyRing.exists_smul_sPow hs 4) i z hz

end TopComb.Hedetniemi.RelativeGysin
