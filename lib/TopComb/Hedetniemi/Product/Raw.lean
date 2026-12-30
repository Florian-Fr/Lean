module

public import TopComb.Hedetniemi.KU.Geometry
public import TopComb.Hedetniemi.Height.OctHeight
public import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# The attaching maps of the cylinder over the nullhomotopy family

The powered-line family over the nullhomotopy family `P q j`, extended radially, gives the raw
attaching map; contracting it along the nullhomotopies gives odd maps to the unit sphere with
prescribed endpoints (`contractRaw_zero`, `contractRaw_one`, `contractRaw_odd`).
-/

@[expose] public section

noncomputable section
open Set Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height
open TopComb.Hedetniemi.KU

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000

namespace TopComb.Hedetniemi.ProductWitness

/-- The nullhomotopy family of the `j`-th iterate of the fourth power in sign dimension `2q`. -/
abbrev P (q j : ℕ) := Pj circlePt circleFourth (2*q) j
/-- The complex coordinate space of the frame. -/
abbrev E (h : ℕ) := FrameE h
/-- The sphere covering the real projective space. -/
abbrev Z (h : ℕ) := RPAbove h
/-- The complex coordinate space `ℂ^q`. -/
abbrev U (q : ℕ) := Fin q → ℂ
/-- The unit sphere of `E h × U q`. -/
abbrev A (h q : ℕ) := UnitSphere (E h × U q)
/-- The domain `Z h × S(E h)` of the attaching maps. -/
abbrev D (h : ℕ) := Z h × UnitSphere (E h)

/-- A real linear isomorphism from `ℝ^{2q}` to `ℂ^q`. -/
def toComplex (q : ℕ) : Hedetniemi.Height.W (2*q) ≃L[ℝ] U q := 
  (LinearEquiv.ofFinrankEq _ _ (by
    rw [show Module.finrank ℝ (Hedetniemi.Height.W (2*q)) = 2*q by simp [Hedetniemi.Height.W]]
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, Nat.mul_comm])).toContinuousLinearEquiv

/-- The identification of `ℝ²` with `ℂ` by the orthonormal basis `1, i`. -/
abbrev lineCoord := Complex.orthonormalBasisOneI.repr.symm

/-- The nullhomotopy family evaluated on the unit circle, as a family of points of the model sphere.
-/
def inputFamily (q j : ℕ) :
    C((P q j × I) × UnitSphere ℂ, UnitSphere (Hedetniemi.Height.V × Hedetniemi.Height.W (2*q))) :=
  ⟨fun x => x.1.1.val (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm x.2,x.1.2),
    continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst.fst).prodMk
        ((TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.continuous.comp continuous_snd).prodMk
          continuous_fst.snd))⟩

/-- The radial extension of `inputFamily` to `ℂ`. -/
def extFamily (q j : ℕ) (H : P q j) (t : I) (a : ℂ) : Hedetniemi.Height.V × Hedetniemi.Height.W
    (2*q) :=
  radial (inputFamily q j) ((H,t),a)

theorem extFamily_cont (q j : ℕ) :
    Continuous (fun p : (P q j × I) × ℂ => extFamily q j p.1.1 p.1.2 p.2) :=
  radial_continuous (inputFamily q j)

theorem extFamily_norm (q j : ℕ) (H : P q j) (t : I) (a : ℂ) :
    ‖extFamily q j H t a‖ = ‖a‖ := radial_norm _ _

theorem extFamily_reflect (q j : ℕ) (H : P q j) (t : I) (a : ℂ) :
    extFamily q j (flip H) t a =
      ((extFamily q j H t a).1,-(extFamily q j H t a).2) := by
  by_cases ha : a=0
  · subst a
    simp [extFamily,radial]
    rfl
  · simp only [extFamily,radial,dite_eq_right ha]
    change ‖a‖ • ((H.val (_,t)).val.1,-(H.val (_,t)).val.2) = _
    change _ = (‖a‖ • (H.val (_,t)).val.1,-(‖a‖ • (H.val (_,t)).val.2))
    rw [Prod.smul_mk,smul_neg]

theorem extFamily_zero (q j : ℕ) (H : P q j) (a : ℂ) :
    lineCoord (extFamily q j H 0 a).1 = powRad (2*j) a ∧
      (extFamily q j H 0 a).2=0 := by
  by_cases ha : a=0
  · subst a
    constructor
    · simp [extFamily,radial,powRad]
    · simp [extFamily,radial]
  · let z : Circle := normalized a ha
    have hh := H.2.1 (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm z)
    simp only [extFamily,radial,dite_eq_right ha]
    change lineCoord (‖a‖ • (H.val (_,0)).val.1) = _ ∧
      ‖a‖ • (H.val (_,0)).val.2=0
    rw [hh]
    constructor
    · simp only [Hedetniemi.Height.inclusion,map_smul]
      have hp := iterateCircle_fourth j (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm z)
      simp only [Homeomorph.apply_symm_apply] at hp
      have hp' := congrArg Subtype.val hp
      rw [TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply] at hp'
      change lineCoord (↑(iterateCircle circleFourth j _)) = (z:ℂ)^(4^j:ℕ) at hp'
      rw [hp']
      have e : 4^j = 2^(2*j) := by rw [pow_mul]; norm_num
      rw [e]
      simp only [powRad,ContinuousMap.coe_mk,radial,dite_eq_right ha,spherePower]
      rfl
    · change ‖a‖ • (0 : Hedetniemi.Height.W (2*q)) = 0
      exact smul_zero _

theorem extFamily_one (q j : ℕ) (H : P q j) (a : ℂ) :
    lineCoord (extFamily q j H 1 a).1 = (‖a‖:ℂ) ∧
      (extFamily q j H 1 a).2=0 := by
  by_cases ha : a=0
  · subst a
    simp [extFamily,radial]
  · have hh := H.2.2.1 (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (normalized a ha))
    simp only [extFamily,radial,dite_eq_right ha]
    change lineCoord (‖a‖ • (H.val (_,1)).val.1) = _ ∧
      ‖a‖ • (H.val (_,1)).val.2=0
    rw [hh]
    have hp : lineCoord circlePt.val=1 := by
      rw [← TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply]
      simp [circlePt]
    constructor
    · change lineCoord (‖a‖ • circlePt.val) = _
      rw [map_smul,hp]
      simp [Complex.real_smul]
    · change ‖a‖ • (0 : Hedetniemi.Height.W (2*q)) = 0
      exact smul_zero _

/-- The raw attaching family: the coordinate along `rpE z` is replaced by the value of the
nullhomotopy family. -/
def rawF (h q j : ℕ) (H : P q j) (t : I) (z : Z h) (x : E h) : E h × U q :=
  let e := rpE h z
  let p := extFamily q j H t (coef e x)
  (lineCoord p.1 • e + cut e x, toComplex q p.2)

theorem rawF_cont (h q j : ℕ) :
    Continuous (fun u : ((P q j × I) × (Z h × E h)) =>
      rawF h q j u.1.1 u.1.2 u.2.1 u.2.2) := by
  let e : Continuous (fun u : ((P q j × I) × (Z h × E h)) => rpE h u.2.1) :=
      (rpE h).continuous.comp continuous_snd.fst
  let x : Continuous (fun u : ((P q j × I) × (Z h × E h)) => u.2.2) := continuous_snd.snd
  have hp : Continuous (fun u : ((P q j × I) × (Z h × E h)) =>
      extFamily q j u.1.1 u.1.2 (coef (rpE h u.2.1) u.2.2)) :=
    (extFamily_cont q j).comp (continuous_fst.prodMk (continuous_coef.comp (e.prodMk x)))
  exact (((lineCoord.continuous.comp hp.fst).smul e).add
      (continuous_cut.comp (e.prodMk x))).prodMk ((toComplex q).continuous.comp hp.snd)

theorem rawF_nonzero (h q j : ℕ) (H : P q j) (t : I) (z : Z h) (x : UnitSphere (E h)) :
    rawF h q j H t z x.val ≠ 0 := by
  intro he
  let e := rpE h z
  let p := extFamily q j H t (coef e x.val)
  have h1 : lineCoord p.1 • e + cut e x.val = 0 :=
    congrArg Prod.fst he
  have h2 : toComplex q p.2 = 0 := congrArg Prod.snd he
  have hb : p.2=0 := (toComplex q).injective (h2.trans (map_zero _).symm)
  have hc := congrArg (coef e) h1
  rw [coef_add,coef_smul,coef_self _ (rpE_unit _ _),mul_one,coef_cut _ _
      (rpE_unit _ _),add_zero,coef_zero] at hc
  have hd : p.1=0 := lineCoord.injective (hc.trans (map_zero _).symm)
  have hP : p=0 := Prod.ext hd hb
  have hN := extFamily_norm q j H t (coef e x.val)
  change ‖p‖ = _ at hN
  rw [hP,norm_zero] at hN
  have ha : coef e x.val=0 := norm_eq_zero.mp hN.symm
  rw [hc,zero_smul,zero_add] at h1
  have hX := coef_eq_zero_cut_eq_zero ha h1
  have := norm_eq_of_mem_sphere x
  rw [hX,norm_zero] at this
  norm_num at this

theorem rawF_odd (h q j : ℕ) (H : P q j) (t : I) (z : Z h) (x : E h) :
    rawF h q j (flip H) t (-z) (-x) = -rawF h q j H t z x := by
  simp only [rawF]
  rw [rpE_odd,coef_neg,cut_neg,extFamily_reflect]
  change (lineCoord (extFamily q j H t (coef (rpE h z) x)).1 • (-rpE h z) +
      (-cut (rpE h z) x),toComplex q (-(extFamily q j H t (coef (rpE h z) x)).2)) = _
  rw [smul_neg,map_neg]
  apply Prod.ext
  · exact (neg_add _ _).symm
  · rfl

/-- The vector `|⟪e, x⟫| e + cut e x` with `e = rpE z`, extended by zero. -/
def mid (h q : ℕ) (d : D h) : E h × U q :=
  ((‖coef (rpE h d.1) d.2.val‖:ℂ) • rpE h d.1 + cut (rpE h d.1) d.2.val, 0)

/-- The vector `powRad (2j) ⟪e, x⟫ e + cut e x` with `e = rpE z`, extended by zero. -/
def rawF0 (h q j : ℕ) (d : D h) : E h × U q :=
  (powRad (2*j) (coef (rpE h d.1) d.2.val) • rpE h d.1 + cut (rpE h d.1) d.2.val,0)

theorem rawF_zero (h q j : ℕ) (H : P q j) (d : D h) :
    rawF h q j H 0 d.1 d.2.val = rawF0 h q j d := by
  have he := extFamily_zero q j H (coef (rpE h d.1) d.2.val)
  simp [rawF,rawF0,he.1,he.2]

theorem rawF_one (h q j : ℕ) (H : P q j) (d : D h) :
    rawF h q j H 1 d.1 d.2.val = mid h q d := by
  have he := extFamily_one q j H (coef (rpE h d.1) d.2.val)
  simp [rawF,mid,he.1,he.2]

/-- Homotopy from the nonnegative real coefficient plus complement to the pole. -/
def contractRaw (h q : ℕ) (t : I) (d : D h) : E h × U q :=
  let e := rpE h d.1
  let a := ‖coef e d.2.val‖
  (((1-(t:ℝ))*a+(t:ℝ):ℝ) • e + (1-(t:ℝ)) • cut e d.2.val,0)

theorem contractRaw_cont (h q : ℕ) :
    Continuous (fun u : I × D h => contractRaw h q u.1 u.2) := by
  let e : Continuous (fun u : I × D h => rpE h u.2.1) := (rpE h).continuous.comp continuous_snd.fst
  let x : Continuous (fun u : I × D h => u.2.2.val) :=
      continuous_subtype_val.comp continuous_snd.snd
  let t : Continuous (fun u : I × D h => (u.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((((continuous_const.sub t).mul ((continuous_coef.comp (e.prodMk x)).norm)).add t).smul
      e |>.add
    ((continuous_const.sub t).smul (continuous_cut.comp (e.prodMk x)))).prodMk continuous_const

theorem contractRaw_nonzero (h q : ℕ) (t : I) (d : D h) :
    contractRaw h q t d ≠ 0 := by
  intro he
  let e := rpE h d.1
  let a := ‖coef e d.2.val‖
  have H : ((1-(t:ℝ))*a+(t:ℝ)) • e + (1-(t:ℝ)) • cut e d.2.val = 0 :=
    congrArg Prod.fst he
  have hcoef := congrArg (coef e) H
  simp only [coef_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),coef_smul,coef_zero] at hcoef
  have hn : ‖e‖=1 := rpE_unit h d.1
  rw [coef_self _ hn,coef_cut _ _ hn,mul_one,mul_zero,add_zero] at hcoef
  have hcoefR : (1-(t:ℝ))*a+(t:ℝ)=0 := Complex.ofReal_eq_zero.mp hcoef
  have ht := t.2.1
  have ht1 := t.2.2
  have ha : 0≤a := norm_nonneg _
  have hmul := mul_nonneg (sub_nonneg.mpr ht1) ha
  have ht0 : (t:ℝ)=0 := by linarith
  have ha0 : a=0 := by linarith [show (1-(t:ℝ))*a=a by rw [ht0]; simp]
  have hcut : cut e d.2.val=0 := by simpa [ht0,ha0] using H
  have hx := coef_eq_zero_cut_eq_zero (norm_eq_zero.mp ha0) hcut
  have := norm_eq_of_mem_sphere d.2
  rw [hx,norm_zero] at this
  norm_num at this

theorem contractRaw_zero (h q : ℕ) (d : D h) :
    contractRaw h q 0 d = mid h q d := by
  simp [contractRaw,mid]

theorem contractRaw_one (h q : ℕ) (d : D h) :
    contractRaw h q 1 d = (rpE h d.1,0) := by
  simp [contractRaw]

theorem contractRaw_odd (h q : ℕ) (t : I) (d : D h) :
    contractRaw h q t (-d.1,-d.2) = -contractRaw h q t d := by
  apply Prod.ext
  · change (((1-(t:ℝ))*‖coef (rpE h (-d.1)) (-d.2.val)‖+(t:ℝ)) • rpE h (-d.1) + (1-(t:ℝ)) • cut
      (rpE h (-d.1)) (-d.2.val))
          = -(((1-(t:ℝ))*‖coef (rpE h d.1) d.2.val‖+(t:ℝ)) • rpE h d.1 + (1-(t:ℝ)) • cut (rpE h d.1)
              d.2.val)
    rw [rpE_odd,coef_neg,cut_neg,smul_neg,smul_neg,neg_add]
  · change (0 : U q) = -0
    simp

end TopComb.Hedetniemi.ProductWitness
