module

public import TopComb.Hedetniemi.KU.Cover

/-!
# The double mapping cylinder of the large witness has index above 397

The join of the `2^r`-th power on the complex line spanned by `z` and the identity on its
orthogonal complement is an odd map `attachF`; together with the constant attaching map
`attachC` it defines the double mapping cylinder `CylinderY` with its free involution. The
K-theory obstruction gives `no_cylinder_map`, and for the parameters `64` and `68` the cylinder
`actY 64 68` admits no odd map to `S^397` (`largeWitness_not_indexLE`).
-/

@[expose] public section

noncomputable section
namespace TopComb.Hedetniemi.KU
open Metric Topology WithLp
open scoped unitInterval
section Powered
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The map applying the `2^r`-th power to the coordinate along `e` and the identity orthogonally to
`e`. -/
def powerVector (r : ℕ) (e x : E) : E :=
  powRad r (coef e x) • e + cut e x

theorem powerVector_norm (r : ℕ) (e x : E) (he : ‖e‖=1) : ‖powerVector r e x‖=‖x‖ := by
  have hOrth (a:ℂ) : inner ℂ (a•e) (cut e x)=0 := by
    rw [inner_smul_left]
    change star a*coef e (cut e x)=0
    rw [coef_cut e x he,mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hOrth (powRad r (coef e x)))
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hOrth (coef e x))
  have hh : coef e x•e+cut e x=x := by simp [cut]
  rw [hh] at h2
  rw [norm_smul,powRad_norm] at h1
  rw [norm_smul] at h2
  unfold powerVector
  nlinarith [norm_nonneg (powRad r (coef e x)•e+cut e x),norm_nonneg x]

theorem powerVector_cont (r : ℕ) : Continuous (fun p : E×E => powerVector r p.1 p.2) :=
  (((powRad r).continuous.comp continuous_coef).smul continuous_fst).add continuous_cut

theorem powerVector_odd (r : ℕ) (e x : E) : powerVector r (-e) (-x)= -powerVector r e x := by
  unfold powerVector
  rw [coef_neg,cut_neg,smul_neg,neg_add]

theorem powerVector_pos_smul (r : ℕ) (e x : E) (a:ℝ) (ha:0≤a) :
    powerVector r e (a•x) = a•powerVector r e x := by
  have hs : a•x=(a:ℂ)•x := by
    rw [← IsScalarTower.algebraMap_smul ℂ a x]
    rfl
  rw [hs,powerVector,coef_smul,cut_smul]
  have hp : powRad r ((a:ℂ)*coef e x)=a•powRad r (coef e x) := by
    rw [← Complex.real_smul]
    exact TopComb.Hedetniemi.radial_pos_smul (spherePower r) () (coef e x) a ha
  rw [hp,smul_assoc,powerVector,smul_add]
  congr 1

end Powered
end TopComb.Hedetniemi.KU

noncomputable section
namespace TopComb.Hedetniemi
open Metric Topology WithLp
open scoped unitInterval
section Transport
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map of unit spheres induced by a linear equivalence, followed by normalization. -/
def sphereTransport (e : U ≃L[ℝ] V) : C(UnitSphere U,UnitSphere V) :=
  ⟨fun x => normalized (e x.val) (by
      intro hh
      have hx := e.injective (by simpa using hh : e x.val=e 0)
      have hn := norm_eq_of_mem_sphere x
      rw [hx,norm_zero] at hn
      norm_num at hn),
    by
      apply Continuous.subtype_mk
      unfold NormedSpace.normalize
      apply Continuous.smul
      · apply Continuous.inv₀ ((e.continuous.comp continuous_subtype_val).norm)
        intro x hx
        have h := e.injective (by simpa using norm_eq_zero.mp hx : e x.val=e 0)
        have hn := norm_eq_of_mem_sphere x
        rw [h,norm_zero] at hn
        norm_num at hn
      · exact e.continuous.comp continuous_subtype_val⟩

theorem sphereTransport_neg (e : U ≃L[ℝ] V) (x : UnitSphere U) :
    sphereTransport e (sphereNeg x)=sphereNeg (sphereTransport e x) := by
  apply Subtype.ext
  change NormedSpace.normalize (e (-x.val))= -NormedSpace.normalize (e x.val)
  rw [map_neg,NormedSpace.normalize_neg]

theorem sphereTransport_inverse (e : U ≃L[ℝ] V) (x : UnitSphere U) :
    sphereTransport e.symm (sphereTransport e x)=x := by
  apply Subtype.ext
  change NormedSpace.normalize (e.symm (NormedSpace.normalize (e x.val)))=x.val
  have he : e.symm (NormedSpace.normalize (e x.val))=‖e x.val‖⁻¹•x.val := by
    rw [NormedSpace.normalize,map_smul,e.symm_apply_apply]
  rw [he,NormedSpace.normalize_smul]
  have h : 0 < ‖e x.val‖ := norm_pos_iff.mpr (by
    intro hh
    have h:=e.injective (by simpa using hh : e x.val=e 0)
    have hn:=norm_eq_of_mem_sphere x
    rw [h,norm_zero] at hn
    norm_num at hn)
  have hsg : SignType.sign (‖e x.val‖⁻¹ : ℝ)=1 := sign_eq_one_iff.mpr (inv_pos.mpr h)
  rw [hsg]
  simp [NormedSpace.normalize,norm_eq_of_mem_sphere]

/-- The homeomorphism of unit spheres induced by a linear equivalence. -/
def sphereHomeo (e : U ≃L[ℝ] V) : UnitSphere U ≃ₜ UnitSphere V where
  toFun := sphereTransport e
  invFun := sphereTransport e.symm
  left_inv := sphereTransport_inverse e
  right_inv := sphereTransport_inverse e.symm
  continuous_toFun := (sphereTransport e).continuous
  continuous_invFun := (sphereTransport e.symm).continuous

theorem sphereHomeo_odd (e : U ≃L[ℝ] V) (x : UnitSphere U) :
    sphereHomeo e (sphereNeg x)=sphereNeg (sphereHomeo e x) := sphereTransport_neg e x

end Transport
end TopComb.Hedetniemi

noncomputable section
namespace TopComb.Hedetniemi
open Metric Topology
open scoped unitInterval
section TransportHomotopy
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {n : ℕ}

/-- A homeomorphism from the unit sphere of a real space of dimension `n + 1` to the standard
sphere. -/
def sphereModel (h : Module.finrank ℝ V=n+1) : UnitSphere V ≃ₜ UnitSphere (EReal n) :=
  sphereHomeo (LinearEquiv.ofFinrankEq V (EReal n)
      (h.trans (by simp [EReal,finrank_euclideanSpace]))).toContinuousLinearEquiv

theorem sphereModel_odd (h : Module.finrank ℝ V=n+1) (x:UnitSphere V) :
    sphereModel h (sphereNeg x)=sphereNeg (sphereModel h x) := sphereHomeo_odd _ x

theorem sphereModel_symm_odd (h : Module.finrank ℝ V=n+1) (x:UnitSphere (EReal n)) :
    (sphereModel h).symm (sphereNeg x)=sphereNeg ((sphereModel h).symm x) := by
  apply (sphereModel h).injective
  rw [Homeomorph.apply_symm_apply,sphereModel_odd,Homeomorph.apply_symm_apply]

theorem oddSphere_homotopy_general (h : Module.finrank ℝ V=n+1) (hdim : n+1<Module.finrank ℝ W)
    (f g : C(UnitSphere V,UnitSphere W))
    (hf : ∀ x,(f (sphereNeg x)).val = -(f x).val)
    (hg : ∀ x,(g (sphereNeg x)).val = -(g x).val) :
    ∃ H : f.Homotopy g,∀ t x,(H (t,sphereNeg x)).val= -(H (t,x)).val := by
  let e := sphereModel h
  let f' : C(UnitSphere (EReal n),UnitSphere W) := f.comp ⟨e.symm,e.symm.continuous⟩
  let g' : C(UnitSphere (EReal n),UnitSphere W) := g.comp ⟨e.symm,e.symm.continuous⟩
  have hf' : ∀ x,(f' (sphereNeg x)).val= -(f' x).val := by
    intro x
    change (f (e.symm (sphereNeg x))).val= -(f (e.symm x)).val
    rw [sphereModel_symm_odd h x]
    exact hf _
  have hg' : ∀ x,(g' (sphereNeg x)).val= -(g' x).val := by
    intro x
    change (g (e.symm (sphereNeg x))).val= -(g (e.symm x)).val
    rw [sphereModel_symm_odd h x]
    exact hg _
  obtain ⟨H,he,h0,h1⟩ := oddSphere_homotopy hdim f' g' hf' hg'
  let P : f.Homotopy g := {
    toFun := fun p => H (p.1,e p.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    map_zero_left := by intro x; rw [h0]; change f (e.symm (e x))=f x; rw [e.symm_apply_apply]
    map_one_left := by intro x; rw [h1]; change g (e.symm (e x))=g x; rw [e.symm_apply_apply] }
  refine ⟨P,?_⟩
  intro t x
  change (H (t,e (sphereNeg x))).val= -(H (t,e x)).val
  rw [sphereModel_odd h x]
  exact he _ _
end TransportHomotopy
end TopComb.Hedetniemi

noncomputable section
namespace TopComb.Hedetniemi
open Metric Topology WithLp
open scoped unitInterval

theorem normalized_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) (hx : x≠0) : ‖x‖ • (normalized x hx).val=x := by
  change ‖x‖ • (‖x‖⁻¹ • x)=x
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

namespace KU

theorem no_rp_sphere_homotopy (k r : ℕ) (hk:0<k)
    (H : C(I × (RPAbove (k+r) × UnitSphere (FrameE (k+r))),
      UnitSphere (FrameE (k+r) × (Fin k→ℂ))))
    (he : ∀ t z x,(H (t,-z,sphereNeg x)).val= -(H (t,z,x)).val)
    (h0 : ∀ z x,(H (0,z,x)).val=(powerVector r (rpE (k+r) z) x.val,0))
    (h1 : ∀ z x,(H (1,z,x)).val=(rpE (k+r) z,0)) : False := by
  let B := I×RPAbove (k+r)
  let D := FrameE (k+r)
  let W := D×(Fin k→ℂ)
  let H' : C(B×UnitSphere D,UnitSphere W) :=
    ⟨fun p=>H (p.1.1,p.1.2,p.2),H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  let R : SphereFamily (Z:=RPAbove (k+r)) (E:=D) k :=
    ⟨radial H',radial_continuous H'⟩
  have hR : ∀ t z x,R ((t,z),x)=0↔x=0 := by
    intro t z x
    have hh := radial_norm H' ((t,z),x)
    change ‖R ((t,z),x)‖=‖x‖ at hh
    rw [← norm_eq_zero,hh,norm_eq_zero]
  have hE : ∀ t z x,R ((t,-z),-x)= -R ((t,z),x) := by
    intro t z x
    exact radial_equivariant H' (fun p => (p.1,-p.2)) (fun p x=>he p.1 p.2 x) (t,z) x
  have hR0 : ∀ z x,R ((0,z),x)=(powerVector r (rpE (k+r) z) x,0) := by
    intro z x
    by_cases hx:x=0
    · subst x
      change radial H' ((0,z),0)=_
      have h : powerVector r (rpE (k+r) z) 0=0 :=
          norm_eq_zero.mp (by rw [powerVector_norm _ _ _ (rpE_unit _ z),norm_zero])
      simp [radial,h]
      rfl
    · change radial H' ((0,z),x)=_
      rw [radial,dite_eq_right hx]
      change ‖x‖ • (H (0,z,normalized x hx)).val=_
      rw [h0]
      apply Prod.ext
      · change ‖x‖ • powerVector r (rpE (k+r) z) (normalized x hx).val = _
        rw [← powerVector_pos_smul _ _ _ _ (norm_nonneg _),normalized_scale]
      · simp
  have hR1 : ∀ z x,R ((1,z),x)=((‖x‖:ℂ)•rpE (k+r) z,0) := by
    intro z x
    by_cases hx:x=0
    · subst x
      change radial H' ((1,z),0)=_
      simp [radial]
      rfl
    · change radial H' ((1,z),x)=_
      rw [radial,dite_eq_right hx]
      change ‖x‖ • (H (1,z,normalized x hx)).val=_
      rw [h1]
      apply Prod.ext
      · exact (IsScalarTower.algebraMap_smul ℂ ‖x‖ (rpE (k+r) z)).symm
      · simp
  exact no_rp_sphere_family k r hk R hE hR hR0 hR1
end KU
end TopComb.Hedetniemi

noncomputable section
namespace TopComb.Hedetniemi.KU
open Metric Topology
open scoped unitInterval

/-- The space `ℂ^{q+1+r+1} × ℂ^q` containing the small sphere. -/
abbrev SmallSpace (q r : ℕ) := FrameE (q+1+r)×(Fin q→ℂ)
/-- The space `ℂ^{q+1+r+1} × ℂ^{q+1}` containing the large sphere. -/
abbrev LargeSpace (q r : ℕ) := FrameE (q+1+r)×(Fin (q+1)→ℂ)
/-- The unit sphere of `SmallSpace q r`. -/
abbrev SmallSphere (q r : ℕ) := UnitSphere (SmallSpace q r)
/-- The unit sphere of `LargeSpace q r`. -/
abbrev LargeSphere (q r : ℕ) := UnitSphere (LargeSpace q r)
/-- The domain `S^{2(q+1+r)+1} × S(ℂ^{q+1+r+1})` of the attaching maps. -/
abbrev AttachDom (q r : ℕ) := RPAbove (q+1+r)×UnitSphere (FrameE (q+1+r))

theorem frameE_finrank (h:ℕ) : Module.finrank ℝ (FrameE h)=2*(h+1) := by
  rw [← Module.finrank_mul_finrank ℝ ℂ
      (FrameE h),Complex.finrank_real_complex,finrank_euclideanSpace,Fintype.card_fin]

theorem complexPi_finrank (q:ℕ) : Module.finrank ℝ (Fin q→ℂ)=2*q := by
  rw [Module.finrank_pi_fintype,Complex.finrank_real_complex]
  simp [Nat.mul_comm]

theorem small_finrank (q r:ℕ) : Module.finrank ℝ (SmallSpace q r)=2*(q+1+r+1)+2*q := by
  rw [Module.finrank_prod,frameE_finrank,complexPi_finrank]

theorem large_finrank (q r:ℕ) : Module.finrank ℝ (LargeSpace q r)=2*(q+1+r+1)+2*(q+1) := by
  rw [Module.finrank_prod,frameE_finrank,complexPi_finrank]

/-- The inclusion of `SmallSpace q r` into `LargeSpace q r` by a zero coordinate. -/
def pad (q r : ℕ) (x : SmallSpace q r) : LargeSpace q r := (x.1,Fin.lastCases 0 x.2)

theorem pad_norm (q r : ℕ) (x : SmallSpace q r) : ‖pad q r x‖=‖x‖ := by
  have hh : ‖(Fin.lastCases 0 x.2 : Fin (q+1)→ℂ)‖=‖x.2‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp only [Fin.lastCases_castSucc]; exact norm_le_pi_norm _ _
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      have w := norm_le_pi_norm (Fin.lastCases 0 x.2 : Fin (q+1)→ℂ) i.castSucc
      simpa only [Fin.lastCases_castSucc] using w
  rw [Prod.norm_def,Prod.norm_def]
  change max ‖x.1‖ ‖(Fin.lastCases 0 x.2 : Fin (q+1)→ℂ)‖=max ‖x.1‖ ‖x.2‖
  rw [hh]

theorem pad_cont (q r : ℕ) : Continuous (pad q r) := by
  apply continuous_fst.prodMk
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simp only [Fin.lastCases_last]; exact continuous_const
  | cast i => simp only [Fin.lastCases_castSucc]; exact (continuous_apply i).comp continuous_snd

theorem pad_odd (q r : ℕ) (x:SmallSpace q r) : pad q r (-x)= -pad q r x := by
  apply Prod.ext
  · rfl
  · funext i
    induction i using Fin.lastCases with
    | last => simp [pad]
    | cast i => simp [pad]

/-- The inclusion of the small sphere into the large sphere. -/
def padSphere (q r:ℕ) : C(SmallSphere q r,LargeSphere q r) :=
  ⟨fun x=>⟨pad q r x.val,mem_sphere_zero_iff_norm.mpr (by rw [pad_norm,norm_eq_of_mem_sphere])⟩,
    ((pad_cont q r).comp continuous_subtype_val).subtype_mk _⟩

/-- The attaching map `(z, x) ↦ powerVector r (rpE z) x`. -/
def attachF (q r : ℕ) : C(AttachDom q r,SmallSphere q r) :=
  ⟨fun p=>⟨(powerVector r (rpE (q+1+r) p.1) p.2.val,0),mem_sphere_zero_iff_norm.mpr (by
    rw [Prod.norm_def,powerVector_norm _ _ _
        (rpE_unit _ _),norm_eq_of_mem_sphere,norm_zero,max_eq_left (by norm_num)])⟩,
    (((powerVector_cont r).comp (((rpE (q+1+r)).continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const).subtype_mk _⟩

/-- The attaching map `(z, x) ↦ rpE z`. -/
def attachC (q r:ℕ) : C(AttachDom q r,SmallSphere q r) :=
  ⟨fun p=>⟨(rpE (q+1+r) p.1,0),mem_sphere_zero_iff_norm.mpr (by
    rw [Prod.norm_def,rpE_unit,norm_zero,max_eq_left (by norm_num)])⟩,
    (((rpE (q+1+r)).continuous.comp continuous_fst).prodMk continuous_const).subtype_mk _⟩

theorem pad_attachF (q r : ℕ) (z:RPAbove (q+1+r)) (x:UnitSphere (FrameE (q+1+r))) :
    (padSphere q r (attachF q r (z,x))).val=(powerVector r (rpE (q+1+r) z) x.val,0) := by
  apply Prod.ext
  · rfl
  · funext i
    induction i using Fin.lastCases <;> simp [padSphere,pad,attachF]

theorem pad_attachC (q r : ℕ) (z:RPAbove (q+1+r)) (x:UnitSphere (FrameE (q+1+r))) :
    (padSphere q r (attachC q r (z,x))).val=(rpE (q+1+r) z,0) := by
  apply Prod.ext
  · rfl
  · funext i
    induction i using Fin.lastCases <;> simp [padSphere,pad,attachC]

theorem attachF_odd (q r : ℕ) (z : RPAbove (q+1+r)) (x : UnitSphere (FrameE (q+1+r))) :
    attachF q r (-z,sphereNeg x)=sphereNeg (attachF q r (z,x)) := by
  apply Subtype.ext
  apply Prod.ext
  · change powerVector r (rpE (q+1+r) (-z)) (-x.val)= -powerVector r (rpE (q+1+r) z) x.val
    rw [rpE_odd,powerVector_odd]
  · simp [attachF,sphereNeg]

theorem attachC_odd (q r : ℕ) (z : RPAbove (q+1+r)) (x : UnitSphere (FrameE (q+1+r))) :
    attachC q r (-z,sphereNeg x)=sphereNeg (attachC q r (z,x)) := by
  apply Subtype.ext
  apply Prod.ext
  · exact rpE_odd _ _
  · simp [attachC,sphereNeg]

/-- The antipodal map of the small sphere. -/
def negA (q r:ℕ) : C(SmallSphere q r,SmallSphere q r) :=
  ⟨sphereNeg,(continuous_subtype_val.neg).subtype_mk _⟩
/-- The free involution `(z, x) ↦ (-z, -x)` of the domain of the attaching maps. -/
def negD (q r:ℕ) : C(AttachDom q r,AttachDom q r) :=
  ⟨fun p=>(-p.1,sphereNeg p.2),continuous_fst.neg.prodMk
    (((continuous_subtype_val.comp continuous_snd).neg).subtype_mk _)⟩

/-- The double mapping cylinder of the attaching maps `attachF q r` and `attachC q r`. -/
abbrev CylinderY (q r : ℕ) := Cylinder (attachF q r) (attachC q r)

/-- The free involution of the double mapping cylinder `CylinderY q r`. -/
def actY (q r : ℕ) : C(CylinderY q r,CylinderY q r) :=
  Cylinder.act (attachF q r) (attachC q r) (negA q r) (negD q r)
    (fun p=>attachF_odd q r p.1 p.2) (fun p=>attachC_odd q r p.1 p.2)

theorem no_cylinder_map (q r n : ℕ) (hn : Module.finrank ℝ (SmallSpace q r)=n+1)
    (g : C(CylinderY q r,LargeSphere q r))
    (hg : ∀ y,g (actY q r y)=sphereNeg (g y)) : False := by
  let f:=attachF q r
  let c:=attachC q r
  let j:=padSphere q r
  let α:=g.comp (Cylinder.left f c)
  have hα : ∀ x,(α (sphereNeg x)).val= -(α x).val := by
    intro x
    change (g (Cylinder.left f c (sphereNeg x))).val= -(g (Cylinder.left f c x)).val
    have hEq : Cylinder.left f c (sphereNeg x)=actY q r (Cylinder.left f c x) := rfl
    rw [hEq,hg]
    rfl
  have hj : ∀ x,(j (sphereNeg x)).val= -(j x).val := fun x=>pad_odd q r x.val
  have hdim : n+1<Module.finrank ℝ (LargeSpace q r) := by
    rw [← hn,small_finrank,large_finrank]
    omega
  obtain ⟨P,hP⟩:=oddSphere_homotopy_general hn hdim j α hj hα
  let F := P.comp (ContinuousMap.Homotopy.refl f)
  let G := Cylinder.restrictionHomotopy f c g
  let L := P.symm.comp (ContinuousMap.Homotopy.refl c)
  let H := (F.trans G).trans L
  have hF : ∀ t z x,(F (t,-z,sphereNeg x)).val= -(F (t,z,x)).val := by
    intro t z x
    simp only [F,ContinuousMap.Homotopy.comp_apply]
    change (P (t,f (-z,sphereNeg x))).val= -(P (t,f (z,x))).val
    rw [attachF_odd]
    exact hP _ _
  have hG : ∀ t z x,(G (t,-z,sphereNeg x)).val= -(G (t,z,x)).val := by
    intro t z x
    have h := Cylinder.restrictionHomotopy_equivariant f c (negA q r) (negD q r)
      (fun p=>attachF_odd q r p.1 p.2) (fun p=>attachC_odd q r p.1 p.2)
      sphereNeg g hg t (z,x)
    exact congrArg Subtype.val h
  have hL : ∀ t z x,(L (t,-z,sphereNeg x)).val= -(L (t,z,x)).val := by
    intro t z x
    simp only [L,ContinuousMap.Homotopy.comp_apply,ContinuousMap.Homotopy.symm_apply]
    change (P (unitInterval.symm t,c (-z,sphereNeg x))).val= -(P (unitInterval.symm t,c (z,x))).val
    rw [attachC_odd]
    exact hP _ _
  have hH : ∀ t z x,(H (t,-z,sphereNeg x)).val= -(H (t,z,x)).val := by
    intro t z x
    simp only [H,ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> first | apply hF | apply hG | apply hL
  exact no_rp_sphere_homotopy (q+1) r (by omega) H.toContinuousMap hH
    (fun z x => by
      change (H (0,(z,x))).val=_
      exact (congrArg Subtype.val (H.map_zero_left (z,x))).trans (pad_attachF q r z x))
    (fun z x => by
      change (H (1,(z,x))).val=_
      exact (congrArg Subtype.val (H.map_one_left (z,x))).trans (pad_attachC q r z x))

end TopComb.Hedetniemi.KU

noncomputable section
namespace TopComb.Hedetniemi.KU
open Metric Topology
open scoped unitInterval

theorem largeWitness_not_indexLE : ¬ TopComb.IndexLE (actY 64 68) 397 := by
  rintro ⟨u,hu,he⟩
  have hb : Module.finrank ℝ (LargeSpace 64 68)=397+1 := by rw [large_finrank]
  let e := sphereModel hb
  let U : C(CylinderY 64 68,UnitSphere (EReal 397)) :=
    ⟨fun y=>⟨u y,mem_sphere_zero_iff_norm.mpr (hu y)⟩,u.continuous.subtype_mk _⟩
  let g : C(CylinderY 64 68,LargeSphere 64 68) :=
    (⟨e.symm,e.symm.continuous⟩ : C(_, _)).comp U
  have hg : ∀ y,g (actY 64 68 y)=sphereNeg (g y) := by
    intro y
    change e.symm (U (actY 64 68 y))=sphereNeg (e.symm (U y))
    have hU : U (actY 64 68 y)=sphereNeg (U y) := Subtype.ext (he y)
    rw [hU]
    exact sphereModel_symm_odd hb (U y)
  exact no_cylinder_map 64 68 395 (by rw [small_finrank]) g hg

end TopComb.Hedetniemi.KU
