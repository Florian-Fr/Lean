module

public import TopComb.MW.LML.RibbonNeighborhood
public import TopComb.MW.LML.MovingFraming

@[expose] public section

/-!
# Coordinated shrinking of the marked lower ribbon

The horizontal tube and the transverse vertical coordinates shrink by one
positive factor. The height coordinate stays fixed. The parameter of the
annulus shrinks from `ε` to `ε ρ`, so its terminal segment is still exact.
The old cut and its admissible upper region work with the new parametrization.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel

variable {k d ni nr q β : ℕ} {D : SurgeryData d ni nr k} {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}
variable {T : ParametrizedTube D A}

def scaleSecond (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ) : E × F →L[ℝ] E × F :=
  (ContinuousLinearMap.id ℝ E).prodMap (ρ • ContinuousLinearMap.id ℝ F)

theorem scaleSecond_injective (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (scaleSecond E F ρ) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  change (x,ρ • y) = (x',ρ • y') at h
  have he : ρ • y = ρ • y' := (Prod.mk.inj h).2
  exact Prod.ext (Prod.mk.inj h).1 ((smul_right_injective _ hρ.ne') he)

theorem scale_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (z : F) (hz : ‖z‖ ≤ a) : ‖ρ • z‖ ≤ a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
  exact (mul_le_of_le_one_left (norm_nonneg z) h1).trans hz

def scaleQBox (k q β : ℕ) (ρ : ℝ) : QPoint k q β →L[ℝ] QPoint k q β :=
  (ContinuousLinearMap.id ℝ (Fin (k+1) → ℝ)).prodMap
    ((ρ • ContinuousLinearMap.id ℝ (Fin q → ℝ)).prodMap (ContinuousLinearMap.id ℝ (Fin β → ℝ)))

theorem scaleQBox_injective {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (scaleQBox k q β ρ) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  change (x,ρ • y,z) = (x',ρ • y',z') at h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  exact Prod.ext hx (Prod.ext ((smul_right_injective _ hρ.ne') (Prod.mk.inj hy).1) (Prod.mk.inj hy).2)

theorem scaleQBox_maps {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    MapsTo (scaleQBox k q β ρ) (qBox k q β) (qBox k q β) := fun p hp =>
  ⟨hp.1, scale_norm_le hρ h1 p.2.1 hp.2.1, hp.2.2⟩

abbrev scaleTube (k q : ℕ) (ρ : ℝ) := scaleSecond (Fin (k+1) → ℝ) (Fin q → ℝ) ρ

theorem scaleTube_maps {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    MapsTo (scaleTube k q ρ) (tubeDomain k q) (tubeDomain k q) := fun z hz =>
  ⟨hz.1,mem_closedBall_zero_iff.2 (scale_norm_le hρ h1 z.2 (mem_closedBall_zero_iff.1 hz.2))⟩

theorem terminal_scaled (T : ParametrizedTube D A) (hq : 0 < D.q') {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    (T.tube ∘ scaleTube k D.q' ρ) '' tubeDomain k D.q' ∩ A '' (CubeBd (k+1) ×ˢ Icc 0 1) =
      A '' (CubeBd (k+1) ×ˢ Icc (1 - 2 * (T.ε * ρ)) 1) := by
  have ht0 := T.ε_pos
  have hερ := mul_pos ht0 hρ
  have hsmall := scaleTube_maps (k := k) (q := D.q') hρ.le h1
  have hεsmall : T.ε*ρ ≤ T.ε := mul_le_of_le_one_right ht0.le h1
  ext w
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hA⟩
    have hOld := T.terminal.le ⟨mem_image_of_mem T.tube (hsmall hz), hA⟩
    obtain ⟨⟨x,t⟩,⟨hx,ht⟩,he⟩ := hOld
    let s := (1-t)/T.ε
    have hs : s ∈ Icc 0 2 := ⟨div_nonneg (sub_nonneg.2 ht.2) ht0.le,
      (div_le_iff₀ ht0).2 (by linarith [ht.1])⟩
    have htime : 1-T.ε*s = t := by dsimp [s]; field_simp; ring
    have hray := T.ray ⟨x,hx⟩ s hs
    rw [htime] at hray
    have hvec : ‖s • (fun _ : Fin D.q' => (1 : ℝ))‖ ≤ 2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).2
      intro j
      simpa only [Pi.smul_apply,smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_nonneg hs.1] using hs.2
    have hv := T.inj (show (x,s • (fun _ => (1:ℝ))) ∈ tubeDomain k D.q' from ⟨hx,mem_closedBall_zero_iff.2 hvec⟩)
      (hsmall hz) (hray.trans he)
    let j : Fin D.q' := ⟨0,hq⟩
    have hs' : s = ρ * z.2 j := by
      have := congrArg (fun v : (Fin (k+1) → ℝ) × (Fin D.q' → ℝ) => v.2 j) hv
      change s * 1 = ρ * z.2 j at this
      simpa only [mul_one] using this
    have hj := (le_abs_self (z.2 j)).trans ((abs_le_norm' z.2 j).trans (mem_closedBall_zero_iff.1 hz.2))
    have hsρ : s ≤ 2*ρ := hs' ▸ (mul_comm 2 ρ ▸ mul_le_mul_of_nonneg_left hj hρ.le)
    exact ⟨(x,t),⟨hx,by nlinarith [mul_le_mul_of_nonneg_left hsρ ht0.le],ht.2⟩,he⟩
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    let s := (1-t)/(T.ε*ρ)
    have hs : s ∈ Icc 0 2 := ⟨div_nonneg (sub_nonneg.2 ht.2) hερ.le,
      (div_le_iff₀ hερ).2 (by linarith [ht.1])⟩
    have hsr : ρ*s ∈ Icc 0 2 := ⟨mul_nonneg hρ.le hs.1,(mul_le_of_le_one_left hs.1 h1).trans hs.2⟩
    have hvec : ‖s • (fun _ : Fin D.q' => (1 : ℝ))‖ ≤ 2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).2
      intro j
      simpa only [Pi.smul_apply,smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_nonneg hs.1] using hs.2
    refine ⟨⟨(x,s • (fun _ => (1:ℝ))),⟨hx,mem_closedBall_zero_iff.2 hvec⟩,?_⟩,
      ⟨(x,t),⟨hx,by linarith [ht.1,T.ε_le],ht.2⟩,rfl⟩⟩
    change T.tube (x,ρ • s • (fun _ => (1:ℝ))) = A (x,t)
    rw [smul_smul,T.ray ⟨x,hx⟩ (ρ*s) hsr]
    congr 2
    dsimp [s]
    field_simp
    ring

/-- Simultaneously rescale the tube and its time parameter. -/
def ParametrizedTube.shrink (T : ParametrizedTube D A) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hq : 0 < D.q') : ParametrizedTube D A where
  tube := T.tube ∘ scaleTube k D.q' ρ
  ε := T.ε*ρ
  ε_pos := mul_pos T.ε_pos hρ
  ε_le := (mul_le_of_le_one_right T.ε_pos.le h1).trans T.ε_le
  pl := T.pl.comp (isPiecewiseAffineOn_continuousAffineMap (scaleTube k D.q' ρ).toContinuousAffineMap _)
    (scaleTube_maps hρ.le h1)
  inj := T.inj.comp (scaleSecond_injective _ _ hρ).injOn (scaleTube_maps hρ.le h1)
  mapsTo := T.mapsTo.comp (scaleTube_maps hρ.le h1)
  off p hp := T.off _ (scaleTube_maps hρ.le h1 hp)
  ray x t ht := by
    change T.tube (x.val,ρ • t • (fun _ => (1:ℝ))) = _
    rw [smul_smul,T.ray x (ρ*t) ⟨mul_nonneg hρ.le ht.1,(mul_le_of_le_one_left ht.1 h1).trans ht.2⟩,mul_assoc]
  terminal := terminal_scaled T hq hρ h1

/-- Shrink only the normal ribbon coordinates in the original horizontal chart. -/
def FixedChart.shrink (Q : FixedChart T) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hq : 0 < D.q') :
    FixedChart (T.shrink ρ hρ h1 hq) where
  map := Q.map ∘ scaleQBox k D.q' D.β ρ
  pl := Q.pl.comp (isPiecewiseAffineOn_continuousAffineMap (scaleQBox k D.q' D.β ρ).toContinuousAffineMap _)
    (scaleQBox_maps hρ.le h1)
  inj := Q.inj.comp (scaleQBox_injective hρ).injOn (scaleQBox_maps hρ.le h1)
  mapsTo := Q.mapsTo.comp (scaleQBox_maps hρ.le h1)
  off p hp := Q.off _ (scaleQBox_maps hρ.le h1 hp)
  ribbon p hp := Q.ribbon _ (scaleTube_maps hρ.le h1 hp)
  trace_eq := by
    ext y
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hy⟩
      have hb := (Q.mem_slice_iff (scaleQBox_maps hρ.le h1 hp)).1 hy
      have hbi : p.2.2 = 0 := hb.1
      have hx : p.1 ∈ CubeBd (k+1) := mem_sphere_zero_iff_norm.2 hb.2
      have hz : (p.1,p.2.1) ∈ tubeDomain k D.q' := ⟨hx,mem_closedBall_zero_iff.2 hp.2.1⟩
      refine ⟨(p.1,p.2.1),hz,?_⟩
      change T.tube (p.1, ρ • p.2.1) = Q.map (p.1,ρ • p.2.1,p.2.2)
      rw [hbi]
      exact (Q.ribbon _ (scaleTube_maps hρ.le h1 hz)).symm
    · rintro ⟨p,hp,rfl⟩
      have hm := (T.mapsTo (scaleTube_maps hρ.le h1 hp)).1
      have hbox : (p.1,p.2,(0 : Fin D.β → ℝ)) ∈ qBox k D.q' D.β :=
        ⟨(mem_sphere_zero_iff_norm.1 hp.1).le.trans (by norm_num),mem_closedBall_zero_iff.1 hp.2,
          by simp⟩
      exact ⟨⟨(p.1,p.2,0),hbox,Q.ribbon _ (scaleTube_maps hρ.le h1 hp)⟩,hm⟩

/-- The height, base and free fixed-sheet normal coordinates of the original model are kept. -/
def scaleModel (ρ : ℝ) (z : D.ModelPt) : D.ModelPt := (z.s,z.x,ρ • z.y,ρ • z.a,z.b)

theorem scaleModel_slab {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) {z : D.ModelPt}
    (hz : z ∈ modelSlab k D.q' D.ca D.β) : scaleModel ρ z ∈ modelSlab k D.q' D.ca D.β :=
  ⟨⟨hz.1.1,hz.1.2.1,hz.1.2.2.1,scale_norm_le hρ h1 _ hz.1.2.2.2.1,
    scale_norm_le hρ h1 _ hz.1.2.2.2.2.1,hz.1.2.2.2.2.2⟩,hz.2⟩

/-- Use the original cut. The longitudinal coordinate of its linear chart is unchanged. -/
def VerticalCut.shrink (C : VerticalCut D) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1) : VerticalCut D where
  ψ := C.ψ.comp (scaleSecond ℝ (Fin D.ca → ℝ) ρ).toLinearMap
  ψ_inj := C.ψ_inj.comp (scaleSecond_injective _ _ hρ)
  cut := C.cut
  lower_mem z hz := C.lower_mem (scaleModel ρ z) (scaleModel_slab hρ.le h1 hz)
  below_mem_cut z hz hs := C.below_mem_cut (scaleModel ρ z) (scaleModel_slab hρ.le h1 hz) hs
  window := by
    rintro _ ⟨p,hp,rfl⟩
    exact C.window ⟨(p.1,ρ • p.2),⟨hp.1,scale_norm_le hρ.le h1 _ hp.2⟩,rfl⟩

def UpperRegion.ofShrink {C : VerticalCut D} (N : UpperRegion C) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    UpperRegion (C.shrink ρ hρ h1) where
  carrier := N.carrier
  in_ball := N.in_ball
  off := N.off
  outside := N.outside

theorem lowerMap_shrink (Q : FixedChart T) (C : VerticalCut D) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hq : 0 < D.q') (z : D.ModelPt) :
    lowerMap (Q.shrink ρ hρ h1 hq) (C.shrink ρ hρ h1) z = lowerMap Q C (scaleModel ρ z) := rfl

theorem shrinkFace_subset (Q : FixedChart T) (C : VerticalCut D) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hq : 0 < D.q') : lowerMap (Q.shrink ρ hρ h1 hq) (C.shrink ρ hρ h1) '' upperFace k D.q' D.ca D.β ⊆
      lowerMap Q C '' upperFace k D.q' D.ca D.β := by
  rintro _ ⟨z,⟨hs,hx,hy,ha,hb⟩,rfl⟩
  exact ⟨scaleModel ρ z,⟨hs,hx,mem_closedBall_zero_iff.2 (scale_norm_le hρ.le h1 _ (mem_closedBall_zero_iff.1 hy)),
    mem_closedBall_zero_iff.2 (scale_norm_le hρ.le h1 _ (mem_closedBall_zero_iff.1 ha)),hb⟩,rfl⟩

abbrev scaleRim {p : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (u : diskRim k p) : diskRim k p :=
  ⟨(u.val.1,ρ • u.val.2),u.property.1,mem_closedBall_zero_iff.2
    (scale_norm_le hρ.le h1 _ (mem_closedBall_zero_iff.1 u.property.2))⟩

theorem seamRibbonEquiv_shrink (Q : FixedChart T) (C : VerticalCut D) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hq : 0 < D.q') (u : diskRim k (D.q'+D.ca)) :
    ((seamRibbonEquiv (Q.shrink ρ hρ h1 hq) (C.shrink ρ hρ h1)).toHomeomorph u :
      (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = (seamRibbonEquiv Q C).toHomeomorph (scaleRim ρ hρ h1 u) := by
  rw [seamRibbonEquiv_apply,seamRibbonEquiv_apply,lowerMap_shrink]
  change lowerMap Q C (toPt (1/2) u.val.1 (ρ • (2 : ℝ) • u.val.2)) =
    lowerMap Q C (toPt (1/2) u.val.1 ((2 : ℝ) • ρ • u.val.2))
  rw [smul_comm]

/-- The entire moving trace after shrinking is the radius-`ρ` subribbon of the original
lower chart. Both transverse blocks are scaled, including the vertical `a` block. -/
theorem seamTrace_shrink (Q : FixedChart T) (C : VerticalCut D) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hq : 0 < D.q') : seamTrace (Q.shrink ρ hρ h1 hq) (C.shrink ρ hρ h1) =
      ribbonRadius (seamRibbonEquiv Q C) ρ := by
  let r := seamRibbonEquiv (Q.shrink ρ hρ h1 hq) (C.shrink ρ hρ h1)
  ext y
  constructor
  · intro hy
    obtain ⟨u,hu⟩ := r.toHomeomorph.surjective ⟨y,hy⟩
    refine ⟨scaleRim ρ hρ h1 u,(seamRibbonEquiv_shrink Q C ρ hρ h1 hq u).symm.trans (congrArg Subtype.val hu),?_⟩
    change ‖ρ • u.val.2‖ ≤ ρ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 u.property.2)
  · rintro ⟨u,rfl,hu⟩
    have hv : ρ⁻¹ • u.val.2 ∈ Cube (D.q'+D.ca) := by
      rw [Cube,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hρ),← div_eq_inv_mul]
      exact (div_le_one hρ).2 hu
    let v : diskRim k (D.q'+D.ca) := ⟨(u.val.1,ρ⁻¹ • u.val.2),u.property.1,hv⟩
    have he : scaleRim ρ hρ h1 v = u := by
      apply Subtype.ext
      exact Prod.ext rfl (smul_inv_smul₀ hρ.ne' u.val.2)
    have hh := seamRibbonEquiv_shrink Q C ρ hρ h1 hq v
    rw [he] at hh
    exact hh ▸ (r.toHomeomorph v).property

end TopComb.MW.LinearFrame.LML
