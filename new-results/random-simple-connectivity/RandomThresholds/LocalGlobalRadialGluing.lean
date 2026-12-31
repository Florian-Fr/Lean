import RandomThresholds.LocalGlobalRimSeams
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-! The compact quotient principle and marked radial charts used for
actual replacement of an internal triangulated disk. -/

namespace RandomThresholds.LocalGlobal
open Set Metric Topology

noncomputable section

/-- If two continuous surjections out of the same compact space have
the same fibers, their compact Hausdorff target spaces are canonically
homeomorphic. -/
def homeoOfSameFibers {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] [T2Space Z]
    (f : X → Y) (g : X → Z) (hf : Continuous f) (hg : Continuous g)
    (hsf : Function.Surjective f) (hsg : Function.Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') : Y ≃ₜ Z := by
  let u : Y → Z := fun y => g (Classical.choose (hsf y))
  have hu (x : X) : u (f x) = g x := (h _ _).mp (Classical.choose_spec (hsf (f x)))
  have hju : Function.Injective u := by
    intro y y' hy
    obtain ⟨x,rfl⟩ := hsf y
    obtain ⟨x',rfl⟩ := hsf y'
    rw [hu,hu] at hy
    exact (h _ _).mpr hy
  have hsu : Function.Surjective u := by
    intro z
    obtain ⟨x,rfl⟩ := hsg z
    exact ⟨f x,hu x⟩
  have hq := IsQuotientMap.of_surjective_continuous hsf hf
  have hcont : Continuous u := hq.continuous_iff.mpr (by
    have he : u ∘ f = g := funext hu
    rw [he]
    exact hg)
  let e := Equiv.ofBijective u ⟨hju,hsu⟩
  letI : CompactSpace Y := hsf.compactSpace hf
  exact Continuous.homeoOfEquivCompactToT2 (f:=e) hcont

theorem homeoOfSameFibers_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] [T2Space Z]
    (f : X → Y) (g : X → Z) (hf : Continuous f) (hg : Continuous g)
    (hsf : Function.Surjective f) (hsg : Function.Surjective g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') (x : X) :
    homeoOfSameFibers f g hf hg hsf hsg h (f x) = g x :=
  (h _ _).mp (Classical.choose_spec (hsf (f x)))

abbrev DiskBall := ↥(closedBall (0 : ℝ × ℝ) 1)
abbrev DiskSphere := ↥(sphere (0 : ℝ × ℝ) 1)

theorem sphere_norm_one (x : DiskSphere) : ‖x.val‖=1 := by
  have h := Metric.mem_sphere.mp x.property
  rwa [dist_zero_right] at h

theorem ball_norm_le (x : DiskBall) : ‖x.val‖≤1 := by
  have h := Metric.mem_closedBall.mp x.property
  rwa [dist_zero_right] at h

def ballBoundarySphere : {x : DiskBall // ‖x.val‖=1} ≃ₜ DiskSphere where
  toFun x := ⟨x.val.val,Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact x.property)⟩
  invFun x := ⟨⟨x.val,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (sphere_norm_one x).le)⟩,
    sphere_norm_one x⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The induced sphere parametrization of a marked disk boundary. -/
def markedSphereHomeo {X J : Type*} [TopologicalSpace X] [TopologicalSpace J]
    (s : Set X) (h : X ≃ₜ DiskBall) (hs : ∀ x, x ∈ s ↔ ‖(h x).val‖=1)
    (r : J ≃ₜ s) : J ≃ₜ DiskSphere :=
  r.trans ((h.subtype hs).trans ballBoundarySphere)

theorem markedSphereHomeo_val {X J : Type*} [TopologicalSpace X] [TopologicalSpace J]
    (s : Set X) (h : X ≃ₜ DiskBall) (hs : ∀ x, x ∈ s ↔ ‖(h x).val‖=1)
    (r : J ≃ₜ s) (x : J) : (markedSphereHomeo s h hs r x).val = (h (r x).val).val := rfl

/-- Change the marking of a disk chart via the radial extension of the
sphere homeomorphism. This fixes the boundary correspondence exactly. -/
def reMarkDisk {X J : Type*} [TopologicalSpace X] [TopologicalSpace J]
    (s : Set X) (h : X ≃ₜ DiskBall) (hs : ∀ x, x ∈ s ↔ ‖(h x).val‖=1)
    (r : J ≃ₜ s) (u : J ≃ₜ DiskSphere) : X ≃ₜ DiskBall :=
  h.trans (((markedSphereHomeo s h hs r).symm.trans u).sphereCone.subtype
    (fun x => by simp only [mem_closedBall,dist_zero_right,Homeomorph.norm_sphereCone_apply]))

theorem reMarkDisk_norm {X J : Type*} [TopologicalSpace X] [TopologicalSpace J]
    (s : Set X) (h : X ≃ₜ DiskBall) (hs : ∀ x, x ∈ s ↔ ‖(h x).val‖=1)
    (r : J ≃ₜ s) (u : J ≃ₜ DiskSphere) (x : X) :
    ‖(reMarkDisk s h hs r u x).val‖=‖(h x).val‖ :=
  Homeomorph.norm_sphereCone_apply _ _

theorem reMarkDisk_boundary {X J : Type*} [TopologicalSpace X] [TopologicalSpace J]
    (s : Set X) (h : X ≃ₜ DiskBall) (hs : ∀ x, x ∈ s ↔ ‖(h x).val‖=1)
    (r : J ≃ₜ s) (u : J ≃ₜ DiskSphere) (x : J) :
    (reMarkDisk s h hs r u (r x).val).val = (u x).val := by
  change (((markedSphereHomeo s h hs r).symm.trans u).sphereCone) ((h (r x).val).val) = _
  rw [← markedSphereHomeo_val s h hs r x,Homeomorph.sphereCone_apply_coe]
  simp

/-- Annular radial parametrization with outer radius one and inner
radius one half. -/
def radialCollar {J : Type*} [TopologicalSpace J] (u : J ≃ₜ DiskSphere)
    (p : J × unitInterval) : DiskBall :=
  ⟨(1 - (p.2 : ℝ)/2) • (u p.1).val,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg, sphere_norm_one,mul_one]
    · linarith [p.2.property.1]
    · linarith [p.2.property.2]⟩

theorem continuous_radialCollar {J : Type*} [TopologicalSpace J] (u : J ≃ₜ DiskSphere) :
    Continuous (radialCollar u) := by
  unfold radialCollar
  fun_prop

theorem radialCollar_norm {J : Type*} [TopologicalSpace J] (u : J ≃ₜ DiskSphere)
    (p : J × unitInterval) : ‖(radialCollar u p).val‖ = 1 - (p.2 : ℝ)/2 := by
  change ‖(1 - (p.2 : ℝ)/2) • (u p.1).val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg,sphere_norm_one,mul_one]
  linarith [p.2.property.2]

theorem radialCollar_injective {J : Type*} [TopologicalSpace J] (u : J ≃ₜ DiskSphere) :
    Function.Injective (radialCollar u) := by
  intro p q h
  have hn := congrArg (fun x : DiskBall => ‖x.val‖) h
  rw [radialCollar_norm,radialCollar_norm] at hn
  have ht : p.2 = q.2 := Subtype.ext (by linarith)
  apply Prod.ext _ ht
  apply u.injective
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  change (1-(p.2:ℝ)/2) • (u p.1).val = (1-(q.2:ℝ)/2) • (u q.1).val at hv
  rw [← ht] at hv
  exact smul_right_injective (ℝ × ℝ) (show 1-(p.2:ℝ)/2 ≠ 0 by linarith [p.2.property.2]) hv

theorem range_radialCollar {J : Type*} [TopologicalSpace J] (u : J ≃ₜ DiskSphere) :
    range (radialCollar u) = {x : DiskBall | (1/2:ℝ) ≤ ‖x.val‖} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change (1/2:ℝ) ≤ ‖(radialCollar u p).val‖
    rw [radialCollar_norm]
    linarith [p.2.property.2]
  · intro hx
    have hx' : (1/2:ℝ) ≤ ‖x.val‖ := hx
    have hn : ‖x.val‖ ≠ 0 := by linarith
    let a : DiskSphere := ⟨‖x.val‖⁻¹ • x.val,by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]⟩
    let t : unitInterval := ⟨2*(1-‖x.val‖),by
      constructor
      · linarith [ball_norm_le x]
      · linarith⟩
    refine ⟨(u.symm a,t),Subtype.ext ?_⟩
    change (1-(2*(1-‖x.val‖))/2) • (u (u.symm a)).val = x.val
    rw [u.apply_symm_apply]
    change (1-(2*(1-‖x.val‖))/2) • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul,show 1-2*(1-‖x.val‖)/2=‖x.val‖ by ring,mul_inv_cancel₀ hn,one_smul]

/-- The replacement disk is scaled to the inner half of the old disk. -/
def radialInner (x : DiskBall) : DiskBall :=
  ⟨(1/2:ℝ) • x.val,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith [ball_norm_le x]⟩

theorem continuous_radialInner : Continuous radialInner := by
  unfold radialInner
  fun_prop

theorem radialInner_norm (x : DiskBall) : ‖(radialInner x).val‖ = ‖x.val‖/2 := by
  change ‖(1/2:ℝ) • x.val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  ring

theorem radialInner_injective : Function.Injective radialInner := by
  intro x y h
  apply Subtype.ext
  exact smul_right_injective (ℝ × ℝ) (by norm_num : (1/2:ℝ)≠0) (congrArg Subtype.val h)

theorem range_radialInner : range radialInner = {x : DiskBall | ‖x.val‖ ≤ (1/2:ℝ)} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change ‖(radialInner p).val‖ ≤ (1/2:ℝ)
    rw [radialInner_norm]
    linarith [ball_norm_le p]
  · intro hx
    have hx' : ‖x.val‖ ≤ (1/2:ℝ) := hx
    refine ⟨⟨(2:ℝ) • x.val,by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith⟩,Subtype.ext ?_⟩
    change (1/2:ℝ) • ((2:ℝ) • x.val) = x.val
    rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]

end
end RandomThresholds.LocalGlobal
