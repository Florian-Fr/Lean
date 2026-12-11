module

public import TopComb.MW.LML.TubeEquatorSide
public import TopComb.MW.LML.RibbonBoundary
public import TopComb.PLMfd.ConeGauge

@[expose] public section

/-! # Compact clutching extensions preserving the longitudinal half-diameter -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k m : ℕ}

/-- Positive multiples of the pole point along the prescribed side of the annulus. -/
def poleRay (u : V m) : Set (V m) := {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • u}

private theorem extend_sphericalSide_fixing_ray (u : CubeBd m)
    (f : PLEquiv (diskRim k m) (diskRim k m))
    (s : PLEquiv (Cube (k+1) ×ˢ CubeBd m) (Cube (k+1) ×ˢ CubeBd m))
    (agree : ∀ z : diskRim k m, ∀ h : z.val.2 ∈ CubeBd m,
      (s.toHomeomorph ⟨z.val,sphere_subset_closedBall z.2.1,h⟩).val = (f.toHomeomorph z).val)
    (fixF : ∀ z : diskRim k m, z.val.2 ∈ poleRay u.val → f.toHomeomorph z = z)
    (fixS : ∀ x : Cube (k+1), (s.toHomeomorph ⟨(x.val,u.val),x.2,u.2⟩).val = (x.val,u.val)) :
    ∃ H : PLEquiv (Cube (k+1) ×ˢ Cube m) (Cube (k+1) ×ˢ Cube m),
      (∀ z : diskRim k m, (H.toHomeomorph ⟨z.val,diskRim_subset z.2⟩).val = (f.toHomeomorph z).val) ∧
      ∀ z : Cube (k+1) ×ˢ Cube m, z.val.2 ∈ poleRay u.val → H.toHomeomorph z = z := by
  let P := Cube (k+1) ×ˢ Cube m
  let S := Cube (k+1) ×ˢ CubeBd m
  let R := diskRim k m
  let W := V (k+1) × V m
  have full : P = closedBall (0 : W) 1 := by
    ext z
    simp only [P,Cube,mem_prod,mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
  have faces : R ∪ S = sphere (0 : W) 1 := by
    ext z
    simp only [R,S,diskRim,Cube,CubeBd,mem_prod,mem_union,mem_closedBall_zero_iff,mem_sphere_zero_iff_norm,Prod.norm_def]
    grind
  have pr : IsCompactPolyhedron R := isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _) (isCell_closedBall _).isCompactPolyhedron
  have ps : IsCompactPolyhedron S := isCompactPolyhedron_prod (isCell_closedBall _).isCompactPolyhedron (L4.isCompactPolyhedron_sphere _)
  obtain ⟨b,br,bs⟩ := PLEquiv.exists_union pr ps f s (fun z hr hs => (agree ⟨z,hr⟩ hs.2).symm) (by
    intro y hy
    obtain ⟨x,hx⟩ := f.toHomeomorph.surjective ⟨y,hy.1⟩
    have hc := ((diskRim_maps_side f) x).1 (by rw [hx]; exact ⟨hy.1.1,hy.2.2⟩)
    exact ⟨x,x.2,⟨sphere_subset_closedBall x.2.1,hc.2⟩,(congrArg Subtype.val hx).symm⟩)
  let B := b.cast faces faces
  have bdFix (z : sphere (0 : W) 1) (hz : z.val.2 ∈ poleRay u.val) : (B.toHomeomorph z).val = z.val := by
    rw [show B = b.cast faces faces from rfl,PLEquiv.cast_apply]
    rcases faces.ge z.2 with hr | hs
    · exact (br _ hr).trans (congrArg Subtype.val (fixF ⟨_,hr⟩ hz))
    · obtain ⟨t,ht,eq⟩ := hz
      have tn := mem_sphere_zero_iff_norm.1 hs.2
      rw [eq,norm_smul,Real.norm_of_nonneg ht,mem_sphere_zero_iff_norm.1 u.2,mul_one] at tn
      rw [tn,one_smul] at eq
      obtain ⟨⟨x,y⟩,h⟩ := z
      change y = u.val at eq
      subst y
      exact (bs _ hs).trans (fixS ⟨x,hs.1⟩)
  have pole : ((0,u.val) : W) ∈ sphere 0 1 := mem_sphere_zero_iff_norm.2 (by
    rw [Prod.norm_def,norm_zero,mem_sphere_zero_iff_norm.1 u.2]; norm_num)
  have cone := (SwapModel.coneSet_zero_sphere pole).trans full.symm
  obtain ⟨G,g⟩ := PLEquiv.exists_coneExtension_of_isCompactPolyhedron (faces ▸ pr.union ps) B
    (a:= (0 : W)) (a':=0) (by simp) SwapModel.isConeInjective_zero_sphere SwapModel.isConeInjective_zero_sphere
  let H := G.cast cone cone
  have radial (z : sphere (0 : W) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ h : t • z.val ∈ P, (H.toHomeomorph ⟨t • z.val,h⟩).val = t • (B.toHomeomorph z).val := by
    have inc : t • z.val + (1-t) • 0 ∈ coneSet (0 : W) (sphere 0 1) := ⟨z,z.2,t,ht,rfl⟩
    have eq := g z z.2 t ht inc
    simp only [smul_zero,add_zero] at inc eq
    exact ⟨cone.le inc,(PLEquiv.cast_apply ..).trans eq⟩
  refine ⟨H,fun z => ?_,fun z hz => ?_⟩
  · let w : sphere (0 : W) 1 := ⟨z.val,faces.le (Or.inl z.2)⟩
    obtain ⟨_,eq⟩ := radial w 1 ⟨zero_le_one,le_rfl⟩
    simp only [one_smul] at eq
    exact eq.trans ((PLEquiv.cast_apply ..).trans (br _ z.2))
  · obtain ⟨v,hv,t,ht,eq⟩ := cone.ge z.2
    simp only [smul_zero,add_zero] at eq
    obtain ⟨hm,action⟩ := radial ⟨v,hv⟩ t ht
    have ze : (⟨t • v,hm⟩ : P) = z := Subtype.ext eq.symm
    apply Subtype.ext
    rw [← ze]
    rcases eq_or_lt_of_le ht.1 with rfl | positive
    · simpa only [zero_smul] using action
    · obtain ⟨a,ha,ea⟩ := hz
      have ev : t • v.2 = a • u.val := (congrArg Prod.snd eq.symm).trans ea
      have ray : v.2 ∈ poleRay u.val := ⟨t⁻¹*a,mul_nonneg (inv_nonneg.2 positive.le) ha,by
        rw [← smul_smul,← ev,smul_smul,inv_mul_cancel₀ positive.ne',one_smul]⟩
      exact action.trans (congrArg (t • ·) (bdFix ⟨v,hv⟩ ray))

/-- When the rim fixes the prescribed longitudinal half-diameter, so can a
filling in the tube dimension range. The extension agrees with the given map
on the full equatorial rim, including the other side in time. -/
theorem RimExtends.fixing_poleRay {f : PLEquiv (diskRim k m) (diskRim k m)} (filling : RimExtends f)
    (dim : k+3 ≤ m) (codim : 4 ≤ m) (u : CubeBd m)
    (mark : ∀ z : diskRim k m, z.val.2 ∈ poleRay u.val → f.toHomeomorph z = z) :
    ∃ H : PLEquiv (Cube (k+1) ×ˢ Cube m) (Cube (k+1) ×ˢ Cube m),
      (∀ z : diskRim k m, (H.toHomeomorph ⟨z.val,diskRim_subset z.2⟩).val = (f.toHomeomorph z).val) ∧
      ∀ z : Cube (k+1) ×ˢ Cube m, z.val.2 ∈ poleRay u.val → H.toHomeomorph z = z := by
  obtain ⟨j,rfl⟩ : ∃ j, m=(j+1)+1 := ⟨m-2,by omega⟩
  obtain ⟨s,sc,sw⟩ := TubeEquator.exists_sphericalSide_of_filling (f:=f) (fun x => by
    simpa only [mem_prod,(f.toHomeomorph x).2.1,x.2.1,true_and] using diskRim_maps_side f x) filling
  have hS := isPLSphere_sphere (j+1)
  have hp : u.val ∈ poleRay u.val := ⟨1,zero_le_one,(one_smul _ _).symm⟩
  obtain ⟨T,wall,pole⟩ := TubeEquator.exists_fix_pole (by omega : k+1 ≤ j) (by omega : 3 ≤ j+1)
    (isPLBall_closedBall (k+1)) hS u.2 s (by rwa [plBoundary_closedBall]) (by
      intro x hx
      rw [plBoundary_closedBall] at hx
      exact (sw ⟨(x.val,u.val),x.2,u.2⟩ hx).trans (congrArg Subtype.val (mark _ hp)))
  apply extend_sphericalSide_fixing_ray u f T _ mark pole
  intro z hz
  let w : Cube (k+1) ×ˢ CubeBd (j+2) := ⟨z.val,sphere_subset_closedBall z.2.1,hz⟩
  exact (congrArg Subtype.val (wall w (plBoundary_closedBall (k+1) ▸ z.2.1))).trans (sw w z.2.1)

end TopComb.MW.LinearFrame.LML
