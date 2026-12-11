module

public import TopComb.MW.LML.TubeHemisphereGlueFilling
public import TopComb.MW.LML.TubeHemisphereGlueShift
public import TopComb.MW.LML.TubeEquatorRay
public import TopComb.MW.LML.TubeWallCoordinates

@[expose] public section

/-!
# Transporting the compact filled clutching map to the physical cap

The full cap parametrization restricts to the same `TubeWall.embed` used to
extract the physical transition. Its positive last-coordinate ray is the
inward time half of the original annulus.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p : ℕ} {t : ℝ}

private def splitLong (p : ℕ) : V (p+1) →ᴬ[ℝ] ℝ × V p :=
  (ContinuousAffineMap.const ℝ (V (p+1)) (1:ℝ) -
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (p+1) => ℝ) (Fin.last p)).toContinuousAffineMap).prod
    (ContinuousLinearMap.pi fun i : Fin p => ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (p+1) => ℝ) i.castSucc).toContinuousAffineMap

private def joinLong (p : ℕ) : (ℝ × V p) →ᴬ[ℝ] V (p+1) :=
  (snocL p).comp ((ContinuousLinearMap.snd ℝ ℝ (V p)).toContinuousAffineMap.prod
    (ContinuousAffineMap.const ℝ (ℝ × V p) (1:ℝ) - (ContinuousLinearMap.fst ℝ ℝ (V p)).toContinuousAffineMap))

private theorem exists_longCube (p : ℕ) : ∃ e : PLEquiv (Cube (p+1)) (Icc (0:ℝ) 2 ×ˢ Cube p),
    ∀ y, (e.toHomeomorph y).val = (1-y.val (Fin.last p),Fin.init y.val) := by
  let a := splitLong p
  let b := joinLong p
  have am : MapsTo a (Cube (p+1)) (Icc (0:ℝ) 2 ×ˢ Cube p) := by
    intro z hz
    have hh := @snoc_mem_cube p (Fin.init z) (z (Fin.last p))
    rw [Fin.snoc_init_self] at hh
    obtain ⟨hn,ht⟩ := hh.1 hz
    change (1-z (Fin.last p) ∈ Icc (0:ℝ) 2) ∧ Fin.init z ∈ Cube p
    exact ⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,hn⟩
  have bm : MapsTo b (Icc (0:ℝ) 2 ×ˢ Cube p) (Cube (p+1)) := by
    rintro ⟨s,w⟩ ⟨hs,hw⟩
    change Fin.snoc w (1-s) ∈ Cube (p+1)
    change s ∈ Icc (0:ℝ) 2 at hs
    exact snoc_mem_cube.2 ⟨hw,⟨by linarith [hs.2],by linarith [hs.1]⟩⟩
  let e := PLEquiv.ofInverse a b (isPLOn_continuousAffineMap a _) (isPLOn_continuousAffineMap b _) am bm
    (fun z _ => (show Fin.snoc (Fin.init z) (1-(1-z (Fin.last p)))=z by rw [sub_sub_cancel,Fin.snoc_init_self]))
    (fun z _ => by
      change (1-(Fin.snoc z.2 (1-z.1) : V (p+1)) (Fin.last p),Fin.init (Fin.snoc z.2 (1-z.1) : V (p+1))) = z
      rw [Fin.snoc_last,sub_sub_cancel,Fin.init_snoc])
  exact ⟨e,fun _ => rfl⟩

/-- A chart on the entire cap window with pointwise formulas in the old physical coordinates. -/
theorem angularRibbonCut_capCoordinates (ht : t ∈ Ioo (-1) 1) (k p : ℕ) :
    ∃ E : PLEquiv (Cube k ×ˢ Cube (p+1)) (hemisphereParameters (angularRibbonCut k ht).cap p),
      (∀ z : Cube k ×ˢ Cube (p+1), z.val.1 ∈ CubeBd k → (E.toHomeomorph z).val = TubeWall.embed t z.val) ∧
      ∀ z : Cube k ×ˢ Cube (p+1), (E.toHomeomorph z).val.1.2 = 1-z.val.2 (Fin.last p) ∧
        (E.toHomeomorph z).val.2 = Fin.init z.val.2 := by
  obtain ⟨b,edge,_⟩ := exists_angularDisk k true ht
  obtain ⟨j,hj⟩ := exists_longCube p
  obtain ⟨a,ha⟩ := exists_product_map b j
  let H := (angularRibbonCut k ht).cap
  let L := (ContinuousLinearEquiv.prodAssoc ℝ (V (k+1)) ℝ (V p)).symm
  let c : PLEquiv (H ×ˢ (Icc (0:ℝ) 2 ×ˢ Cube p)) (hemisphereParameters H p) := PLEquiv.ofInverse L L.symm
    (isPLOn_continuousAffineMap L.toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap L.symm.toContinuousLinearMap.toContinuousAffineMap _)
    (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _ h => ⟨h.1.1,⟨h.1.2,h.2⟩⟩)
    (fun z _ => L.symm_apply_apply z) (fun z _ => L.apply_symm_apply z)
  let E := a.trans c
  have form (z : Cube k ×ˢ Cube (p+1)) : (E.toHomeomorph z).val =
      (((b.toHomeomorph ⟨z.val.1,z.2.1⟩).val,1-z.val.2 (Fin.last p)),Fin.init z.val.2) := by
    change L (a.toHomeomorph z).val = _
    rw [ha,hj]
    rfl
  refine ⟨E,fun z hz => ?_,fun z => ⟨congrArg (fun y => y.1.2) (form z),congrArg Prod.snd (form z)⟩⟩
  rw [form,edge _ hz]
  rfl

theorem northPole_mem_cubeBd (p : ℕ) : northPole p ∈ CubeBd (p+1) :=
  mem_sphere_iff_exists.2 ⟨fun i => Fin.lastCases (by simp [northPole]) (fun j => by simp [northPole]) i,
    Fin.last p,by simp [northPole]⟩

/-- Conjugate a filling to the closed angular cap with its physical normal parameters.
The whole inward half of the included annulus is fixed pointwise. -/
theorem angularRibbonCut_capAction (ht : t ∈ Ioo (-1) 1)
    (f : PLEquiv (TubeWall.window k p) (TubeWall.window k p))
    (G : PLEquiv (Cube k ×ˢ Cube (p+1)) (Cube k ×ˢ Cube (p+1)))
    (wall : ∀ z : TubeWall.window k p, (G.toHomeomorph ⟨z.val,sphere_subset_closedBall z.2.1,z.2.2⟩).val = (f.toHomeomorph z).val)
    (pole : ∀ z : Cube k ×ˢ Cube (p+1), z.val.2 ∈ poleRay (northPole p) → G.toHomeomorph z=z) :
    let C := hemisphereParameters (angularRibbonCut k ht).cap p
    ∃ a : PLEquiv C C,
      (∀ z : TubeWall.window k p, ∃ h : TubeWall.embed t z.val ∈ C,
        (a.toHomeomorph ⟨TubeWall.embed t z.val,h⟩).val = TubeWall.embed t (f.toHomeomorph z).val) ∧
      ∀ z : C, z.val.1.2 ≤ 1 → z.val.2 = 0 → a.toHomeomorph z=z := by
  obtain ⟨E,wallE,normalE⟩ := angularRibbonCut_capCoordinates ht k p
  let a := E.symm.trans (G.trans E)
  refine ⟨a,fun z => ?_,fun z time zero => ?_⟩
  · let u : Cube k ×ˢ Cube (p+1) := ⟨z.val,sphere_subset_closedBall z.2.1,z.2.2⟩
    let w := f.toHomeomorph z
    let v : Cube k ×ˢ Cube (p+1) := ⟨w.val,sphere_subset_closedBall w.2.1,w.2.2⟩
    have e := wallE u z.2.1
    refine ⟨e ▸ (E.toHomeomorph u).2,?_⟩
    have xeq : (⟨TubeWall.embed t z.val,e ▸ (E.toHomeomorph u).2⟩ : hemisphereParameters (angularRibbonCut k ht).cap p) = E.toHomeomorph u := Subtype.ext e.symm
    have geq : G.toHomeomorph u=v := Subtype.ext (wall z)
    change (E.toHomeomorph (G.toHomeomorph (E.toHomeomorph.symm _))).val = _
    rw [xeq,Homeomorph.symm_apply_apply,geq,wallE v w.2.1]
  · obtain ⟨u,rfl⟩ := E.toHomeomorph.surjective z
    obtain ⟨ut,uw⟩ := normalE u
    have hr : 0 ≤ u.val.2 (Fin.last p) := by linarith
    have hi : Fin.init u.val.2=0 := uw.symm.trans zero
    have inRay : u.val.2 ∈ poleRay (northPole p) := by
      refine ⟨u.val.2 (Fin.last p),hr,?_⟩
      ext i
      refine Fin.lastCases (by simp [northPole]) (fun j => ?_) i
      have h : u.val.2 j.castSucc = 0 := congrFun hi j
      simp [northPole,h]
    change E.toHomeomorph (G.toHomeomorph (E.toHomeomorph.symm (E.toHomeomorph u))) = E.toHomeomorph u
    rw [Homeomorph.symm_apply_apply,pole u inRay]

/-- A compact clutching obstruction that vanishes has the cap correction with
its exact original angular and longitudinal coordinates. -/
theorem angularRibbonCut_capAction_of_filling (ht : t ∈ Ioo (-1) 1) {f : PLEquiv (diskRim k (p+1)) (diskRim k (p+1))}
    (fill : RimExtends f) (dim : k+3 ≤ p+1) (codim : 4 ≤ p+1)
    (mark : ∀ z : diskRim k (p+1), z.val.2 ∈ poleRay (northPole p) → f.toHomeomorph z = z) :
    let C := hemisphereParameters (angularRibbonCut (k+1) ht).cap p
    ∃ a : PLEquiv C C,
      (∀ z : TubeWall.window (k+1) p, ∃ h : TubeWall.embed t z.val ∈ C,
        (a.toHomeomorph ⟨TubeWall.embed t z.val,h⟩).val = TubeWall.embed t (f.toHomeomorph z).val) ∧
      ∀ z : C, z.val.1.2 ≤ 1 → z.val.2 = 0 → a.toHomeomorph z=z := by
  obtain ⟨G,wall,pole⟩ := fill.fixing_poleRay dim codim ⟨northPole p,northPole_mem_cubeBd p⟩ mark
  exact angularRibbonCut_capAction ht f G wall pole

end TopComb.MW.LinearFrame.LML
