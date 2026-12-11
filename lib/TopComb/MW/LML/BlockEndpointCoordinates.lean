module

public import TopComb.MW.LML.BlockEndpointReflection

@[expose] public section

/-!
# Coordinates for a stabilized endpoint correction

Express a normalized full fiber both in its given ray coordinates and in
standard split coordinates. Switching between them conjugates the stabilized
rank-smaller reflection to one coordinate reflection of the full disk.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal Model SwapModel
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- Normal, longitudinal, then annulus-transverse coordinates of a full disk. -/
def rawRay {s : ℕ} (c : RayCoordinates (s+1)) (ca : ℕ) :
    V (s+1+ca) ≃ V ca × (ℝ × V s) :=
  (rimVerticalSplit (s+1) ca).toEquiv.trans ((Equiv.refl (V ca)).prodCongr c.equiv)

theorem rawRay_pl {s : ℕ} (c : RayCoordinates (s+1)) (ca : ℕ) :
    TauCeti.IsPLOn (rawRay c ca) univ := by
  let L := (rimVerticalSplit (s+1) ca).toContinuousLinearEquiv.toContinuousLinearMap
  let fst := (ContinuousLinearMap.fst ℝ (V ca) (V (s+1))).comp L
  let snd := (ContinuousLinearMap.snd ℝ (V ca) (V (s+1))).comp L
  exact (isPLOn_continuousAffineMap fst.toContinuousAffineMap univ).prodMk
    (c.pl.isPLOn.comp (isPLOn_continuousAffineMap snd.toContinuousAffineMap univ) (mapsTo_univ _ _))

theorem rawRay_inv_pl {s : ℕ} (c : RayCoordinates (s+1)) (ca : ℕ) :
    TauCeti.IsPLOn (rawRay c ca).symm univ := by
  let L := (rimVerticalSplit (s+1) ca).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let fst := ContinuousLinearMap.fst ℝ (V ca) (ℝ × V s)
  let snd := ContinuousLinearMap.snd ℝ (V ca) (ℝ × V s)
  exact (isPLOn_continuousAffineMap L.toContinuousAffineMap univ).comp
    ((isPLOn_continuousAffineMap fst.toContinuousAffineMap univ).prodMk
      (c.inv_pl.isPLOn.comp (isPLOn_continuousAffineMap snd.toContinuousAffineMap univ) (mapsTo_univ _ _)))
    (mapsTo_univ _ _)

theorem rawRay_norm {s : ℕ} (c : RayCoordinates (s+1)) (ca : ℕ) (v : V (s+1+ca)) :
    ‖rawRay c ca v‖ = ‖v‖ := by
  change max ‖(rimVerticalSplit (s+1) ca v).1‖ ‖c.equiv (rimVerticalSplit (s+1) ca v).2‖ = _
  rw [c.norm]
  exact (rimVerticalSplit (s+1) ca).norm_map v

/-- The same split, using the last coordinate of the horizontal block as
the standard longitudinal direction. -/
def rawAxes (s ca : ℕ) : V (s+1+ca) ≃L[ℝ] V ca × (ℝ × V s) :=
  (rimVerticalSplit (s+1) ca).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.refl ℝ (V ca)).prodCongr
      ((rimVerticalSplit s 1).toContinuousLinearEquiv.trans
        ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ (V s)))))

theorem rawAxes_norm (s ca : ℕ) (z : V (s+1+ca)) : ‖rawAxes s ca z‖ = ‖z‖ := by
  let w := rimVerticalSplit (s+1) ca z
  let v := rimVerticalSplit s 1 w.2
  have he : (fun _ : Fin 1 => v.1 0) = v.1 := funext fun j => congrArg v.1 (Subsingleton.elim 0 j)
  have hn : ‖v.1 0‖ = ‖v.1‖ := by rw [← he,pi_norm_const]
  change max ‖w.1‖ (max ‖v.1 0‖ ‖v.2‖) = _
  rw [hn,← Prod.norm_def,show ‖v‖ = ‖w.2‖ from (rimVerticalSplit s 1).norm_map _]
  exact (rimVerticalSplit (s+1) ca).norm_map z

/-- The reflected standard coordinate in the full disk. -/
def stabilizedIndex {s : ℕ} (ca : ℕ) (i : Fin s) : Fin (s+1+ca) := (i.castAdd 1).castAdd ca

theorem rawAxes_negCoord {s ca : ℕ} (i : Fin s) (z : V (s+1+ca)) :
    rawAxes s ca (negCoord (stabilizedIndex ca i) z) =
      ((rawAxes s ca z).1,(rawAxes s ca z).2.1,negCoord i (rawAxes s ca z).2.2) := by
  apply Prod.ext
  · funext j
    change negCoord (stabilizedIndex ca i) z (j.natAdd (s+1)) = z _
    have hne : j.natAdd (s+1) ≠ stabilizedIndex ca i := by
      intro h
      have := congrArg Fin.val h
      simp [stabilizedIndex] at this
      omega
    rw [negCoord_apply,ite_eq_right hne]
  · apply Prod.ext
    · change negCoord (stabilizedIndex ca i) z (((0 : Fin 1).natAdd s).castAdd ca) = z _
      have hne : ((0 : Fin 1).natAdd s).castAdd ca ≠ stabilizedIndex ca i := by
        intro h
        have := congrArg Fin.val h
        simp [stabilizedIndex] at this
        omega
      rw [negCoord_apply,ite_eq_right hne]
      rfl
    · funext j
      change negCoord (stabilizedIndex ca i) z ((j.castAdd 1).castAdd ca) =
        negCoord i (rawAxes s ca z).2.2 j
      simp only [negCoord_apply,stabilizedIndex,Fin.castAdd_inj]
      rfl

/-- Conjugator at the unit disk scale for an arbitrary choice of ray coordinates. -/
def stabilizedChart {s : ℕ} (c : RayCoordinates (s+1)) (ca : ℕ) : PLEquiv (Cube (s+1+ca)) (Cube (s+1+ca)) := by
  let F := (rawRay c ca).trans (rawAxes s ca).symm.toEquiv
  have hF : TauCeti.IsPLOn F univ := (isPLOn_continuousAffineMap (rawAxes s ca).symm.toContinuousLinearMap.toContinuousAffineMap univ).comp
    (rawRay_pl c ca) (mapsTo_univ _ _)
  have hG : TauCeti.IsPLOn F.symm univ := (rawRay_inv_pl c ca).comp
    (isPLOn_continuousAffineMap (rawAxes s ca).toContinuousLinearMap.toContinuousAffineMap univ) (mapsTo_univ _ _)
  have hn (z) : ‖F z‖ = ‖z‖ := by
    rw [← rawAxes_norm s ca (F z)]
    change ‖rawAxes s ca ((rawAxes s ca).symm _)‖ = _
    rw [ContinuousLinearEquiv.apply_symm_apply,rawRay_norm]
  have hni (w) : ‖F.symm w‖ = ‖w‖ := (hn (F.symm w)).symm.trans (congrArg norm (F.apply_symm_apply w))
  let f := fun z => (1/2:ℝ) • F ((2:ℝ) • z)
  let g := fun z => (1/2:ℝ) • F.symm ((2:ℝ) • z)
  let L (r : ℝ) := (r • ContinuousLinearMap.id ℝ (V (s+1+ca))).toContinuousAffineMap
  have hpl (e : V (s+1+ca) ≃ V (s+1+ca)) (he : TauCeti.IsPLOn e univ) :
      TauCeti.IsPLOn (fun z => (1/2:ℝ) • e ((2:ℝ) • z)) (Cube (s+1+ca)) :=
    (isPLOn_continuousAffineMap (L (1/2)) univ).comp
      (he.comp (isPLOn_continuousAffineMap (L 2) _) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hmap (e : V (s+1+ca) ≃ V (s+1+ca)) (hnorm : ∀ z, ‖e z‖=‖z‖) :
      MapsTo (fun z => (1/2:ℝ) • e ((2:ℝ) • z)) (Cube (s+1+ca)) (Cube (s+1+ca)) := by
    intro z hz
    apply mem_closedBall_zero_iff.2
    simp only [norm_smul,Real.norm_eq_abs,hnorm]
    norm_num [abs_of_nonneg,mem_closedBall_zero_iff] at hz ⊢
    linarith
  have h2 (v : V (s+1+ca)) : (2:ℝ) • (1/2:ℝ) • v = v := by rw [smul_smul]; norm_num
  have hhalf (v : V (s+1+ca)) : (1/2:ℝ) • (2:ℝ) • v = v := by rw [smul_smul]; norm_num
  refine PLEquiv.ofInverse f g (hpl F hF) (hpl F.symm hG) (hmap F hn) (hmap F.symm hni) ?_ ?_
  · intro z _; change (1/2:ℝ) • F.symm ((2:ℝ) • (1/2:ℝ) • F ((2:ℝ) • z)) = z
    rw [h2,Equiv.symm_apply_apply,hhalf]
  · intro z _; change (1/2:ℝ) • F ((2:ℝ) • (1/2:ℝ) • F.symm ((2:ℝ) • z)) = z
    rw [h2,Equiv.apply_symm_apply,hhalf]

theorem stabilizedChart_axes {s ca : ℕ} (c : RayCoordinates (s+1)) (z : Cube (s+1+ca)) :
    rawAxes s ca ((stabilizedChart c ca).toHomeomorph z) = (1/2:ℝ) • rawRay c ca ((2:ℝ) • z.val) := by
  change rawAxes s ca ((1/2:ℝ) • (rawAxes s ca).symm _) = _
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]

end TopComb.MW.LinearFrame.LML

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal Model SwapModel
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- In the full normalized disk, the negative end acts by the conjugated
coordinate reflection when selected and the positive end always acts by the
identity. This is the actual stabilized action of the correction on the rim. -/
theorem exists_stabilized_endpoint_block {s : ℕ} (ca : ℕ) (c : RayCoordinates (s+1)) (i : Fin s) (flip : Bool) :
    ∃ a : BlockRim 0 s, ∀ b (y : Cube (s+1+ca)),
      (((c.change a.radiusChange).onDiskRim ca).toHomeomorph
          ⟨(ZeroSphere.pole b,y),ZeroSphere.pole_mem b,y.2⟩ : V 1 × V (s+1+ca)) =
      (ZeroSphere.pole b, if flip = true ∧ b = false then
        ((((stabilizedChart c ca).trans (diskCoordinateReflection (stabilizedIndex ca i))).trans
          (stabilizedChart c ca).symm).toHomeomorph y : V (s+1+ca)) else y.val) := by
  obtain ⟨a,ha⟩ := exists_endpoint_block i flip
  refine ⟨a,fun b y => ?_⟩
  let x := ZeroSphere.pole b
  let p : diskRim 0 (s+1+ca) := ⟨(x,y),ZeroSphere.pole_mem b,y.2⟩
  let t := ((c.change a.radiusChange).onDiskRim ca).toHomeomorph p
  let v := split (q:=s+1) (ca:=ca) ((2:ℝ) • y.val)
  let u := c.equiv v.1
  have hv : ‖(2:ℝ) • y.val‖ ≤ 2 := by
    rw [norm_smul,Real.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 y.2]
  have hu : (x,u.2) ∈ tubeDomain 0 s := by
    refine ⟨ZeroSphere.pole_mem b,mem_closedBall_zero_iff.2 ((norm_snd_le u).trans ?_)⟩
    change ‖c.equiv v.1‖ ≤ 2
    rw [c.norm]
    exact (le_max_left ‖v.1‖ ‖v.2‖).trans ((norm_split_eq ((2:ℝ) • y.val)).le.trans hv)
  have hcond : x 0 < 0 ↔ b = false := by cases b <;> norm_num [x,ZeroSphere.pole]
  have h := ha ⟨(x,u.2),hu⟩
  change a.radiusChange.map (x,u.2) = (x,if flip = true ∧ x 0<0 then negCoord i u.2 else u.2) at h
  simp only [hcond] at h
  obtain ⟨hx,hv'⟩ := (c.change a.radiusChange).onDiskRim_coords p
  change t.val.1 = (a.radiusChange.map (x,u.2)).1 at hx
  change split ((2:ℝ) • t.val.2) = (c.equiv.symm (u.1,(a.radiusChange.map (x,u.2)).2),v.2) at hv'
  rw [h] at hx hv'
  have hR : rawRay c ca ((2:ℝ) • t.val.2) =
      (v.2,u.1,if flip = true ∧ b = false then negCoord i u.2 else u.2) := by
    change ((split (q:=s+1) ((2:ℝ) • t.val.2)).2,c.equiv (split (q:=s+1) ((2:ℝ) • t.val.2)).1) = _
    rw [hv',Equiv.apply_symm_apply]
  let z : Cube (s+1+ca) := ⟨t.val.2,t.2.2⟩
  let G := stabilizedChart c ca
  let R := diskCoordinateReflection (stabilizedIndex ca i)
  apply Prod.ext hx
  split_ifs with hflip
  · rw [ite_eq_left hflip] at hR
    have he : G.toHomeomorph z = R.toHomeomorph (G.toHomeomorph y) := by
      apply Subtype.ext
      apply (rawAxes s ca).injective
      rw [stabilizedChart_axes,diskCoordinateReflection_apply,rawAxes_negCoord,stabilizedChart_axes,hR]
      change ((1/2:ℝ) • v.2,(1/2:ℝ) • u.1,(1/2:ℝ) • negCoord i u.2) =
        ((1/2:ℝ) • v.2,(1/2:ℝ) • u.1,negCoord i ((1/2:ℝ) • u.2))
      rw [map_smul]
    change z.val = (G.toHomeomorph.symm (R.toHomeomorph (G.toHomeomorph y))).val
    rw [← he,Homeomorph.symm_apply_apply]
  · rw [ite_eq_right hflip] at hR
    have he : G.toHomeomorph z = G.toHomeomorph y := by
      apply Subtype.ext
      apply (rawAxes s ca).injective
      rw [stabilizedChart_axes,stabilizedChart_axes,hR]
      rfl
    exact congrArg Subtype.val (G.toHomeomorph.injective he)

end TopComb.MW.LinearFrame.LML
