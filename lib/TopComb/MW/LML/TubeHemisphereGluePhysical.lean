module

public import TopComb.MW.LML.TubeHemisphereGlueBox
public import TopComb.MW.LML.TubeHemisphereGlueFootprints
public import TopComb.MW.Main.LMLTubePhysicalWall

@[expose] public section

/-! # Sewing the actual side-preserving coordinate transition of the physical patches -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {J : (V (k+1)) × ℝ → V n} {M : Set (V n)} {L : Set (V (k+1))}

/-- The relative angular correction preserves all zero-section values of the cap chart. -/
theorem NormalBallPatch.exists_correctedMap
    (P : NormalBallPatch k p (rimFootprint J L) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (a : PLEquiv (P.paramBase ×ˢ Cube p) (P.paramBase ×ˢ Cube p))
    (fix : ∀ z (hz : z ∈ P.paramBase), (a.toHomeomorph ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩).val = (z,0)) :
    ∃ q : NormalParameter k p → V n, IsNormalMapOn J M q (P.paramBase ×ˢ Cube p) ∧
      ∀ z : P.paramBase ×ˢ Cube p, q z = ((a.symm.trans (P.coordinates hJ hi)).toHomeomorph z : V n) := by
  let e := a.symm.trans (P.coordinates hJ hi)
  obtain ⟨q,hq,eq⟩ := e.exists_isPLOn_toFun
  refine ⟨q,⟨hq,?_,?_,?_⟩,eq⟩
  · intro z hz v hv he
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext ((eq ⟨z,hz⟩).symm.trans (he.trans (eq ⟨v,hv⟩)))))
  · intro z hz
    exact eq ⟨z,hz⟩ ▸ P.ambient_sub (e.toHomeomorph ⟨z,hz⟩).2
  · intro v _ hv
    let z : P.paramBase ×ˢ Cube p := ⟨(v,0),hv⟩
    have fz : a.toHomeomorph z=z := Subtype.ext (fix v hv.1)
    have inv : a.toHomeomorph.symm z=z := a.toHomeomorph.symm_apply_eq.2 fz.symm
    rw [eq z]
    change ((P.coordinates hJ hi).toHomeomorph (a.toHomeomorph.symm z) : V n) = J v
    rw [inv]
    exact P.coordinates_zero hJ hi hv.1

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {t : ℝ}
  {H K : Set (V (k+1))} {A J : (V (k+1)) × ℝ → V nr}
  {P : NormalBallPatch k (D.q'-1) (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1)}
  {Q : NormalBallPatch k (D.q'-1) (rimFootprint J K) (J '' continuedBase k) (D.M ∩ ball 0 1)}
  {hJ : IsPiecewiseAffineOn J (continuedBase k)} {hi : InjOn J (continuedBase k)}

/-- On the selected physical wall it is enough to fill the actual transition
on a uniform small cube. Side preservation precludes collisions across the cut. -/
theorem PhysicalWall.extendedTube_of_matchingCap (w : PhysicalWall P Q hJ hi t)
    (left : EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1)) (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    (main : ∀ x ∈ (angularRibbonCut k w.inside).main, P.paramBase ×ˢ Cube (D.q'-1) ∈
      𝓝[hemisphereParameters (angularRibbonCut k w.inside).main (D.q'-1)] ((x,1),0))
    (cap : ∀ x ∈ (angularRibbonCut k w.inside).cap, Q.paramBase ×ˢ Cube (D.q'-1) ∈
      𝓝[hemisphereParameters (angularRibbonCut k w.inside).cap (D.q'-1)] ((x,1),0))
    (a : PLEquiv (hemisphereParameters (angularRibbonCut k w.inside).cap (D.q'-1))
      (hemisphereParameters (angularRibbonCut k w.inside).cap (D.q'-1)))
    (axis : ∀ z, z.val.1.2 ≤ 1 → z.val.2=0 → a.toHomeomorph z=z)
    {r : ℝ} (hr : 0 < r)
    (wall : ∀ z : overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient), z.val ∈ TubeWall.level k (D.q'-1) t →
      ‖(TubeWall.project z.val).2‖ ≤ r → ∀ h : z.val ∈ hemisphereParameters (angularRibbonCut k w.inside).cap (D.q'-1),
        (w.change.toHomeomorph z).val = (a.toHomeomorph ⟨z.val,h⟩).val) : Nonempty (ExtendedTube D A) := by
  let p := D.q'-1
  let B := angularRibbonCut k w.inside
  let C := hemisphereParameters B.cap p
  let M := continuedBase k ×ˢ Cube p
  let S := overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient)
  let T := overlapDomain (Q.coordinates hJ hi) (P.ambient ∩ Q.ambient)
  have src : S ⊆ P.paramBase ×ˢ Cube p := (P.coordinates hJ hi).symm.image_subset _
  have tgt : T ⊆ Q.paramBase ×ˢ Cube p := (Q.coordinates hJ hi).symm.image_subset _
  obtain ⟨q,qr,qeq⟩ := Q.exists_correctedMap hJ hi w.correction w.fixes
  let f := P.coordinateMap hJ hi
  have phys (z : S) : f z = q (w.change.toHomeomorph z).val :=
    (P.coordinateMap_apply hJ hi ⟨z.val,src z.2⟩).trans ((w.physical z).trans (qeq ⟨_,tgt (w.change.toHomeomorph z).2⟩).symm)
  let P' : ClosedHemisphereNormalMap (p:=p) B.main J (D.M ∩ ball 0 1) := ⟨_,f,P.coordinateMap_normal hJ hi,main⟩
  let Q' : ClosedHemisphereNormalMap (p:=p) B.cap J (D.M ∩ ball 0 1) := ⟨_,q,qr,cap⟩
  obtain ⟨R,act,domain⟩ := Q'.exists_rechart a axis
  apply B.extendedTube_of_matchingWall D hJ hi left hu hq P' R
  intro x hx
  let core : NormalParameter k p := ((x,1),0)
  have ns : S ∈ 𝓝[M] core := mem_of_superset (w.near x hx) inter_subset_left
  have cm : core ∈ M := ⟨⟨B.cap_sub hx.2,by norm_num⟩,mem_closedBall_self zero_le_one⟩
  let xS : S := ⟨core,mem_of_mem_nhdsWithin cm ns⟩
  let sign : Set (NormalParameter k p) := {z | ∃ h : z ∈ S,
    angularHeight k z.1.1 ≤ t ↔ angularHeight k (w.change.toHomeomorph ⟨z,h⟩).val.1.1 ≤ t}
  have sig : sign ∈ 𝓝[M] core := by
    apply nhdsWithin_le_of_mem ns
    apply (eventually_nhds_subtype_iff S xS (fun z => z ∈ sign)).1
    filter_upwards [w.sides xS rfl] with u h
    exact ⟨u.2,h.1⟩
  let normBox : Set (NormalParameter k p) := {z | ‖(TubeWall.project z).2‖ ≤ r}
  have small : normBox ∈ 𝓝[M] core := by
    have cont := continuous_snd.comp (continuousOn_univ.1 (TubeWall.project_pl (univ : Set (NormalParameter k p))).continuousOn)
    have eq : (TubeWall.project core).2 = 0 := by ext i; refine Fin.lastCases (by simp [TubeWall.project,core]) (fun j => by simp [TubeWall.project,core]) i
    have near : closedBall (0:V (p+1)) r ∈ 𝓝 ((TubeWall.project core).2) := by rw [eq]; exact closedBall_mem_nhds _ hr
    have pre := (cont.continuousAt (x:=core)) near
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset pre (fun _ h => mem_closedBall_zero_iff.1 h))
  obtain ⟨O,ho,xO,subO⟩ := mem_nhdsWithin.1 (R.around x hx.2)
  let U := (sign ∩ normBox) ∩ (O ∩ M)
  have hu' : U ∈ 𝓝[M] core := inter_mem (inter_mem sig small) (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds xO)) self_mem_nhdsWithin)
  have capmem (z : NormalParameter k p) (zU : z ∈ U) (hz : z.1.1 ∈ B.cap) : z ∈ C :=
    ⟨⟨hz,zU.2.2.1.2⟩,zU.2.2.2⟩
  refine ⟨U,hu',⟨?_,?_⟩⟩
  · intro z hz edge
    obtain ⟨zs,_⟩ := hz.1.1
    have zc := capmem _ hz edge.2
    have same := wall ⟨z,zs⟩ ⟨hz.2.2,((mem_angularRibbon_wall w.inside).1 edge).2⟩ hz.1.2 zc
    exact (phys ⟨z,zs⟩).trans ((congrArg q same).trans (act ⟨z,zc⟩).symm)
  · intro z hz strict v hv atCap eq
    obtain ⟨zs,hsg⟩ := hz.1.1
    let y := w.change.toHomeomorph ⟨z,zs⟩
    let vC : C := ⟨v,capmem v hv atCap⟩
    have qv := domain vC (subO ⟨hv.2.1,vC.2⟩)
    have same : y.val=(a.toHomeomorph vC).val := qr.inj (tgt y.2) qv ((phys ⟨z,zs⟩).symm.trans (eq.trans (act vC)))
    have hle : angularHeight k y.val.1.1 ≤ t := same ▸ (a.toHomeomorph vC).2.1.1.2
    exact strict.2 ⟨hz.2.2.1.1,hsg.2 hle⟩

end TopComb.MW.LinearFrame.LML
