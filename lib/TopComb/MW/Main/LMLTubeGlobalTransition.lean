module

public import TopComb.MW.Main.LMLTubeBeltCoordinates
public import TopComb.MW.Main.LMLTubePhysicalWall
public import TopComb.MW.LML.TubeStableWallCoordinates

@[expose] public section

/-!
# The realized stabilized physical wall transition extends across the sphere

Globalize each hemisphere comparison on the shifted angular disks. In their
intersection the two external products carry the same point of the global
graph chart. Their quotient is the actual physical change on the original
parameters and is the identity on every additional coordinate.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Topology Filter TauCeti Module
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {d ni nr k p s : ℕ} {D : SurgeryData d ni nr k} {J : (V (k+1)) × ℝ → V nr}
variable {H K : Set (V (k+1))}

/-- A global extension of the externally stabilized physical change, expressed
on its natural source coordinates near each point of the shifted equator. -/
theorem PhysicalWall.exists_global_lift {t : ℝ}
    {P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1)}
    {Q : NormalBallPatch k p (rimFootprint J K) (J '' continuedBase k) (D.M ∩ ball 0 1)}
    {hJ : IsPiecewiseAffineOn J (continuedBase k)} {hi : InjOn J (continuedBase k)}
    (W : PhysicalWall P Q hJ hi t) (G : ContinuedStableChart D J)
    (nearP : ∀ x ∈ (angularRibbonCut k W.inside).main, P.paramBase ∈ 𝓝[continuedBase k] (x,1))
    (nearQ : ∀ x ∈ (angularRibbonCut k W.inside).cap, Q.paramBase ∈ 𝓝[continuedBase k] (x,1))
    (rank : 3 ≤ s) (L : ((V p × V (d-nr)) × (V (k+1) × ℝ)) ≃L[ℝ] V s) (M : (ℝ × V ni) ≃L[ℝ] V s) :
    ∃ F : PLEquiv (beltSphere k s) (beltSphere k s),
      (∀ z : beltCenter k s, (F.toHomeomorph ⟨z.val,beltCenter_subset k s z.2⟩).val = z.val) ∧
      ∀ x ∈ (angularRibbonCut k W.inside).main ∩ (angularRibbonCut k W.inside).cap,
        ∀ᶠ u in 𝓝[unrestrictedLocal k p (d-nr)] (externalZero p (d-nr) (x,1)),
          ∃ hu : u.1.1 ∈ overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient),
          ∃ h : localBeltCoordinates L u ∈ beltSphere k s, (F.toHomeomorph ⟨localBeltCoordinates L u,h⟩).val =
            localBeltCoordinates L (((W.change.toHomeomorph ⟨u.1.1,hu⟩).val,u.1.2),u.2) := by
  let B := angularRibbonCut k W.inside
  let e := P.coordinates hJ hi
  let f := W.correction.symm.trans (Q.coordinates hJ hi)
  let S := overlapDomain e (P.ambient ∩ Q.ambient)
  have fc (z) (hz : z ∈ Q.paramBase) : (f.toHomeomorph ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩).val = J z := by
    let v : Q.paramBase ×ˢ Cube p := ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩
    have fix : W.correction.toHomeomorph v = v := Subtype.ext (W.fixes z hz)
    have inv : W.correction.toHomeomorph.symm v = v := W.correction.toHomeomorph.injective (by rw [Homeomorph.apply_symm_apply,fix])
    exact (congrArg (fun y => ((Q.coordinates hJ hi).toHomeomorph y).val) inv).trans (Q.coordinates_zero hJ hi hz)
  obtain ⟨FP,pfix,AP,pdom,pnear,pa⟩ := P.exists_global_stable_gauge G nearP e (fun _ hz => P.coordinates_zero hJ hi hz)
    B.main_ball B.main_sub rank L M
  obtain ⟨FQ,qfix,AQ,qdom,qnear,qa⟩ := Q.exists_global_stable_gauge G nearQ f fc B.cap_ball B.cap_sub rank L M
  let F := FP.trans FQ.symm
  refine ⟨F,fun z => ?_,fun x hx => ?_⟩
  · have eq : FP.toHomeomorph ⟨z.val,beltCenter_subset k s z.2⟩ = FQ.toHomeomorph ⟨z.val,beltCenter_subset k s z.2⟩ :=
      Subtype.ext ((pfix z).trans (qfix z).symm)
    exact congrArg Subtype.val ((congrArg FQ.toHomeomorph.symm eq).trans (FQ.toHomeomorph.symm_apply_apply _))
  · obtain ⟨j,_,hj,_,jv,_⟩ := W.change.exists_maps
    let z := ((x,(1:ℝ)),(0:V p))
    let u₀ := externalZero p (d-nr) (x,1)
    let A := ((CubeBd (k+1) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (V p)))
    let action (u : LocalStableParam k p (d-nr)) := ((j u.1.1,u.1.2),u.2)
    have hnb : continuedBase k ×ˢ Cube p ∈ 𝓝[A] z := nhdsWithin_prod (nhdsWithin_prod self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))))
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos))
    have near : S ∈ 𝓝[A] z := nhdsWithin_le_of_mem hnb (mem_of_superset (W.near x hx) inter_subset_left)
    have hz : z ∈ S := mem_of_mem_nhdsWithin (s:=A) ⟨⟨B.main_sub hx.1,mem_univ _⟩,mem_univ _⟩ near
    have j0 : j z = z := (jv ⟨z,hz⟩).trans (W.zero ⟨z,hz⟩ rfl)
    have jp : Tendsto (fun u : LocalStableParam k p (d-nr) => u.1.1) (𝓝[unrestrictedLocal k p (d-nr)] u₀) (𝓝[A] z) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.comp continuous_fst).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin (fun _ h => h.1.1)⟩
    have jS := jp near
    have jt : Tendsto (fun u : LocalStableParam k p (d-nr) => u.1.1) (𝓝[unrestrictedLocal k p (d-nr)] u₀) (𝓝[S] z) :=
      jp.mono_right (nhdsWithin_le_of_mem near)
    have jc : Tendsto (fun u : LocalStableParam k p (d-nr) => j u.1.1) (𝓝[unrestrictedLocal k p (d-nr)] u₀) (𝓝 z) := by
      have h : Tendsto j (𝓝[S] z) (𝓝 (j z)) := hj.continuousOn _ hz
      rw [j0] at h
      exact h.comp jt
    have ja (u : S) : j u ∈ A := by
      rw [jv u]
      have h := (Q.coordinates hJ hi).symm.image_subset (P.ambient ∩ Q.ambient) (W.change.toHomeomorph u).2
      exact ⟨⟨h.1.1.1,mem_univ _⟩,mem_univ _⟩
    have ac : Tendsto action (𝓝[unrestrictedLocal k p (d-nr)] u₀) (𝓝[unrestrictedLocal k p (d-nr)] u₀) :=
      tendsto_nhdsWithin_iff.2 ⟨(jc.prodMk_nhds ((continuous_snd.comp continuous_fst).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).prodMk_nhds
        (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
        mem_of_superset jS (fun u h => ⟨⟨ja ⟨u.1.1,h⟩,mem_univ _⟩,mem_univ _⟩)⟩
    filter_upwards [pnear x hx.1,ac (qnear x hx.2),jS] with u hu hv zS
    have gval := jv ⟨u.1.1,zS⟩
    obtain ⟨hp,ep⟩ := pa ⟨u,pdom hu⟩ hu
    obtain ⟨hq,eq⟩ := qa ⟨action u,qdom hv⟩ hv
    let a := externalChart (d-nr) k G.ε e
    let b := externalChart (d-nr) k G.ε f
    let C := withStabilizers (d-nr) k G.ε P.ambient ∩ G.carrier
    let C' := withStabilizers (d-nr) k G.ε Q.ambient ∩ G.carrier
    let u' : overlapDomain a C := ⟨u,pdom hu⟩
    let v' : overlapDomain b C' := ⟨action u,qdom hv⟩
    have physical : (a.toHomeomorph ⟨u,a.symm.image_subset C u'.2⟩).val =
        (b.toHomeomorph ⟨action u,b.symm.image_subset C' v'.2⟩).val := by
      apply (externalChart_apply _ _ _ e _).trans
      apply Eq.trans _ (externalChart_apply _ _ _ f _).symm
      apply congrArg (fun w : V nr => ((w,u.1.2),u.2))
      exact (W.physical ⟨u.1.1,zS⟩).trans (congrArg (fun w => (f.toHomeomorph w).val) (Subtype.ext gval.symm))
    have same := (comparison_realizes a G.chart u').symm.trans (physical.trans (comparison_realizes b G.chart v'))
    have coords := congrArg Subtype.val (G.chart.toHomeomorph.injective (Subtype.ext same))
    have im : FP.toHomeomorph ⟨localBeltCoordinates L u,hp⟩ = FQ.toHomeomorph ⟨localBeltCoordinates L (action u),hq⟩ :=
      Subtype.ext (ep.trans ((congrArg (globalBeltCoordinates k M) coords).trans eq.symm))
    refine ⟨zS,hp,?_⟩
    have raw := congrArg Subtype.val ((congrArg FQ.toHomeomorph.symm im).trans (FQ.toHomeomorph.symm_apply_apply _))
    exact raw.trans (congrArg (fun z => localBeltCoordinates L ((z,u.1.2),u.2)) gval)

end TopComb.MW.LinearFrame.LML
