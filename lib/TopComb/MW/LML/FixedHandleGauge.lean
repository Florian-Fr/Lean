module

public import TopComb.MW.LML.FixedHandlePieces
public import TopComb.MW.LML.FixedCollar
public import TopComb.MW.LinearFrame.Cap.PLTools

@[expose] public section

/-!
# Exact collar radii for fixed-sheet neighborhoods

Prescribe the ambient neighborhood function on the entire extended tube.
Its positive sublevels then use the original tube coordinates all the way
to their boundary, including all angular handles and their common levels.
-/

noncomputable section
open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {A : V (k+1) × ℝ → V nr}

theorem FixedHandleDisk.full_spine (P : FixedHandleDisk D) (T : ExtendedTube D A)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    ∃ S : FixedSpine T.toParametrizedTube, S.carrier = P.piece T univ := by
  have hne : (Cube (k+1) ∩ univ).Nonempty := ⟨0,mem_closedBall_self zero_le_one,mem_univ _⟩
  obtain ⟨_,p,hp,hc⟩ := P.collapses_piece (T:=T) hend isConvexPolyhedron_univ hne
  have rib : FixedHandleDisk.ribbonPart T univ = T.tube '' tubeDomain k D.q' := by
    simp [FixedHandleDisk.ribbonPart,tubeDomain]
  have ca : P.cap univ = P.disk := by
    refine Subset.antisymm (P.chart.image_subset _) ?_
    intro z hz
    let x := P.chart.toHomeomorph.symm ⟨z,hz⟩
    exact ⟨x,⟨x.2,mem_univ _⟩,(congrArg Subtype.val (P.chart.toHomeomorph.apply_symm_apply ⟨z,hz⟩)).symm⟩
  have center (x : CubeBd (k+1)) : T.tube (x,0) = D.u x := by
    simpa [hend x x.2] using T.ray x 0 ⟨by norm_num,by norm_num⟩
  have sub : D.u '' CubeBd (k+1) ⊆ T.tube '' tubeDomain k D.q' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(x,0),⟨hx,mem_closedBall_self (by norm_num)⟩,center ⟨x,hx⟩⟩
  have full : P.piece T univ = T.tube '' tubeDomain k D.q' ∪ P.disk := by rw [FixedHandleDisk.piece,rib,ca]
  refine ⟨⟨P.piece T univ,⟨p,Or.inr hp,hc⟩,?_,?_,?_⟩,rfl⟩
  · rw [full]
    exact union_subset (fun _ ⟨z,hz,e⟩ => e ▸ (T.mapsTo hz).2) P.inside
  · rw [full]
    rintro _ (⟨z,hz,rfl⟩|h)
    · exact T.off _ hz
    · exact disjoint_left.1 P.off ⟨_,h,rfl⟩
  · have hM : T.tube '' tubeDomain k D.q' ⊆ D.M := fun _ ⟨z,hz,e⟩ => e ▸ (T.mapsTo hz).1
    rw [full,union_inter_distrib_right,P.trace,inter_eq_left.2 hM,union_eq_left.2 sub]

/-- Any extra property holding for all small neighborhoods may be imposed
while the wide ribbon map stays exactly equal to the original radius-three map. -/
theorem FixedSpine.exists_exactCollaredTube_with (T : ExtendedTube D A) (S : FixedSpine T.toParametrizedTube)
    (hm : 2*k+3 ≤ ni+nr-d) (W : Set (V nr) → Prop)
    (hW : ∀ f, IsNbhdFn (Cube nr) S.carrier f → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ z ∈ {w ∈ Cube nr | f w ≤ ε}, z ∈ plBoundary nr {w ∈ Cube nr | f w ≤ ε} ↔ f z = ε) →
        W {z ∈ Cube nr | f z ≤ ε}) :
    ∃ C : CollaredTube T.toParametrizedTube, C.wide = T.tube ∧ C.radius < 3 ∧ W C.ballSet := by
  let X := ribbonDomain k D.q' 3
  let K := tubeDomain k D.q'
  have hX : IsCompactPolyhedron X := UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall_zero 3).isCompactPolyhedron
  let e := PLEquiv.ofInjOn hX T.pl_three.isPLOn T.inj_three
  have ev (z : X) : (e.toHomeomorph z : V nr) = T.tube z := rfl
  obtain ⟨_,g,_,hg,_,hge⟩ := e.exists_maps
  have giv (z : X) : g (T.tube z) = z.val := by
    rw [← ev]
    exact (hge _).trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply z))
  have gX : MapsTo g (T.tube '' X) X := fun z hz => (hge ⟨z,hz⟩).symm ▸ (e.toHomeomorph.symm ⟨z,hz⟩).2
  let φ (z : (V (k+1)) × (V D.q')) := max 0 (‖z.2‖-2)
  have hy := (isPLOn_norm univ).comp (Cap.isPLOn_clm (ContinuousLinearMap.snd ℝ (V (k+1)) (V D.q')) X)
    (mapsTo_univ _ _)
  have hφ : TauCeti.IsPLOn φ X := isPLOn_max (Cap.isPLOn_const 0 X) (Cap.isPLOn_sub hy (Cap.isPLOn_const 2 X))
  obtain ⟨p,hp,hsp⟩ := S.collapse
  have hKX : K ⊆ X := prod_mono_right (closedBall_subset_closedBall (by norm_num))
  have hKψ (z : X) : φ z = 0 ↔ T.tube z ∈ S.carrier := by
    have hM := (T.mapsTo_three z.2).1
    have mem : T.tube z ∈ S.carrier ↔ T.tube z ∈ T.tube '' tubeDomain k D.q' := by
      rw [← S.trace,mem_inter_iff,and_iff_left hM]
    change max 0 (‖z.val.2‖-2) = 0 ↔ _
    rw [mem,max_eq_left_iff]
    constructor
    · intro h
      exact ⟨z,⟨z.2.1,mem_closedBall_zero_iff.2 (by linarith)⟩,rfl⟩
    · rintro ⟨w,hw,eq⟩
      have ew := T.inj_three (hKX hw) z.2 eq
      exact sub_nonpos.2 (show ‖z.val.2‖ ≤ 2 from ew ▸ mem_closedBall_zero_iff.1 hw.2)
  have hCube := isPLBall_closedBall nr
  have sub := S.inside.trans ball_subset_closedBall
  obtain ⟨f,hf,hfa⟩ := TopComb.MW.LML.exists_relative_nbhdFn hCube.isCompactPolyhedron'
    (isCompactPolyhedron_of_collapses_point hsp) (e.isCompactPolyhedron hX) sub
    (fun _ ⟨z,hz,eq⟩ => eq ▸ ball_subset_closedBall (T.mapsTo_three hz).2) (hφ.comp hg gX)
    (fun _ _ => le_max_left _ _) (by rintro _ ⟨z,hz,rfl⟩; rw [Function.comp_apply,giv ⟨z,hz⟩]; exact hKψ ⟨z,hz⟩)
  have fe (z) (hz : z ∈ X) : f (T.tube z) = φ z := (hfa (mem_image_of_mem _ hz)).trans (congrArg φ (giv ⟨z,hz⟩))
  have hint (z) (hz : z ∈ S.carrier) : IsPLInteriorPoint nr (Cube nr) z := by
    refine ⟨Cube nr,subset_rfl,hCube,self_mem_nhdsWithin,?_⟩
    rw [plBoundary_closedBall,mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.1 (S.inside hz)).ne
  have hball := collapsibleSublevelBall supportedC2Stmt hCube.isPLManifold S.collapse sub hint
    (hf.1.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hCube.isPLManifold.1.isCompact) hf.2.1 hf.2.2
  let O := ball (0 : V nr) 1 ∩ (fun x => (x,(0:V (d-nr)))) ⁻¹' D.Ξᶜ
  have op : IsOpen O := isOpen_ball.inter (D.Ξ_cpt.isClosed.isOpen_compl.preimage (continuous_id.prodMk continuous_const))
  have small := eventually_sublevel_subset hCube.isPLManifold.1.isCompact hf.1.continuousOn hf.2.1 op
    (fun z hz h => ⟨S.inside ((hf.2.2 z hz).1 h),S.off z ((hf.2.2 z hz).1 h)⟩)
  let outside := closure (D.M \ (T.tube '' X))
  have smallM := eventually_sublevel_subset D.M_mfd.1.isCompact (hf.1.continuousOn.mono D.M_sub)
    (fun z hz => hf.2.1 z (D.M_sub hz)) (show IsOpen outsideᶜ from isClosed_closure.isOpen_compl) (by
      intro z hz he hcl
      obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ := S.trace.le ⟨(hf.2.2 z (D.M_sub hz)).1 he,hz⟩
      have hy' := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).trans_lt (by norm_num : (2:ℝ) < 3))
      obtain ⟨U,hU,hpU,hsub⟩ := mem_nhdsWithin.1 (T.mem_nhdsWithin hm hx hy')
      obtain ⟨w,hw,hout⟩ := mem_closure_iff.1 hcl U hU hpU
      exact hout.2 (hsub ⟨hw,hout.1⟩))
  obtain ⟨ε,⟨⟨⟨⟨hb,ho⟩,hms⟩,hw⟩,hε⟩⟩ := ((((hball.and small).and smallM).and (hW f hf)).and
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1))).exists
  let N := {z ∈ Cube nr | f z ≤ ε}
  obtain ⟨l,hpl,hi,himg,hle⟩ := hb
  let sb := PLEquiv.ofInjOn' hCube.isPLManifold.1 hpl.isPLOn hi himg
  have hN : IsPLBallE nr N := hCube.of_plEquiv sb
  have bd (z) (hz : z ∈ N) : z ∈ plBoundary nr N ↔ f z = ε := by
    obtain ⟨u,hu,rfl⟩ := himg.ge hz
    rw [← PLEquiv.ofInjOn'_apply hCube.isPLManifold.1 hpl.isPLOn hi himg ⟨u,hu⟩,
      sb.image_plBoundary hCube,plBoundary_closedBall,PLEquiv.ofInjOn'_apply,hle u hu]
  let R := ribbonDomain k D.q' (2+ε)
  have hRX : R ⊆ X := prod_mono_right (closedBall_subset_closedBall (by linarith [hε.2]))
  have ltφ (z) (hz : z ∈ X) : φ z ≤ ε ↔ z ∈ R := by
    change max 0 (‖z.2‖-2) ≤ ε ↔ z.1 ∈ CubeBd (k+1) ∧ z.2 ∈ closedBall 0 (2+ε)
    rw [max_le_iff,mem_closedBall_zero_iff,and_iff_right hε.1.le,and_iff_right hz.1]
    constructor <;> intro h <;> linarith
  have hmap : MapsTo T.tube R N := fun z hz => ⟨ball_subset_closedBall (T.mapsTo_three (hRX hz)).2,
    (fe z (hRX hz)).symm ▸ (ltφ z (hRX hz)).2 hz⟩
  have hε' : 2+ε < 3 := by linarith [hε.2]
  refine ⟨⟨2+ε,by linarith [hε.1],N,hN,fun _ hz => (ho hz).1, fun _ hz => (ho hz).2,T.tube,
    ⟨T.pl_three.mono hRX,T.inj_three.mono hRX,hmap,?_⟩,fun _ _ => rfl,?_⟩,rfl,hε',hw bd⟩
  · intro z hz
    rw [bd _ (hmap hz),fe _ (hRX hz)]
    change max 0 (‖z.2‖-2) = ε ↔ ‖z.2‖ = 2+ε
    rw [max_eq_iff]
    constructor
    · rintro (⟨e,_⟩|⟨e,_⟩) <;> linarith [hε.1]
    · intro h
      exact Or.inr ⟨by linarith,by linarith [hε.1]⟩
  · ext z
    constructor
    · rintro ⟨hz,hm'⟩
      have hit : z ∈ T.tube '' X := by by_contra h; exact hms ⟨hm',hz.2⟩ (subset_closure ⟨hm',h⟩)
      obtain ⟨w,hw,rfl⟩ := hit
      exact ⟨w,(ltφ w hw).1 ((fe w hw) ▸ hz.2),rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hmap hz,(T.mapsTo_three (hRX hz)).1⟩

end TopComb.MW.LinearFrame.LML
