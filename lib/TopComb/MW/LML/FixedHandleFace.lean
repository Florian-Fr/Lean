module

public import TopComb.MW.LML.FixedHandleGauge
public import TopComb.MW.LML.FixedRegularWall

@[expose] public section

/-!
# The dividing ball of an angular handle

Cut the fixed-sheet spanning disk and ribbon at a common regular value of the
last angular coordinate. In the same neighborhood that parametrizes the wide
ribbon, the wall is a PL ball of codimension one. Its boundary is exactly its
intersection with the fixed neighborhood boundary.
-/

noncomputable section
open Set Metric Topology Filter TauCeti

namespace TopComb.MW.LinearFrame.LML
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {A : V (k+1) × ℝ → V nr}

/-- Extend a prescribed linear angular coordinate over the original cube,
retaining its value on the entire cap and tube and separating the outer boundary. -/
theorem exists_angular_height_for (P : FixedHandleDisk D) (T : ExtendedTube D A)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) (L : V (k+1) →L[ℝ] ℝ) :
    ∃ f : V nr → ℝ, TauCeti.IsPLOn f (Cube nr) ∧
      (∀ x : Cube (k+1), f (P.chart.toHomeomorph x) = L x) ∧
      (∀ z ∈ ribbonDomain k D.q' 3, f (T.tube z) = L z.1) ∧ ∀ x ∈ CubeBd nr, f x = 2 := by
  obtain ⟨h,hh,hd,ht⟩ := P.exists_height T hend (Cap.isPLOn_clm L _)
  let X := ribbonDomain k D.q' 3
  have hX : IsCompactPolyhedron X := UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall_zero 3).isCompactPolyhedron
  let Z := P.disk ∪ T.tube '' X
  have hZ := (P.chart.isCompactPolyhedron (isCell_closedBall_zero 1).isCompactPolyhedron).union (hX.image T.pl_three.isPLOn)
  have zsub : Z ⊆ ball 0 1 := union_subset P.inside (fun _ ⟨w,hw,e⟩ => e ▸ (T.mapsTo_three hw).2)
  classical
  let g := Z.piecewise h (fun _ => 2)
  have gz : EqOn g h Z := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have gb : EqOn g (fun _ => 2) (CubeBd nr) := fun _ hx => piecewise_eq_of_notMem _ _ _ (fun hz =>
    (mem_ball_zero_iff.1 (zsub hz)).ne (mem_sphere_zero_iff_norm.1 hx))
  obtain ⟨f,hf,fg⟩ := TopComb.MW.LML.exists_pl_extension (isCell_closedBall_zero 1).isCompactPolyhedron
    (hZ.union (L4.isCompactPolyhedron_sphere nr)) (union_subset (zsub.trans ball_subset_closedBall) sphere_subset_closedBall)
    (isPLOn_union hZ (L4.isCompactPolyhedron_sphere nr) ((hh.mono (zsub.trans ball_subset_closedBall)).congr gz)
      ((Cap.isPLOn_const 2 _).congr gb))
  have fz : EqOn f h Z := fun _ hx => (fg (Or.inl hx)).trans (gz hx)
  exact ⟨f,hf,fun x => (fz (Or.inl (P.chart.toHomeomorph x).2)).trans (hd x),
    fun z hz => (fz (Or.inr (mem_image_of_mem _ hz))).trans (ht z hz),fun x hx => (fg (Or.inr hx)).trans (gb hx)⟩

theorem exists_angular_height (P : FixedHandleDisk D) (T : ExtendedTube D A)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    ∃ f : V nr → ℝ, TauCeti.IsPLOn f (Cube nr) ∧
      (∀ x : Cube (k+1), f (P.chart.toHomeomorph x) = x.val (Fin.last k)) ∧
      (∀ z ∈ ribbonDomain k D.q' 3, f (T.tube z) = z.1 (Fin.last k)) ∧ ∀ x ∈ CubeBd nr, f x = 2 :=
  exists_angular_height_for P T hend (ContinuousLinearMap.proj (Fin.last k))

/-- The actual common face, before recognition of the two complementary halves. -/
structure FixedHandleFace (T : ExtendedTube D A) where
  collar : CollaredTube T.toParametrizedTube
  exact_wide : collar.wide = T.tube
  radius_lt : collar.radius < 3
  height : V nr → ℝ
  pl : TauCeti.IsPLOn height (Cube nr)
  level : ℝ
  in_interval : level ∈ Ioo (-1) 1
  angular : ∀ z ∈ ribbonDomain k D.q' 3, height (T.tube z) = z.1 (Fin.last k)
  face_ball : IsPLBallE (nr-1) (collar.ballSet ∩ {z | height z = level})
  face_boundary : plBoundary (nr-1) (collar.ballSet ∩ {z | height z = level}) =
    plBoundary nr collar.ballSet ∩ {z | height z = level}

/-- At each regular angular level the face and its exact boundary are recognized
for every sufficiently small ambient neighborhood radius. -/
theorem FixedHandleDisk.eventually_face (P : FixedHandleDisk D) (T : ExtendedTube D A)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) (S : FixedSpine T.toParametrizedTube)
    (hS : S.carrier = P.piece T univ) {f ψ : V nr → ℝ} (hf : TauCeti.IsPLOn f (Cube nr))
    (fc : ∀ x : Cube (k+1), f (P.chart.toHomeomorph x) = x.val (Fin.last k))
    (ft : ∀ z ∈ ribbonDomain k D.q' 3, f (T.tube z) = z.1 (Fin.last k)) (fr : ∀ x ∈ CubeBd nr, f x=2)
    {t : ℝ} (ht : t ∈ Ioo (-1) 1)
    (charts : ∀ x ∈ interior (Cube nr), f x=t → IsPLInteriorPoint (nr-1) {z ∈ Cube nr | f z=t} x)
    (hψ : IsNbhdFn (Cube nr) S.carrier ψ) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    let N := {z ∈ Cube nr | ψ z ≤ s}
    (∀ z ∈ N, z ∈ plBoundary nr N ↔ ψ z = s) → IsPLBallE (nr-1) (N ∩ {z | f z=t}) ∧
      plBoundary (nr-1) (N ∩ {z | f z=t}) = plBoundary nr N ∩ {z | f z=t} := by
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (k+1) => ℝ) (Fin.last k)
  let E := {z ∈ Cube nr | f z=t}
  have eq : ({t}:Set ℝ) = Icc t t := by simp
  have cp : IsCompactPolyhedron E := by
    change IsCompactPolyhedron (Cube nr ∩ f ⁻¹' ({t}:Set ℝ))
    rw [eq]
    exact (isCell_closedBall nr).isCompactPolyhedron.inter_preimage hf (isCompactPolyhedron_Icc t t)
  have interiorE (x) (hx : x ∈ E) : IsPLInteriorPoint (nr-1) E x := by
    apply charts x _ hx.2
    rw [interior_closedBall _ one_ne_zero,mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.1 hx.1).lt_of_ne (fun e => by
      have eh := fr x (mem_sphere_zero_iff_norm.2 e)
      linarith [hx.2,ht.2])
  have hE : IsPLManifold (nr-1) E := ⟨cp,fun x hx => by
    obtain ⟨B,sub,hb,hm,_⟩ := interiorE x hx
    exact ⟨B,sub,hb,hm⟩⟩
  let K := L ⁻¹' ({t}:Set ℝ)
  have hk : IsConvexPolyhedron K := by
    change IsConvexPolyhedron (L ⁻¹' ({t}:Set ℝ))
    rw [eq]
    exact (isConvexPolyhedron_Icc_real t t).preimage L.toContinuousAffineMap
  have hn : (Cube (k+1) ∩ K).Nonempty := by
    refine ⟨fun _ => t,mem_closedBall_iff_abs.2 (fun _ => abs_le.2 ⟨ht.1.le,ht.2.le⟩),rfl⟩
  have ci := P.collapses_piece (T:=T) hend hk hn
  obtain ⟨p,hp,hcol⟩ := ci.2
  have cut := P.piece_eq_cut (T:=T) (u:=L) fc ft ({t}:Set ℝ)
  have sub : S.carrier ⊆ Cube nr := S.inside.trans ball_subset_closedBall
  have phys : P.piece T K = S.carrier ∩ E := by
    rw [cut,← hS]
    ext z
    exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have esub : P.piece T K ⊆ E := phys.le.trans inter_subset_right
  have Xe (z) (hz : z ∈ E) : ψ z = 0 ↔ z ∈ P.piece T K := by
    rw [hψ.2.2 z hz.1,phys,mem_inter_iff,and_iff_left hz]
  have hev := collapsibleSublevelBall supportedC2Stmt hE ⟨p,Or.inr hp,hcol⟩ esub
    (fun z hz => interiorE z (esub hz)) ((hψ.1.mono (show E ⊆ Cube nr from fun _ h => h.1)
    ).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional cp.isCompact) (fun z hz => hψ.2.1 z hz.1) Xe
  filter_upwards [hev] with s hs
  dsimp only
  intro rim
  let N := {z ∈ Cube nr | ψ z ≤ s}
  let F := N ∩ {z | f z=t}
  have same : {z ∈ E | ψ z ≤ s} = F := by
    ext z
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  obtain ⟨g,gpl,gi,gs,ge⟩ := hs
  let e := PLEquiv.ofInjOn' (isCell_closedBall (nr-1)).isCompactPolyhedron gpl.isPLOn gi (gs.trans same)
  have hF := (isPLBall_closedBall (nr-1)).of_plEquiv e
  refine ⟨hF,?_⟩
  ext z
  by_cases h : z ∈ F
  · obtain ⟨x,hx,rfl⟩ := (gs.trans same).ge h
    have ev (w : Cube (nr-1)) : (e.toHomeomorph w : V nr) = g w := PLEquiv.ofInjOn'_apply _ _ _ _ _
    rw [← ev ⟨x,hx⟩,e.image_plBoundary (isPLBall_closedBall _),plBoundary_closedBall,ev]
    exact (ge x hx).symm.trans ((rim _ h.1).symm.trans (and_iff_left h.2).symm)
  · exact iff_of_false (fun hb => h (plBoundary_subset _ _ hb)) (fun c => h ⟨plBoundary_subset _ _ c.1,c.2⟩)

theorem exists_fixedHandleFace (T : ExtendedTube D A) (hm : 2*k+3 ≤ ni+nr-d)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) : Nonempty (FixedHandleFace T) := by
  obtain ⟨P⟩ := exists_fixedHandleDisk D hm
  obtain ⟨f,hf,fc,ft,fr⟩ := exists_angular_height P T hend
  obtain ⟨S,hS⟩ := P.full_spine T hend
  obtain ⟨bad,hbad,charts⟩ := exists_regular_level_charts
    (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_closedBall _ _))
  obtain ⟨t,ht,treg⟩ := (Ioo_infinite (by norm_num : (-1:ℝ)<1)).exists_notMem_finite hbad
  obtain ⟨C,wide,rad,ball,bd⟩ := S.exists_exactCollaredTube_with T hm
    (fun N => IsPLBallE (nr-1) (N ∩ {z | f z=t}) ∧
      plBoundary (nr-1) (N ∩ {z | f z=t}) = plBoundary nr N ∩ {z | f z=t})
    (fun _ => P.eventually_face T hend S hS hf fc ft fr ht (charts t treg))
  exact ⟨⟨C,wide,rad,f,hf,t,ht,ft,ball,bd⟩⟩

end TopComb.MW.LinearFrame.LML
