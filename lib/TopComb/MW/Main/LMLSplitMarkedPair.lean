module

public import TopComb.MW.LML.FixedHalfMatch
public import TopComb.MW.Main.LMLDiskProduct
public import TopComb.MW.Main.LMLMarkedFaceModel

@[expose] public section

/-!
# Marked half-balls from motion of a face in the standard boundary sphere

Unknot the prescribed disk first. The remaining change is supported on the
ambient boundary away from its equator. Relative ball-pair extension carries
that change over the ball and keeps the whole disk fixed pointwise.
-/

noncomputable section
open Set Metric

namespace TopComb.MW.LinearFrame.LML

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {q n m : ℕ}

/-- An arbitrary disk parametrization can be matched before the face is placed. -/
theorem exists_parametrized_pairMap (hq : 0 < q) (hc : q+3 ≤ n) {B D : Set E} {B' D' : Set F}
    (s : IsProperBallPair n q B D) (s' : IsProperBallPair n q B' D')
    (a : PLEquiv (Cube q) D) (b : PLEquiv (Cube q) D') :
    ∃ H : PLEquiv B B', H.MapsPair D D' ∧ ∀ y : Cube q,
      (H.toHomeomorph ⟨a.toHomeomorph y,s.1.2.2 (a.toHomeomorph y).2⟩ : F) = b.toHomeomorph y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
  obtain ⟨A,hA,ha⟩ := exists_diskProduct_of_proper (by omega : 3 ≤ c) s a
  obtain ⟨G,hG,hb⟩ := exists_diskProduct_of_proper (by omega : 3 ≤ c) s' b
  refine ⟨A.symm.trans G,hA.symm.trans hG,fun y => ?_⟩
  let u : Cube (k+1) ×ˢ Cube c := ⟨(y.val,0),y.2,mem_closedBall_self zero_le_one⟩
  have e : A.toHomeomorph u = ⟨a.toHomeomorph y,s.1.2.2 (a.toHomeomorph y).2⟩ := Subtype.ext (ha y)
  change (G.toHomeomorph (A.toHomeomorph.symm _) : F) = _
  rw [← e,Homeomorph.symm_apply_apply]
  exact hb y

private abbrev transport {X : Set E} {Y : Set F} (e : PLEquiv X Y) (A : Set E) : Set F :=
  {y | ∃ x : X, x.val ∈ A ∧ y = (e.toHomeomorph x : F)}

private theorem move_in_marked_ball (hq : 0 < q) (hc : q+3 ≤ m+2)
    {B D U V : Set E} (s : IsProperBallPair (m+2) q B D)
    (hU : IsPLBallE (m+1) U) (hV : IsPLBallE (m+1) V)
    (hu : U ⊆ plBoundary (m+2) B) (hv : V ⊆ plBoundary (m+2) B)
    (hdis : Disjoint D (U ∪ V)) :
    ∃ H : PLEquiv B B, H.MapsPair U V ∧ ∀ x : B, x.val ∈ D → H.toHomeomorph x = x := by
  have st := TopComb.MW.unknotBallStmt_all' q _ hc E B D s
  obtain ⟨e,he⟩ := st.2.2
  let E₀ := (e.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _)
    (e.image_plBoundary (isPLBall_crossBall (m+2)))).cast (plBoundary_crossBall _) rfl
  have he₀ (x : crossSphere (m+2)) : (E₀.toHomeomorph x : E) =
      e.toHomeomorph ⟨x,crossSphere_subset_crossBall x.2⟩ := (PLEquiv.cast_apply _ _ _ _).trans
    (PLEquiv.restrictPair_apply _ _ _ _ _)
  let U₀ := transport E₀.symm U
  let V₀ := transport E₀.symm V
  have uMap : E₀.symm.MapsPair U U₀ := E₀.symm.mapsPair_image U
  have vMap : E₀.symm.MapsPair V V₀ := E₀.symm.mapsPair_image V
  have us : U₀ ⊆ crossSphere (m+2) := E₀.symm.image_subset U
  have vs : V₀ ⊆ crossSphere (m+2) := E₀.symm.image_subset V
  have disj : Disjoint (crossSphere (m+2) ∩ coordSub (m+2) q) (U₀ ∪ V₀) := by
    refine disjoint_left.2 fun {y} hy huv => ?_
    let x : crossSphere (m+2) := ⟨y,hy.1⟩
    have hd : (E₀.toHomeomorph x : E) ∈ D := by rw [he₀]; exact (he _).2 hy.2
    exact disjoint_left.1 hdis hd (huv.elim (fun hu' => Or.inl ((uMap.symm x).2 hu'))
      (fun hv' => Or.inr ((vMap.symm x).2 hv')))
  obtain ⟨g,gm,gfix⟩ := TopComb.MW.LML.MarkedFace.compare_model_faces (by omega : q ≤ m+1) (hU.of_plEquiv (E₀.symm.restrictPair hu us uMap))
    (hV.of_plEquiv (E₀.symm.restrictPair hv vs vMap)) us vs disj
  let K := (E₀.symm.trans g).trans E₀
  have km : K.MapsPair U V := (uMap.trans gm).trans vMap.symm
  have kfix (x : plBoundary (m+2) B) (hd : x.val ∈ D) : K.toHomeomorph x = x := by
    let u := E₀.toHomeomorph.symm x
    have hx : E₀.toHomeomorph u = x := E₀.toHomeomorph.apply_symm_apply x
    have hh : (e.toHomeomorph ⟨u,crossSphere_subset_crossBall u.2⟩ : E) = x.val :=
      (he₀ u).symm.trans (congrArg Subtype.val hx)
    have hc' : u.val ∈ coordSub (m+2) q := (he _).1 (hh ▸ hd)
    change E₀.toHomeomorph (g.toHomeomorph u) = x
    rw [gfix u hc',hx]
  obtain ⟨H,hb,hd⟩ := TopComb.MW.LML.extendBoundaryAndBall hq (by omega) st st K (PLEquiv.refl D)
    (fun x hx hy => (congrArg Subtype.val (kfix ⟨x,hy⟩ hx)).symm)
  refine ⟨H,fun x => ?_,fun x hx => Subtype.ext (hd x hx)⟩
  by_cases hxb : x.val ∈ plBoundary (m+2) B
  · rw [hb x hxb]
    exact km ⟨x,hxb⟩
  · exact iff_of_false (fun h => hxb ((H.image_plBoundary s.1.1 x).1 (hv h))) (fun h => hxb (hu h))

/-- Standard equator motion supplies the setwise face map and the complete
pointwise disk parametrization for two arbitrary proper ball pairs. -/
theorem exists_marked_pairMap (hq : 0 < q) (hc : q+3 ≤ m+2)
    {B D U : Set E} {B' D' V : Set F} (s : IsProperBallPair (m+2) q B D) (s' : IsProperBallPair (m+2) q B' D')
    (hU : IsPLBallE (m+1) U) (hV : IsPLBallE (m+1) V)
    (hu : U ⊆ plBoundary (m+2) B) (hv : V ⊆ plBoundary (m+2) B')
    (hDU : Disjoint U D) (hDV : Disjoint V D') (a : PLEquiv (Cube q) D) (b : PLEquiv (Cube q) D') :
    ∃ H : PLEquiv B B', H.MapsPair U V ∧ ∀ y : Cube q,
      (H.toHomeomorph ⟨a.toHomeomorph y,s.1.2.2 (a.toHomeomorph y).2⟩ : F) = b.toHomeomorph y := by
  obtain ⟨J,jd,jh⟩ := exists_parametrized_pairMap hq hc s s' a b
  let U' := transport J U
  have jp : J.MapsPair U U' := J.mapsPair_image U
  have us : U ⊆ B := hu.trans (plBoundary_subset _ _)
  have us' : U' ⊆ B' := J.image_subset U
  have ub : U' ⊆ plBoundary (m+2) B' := by
    rintro _ ⟨x,hx,rfl⟩
    exact (J.image_plBoundary s.1.1 x).2 (hu hx)
  have hd : Disjoint D' (U' ∪ V) := by
    refine disjoint_left.2 fun {y} hy huv => ?_
    rcases huv with ⟨x,hx,rfl⟩|hv'
    · exact disjoint_left.1 hDU hx ((jd x).1 hy)
    · exact disjoint_left.1 hDV hv' hy
  obtain ⟨H,hp,hfix⟩ := move_in_marked_ball hq hc s' (hU.of_plEquiv (J.restrictPair us us' jp)) hV ub hv hd
  refine ⟨J.trans H,jp.trans hp,fun y => ?_⟩
  let x : B := ⟨a.toHomeomorph y,s.1.2.2 (a.toHomeomorph y).2⟩
  have hb : (J.toHomeomorph x : F) ∈ D' := (jd x).2 (a.toHomeomorph y).2
  exact (congrArg Subtype.val (hfix (J.toHomeomorph x) hb)).trans (jh y)

/-- A move of faces off the standard equator supplies both half-ball matches. -/
theorem DividedRibbon.matchesHalf_of_proper {β : ℕ} {r : ℝ} {B : Set F}
    {f : (Fin 1 → ℝ) × (Fin q → ℝ) → F} (L : DividedRibbon n q r (ribbonBox 0 q β r) (ribbonInclusion 0 q β))
    (R : DividedRibbon n q r B f) (hq : 0 < q) (hc : q+3 ≤ n)
    (b : Bool) : L.MatchesHalf R b := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have ml : IsPLBallE (m+1) L.face := by simpa using L.face_ball
  have mr : IsPLBallE (m+1) R.face := by simpa using R.face_ball
  exact exists_marked_pairMap hq hc (L.proper b) (R.proper b) ml mr
    (L.face_boundary b) (R.face_boundary b) (L.face_off b) (R.face_off b) (L.param b) (R.param b)

/-- An initial zero-core chart built from the prescribed annulus after moving two faces
in the standard sphere away from its equator. -/
theorem RelativeProblem.exists_fixedChart_zero (B : RelativeProblem 0)
    :
    ∃ T : ParametrizedTube B.data B.annulus, Nonempty (FixedChart T) := by
  have hq : 0 < B.data.q' := by have h := B.dimension; dsimp [SurgeryData.q']; omega
  obtain ⟨T,C,⟨R⟩⟩ := exists_dividedRibbon_zero B.data B.pl B.inj B.end_eq B.mapsTo B.dimension
  refine ⟨T.toParametrizedTube,C.fixedChart_of_halfMatches R (fun L _ => ?_)⟩
  exact L.matchesHalf_of_proper R hq (by simpa using fixedRibbon_range B.data)

end TopComb.MW.LinearFrame.LML
