module

public import TopComb.MW.LML.GeneralPositionSpine
public import TopComb.MW.LML.UpperCollapse
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.ColumnPair

@[expose] public section

/-!
# The ambient spine collapses onto the seam

A PL ball with a marked boundary disk of full boundary dimension is equivalent
as a pair to a cylinder with its floor. Transporting the elementary prism
collapses gives the required collapse of the upper filling.
-/

noncomputable section

open Set Metric Module Topology TauCeti

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML LinearFrame.Model

private theorem exists_markedBallEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {H B : Set E} (hH : IsPLBallE (k+2) H)
    (hB : IsPLBallE (k+1) B) (hs : B ⊆ plBoundary (k+2) H) :
    ∃ e : PLEquiv (crossBall (k+2)) H, e.MapsPair (hemisphere (k+1) (-1)) B := by
  let P := closure (plBoundary (k+2) H \ B)
  obtain ⟨hP,hPd,hBP⟩ := UKCollar.ballComplementStmt (k+1) E _ _ hH.isPLSphere_plBoundary hB hs
  have hPc : P ⊆ plBoundary (k+2) H := closure_minimal sdiff_subset hH.isPLSphere_plBoundary.isCompact.isClosed
  have hu : B ∪ P = plBoundary (k+2) H := by
    refine Subset.antisymm (union_subset hs hPc) fun p hp => ?_
    by_cases hb : p ∈ B
    · exact Or.inl hb
    · exact Or.inr (subset_closure ⟨hp,hb⟩)
  have hb : B ∩ H = B := inter_eq_left.2 (hs.trans (plBoundary_subset _ _))
  have hp : P ∩ H = P := inter_eq_left.2 (hPc.trans (plBoundary_subset _ _))
  obtain ⟨e, _, he⟩ := (isStdBallPair_self_of_ball hH).exists_face (by omega)
    (F := B) (F' := P) (by rw [hb]; exact isStdBallPair_self_of_ball hB)
    (by rw [hp]; exact isStdBallPair_self_of_ball hP) hu ((inter_comm B P).trans hBP) hPd
  exact ⟨e, he⟩

/-- A PL ball collapses onto any marked PL ball of full dimension in its
boundary. The result allows an arbitrary embedding of the marked ball. -/
theorem collapses_boundaryBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {H B : Set E} (hH : IsPLBallE (k+2) H)
    (hB : IsPLBallE (k+1) B) (hs : B ⊆ plBoundary (k+2) H) : Collapses H B := by
  let V := Fin (k+1) → ℝ
  let X := Cube (k+1) ×ˢ Icc (-1 : ℝ) 1
  let Y := Cube (k+1) ×ˢ ({-1} : Set ℝ)
  have hc := (isCell_closedBall (k+1)).prod_Icc (-1) 1
  obtain ⟨hX, hXb, _⟩ := column_facts (isCell_closedBall (k+1))
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) (by norm_num : (-1:ℝ) < 1)
  have hyPL : TauCeti.IsPLOn (fun x : V => (x, (-1 : ℝ))) (Cube (k+1)) := (isPLOn_id _).prodMk (Cap.isPLOn_const _ _)
  have hyi : (fun x : V => (x,(-1 : ℝ))) '' Cube (k+1) = Y := by
    ext ⟨x,r⟩
    constructor
    · rintro ⟨y,hy,h⟩; cases h; exact ⟨hy,rfl⟩
    · rintro ⟨hx,hr⟩; exact ⟨x,hx,Prod.ext rfl (mem_singleton_iff.1 hr).symm⟩
  have hY := (isPLBall_closedBall (k+1)).of_plEquiv (PLEquiv.ofInjOn' (isCell_closedBall _).isCompactPolyhedron
    hyPL (fun _ _ _ _ h => congrArg Prod.fst h) hyi)
  have hYs : Y ⊆ plBoundary (k+2) X := by
    change Y ⊆ plBoundary (k+2) (Cube (k+1) ×ˢ Icc (-1:ℝ) 1)
    rw [hXb, frontier, hc.2.isClosed.closure_eq]
    rintro ⟨x,r⟩ ⟨hx,hr⟩
    have he : r = -1 := hr
    subst r
    refine ⟨⟨hx, by norm_num⟩, ?_⟩
    rw [interior_prod_eq, interior_Icc]
    exact fun h => lt_irrefl _ h.2.1
  obtain ⟨s,hs'⟩ := exists_markedBallEquiv hX hY hYs
  obtain ⟨e,he⟩ := exists_markedBallEquiv hH hB hs
  let φ := s.symm.trans e
  have hφ : φ.MapsPair Y B := hs'.symm.trans he
  obtain ⟨f, g, hf, _, hfH, hgX, hgf, hfg, hfe, _⟩ := UKCollar.exists_maps' φ
  have hfi : InjOn f X := fun x hx y hy h => by rw [← hgf x hx, h, hgf y hy]
  have hYsub := hYs.trans (plBoundary_subset _ _)
  have hfc := (collapses_prod_interval (isCell_closedBall (k+1)).isCompactPolyhedron
    (by norm_num : (-1:ℝ) < 1)).image_of_isPLOn hY.isCompactPolyhedron'.isCompact hf hfi
  have hx : f '' X = H := Subset.antisymm hfH.image_subset fun x hx => ⟨g x, hgX hx, hfg x hx⟩
  have hy : f '' Y = B := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [hfe _ (hYsub hx)]
      exact (hφ ⟨x,hYsub hx⟩).2 hx
    · intro hy
      have hyH := (hs.trans (plBoundary_subset _ _)) hy
      refine ⟨g y, (hφ ⟨g y, hgX hyH⟩).1 ?_, hfg y hyH⟩
      rwa [← hfe, hfg _ hyH]
  change Collapses (f '' X) (f '' Y) at hfc
  rwa [hx, hy] at hfc

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
    {Q : FixedChart T} {C : CutCoordinates D}

/-- The marked filling ball collapses onto the seam disk. -/
theorem UpperSpine.collapses_filling_base (S : UpperSpine Q C) : Collapses S.filling S.base :=
  collapses_boundaryBall S.filling_ball S.base_ball (S.filling_boundary ▸ subset_union_left)

/-- The filling touches the whole seam face exactly along the prescribed disk. -/
theorem UpperSpine.face_inter_filling (S : UpperSpine Q C) :
    lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1/2}) ∩ S.filling = S.base := by
  apply Subset.antisymm _ (subset_inter S.base_on_face (subset_union_left.trans (S.filling_boundary ▸ plBoundary_subset _ _)))
  rintro p ⟨⟨z,⟨hz,hs⟩,rfl⟩, hfill⟩
  rw [← S.cut_trace]
  exact ⟨hfill, mem_image_of_mem C.map (CutCoordinates.lower_mem_box ⟨hz,(show z.s = 1/2 from hs).le⟩)⟩

/-- The moving disk touches the entire seam only along the common rim. -/
theorem UpperSpine.face_inter_moving (S : UpperSpine Q C) :
    lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1/2}) ∩ S.moving = plBoundary (k+1) S.base := by
  rw [← S.overlap]
  refine Subset.antisymm (fun x hx => ⟨?_, hx.2⟩) (inter_subset_inter_left _ S.base_on_face)
  exact S.face_inter_filling ▸ (show _ ∈ _ ∩ S.filling from ⟨hx.1,
    (S.filling_boundary ▸ plBoundary_subset _ _) (Or.inr hx.2)⟩)

/-- The entire upper spine collapses onto the marked face of the lower chart. -/
theorem UpperSpine.collapses_union_face (S : UpperSpine Q C)
    (hF : IsClosed (lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1/2}))) :
    let F := lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1/2})
    Collapses (F ∪ S.filling) F := by
  have hc := S.collapses_filling_base.union_right hF S.face_inter_filling.subset
  rw [union_eq_right.2 S.base_on_face, union_comm] at hc
  exact hc

end TopComb.MW.LML
