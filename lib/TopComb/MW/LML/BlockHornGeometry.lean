module

public import TopComb.MW.LML.BlockPoleMove

@[expose] public section

/-! # The bottom and sides of a PL ball prism -/

noncomputable section

open Set Metric Topology Module TauCeti TopComb

namespace TopComb.MW.LML.BlockHorn

open LinearFrame.LML

abbrev times := Icc (0:ℝ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The horizontal copy of a set at height `t`. -/
abbrev level (B : Set E) (t : ℝ) : Set (E × ℝ) := B ×ˢ {t}

/-- The bottom and the full vertical sides of a prism. -/
def horn (d : ℕ) (B : Set E) : Set (E × ℝ) := level B 0 ∪ plBoundary d B ×ˢ times

/-- The upper edge of the sides. -/
abbrev rim (d : ℕ) (B : Set E) : Set (E × ℝ) := level (plBoundary d B) 1

variable {d : ℕ} {B : Set E}

theorem horn_subset : horn d B ⊆ B ×ˢ times := by
  rintro ⟨x,t⟩ (⟨hx,rfl : t=0⟩|⟨hx,ht⟩)
  · exact ⟨hx,le_rfl,zero_le_one⟩
  · exact ⟨plBoundary_subset _ _ hx,ht⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem top_subset : level B 1 ⊆ B ×ˢ times := by
  rintro ⟨x,t⟩ ⟨hx,rfl : t=1⟩; exact ⟨hx,zero_le_one,le_rfl⟩

theorem horn_inter_top : horn d B ∩ level B 1 = rim d B := by
  ext ⟨x,t⟩
  constructor
  · rintro ⟨hb,_,rfl : t=1⟩
    rcases hb with h|h
    · exact absurd (show (1:ℝ)=0 from h.2) one_ne_zero
    · exact ⟨h.1,rfl⟩
  · rintro ⟨hx,rfl : t=1⟩
    exact ⟨Or.inr ⟨hx,zero_le_one,le_rfl⟩,plBoundary_subset _ _ hx,rfl⟩

theorem interval_ball : IsPLBallE 1 times := by
  have hc : IsConvexCell times := ⟨isConvexPolyhedron_Icc_real _ _,isCompact_Icc⟩
  have hint : (1/2:ℝ) ∈ interior times := by rw [times,interior_Icc]; norm_num
  have hspan := hc.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hint⟩
  have hb := isPLBall_of_isCell hc ⟨_,interior_subset hint⟩
  rwa [← direction_affineSpan,hspan,AffineSubspace.direction_top,finrank_top,finrank_self] at hb

theorem interval_boundary : plBoundary 1 times = {0,1} := by
  rw [plBoundary_eq_frontier_of_finrank (by simp) interval_ball isClosed_Icc,times,frontier_Icc zero_le_one]

theorem prism_ball (hB : IsPLBallE d B) : IsPLBallE (d+1) (B ×ˢ times) :=
  (blockProduct_ball_boundary hB interval_ball).1

theorem prism_boundary (hB : IsPLBallE d B) : plBoundary (d+1) (B ×ˢ times) = horn d B ∪ level B 1 := by
  have bd := (blockProduct_ball_boundary hB interval_ball).2
  ext z
  constructor
  · intro hz
    have hp := plBoundary_subset _ _ hz
    rcases (bd ⟨z,hp⟩).1 hz with h | h
    · exact Or.inl (Or.inr ⟨h,hp.2⟩)
    rw [interval_boundary] at h
    rcases h with h|h
    · exact Or.inl (Or.inl ⟨hp.1,h⟩)
    · exact Or.inr ⟨hp.1,h⟩
  · rintro (hh|ht)
    · apply (bd ⟨_,horn_subset hh⟩).2
      rcases hh with hh|hh
      · exact Or.inr (interval_boundary.symm ▸ Or.inl hh.2)
      · exact Or.inl hh.1
    · apply (bd ⟨_,top_subset ht⟩).2
      exact Or.inr (interval_boundary.symm ▸ Or.inr ht.2)

theorem level_ball (hB : IsPLBallE d B) (t : ℝ) : IsPLBallE d (level B t) := by
  simpa using (blockProduct_ball_boundary hB (UKCollar.isPLBall_singleton t)).1

theorem level_boundary (hB : IsPLBallE d B) (t : ℝ) : plBoundary d (level B t) = level (plBoundary d B) t := by
  have bd := (blockProduct_ball_boundary hB (UKCollar.isPLBall_singleton t)).2
  ext z
  constructor
  · intro hz
    have hp := plBoundary_subset _ _ hz
    refine ⟨?_,hp.2⟩
    exact ((bd ⟨z,hp⟩).1 hz).resolve_right (by rw [plBoundary_zero]; exact notMem_empty _)
  · intro h
    exact (bd ⟨z,plBoundary_subset _ _ h.1,h.2⟩).2 (Or.inl h.1)

variable [FiniteDimensional ℝ E]

/-- Removing the top face from the prism boundary and taking the closure retains the
whole upper edge. This includes the interval over a zero-dimensional base. -/
theorem closure_boundary_sdiff_top (hB : IsPLBallE d B) :
    closure (plBoundary (d+1) (B ×ˢ times) \ level B 1) = horn d B := by
  let P := plBoundary (d+1) (B ×ˢ times) \ level B 1
  have hbc : IsClosed (plBoundary d B) := by
    cases d with
    | zero => rw [plBoundary_zero]; exact isClosed_empty
    | succ n => exact hB.isPLSphere_plBoundary.isCompact.isClosed
  have hc : IsClosed (horn d B) :=
    (hB.isCompactPolyhedron'.isClosed.prod isClosed_singleton).union (hbc.prod isClosed_Icc)
  refine Subset.antisymm (closure_minimal (fun z hz => ((prism_boundary hB).le hz.1).resolve_right hz.2) hc) ?_
  have sub : plBoundary d B ×ˢ Ico (0:ℝ) 1 ⊆ P := by
    intro z hz
    exact ⟨(prism_boundary hB).ge (Or.inl (Or.inr ⟨hz.1,hz.2.1,hz.2.2.le⟩)),fun h => hz.2.2.ne h.2⟩
  intro z hz
  rcases hz with h|h
  · exact subset_closure ⟨(prism_boundary hB).ge (Or.inl (Or.inl h)),fun ht =>
      zero_ne_one ((show z.2=0 from h.2).symm.trans ht.2)⟩
  · apply closure_mono sub
    rw [closure_prod_eq,hbc.closure_eq,closure_Ico zero_ne_one]
    exact h

/-- The prism horn is a PL ball whose intrinsic boundary is exactly its upper edge. -/
theorem horn_ball_boundary (hB : IsPLBallE d B) :
    IsPLBallE d (horn d B) ∧ plBoundary d (horn d B) = rim d B := by
  have top : level B 1 ⊆ plBoundary (d+1) (B ×ˢ times) := fun _ hx => (prism_boundary hB).ge (Or.inr hx)
  obtain ⟨hb,bd,_⟩ := UKCollar.ballComplementStmt d (E × ℝ) _ _ (prism_ball hB).isPLSphere_plBoundary
    (level_ball hB 1) top
  rw [closure_boundary_sdiff_top hB] at hb bd
  exact ⟨hb,bd.trans (level_boundary hB 1)⟩

end TopComb.MW.LML.BlockHorn
