module

public import TopComb.MW.LML.RibbonBaseCut
public import TopComb.MW.LML.BlockPoleMove

@[expose] public section

/-! # The proper disk opposite a thickened base ball in a ribbon -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.RibbonBaseCut

open Set Metric TauCeti TopComb.MW.LML UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S R : Set E} (B : RibbonBaseCut k) (r : PLEquiv (diskRim k p) R)

def thick : Set E :=
  {y | ∃ z : diskRim k p, z.val ∈ B.main ×ˢ Cube p ∧ y = (r.toHomeomorph z : E)}

def capDisk : Set E :=
  {y | ∃ x : B.cap, (r.toHomeomorph (zeroOfRim ⟨x,B.cap_sub x.2⟩ p) : E) = y}

def outside (S : Set E) : Set E := closure (S \ B.thick r)

theorem thick_sub : B.thick r ⊆ R := r.image_subset (B.main ×ˢ Cube p)

def thickChart : PLEquiv (B.main ×ˢ Cube p) (B.thick r) :=
  r.restrictPair (Set.prod_mono_left B.main_sub) (B.thick_sub r) (r.mapsPair_image _)

theorem thickChart_val (z : B.main ×ˢ Cube p) :
    ((B.thickChart r).toHomeomorph z : E) = r.toHomeomorph ⟨z, B.main_sub z.2.1, z.2.2⟩ :=
  PLEquiv.restrictPair_apply _ _ _ _ _

theorem zero_mem_thick (x : CubeBd (k+1)) :
    (r.toHomeomorph (zeroOfRim x p) : E) ∈ B.thick r ↔ x.val ∈ B.main :=
  (r.mapsPair_image (B.main ×ˢ Cube p) (zeroOfRim x p)).trans
    (and_iff_left (mem_closedBall_self zero_le_one))

theorem exists_capChart [FiniteDimensional ℝ E] : ∃ a : PLEquiv B.cap (B.capDisk r), ∀ x : B.cap,
    (a.toHomeomorph x : E) = r.toHomeomorph (zeroOfRim ⟨x,B.cap_sub x.2⟩ p) := by
  obtain ⟨f,hf,he⟩ := r.exists_isPLOn_toFun
  let c (x : V (k+1)) := (x,(0:V p))
  have hc : TauCeti.IsPLOn c B.cap := (isPLOn_id _).prodMk
    (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (0:V p)) _)
  have cv (x : B.cap) : f (c x) = r.toHomeomorph (zeroOfRim ⟨x,B.cap_sub x.2⟩ p) :=
    he (zeroOfRim ⟨x,B.cap_sub x.2⟩ p)
  have hi : InjOn (f ∘ c) B.cap := by
    intro x hx y hy h
    have eq := r.toHomeomorph.injective (Subtype.ext (((cv ⟨x,hx⟩).symm.trans h).trans (cv ⟨y,hy⟩)))
    exact congrArg (fun z : diskRim k p => z.val.1) eq
  have him : (f ∘ c) '' B.cap = B.capDisk r := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(cv ⟨x,hx⟩).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.2,cv x⟩
  have pl := hf.comp hc (show MapsTo c B.cap (diskRim k p) from fun x hx =>
    ⟨B.cap_sub hx,mem_closedBall_self zero_le_one⟩)
  let a := PLEquiv.ofInjOn' B.cap_ball.isCompactPolyhedron' pl hi him
  exact ⟨a,fun x => (PLEquiv.ofInjOn'_apply _ _ _ _ x).trans (cv x)⟩

theorem thick_ball : IsPLBallE (k+p) (B.thick r) :=
  (blockProduct_ball_boundary B.main_ball (isPLBall_closedBall p)).1.of_plEquiv (B.thickChart r)

theorem thick_zero_boundary (x : CubeBd (k+1)) (hx : x.val ∈ B.main) :
    (r.toHomeomorph (zeroOfRim x p) : E) ∈ plBoundary (k+p) (B.thick r) ↔ x.val ∈ plBoundary k B.main := by
  let z : B.main ×ˢ Cube p := ⟨(x.val,0),hx,mem_closedBall_self zero_le_one⟩
  obtain ⟨hb,hB⟩ := blockProduct_ball_boundary B.main_ball (isPLBall_closedBall p)
  change _ ↔ z.val.1 ∈ _
  rw [← B.thickChart_val r z,(B.thickChart r).image_plBoundary hb,hB z,plBoundary_closedBall]
  simp [z]

variable [FiniteDimensional ℝ E]

theorem outside_facts (hs : IsPLSphere (k+p) S) (hr : R ⊆ S) :
    IsPLBallE (k+p) (B.outside r S) ∧
    plBoundary (k+p) (B.outside r S) = plBoundary (k+p) (B.thick r) ∧
    B.outside r S ∩ B.thick r = plBoundary (k+p) (B.thick r) :=
  ballComplementStmt (k+p) E S (B.thick r) hs (B.thick_ball r) ((B.thick_sub r).trans hr)

omit [FiniteDimensional ℝ E] in
theorem outside_cover (hs : IsPLSphere (k+p) S) (hr : R ⊆ S) :
    B.thick r ∪ B.outside r S = S := by
  refine Subset.antisymm (union_subset ((B.thick_sub r).trans hr)
    (closure_minimal sdiff_subset hs.isCompact.isClosed)) fun x hx => ?_
  by_cases ht : x ∈ B.thick r
  · exact Or.inl ht
  · exact Or.inr (subset_closure ⟨hx,ht⟩)

/-- The remaining base disk is proper in the complement of the entire thickened
first base ball. This uses only the two base-ball boundaries and the exact
zero section in the ribbon chart. -/
theorem outside_proper (hs : IsPLSphere (k+p) S) (hr : R ⊆ S) :
    IsProperBallPair (k+p) k (B.outside r S) (B.capDisk r) := by
  obtain ⟨a,ha⟩ := B.exists_capChart r
  obtain ⟨hO,hOb,hOm⟩ := B.outside_facts r hs hr
  have bound (x : B.cap) : (a.toHomeomorph x : E) ∈ plBoundary (k+p) (B.outside r S)
      ↔ x.val ∈ plBoundary k B.cap := by
    let u : CubeBd (k+1) := ⟨x,B.cap_sub x.2⟩
    rw [ha,hOb]
    by_cases hm : x.val ∈ B.main
    · rw [B.thick_zero_boundary r u hm,← B.meet_main,← B.meet_cap]
    · exact iff_of_false (fun h => hm ((B.zero_mem_thick r u).1 (plBoundary_subset _ _ h)))
        (fun h => hm ((B.meet_cap.ge h).1))
  have sub : B.capDisk r ⊆ B.outside r S := by
    intro y hy
    obtain ⟨x,hx⟩ := a.toHomeomorph.surjective ⟨y,hy⟩
    have eq : (a.toHomeomorph x : E) = y := congrArg Subtype.val hx
    by_cases hm : x.val ∈ B.main
    · exact eq ▸ plBoundary_subset _ _ ((bound x).2 (B.meet_cap.le ⟨hm,x.2⟩))
    · apply subset_closure
      rw [← eq,ha]
      exact ⟨hr (r.toHomeomorph _).2,fun h => hm ((B.zero_mem_thick r _).1 h)⟩
  refine ⟨⟨hO,B.cap_ball.of_plEquiv a,sub⟩,?_⟩
  ext y
  by_cases hy : y ∈ B.capDisk r
  · obtain ⟨x,hx⟩ := a.toHomeomorph.surjective ⟨y,hy⟩
    rw [mem_inter_iff,and_iff_right hy,← show (a.toHomeomorph x : E) = y from congrArg Subtype.val hx,
      a.image_plBoundary B.cap_ball,bound]
  · exact iff_of_false (fun h => hy h.1) (fun h => hy (plBoundary_subset _ _ h))

end TopComb.MW.LinearFrame.LML.RibbonBaseCut
