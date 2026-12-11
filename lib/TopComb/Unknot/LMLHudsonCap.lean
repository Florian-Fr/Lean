module

public import TopComb.Unknot.LMLHudsonMeridian

@[expose] public section

/-!
# A PL ball above a piecewise-linear graph

For moving a disk while protecting another disk, use a cap cut out by a graph in a rectangular
box. Interpolation by the minimum of two affine functions gives a PL chart even when the graph
touches the bottom of the box. The intrinsic boundary of the cap consists exactly of the part
on the ambient boundary and the graph itself.
-/

noncomputable section

open Set Metric Topology Filter Module TauCeti

namespace TopComb.MW.LML

abbrev heightBox (m : ℕ) (lo hi : ℝ) : Set ((Fin m → ℝ) × ℝ) :=
  closedBall 0 1 ×ˢ Icc lo hi

/-- The closed part of the box lying on or above the graph of `g`. -/
def heightCap {m : ℕ} (g : (Fin m → ℝ) → ℝ) : Set ((Fin m → ℝ) × ℝ) :=
  heightBox m (-1) 1 ∩ {z | g z.1 ≤ z.2}

theorem heightBox_ball (m : ℕ) {lo hi : ℝ} (hlt : lo < hi) :
    IsPLBallE (m + 1) (heightBox m lo hi) := by
  have cell : IsConvexCell (heightBox m lo hi) := UKCollar.isCell_prod (isCell_closedBall _)
    ⟨isConvexPolyhedron_Icc_real _ _, isCompact_Icc⟩
  have hint : (interior (heightBox m lo hi)).Nonempty := by
    rw [heightBox, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact ⟨(0, (lo + hi) / 2), mem_ball_self one_pos, by constructor <;> linarith⟩
  have span := (cell.1.convex.interior_nonempty_iff_affineSpan_eq_top).1 hint
  have hball := isPLBall_of_isCell cell (hint.mono interior_subset)
  rwa [← direction_affineSpan, span, AffineSubspace.direction_top, finrank_top, finrank_prod,
    Module.finrank_fin_fun, Module.finrank_self] at hball

private def up (b t : ℝ) := min (b + 2 * t) (1 / 2 + (1 / 2) * t)
private def down (b u : ℝ) := max ((u - b) / 2) (2 * u - 1)

private theorem down_up (b t : ℝ) : down b (up b t) = t := by
  unfold up down
  by_cases h : b + 2 * t ≤ 1 / 2 + 1 / 2 * t
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
    ring

private theorem up_down (b u : ℝ) : up b (down b u) = u := by
  unfold up down
  by_cases h : 2 * u - 1 ≤ (u - b) / 2
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (le_of_not_ge h), min_eq_right (by linarith)]
    ring

/-- A PL chart for a capped box. The first affine branch starts at the prescribed height with
slope two and the other ends at height one with slope one half. -/
theorem heightCap_ball {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : TauCeti.IsPLOn g (closedBall 0 1))
    (bounds : ∀ x ∈ closedBall (0 : Fin m → ℝ) 1, -(1:ℝ) ≤ g x ∧ g x ≤ 1/2) :
    IsPLBallE (m + 1) (heightCap g) := by
  let D := heightBox m 0 1
  let f (z : (Fin m → ℝ) × ℝ) := (z.1, up (g z.1) z.2)
  have hf : TauCeti.IsPLOn f D := by
    have hfst := isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).toContinuousAffineMap D
    have hsnd := isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).toContinuousAffineMap D
    refine hfst.prodMk (isPLOn_min (isPLOn_add (hg.comp hfst (fun _ hx => hx.1)) (isPLOn_const_mul hsnd 2))
      (isPLOn_add (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (1/2 : ℝ)) D)
        (isPLOn_const_mul hsnd (1/2))))
  have hinj : InjOn f D := by
    intro x _ y _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change x.1 = y.1 at h₁
    change up (g x.1) x.2 = up (g y.1) y.2 at h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ ((down_up (g y.1) x.2).symm.trans
      ((congrArg (down (g y.1)) h₂).trans (down_up (g y.1) y.2)))
  have him : f '' D = heightCap g := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hb, ht⟩ := bounds _ hx.1
      have h₀ : 0 ≤ x.2 := hx.2.1
      have h₁ : x.2 ≤ 1 := hx.2.2
      have hmin : g x.1 ≤ up (g x.1) x.2 := le_min (by linarith) (by linarith)
      exact ⟨⟨hx.1, hb.trans hmin, (min_le_right _ _).trans (by linarith)⟩, hmin⟩
    · rintro ⟨⟨hx, h₀, h₁⟩, hmin⟩
      change g z.1 ≤ z.2 at hmin
      have hb := (bounds _ hx).1
      have ht₀ : 0 ≤ down (g z.1) z.2 := le_max_of_le_left (by linarith)
      have ht₁ : down (g z.1) z.2 ≤ 1 := max_le (by linarith) (by linarith)
      exact ⟨(z.1, down (g z.1) z.2), ⟨hx, ht₀, ht₁⟩, Prod.ext rfl (up_down _ _)⟩
  have hD : IsPLBallE (m + 1) D := heightBox_ball _ zero_lt_one
  exact hD.of_plEquiv (PLEquiv.ofInjOn' hD.isCompactPolyhedron' hf hinj him)

/-- The boundary of the cap has no additional points in the interior strictly above its graph. -/
theorem mem_heightCap_boundary_iff {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : TauCeti.IsPLOn g univ)
    (bounds : ∀ x ∈ closedBall (0 : Fin m → ℝ) 1, -(1:ℝ) ≤ g x ∧ g x ≤ 1/2)
    {z : (Fin m → ℝ) × ℝ} (hz : z ∈ heightCap g) :
    z ∈ plBoundary (m + 1) (heightCap g) ↔
      z ∈ plBoundary (m + 1) (heightBox m (-1) 1) ∨ z.2 = g z.1 := by
  have hd : finrank ℝ ((Fin m → ℝ) × ℝ) = m + 1 := by simp [finrank_prod]
  have hC := heightCap_ball (hg.mono (subset_univ _)) bounds
  have hD := heightBox_ball m (show -(1:ℝ) < 1 by norm_num)
  have hc := hC.isCompactPolyhedron'.isCompact.isClosed
  have hd' := hD.isCompactPolyhedron'.isCompact.isClosed
  rw [plBoundary_eq_frontier_of_finrank hd hC hc, plBoundary_eq_frontier_of_finrank hd hD hd',
    hc.frontier_eq, hd'.frontier_eq]
  simp only [Set.mem_sdiff, hz, hz.1, true_and]
  constructor
  · intro h
    by_contra! h'
    have hlt : g z.1 < z.2 := lt_of_le_of_ne hz.2 (Ne.symm h'.2)
    have hopen : IsOpen {u : (Fin m → ℝ) × ℝ | g u.1 < u.2} :=
      isOpen_lt (continuousOn_univ.1 hg.continuousOn |>.comp continuous_fst) continuous_snd
    exact h (mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem
      (mem_interior_iff_mem_nhds.1 h'.1) (hopen.mem_nhds hlt)) (fun w hw =>
        ⟨hw.1, le_of_lt (show g w.1 < w.2 from hw.2)⟩)))
  · rintro (h | h) hI
    · exact h (interior_mono inter_subset_left hI)
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hI)
      have hbad : (z.1, z.2 - δ / 2) ∈ ball z δ := by
        rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left,
          abs_neg, abs_of_pos (half_pos hδ)]
        exact max_lt (by positivity) (half_lt_self hδ)
      have lower := (hball hbad).2
      change g z.1 ≤ z.2 - δ / 2 at lower
      linarith

/-- If both proper disks lie above the graph, touching it only on the old boundary, the
prescribed disk map is realized by an ambient move supported above that graph. In particular a
previously matched disk lying below the graph is fixed pointwise. -/
theorem exists_move_in_heightCap {m l : ℕ} (hl : 0 < l) (hcod : l + 3 ≤ m + 1)
    (unknot : UnknotBallStmt l) {g : (Fin m → ℝ) → ℝ} (hg : TauCeti.IsPLOn g univ)
    (bounds : ∀ x ∈ closedBall (0 : Fin m → ℝ) 1, -(1:ℝ) ≤ g x ∧ g x ≤ 1/2)
    {X Y : Set ((Fin m → ℝ) × ℝ)}
    (hX : IsProperBallPair (m + 1) l (heightBox m (-1) 1) X)
    (hY : IsProperBallPair (m + 1) l (heightBox m (-1) 1) Y)
    (above : ∀ z ∈ X ∪ Y, g z.1 ≤ z.2 ∧
      (z.2 = g z.1 → z ∈ plBoundary (m + 1) (heightBox m (-1) 1)))
    (f : PLEquiv X Y)
    (fix : ∀ z : X, z.val ∈ plBoundary (m + 1) (heightBox m (-1) 1) → (f.toHomeomorph z).val = z.val) :
    ∃ U : PLEquiv (heightBox m (-1) 1) (heightBox m (-1) 1),
      (∀ z, z.val ∈ plBoundary (m + 1) (heightBox m (-1) 1) ∨ z.val.2 ≤ g z.val.1 →
        U.toHomeomorph z = z) ∧
      ∀ z : X, (U.toHomeomorph ⟨z, hX.1.2.2 z.2⟩).val = (f.toHomeomorph z).val := by
  let B := heightBox m (-1) 1
  let C := heightCap g
  let W := B ∩ {z | z.2 ≤ g z.1}
  have hC : IsPLBallE (m + 1) C := heightCap_ball (hg.mono (subset_univ _)) bounds
  have properCap {S : Set ((Fin m → ℝ) × ℝ)} (hs : S ⊆ X ∪ Y)
      (h : IsProperBallPair (m + 1) l B S) : IsProperBallPair (m + 1) l C S := by
    have subC : S ⊆ C := fun z hz => ⟨h.1.2.2 hz, (above z (hs hz)).1⟩
    refine ⟨⟨hC, h.1.2.1, subC⟩, ?_⟩
    rw [← h.2]
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      exact ⟨hz, ((mem_heightCap_boundary_iff hg bounds (subC hz)).1 hb).elim id
        (above z (hs hz)).2⟩
    · rintro ⟨hz, hb⟩
      exact ⟨hz, (mem_heightCap_boundary_iff hg bounds (subC hz)).2 (Or.inl hb)⟩
  have pairX := properCap subset_union_left hX
  have pairY := properCap subset_union_right hY
  obtain ⟨u, ub, uf⟩ := extendBoundaryAndBall hl (by omega) (unknot _ hcod _ _ _ pairX)
    (unknot _ hcod _ _ _ pairY) (PLEquiv.refl _) f (by
      intro z hz hb
      have hbd := (mem_heightCap_boundary_iff hg bounds (pairX.1.2.2 hz)).1 hb
      exact fix ⟨z, hz⟩ (hbd.elim id (above z (Or.inl hz)).2))
  have hW : IsCompactPolyhedron W := by
    let gap := fun z : (Fin m → ℝ) × ℝ => z.2 + -g z.1
    have hfst := isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).toContinuousAffineMap B
    have hsnd := isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).toContinuousAffineMap B
    have hp : TauCeti.IsPLOn gap B := isPLOn_add hsnd (isPLOn_neg (hg.comp hfst (fun _ _ => mem_univ _)))
    have eq : W = B ∩ gap ⁻¹' Icc (-3) 0 := by
      ext z
      constructor
      · rintro ⟨hz, hb⟩
        have h₀ := (bounds _ hz.1).2
        have h₁ : -(1:ℝ) ≤ z.2 := hz.2.1
        change z.2 ≤ g z.1 at hb
        exact ⟨hz, show -3 ≤ z.2 + -g z.1 by linarith, show z.2 + -g z.1 ≤ 0 by linarith⟩
      · rintro ⟨hz, _, hb⟩
        change z.2 + -g z.1 ≤ 0 at hb
        exact ⟨hz, show z.2 ≤ g z.1 by linarith⟩
    rw [eq]
    exact hX.1.1.isCompactPolyhedron'.inter_preimage hp (UKCollar.isCompactPolyhedron_Icc _ _)
  have cover : C ∪ W = B := by
    ext z
    exact ⟨fun h => h.elim And.left And.left, fun hz =>
      (le_total (g z.1) z.2).elim (fun h => Or.inl ⟨hz, h⟩) (fun h => Or.inr ⟨hz, h⟩)⟩
  have meet (z) (hc : z ∈ C) (hw : z ∈ W) : (u.toHomeomorph ⟨z, hc⟩).val = z :=
    ub _ ((mem_heightCap_boundary_iff hg bounds hc).2 (Or.inr (le_antisymm hw.2 hc.2)))
  obtain ⟨w, wC, wW⟩ := PLEquiv.exists_union hC.isCompactPolyhedron' hW u (PLEquiv.refl W)
    meet (fun z hz => ⟨z, hz.1, hz.2, (meet z hz.1 hz.2).symm⟩)
  refine ⟨w.cast cover cover, fun z hz => Subtype.ext ?_, fun z => ?_⟩
  · rcases hz with hb | hw
    · rcases cover.ge z.2 with hc | hw
      · have hcb := (mem_heightCap_boundary_iff hg bounds hc).2 (Or.inl hb)
        rw [PLEquiv.cast_apply, wC _ hc, ub _ hcb]
        rfl
      · rw [PLEquiv.cast_apply, wW _ hw]
        rfl
    · rw [PLEquiv.cast_apply, wW _ (show z.val ∈ W from ⟨z.2, hw⟩)]
      rfl
  · rw [PLEquiv.cast_apply, wC _ (pairX.1.2.2 z.2), uf _ z.2]

/-- A disk move supported off a horizontal flat. If both disks have nonzero horizontal normal
projection everywhere, compactness gives a cap that contains both and misses the flat at
height zero. -/
theorem exists_move_away_from_flat {m c l : ℕ} (hl : 0 < l) (hcod : l + 3 ≤ m + 1)
    (unknot : UnknotBallStmt l) (π : (Fin m → ℝ) →L[ℝ] (Fin c → ℝ))
    {X Y : Set ((Fin m → ℝ) × ℝ)}
    (hX : IsProperBallPair (m + 1) l (heightBox m (-1) 1) X)
    (hY : IsProperBallPair (m + 1) l (heightBox m (-1) 1) Y)
    (avoid : ∀ z ∈ X ∪ Y, π z.1 ≠ 0) (f : PLEquiv X Y)
    (fix : ∀ z : X, z.val ∈ plBoundary (m + 1) (heightBox m (-1) 1) → (f.toHomeomorph z).val = z.val) :
    ∃ U : PLEquiv (heightBox m (-1) 1) (heightBox m (-1) 1),
      (∀ z, z.val ∈ plBoundary (m + 1) (heightBox m (-1) 1) ∨ (π z.val.1 = 0 ∧ z.val.2 = 0) →
        U.toHomeomorph z = z) ∧
      ∀ z : X, (U.toHomeomorph ⟨z, hX.1.2.2 z.2⟩).val = (f.toHomeomorph z).val := by
  let ρ := fun x => l1Norm (π x)
  let R := (fun z : (Fin m → ℝ) × ℝ => ρ z.1) '' (X ∪ Y)
  have compact : IsCompact R := (hX.1.2.1.isCompactPolyhedron'.isCompact.union
    hY.1.2.1.isCompactPolyhedron'.isCompact).image ((continuous_l1Norm.comp π.continuous).comp continuous_fst)
  have h0 : 0 ∉ R := by
    rintro ⟨z, hz, he⟩
    exact avoid z hz (l1Norm_eq_zero_iff.mp he)
  obtain ⟨δ, hδ, gap⟩ := Metric.mem_nhds_iff.1 (compact.isClosed.isOpen_compl.mem_nhds h0)
  have hδ' : ∀ z ∈ X ∪ Y, δ ≤ ρ z.1 := by
    intro z hz
    apply le_of_not_gt
    intro h
    have hn := l1Norm_nonneg (π z.1)
    have hv : ρ z.1 ∈ ball 0 δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hn]
      exact h
    exact gap hv ⟨z, hz, rfl⟩
  let g (x : Fin m → ℝ) := max (-1) (1/2 + -(2 / δ) * ρ x)
  have hg : TauCeti.IsPLOn g univ := isPLOn_max (UKCollar.isPLOn_const' _ _)
    (isPLOn_add (UKCollar.isPLOn_const' _ _) (isPLOn_const_mul ((isPLOn_l1Norm univ).comp
      (isPLOn_continuousAffineMap π.toContinuousAffineMap _) (fun _ _ => mem_univ _)) _))
  have bounds (x : Fin m → ℝ) (_ : x ∈ closedBall 0 1) : -(1:ℝ) ≤ g x ∧ g x ≤ 1/2 := by
    have hn := l1Norm_nonneg (π x)
    have hcoef : 0 ≤ 2 / δ := by positivity
    exact ⟨le_max_left _ _, max_le (by norm_num) (by dsimp [ρ]; nlinarith [mul_nonneg hcoef hn])⟩
  have lower (z) (hz : z ∈ X ∪ Y) : g z.1 = -1 := by
    refine max_eq_left ?_
    have t := mul_le_mul_of_nonneg_left (hδ' z hz) (show 0 ≤ 2 / δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at t
    linarith
  obtain ⟨U, hu, hf⟩ := exists_move_in_heightCap hl hcod unknot hg bounds hX hY (by
    intro z hz
    have hB : z ∈ heightBox m (-1) 1 := hz.elim (fun h => hX.1.2.2 h) (fun h => hY.1.2.2 h)
    rw [lower z hz]
    refine ⟨hB.2.1, fun hfloor => ?_⟩
    rw [plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) hX.1.1
      hX.1.1.isCompactPolyhedron'.isCompact.isClosed, hX.1.1.isCompactPolyhedron'.isCompact.isClosed.frontier_eq]
    refine ⟨hB, fun hI => ?_⟩
    rw [heightBox, interior_prod_eq, interior_Icc] at hI
    exact (ne_of_lt hI.2.1) hfloor.symm) f fix
  refine ⟨U, fun z hz => hu z (hz.imp_right fun h => ?_), hf⟩
  rcases h with ⟨hπ, ht⟩
  norm_num [g, ρ, ht, hπ, l1Norm_zero]

end TopComb.MW.LML
