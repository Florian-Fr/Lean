module

public import TopComb.LowerEnvelopes.DiagramFaceCounts

/-!
# The vertices of the projected envelope on the walls

Consider the projection of the lower envelope of a family of polygons in space. This file
bounds the number of its vertices on the walls, that is, on the lines through the sides of the
projected polygons, and finally the number of all vertices, edges and polygons.

The diagram on both sides of a wall and on the wall itself is compared at two points of the wall
before and after a given point `x` in which no other wall crosses. If it is the same at both points,
then it is constant in the direction of the wall close to `x`. Otherwise the set of the lowest
polygons changes close to `x` on the wall or on one of the two parallels at a small distance, and
the number of these changes is bounded by the complexity of the lower envelope of segments.

## Main definitions

* `TopComb.LowerEnvelopes.PolygonFamily.boundaryVertices`: the vertices that lie on a wall.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.ncard_boundaryVertices_le`: for `m` polygons with `e` sides
  there are at most `m e (m e + 9 σ(m))` vertices on the walls.
* `TopComb.LowerEnvelopes.PolygonFamily.ncard_faces_le`: the number of all vertices, edges and
  polygons is at most eight times the number of the germs at the inner vertices plus
  `m e (7 m e + 39 σ(m) + 3)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Filter Topology

namespace TopComb.LowerEnvelopes.PolygonFamily

variable {ι κ : Type*} {F : PolygonFamily ι κ} {S : Finset ι} {x y q v w : ℝ × ℝ}

/-- **The boundary vertices**: the vertices of the projection of the lower envelope that lie on a
wall. -/
def boundaryVertices (F : PolygonFamily ι κ) (S : Finset ι) : Set (ℝ × ℝ) :=
  {x | x ∈ PlanarDiagram.vertices (F.lowest S) ∧ ∃ i ∈ S, ∃ e, F.wall i e x = 0}

/-- Every vertex is an inner vertex or a boundary vertex. -/
theorem vertices_eq [Finite κ] :
    PlanarDiagram.vertices (F.lowest S) = F.innerVertices S ∪ F.boundaryVertices S := by
  ext x
  by_cases hx : ∃ i ∈ S, ∃ e, F.wall i e x = 0
  · refine ⟨fun h => Or.inr ⟨h, hx⟩, fun h => h.elim (fun h => ?_) fun h => h.1⟩
    obtain ⟨i, hi, e, h0⟩ := hx
    exact absurd h0 (h.1 i hi e)
  · have hx' : F.OffWalls S x := fun i hi e h => hx ⟨i, hi, e, h⟩
    rw [mem_vertices_iff hx']
    exact ⟨fun h => Or.inl ⟨hx', h⟩, fun h => h.elim (fun h => h.2) fun h => absurd h.2 hx⟩

/-! ### The diagram close to a point of a wall -/

private theorem wall_line (i : ι) (e : κ) (c s t : ℝ) (h : (F.wall i e).linear w = 0) :
    F.wall i e (q + c • v + s • w) = F.wall i e (q + t • w) + c * (F.wall i e).linear v := by
  simp only [F.wall_add, map_smul, h, smul_eq_mul, mul_zero, add_zero]

/-- Close to a point of the line `{q + t w}` in which no wall crosses the line, the signs of the
walls depend only on the side of the line. -/
private theorem exists_box [Finite κ] {t : ℝ} (ht : t ∉ F.wallCrossings S q w) :
    ∃ η > 0, ∀ c s s' : ℝ, |c| < η → |s - t| < η → |s' - t| < η → ∀ i ∈ S, ∀ e,
      SignType.sign (F.wall i e (q + c • v + s • w)) =
        SignType.sign (F.wall i e (q + c • v + s' • w)) := by
  have h1 : ∀ᶠ r : ℝ × ℝ in 𝓝 (0, t), ∀ i ∈ S, ∀ e, F.wall i e (q + t • w) ≠ 0 →
      SignType.sign (F.wall i e (q + r.1 • v + r.2 • w)) =
        SignType.sign (F.wall i e (q + t • w)) := by
    refine (Filter.eventually_all_finset S).2 fun i _ => eventually_all.2 fun e => ?_
    by_cases h : F.wall i e (q + t • w) = 0
    · exact Eventually.of_forall fun r h' => absurd h h'
    · have h2 : Continuous fun r : ℝ × ℝ => q + r.1 • v + r.2 • w := by fun_prop
      have h3 := ((F.continuous_wall i e).comp h2).tendsto (0, t)
      simp only [Function.comp_apply, zero_smul, add_zero] at h3
      rcases lt_or_gt_of_ne h with h4 | h4
      · exact (h3.eventually (gt_mem_nhds h4)).mono fun r hr _ => by
          rw [sign_neg h4]
          exact sign_neg hr
      · exact (h3.eventually (lt_mem_nhds h4)).mono fun r hr _ => by
          rw [sign_pos h4]
          exact sign_pos hr
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨η, hη, fun c s s' hc hs hs' i hi e => ?_⟩
  have h3 : ∀ s : ℝ, |s - t| < η → dist (c, s) (0, t) < η := fun s hs => by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨hc, hs⟩
  by_cases h : F.wall i e (q + t • w) = 0
  · have h4 : (F.wall i e).linear w = 0 := by
      by_contra h4
      exact ht ⟨i, hi, e, h4, h⟩
    rw [wall_line i e c s t h4, wall_line i e c s' t h4]
  · rw [h2 (h3 s hs) i hi e h, h2 (h3 s' hs') i hi e h]

/-- Coordinates close to a point of a line. -/
private theorem eventually_coordinates {φ : ℝ × ℝ →ᵃ[ℝ] ℝ} (hw : w ≠ 0)
    (hφ : ∀ c t : ℝ, φ (q + c • v + t • w) = c)
    (hline : ∀ y, ∃ t : ℝ, y = q + φ y • v + t • w) {t t₁ t₂ η : ℝ} (hη : 0 < η) (h₁ : t₁ < t)
    (h₂ : t < t₂) : ∀ᶠ y in 𝓝 (q + t • w), ∃ c s : ℝ, y = q + c • v + s • w ∧ |c| < η ∧
      t₁ < s ∧ s < t₂ := by
  have h0 : φ (q + t • w) = 0 := by simpa using hφ 0 t
  have hc : Continuous φ := φ.continuous_of_finiteDimensional
  have h1 : ∀ᶠ y in 𝓝 (q + t • w), |φ y| < η := by
    refine (hc.abs.tendsto _).eventually (gt_mem_nhds ?_)
    rwa [h0, abs_zero]
  have h2 : ∀ᶠ y in 𝓝 (q + t • w), ‖y - (q + t • w)‖ + |φ y| * ‖v‖ <
      min (t - t₁) (t₂ - t) * ‖w‖ := by
    have h3 : Continuous fun y => ‖y - (q + t • w)‖ + |φ y| * ‖v‖ := by fun_prop
    refine (h3.tendsto _).eventually (gt_mem_nhds ?_)
    rw [sub_self, norm_zero, h0, abs_zero, zero_mul, add_zero]
    exact mul_pos (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)) (norm_pos_iff.2 hw)
  filter_upwards [h1, h2] with y hy hy'
  obtain ⟨s, hs⟩ := hline y
  have h3 : (s - t) • w = (y - (q + t • w)) - φ y • v := by
    nth_rewrite 1 [hs]
    rw [sub_smul]
    abel
  have h4 : |s - t| * ‖w‖ < min (t - t₁) (t₂ - t) * ‖w‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, h3]
    refine (norm_sub_le _ _).trans_lt ?_
    rwa [norm_smul, Real.norm_eq_abs]
  have h5 := abs_lt.1 (lt_of_mul_lt_mul_right h4 (norm_nonneg w))
  have h6 := min_le_left (t - t₁) (t₂ - t)
  have h7 := min_le_right (t - t₁) (t₂ - t)
  exact ⟨φ y, s, hs, hy, by linarith [h5.1], by linarith [h5.2]⟩

/-- If the lowest polygons on both sides of a wall and on the wall are the same at two points close
to `t`, one before and one after `t`, then the diagram is constant in the direction of the wall. -/
private theorem exists_constantAlong [Finite κ] {φ : ℝ × ℝ →ᵃ[ℝ] ℝ} (hw : w ≠ 0)
    (hφ : ∀ c t : ℝ, φ (q + c • v + t • w) = c)
    (hline : ∀ y, ∃ t : ℝ, y = q + φ y • v + t • w) {t : ℝ}
    (ht : t ∉ F.wallCrossings S q w) : ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lowest S (q + ε • v + (t - r) • w) =
        F.lowest S (q + ε • v + (t + r) • w)) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lowest S (q + (-ε) • v + (t - r) • w) =
        F.lowest S (q + (-ε) • v + (t + r) • w)) →
      F.lowest S (q + (t - r) • w) = F.lowest S (q + (t + r) • w) →
        PlanarDiagram.ConstantAlong (F.lowest S) (q + t • w) w := by
  obtain ⟨δ, hδ, hbox⟩ := exists_box (v := v) ht
  refine ⟨δ, hδ, fun r hr hrδ h1 h2 h3 => ?_⟩
  obtain ⟨η₁, hη₁, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
  obtain ⟨η₂, hη₂, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
  set η := min δ (min η₁ η₂) with hη
  have hη0 : 0 < η := lt_min hδ (lt_min hη₁ hη₂)
  have hr1 : |t - r - t| < δ := by
    rw [show t - r - t = -r by ring, abs_neg, abs_of_pos hr]
    exact hrδ
  have hr2 : |t + r - t| < δ := by
    rw [show t + r - t = r by ring, abs_of_pos hr]
    exact hrδ
  have h4 : ∀ c : ℝ, |c| < η → F.lowest S (q + c • v + (t - r) • w) =
      F.lowest S (q + c • v + (t + r) • w) := by
    intro c hc
    have hc1 := hc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hc2 := hc.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rcases lt_trichotomy c 0 with h | rfl | h
    · have h5 := h2 (y := -c) (by rwa [Real.dist_eq, sub_zero, abs_neg]) (neg_pos.2 h)
      rwa [neg_neg] at h5
    · simpa using h3
    · exact h1 (by rwa [Real.dist_eq, sub_zero]) h
  -- the diagram is constant on the segments between the two points
  have h5 : ∀ c s : ℝ, |c| < η → t - r < s → s < t + r →
      F.lowest S (q + c • v + s • w) = F.lowest S (q + c • v + (t + r) • w) := by
    intro c s hc hs hs'
    have h6 : F.SameCell S (q + c • v + (t + r) • w) (q + c • v + (t - r) • w) :=
      ⟨fun i hi e => hbox c _ _ (hc.trans_le (min_le_left _ _)) hr1 hr2 i hi e, h4 c hc⟩
    have h7 := (sameCell_add_smul h6.mem_cellClosure (s := (s - (t - r)) / (2 * r))
      (div_pos (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))).2
    rw [← h7]
    congr 1
    rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, add_assoc _ ((t - r) • w), ← add_smul]
    congr 2
    field_simp
    ring
  refine ⟨_, eventually_coordinates hw hφ hline hη0 (sub_lt_self t hr) (lt_add_of_pos_right t hr),
    ?_⟩
  rintro y ⟨c, s, rfl, hc, hs, hs'⟩ a ⟨c', s', h6, hc', hs1, hs1'⟩
  have h7 : c' = c := by
    rw [← hφ c' s', ← h6, add_assoc, ← add_smul, hφ]
  rw [h6, h7, h5 c s hc hs hs', h5 c s' hc hs1 hs1']

/-- On a ray the set of the lowest polygons is constant close to the starting point. -/
private theorem exists_eventually_lowest_eq (z : ℝ × ℝ) (hv : v ≠ 0) :
    ∃ P, ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lowest S (z + ε • v) = P := by
  have hfin := (F.planeSection S z v).finite_changes
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b ∈ (F.planeSection S z v).changes, 0 < b → ε < b := by
    refine (eventually_all_finite hfin).2 fun b _ => ?_
    by_cases hb : 0 < b
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hb)] with ε hε _ using hε
    · exact Eventually.of_forall fun ε h => absurd h hb
  obtain ⟨ε₀, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨F.lowest S (z + ε₀ • v), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h3)] with ε hε hε'
  refine lowest_eq_of_planeSection hv (PlanarDiagram.eq_of_forall_eventually_eq (le_of_lt hε')
    fun u hu => ?_)
  by_contra h4
  exact (h2 u h4 (lt_of_lt_of_le hε hu.1)).not_ge hu.2

/-- For points with disjoint neighbourhoods on a line, the lowest polygons differ at the ends of at
most `3 σ(m)` of the neighbourhoods. -/
private theorem card_filter_ne_le (q : ℝ × ℝ) (hw : w ≠ 0) (X : Finset ℝ) {r : ℝ} (hr : 0 < r)
    (hX : ∀ t ∈ X, ∀ t' ∈ X, t ≠ t' → 2 * r < |t - t'|)
    [DecidablePred fun t : ℝ => F.lowest S (q + (t - r) • w) ≠ F.lowest S (q + (t + r) • w)] :
    (X.filter fun t => F.lowest S (q + (t - r) • w) ≠ F.lowest S (q + (t + r) • w)).card ≤
      3 * maxSegmentPieces S.card := by
  have h1 : ∀ t ∈ X.filter fun t =>
      F.lowest S (q + (t - r) • w) ≠ F.lowest S (q + (t + r) • w),
      ∃ u ∈ (F.planeSection S q w).changes, |u - t| ≤ r := by
    intro t ht
    by_contra h
    simp only [not_exists, not_and, not_le] at h
    refine (Finset.mem_filter.1 ht).2 (lowest_eq_of_planeSection hw
      (PlanarDiagram.eq_of_forall_eventually_eq (by linarith) fun u hu => ?_))
    by_contra h2
    refine (h u h2).not_ge (abs_le.2 ⟨?_, ?_⟩)
    · linarith [hu.1]
    · linarith [hu.2]
  choose! u hu hu' using h1
  have h2 := (F.planeSection S q w).ncard_changes_le
  rw [Fintype.card_coe] at h2
  refine le_trans ?_ h2
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn u (fun t ht => hu t ht) (fun t ht t' ht' h => ?_)
    (SegmentFamily.finite_changes _)
  by_contra hne
  have h3 := hX t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1 hne
  have h4 := hu' t ht
  have h5 := hu' t' ht'
  rw [← h] at h5
  have h6 := abs_sub_le t (u t) t'
  rw [abs_sub_comm t (u t)] at h6
  linarith

/-- The points of the line `{q + t w}` in which a wall crosses or the diagram is not constant in the
direction of the line. -/
def lineBreaks (F : PolygonFamily ι κ) (S : Finset ι) (q w : ℝ × ℝ) : Set ℝ :=
  F.wallCrossings S q w ∪ {t | ¬ PlanarDiagram.ConstantAlong (F.lowest S) (q + t • w) w}

/-- **The breaks on a wall**: for `m` polygons with `e` sides there are at most `m e + 9 σ(m)`
points of a wall in which another wall crosses or the diagram is not constant along the wall. -/
theorem lineBreaks_bound [Fintype κ] {φ : ℝ × ℝ →ᵃ[ℝ] ℝ} (hw : w ≠ 0)
    (hφ : ∀ c t : ℝ, φ (q + c • v + t • w) = c)
    (hline : ∀ y, ∃ t : ℝ, y = q + φ y • v + t • w) :
    (F.lineBreaks S q w).Finite ∧ (F.lineBreaks S q w).ncard ≤
      S.card * Fintype.card κ + 9 * maxSegmentPieces S.card := by
  classical
  have hv : v ≠ 0 := by
    rintro rfl
    have h1 := hφ 1 0
    have h2 := hφ 0 0
    simp only [smul_zero] at h1 h2
    exact one_ne_zero (h1.symm.trans h2)
  obtain ⟨hC, hC'⟩ := F.wallCrossings_bound (S := S) q w
  set N : Set ℝ := {t | ¬ PlanarDiagram.ConstantAlong (F.lowest S) (q + t • w) w} \
    F.wallCrossings S q w with hN
  -- finite sets of breaks
  have key : ∀ X : Finset ℝ, (X : Set ℝ) ⊆ N → X.card ≤ 9 * maxSegmentPieces S.card := by
    intro X hX
    have h1 : ∀ t ∈ X, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ¬ ((∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lowest S (q + ε • v + (t - r) • w) =
          F.lowest S (q + ε • v + (t + r) • w)) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lowest S (q + (-ε) • v + (t - r) • w) =
          F.lowest S (q + (-ε) • v + (t + r) • w)) ∧
        F.lowest S (q + (t - r) • w) = F.lowest S (q + (t + r) • w)) := by
      intro t ht
      obtain ⟨δ, hδ, h⟩ := exists_constantAlong hw hφ hline (hX ht).2
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hr' h'
      exact (hX ht).1 (h r hr hr' h'.1 h'.2.1 h'.2.2)
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ X, ∀ t' ∈ X, t ≠ t' → 2 * r < |t - t'| := by
      refine (Filter.eventually_all_finset X).2 fun t _ =>
        (Filter.eventually_all_finset X).2 fun t' _ => ?_
      by_cases h : t = t'
      · exact Eventually.of_forall fun r h' => absurd h h'
      · have h3 : 0 < |t - t'| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 h))
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h3)] with r hr _
        replace hr : r < |t - t'| / 2 := hr
        linarith
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := ((((Filter.eventually_all_finset X).2 h1).and h2).and
      self_mem_nhdsWithin).exists
    replace hr : 0 < r := hr
    -- the comparison on a parallel does not depend on its small distance
    have h3 : ∀ d : ℝ × ℝ, d ≠ 0 → ∀ t : ℝ,
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lowest S (q + ε • d + (t - r) • w) =
          F.lowest S (q + ε • d + (t + r) • w)) ∨
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lowest S (q + ε • d + (t - r) • w) ≠
          F.lowest S (q + ε • d + (t + r) • w) := by
      intro d hd t
      obtain ⟨P, hP⟩ := F.exists_eventually_lowest_eq (S := S) (q + (t - r) • w) hd
      obtain ⟨Q, hQ⟩ := F.exists_eventually_lowest_eq (S := S) (q + (t + r) • w) hd
      by_cases hPQ : P = Q
      · refine Or.inl ((hP.and hQ).mono fun ε h => ?_)
        rw [add_right_comm, h.1, add_right_comm, h.2, hPQ]
      · refine Or.inr ((hP.and hQ).mono fun ε h => ?_)
        rwa [add_right_comm, h.1, add_right_comm, h.2]
    have h4 : ∀ t ∈ X, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        F.lowest S (q + ε • v + (t - r) • w) ≠ F.lowest S (q + ε • v + (t + r) • w) ∨
        F.lowest S (q + (-ε) • v + (t - r) • w) ≠ F.lowest S (q + (-ε) • v + (t + r) • w) ∨
        F.lowest S (q + (t - r) • w) ≠ F.lowest S (q + (t + r) • w) := by
      intro t ht
      rcases h3 v hv t with h5 | h5
      · rcases h3 (-v) (neg_ne_zero.2 hv) t with h6 | h6
        · simp only [smul_neg, ← neg_smul] at h6
          exact Eventually.of_forall fun ε => Or.inr (Or.inr fun h7 => h1 t ht ⟨h5, h6, h7⟩)
        · simp only [smul_neg, ← neg_smul] at h6
          exact h6.mono fun ε h => Or.inr (Or.inl h)
      · exact h5.mono fun ε h => Or.inl h
    obtain ⟨ε, hε⟩ := ((Filter.eventually_all_finset X).2 h4).exists
    have h5 := card_filter_ne_le (F := F) (S := S) (q + ε • v) hw X hr h2
    have h6 := card_filter_ne_le (F := F) (S := S) (q + (-ε) • v) hw X hr h2
    have h7 := card_filter_ne_le (F := F) (S := S) q hw X hr h2
    have h8 : X ⊆ (X.filter fun t => F.lowest S (q + ε • v + (t - r) • w) ≠
        F.lowest S (q + ε • v + (t + r) • w)) ∪
        ((X.filter fun t => F.lowest S (q + (-ε) • v + (t - r) • w) ≠
          F.lowest S (q + (-ε) • v + (t + r) • w)) ∪
        X.filter fun t => F.lowest S (q + (t - r) • w) ≠ F.lowest S (q + (t + r) • w)) := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_filter, ht, true_and]
      exact hε t ht
    have h9 := (Finset.card_le_card h8).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  have hNfin : N.Finite := by
    by_contra h
    obtain ⟨X, hX, hX'⟩ := Set.Infinite.exists_subset_card_eq h
      (9 * maxSegmentPieces S.card + 1)
    have := key X hX
    omega
  have hNc : N.ncard ≤ 9 * maxSegmentPieces S.card := by
    rw [Set.ncard_eq_toFinset_card _ hNfin]
    exact key _ (by simp)
  have h1 : F.lineBreaks S q w = F.wallCrossings S q w ∪ N := by
    rw [hN, Set.union_sdiff_self]
    rfl
  rw [h1]
  exact ⟨hC.union hNfin, (Set.ncard_union_le _ _).trans (add_le_add hC' hNc)⟩

/-! ### Boundary vertices -/

private theorem wall_family [Fintype κ] (F : PolygonFamily ι κ) (S : Finset ι) (i : ι) (e : κ) :
    ∃ q w : ℝ × ℝ, w ≠ 0 ∧ (F.wall i e).linear w = 0 ∧
      (∀ y, F.wall i e y = 0 → ∃ t : ℝ, y = q + t • w) ∧
      (F.lineBreaks S q w).Finite ∧ (F.lineBreaks S q w).ncard ≤
        S.card * Fintype.card κ + 9 * maxSegmentPieces S.card := by
  obtain ⟨q, v, w, hw, h0, hφ, hline⟩ := exists_line_coordinates (F.linear_wall_ne_zero i e)
  refine ⟨q, w, hw, h0, fun y hy => ?_, lineBreaks_bound hw hφ hline⟩
  obtain ⟨t, ht⟩ := hline y
  exact ⟨t, by rw [ht, hy, zero_smul, add_zero]⟩

/-- **The boundary vertices**: for `m` polygons with `e` sides at most `m e (m e + 9 σ(m))` vertices
of the projection of the lower envelope lie on the walls. -/
theorem ncard_boundaryVertices_le [Fintype κ] : (F.boundaryVertices S).Finite ∧
    (F.boundaryVertices S).ncard ≤ S.card * Fintype.card κ *
      (S.card * Fintype.card κ + 9 * maxSegmentPieces S.card) := by
  classical
  choose q w hw _ hline hfin hcard using F.wall_family S
  set A := (S ×ˢ (Finset.univ : Finset κ)).biUnion fun c =>
    (hfin c.1 c.2).toFinset.image fun t => q c.1 c.2 + t • w c.1 c.2 with hA
  have h1 : F.boundaryVertices S ⊆ A := by
    rintro x ⟨hx, i, hi, e, h0⟩
    obtain ⟨t, rfl⟩ := hline i e x h0
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(i, e), by simpa using hi,
      Finset.mem_image.2 ⟨t, (Set.Finite.mem_toFinset _).2 (Or.inr (hx _ (hw i e))), rfl⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset h1, ?_⟩
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  refine h2.trans ((Finset.card_biUnion_le_card_mul _ _
    (S.card * Fintype.card κ + 9 * maxSegmentPieces S.card) fun c _ => ?_).trans (le_of_eq ?_))
  · refine Finset.card_image_le.trans ?_
    rw [← Set.ncard_eq_toFinset_card _ (hfin _ _)]
    exact hcard _ _
  · rw [Finset.card_product, Finset.card_univ]

/-! ### All faces -/

/-- Every face of the diagram that is not a vertex contains a point on no wall, or a point of a wall
that is not a break. -/
private theorem exists_mem_face [Finite κ] (hx : x ∉ PlanarDiagram.vertices (F.lowest S)) :
    ∃ y, PlanarDiagram.face (F.lowest S) y = PlanarDiagram.face (F.lowest S) x ∧
      (F.OffWalls S y ∨ ∃ i ∈ S, ∃ e, F.wall i e y = 0 ∧ ∀ q w : ℝ × ℝ, ∀ t : ℝ, w ≠ 0 →
        (F.wall i e).linear w = 0 → y = q + t • w → t ∉ F.lineBreaks S q w) := by
  simp only [PlanarDiagram.vertices, Set.mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨r, hr, h1⟩ := PlanarDiagram.exists_add_smul_mem_face hx
  obtain ⟨U, hU, hUd⟩ := hx
  have hc : Tendsto (fun s : ℝ => x + s • d) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun s : ℝ => x + s • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h2 := h.tendsto 0
    rw [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i ∈ S, ∀ e, F.wall i e (x + s • d) = 0 →
      (F.wall i e).linear d = 0 := by
    refine (Filter.eventually_all_finset S).2 fun i _ => eventually_all.2 fun e => ?_
    by_cases h3 : F.wall i e x = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs h4
      rw [F.wall_add, h3, zero_add, map_smul, smul_eq_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left (ne_of_gt hs)
    · have h4 := (hc.eventually ((F.continuous_wall i e).continuousAt.eventually_ne h3))
      exact h4.mono fun s hs hs' => absurd hs' hs
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < r := nhdsWithin_le_nhds (gt_mem_nhds hr)
  obtain ⟨s, ⟨⟨hs1, hs2⟩, hs4⟩, hs3⟩ := (((h2.and
    (hc.eventually (eventually_mem_nhds_iff.2 hU))).and h3).and self_mem_nhdsWithin).exists
  replace hs3 : 0 < s := hs3
  clear h3
  refine ⟨x + s • d, h1 s (by rwa [abs_of_pos hs3]), ?_⟩
  by_cases h3 : ∃ i ∈ S, ∃ e, F.wall i e (x + s • d) = 0
  swap
  · exact Or.inl fun i hi e h => h3 ⟨i, hi, e, h⟩
  obtain ⟨i, hi, e, h3⟩ := h3
  refine Or.inr ⟨i, hi, e, h3, fun q w t hw hw' hy => ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_of_apply_eq_zero (F.linear_wall_ne_zero i e) hd
    (hs1 i hi e h3) hw'
  rintro (⟨j, hj, e', h4, h5⟩ | h4)
  · rw [← hy] at h5
    rw [ha, map_smul, hs1 j hj e' h5, smul_zero] at h4
    exact h4 rfl
  · refine h4 ?_
    rw [← hy, ha]
    exact PlanarDiagram.ConstantAlong.smul ⟨U, hs2, hUd⟩ a

/-- **The complexity of the projection of the lower envelope**: for `m ≥ 1` polygons with `e` sides
the number of all vertices, edges and polygons is at most eight times the number of the germs at the
inner vertices plus `m e (7 m e + 39 σ(m) + 3)`. -/
theorem ncard_faces_le [Fintype κ] [Nonempty κ] (hS : S.Nonempty) :
    (PlanarDiagram.faces (F.lowest S)).Finite ∧
    (PlanarDiagram.faces (F.lowest S)).ncard ≤ 8 * (F.germs S).ncard +
      S.card * Fintype.card κ *
        (7 * (S.card * Fintype.card κ) + 39 * maxSegmentPieces S.card + 3) := by
  classical
  choose q w hw hw0 hline hfin hcard using F.wall_family S
  obtain ⟨hB, hBc⟩ := ncard_boundaryVertices_le (F := F) (S := S)
  have hI := finite_innerVertices (F := F) (S := S)
  have hIc := ncard_innerVertices_le (F := F) (S := S)
  obtain ⟨hO, hOc⟩ := ncard_offWalls_faces_le (F := F) hS
  -- the faces that contain a point of a wall that is not a break
  let g : ι → κ → ℝ → Option (Set (ℝ × ℝ)) := fun i e t =>
    if t ∈ F.lineBreaks S (q i e) (w i e) then none
    else some (PlanarDiagram.face (F.lowest S) (q i e + t • w i e))
  have hg : ∀ i e, (Set.range (g i e)).Finite ∧ (Set.range (g i e)).ncard ≤
      2 * (S.card * Fintype.card κ + 9 * maxSegmentPieces S.card) + 1 := by
    intro i e
    have h1 := PlanarDiagram.ncard_range_le (g := g i e) (hfin i e) fun t ht => by
      have h2 : PlanarDiagram.ConstantAlong (F.lowest S) (q i e + t • w i e) (w i e) := by
        by_contra h
        exact ht (Or.inr h)
      obtain ⟨r, hr, h3⟩ := PlanarDiagram.exists_add_smul_mem_face h2
      filter_upwards [(hfin i e).isClosed.isOpen_compl.mem_nhds ht,
        Metric.ball_mem_nhds t hr] with s hs hs'
      simp only [g, ite_eq_right ht, ite_eq_right (show s ∉ F.lineBreaks S (q i e) (w i e) from hs)]
      rw [Metric.mem_ball, Real.dist_eq] at hs'
      rw [← h3 (s - t) hs', add_assoc, ← add_smul, add_sub_cancel]
    exact ⟨h1.1, h1.2.trans (by have := hcard i e; omega)⟩
  set W := (S ×ˢ (Finset.univ : Finset κ)).biUnion fun c => (hg c.1 c.2).1.toFinset with hW
  have hWc : W.card ≤ S.card * Fintype.card κ *
      (2 * (S.card * Fintype.card κ + 9 * maxSegmentPieces S.card) + 1) := by
    refine (Finset.card_biUnion_le_card_mul _ _
      (2 * (S.card * Fintype.card κ + 9 * maxSegmentPieces S.card) + 1) fun c _ => ?_).trans
      (le_of_eq ?_)
    · rw [← Set.ncard_eq_toFinset_card _ (hg _ _).1]
      exact (hg _ _).2
    · rw [Finset.card_product, Finset.card_univ]
  set A := PlanarDiagram.face (F.lowest S) '' F.innerVertices S
  set B := PlanarDiagram.face (F.lowest S) '' F.boundaryVertices S
  set O := PlanarDiagram.face (F.lowest S) '' {x | F.OffWalls S x}
  set W' : Set (Set (ℝ × ℝ)) := (fun o : Option (Set (ℝ × ℝ)) => o.getD ∅) '' (W : Set _)
  have h1 : PlanarDiagram.faces (F.lowest S) ⊆ (A ∪ B) ∪ (O ∪ W') := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ PlanarDiagram.vertices (F.lowest S)
    · rw [vertices_eq] at hx
      exact Or.inl (hx.imp (fun h => ⟨x, h, rfl⟩) fun h => ⟨x, h, rfl⟩)
    · obtain ⟨y, hy, h | ⟨i, hi, e, h0, h⟩⟩ := exists_mem_face hx
      · exact Or.inr (Or.inl ⟨y, h, hy⟩)
      · obtain ⟨t, rfl⟩ := hline i e y h0
        have ht := h (q i e) (w i e) t (hw i e) (hw0 i e) rfl
        refine Or.inr (Or.inr ⟨g i e t, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(i, e),
          by simpa using hi, (Set.Finite.mem_toFinset _).2 ⟨t, rfl⟩⟩), ?_⟩)
        simp only [g, ite_eq_right ht, Option.getD_some]
        exact hy
  have hW' : W'.Finite := (Finset.finite_toSet W).image _
  have hall : ((A ∪ B) ∪ (O ∪ W')).Finite :=
    ((hI.image _).union (hB.image _)).union (hO.union hW')
  refine ⟨hall.subset h1, (Set.ncard_le_ncard h1 hall).trans ?_⟩
  have h2 : A.ncard ≤ _ := Set.ncard_image_le hI
  have h3 : B.ncard ≤ _ := Set.ncard_image_le hB
  have h4 : W'.ncard ≤ W.card := by
    refine (Set.ncard_image_le (Finset.finite_toSet W)).trans (le_of_eq ?_)
    exact Set.ncard_coe_finset W
  have h5 := Set.ncard_union_le (A ∪ B) (O ∪ W')
  have h6 := Set.ncard_union_le A B
  have h7 := Set.ncard_union_le O W'
  calc ((A ∪ B) ∪ (O ∪ W')).ncard ≤ (A.ncard + B.ncard) + (O.ncard + W'.ncard) := by omega
    _ ≤ ((F.germs S).ncard + S.card * Fintype.card κ *
          (S.card * Fintype.card κ + 9 * maxSegmentPieces S.card)) +
        ((7 * (F.germs S).ncard + S.card * Fintype.card κ *
          (4 * (S.card * Fintype.card κ + 3 * maxSegmentPieces S.card) + 2)) +
        S.card * Fintype.card κ *
          (2 * (S.card * Fintype.card κ + 9 * maxSegmentPieces S.card) + 1)) :=
        add_le_add (add_le_add (h2.trans hIc) (h3.trans hBc))
          (add_le_add hOc (h4.trans hWc))
    _ = _ := by ring

end TopComb.LowerEnvelopes.PolygonFamily
