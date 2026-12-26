module

public import TopComb.SphereGraphs.VertexCorners
public import TopComb.Planar.FiveColorPlane

/-!
# Two-coloured edges of a planar graph

Let a finite simple graph with at least one vertex be drawn in the plane, and let its edges have two
colours. Then there is a vertex around which the edges of each colour are consecutive in the cyclic
order induced by the drawing: `TopComb.GraphDrawing.exists_consecutive`.

The edges are arbitrary continuous arcs, so an edge can meet a small circle about its end many
times. The cyclic order at a vertex `v` is that of the points at which the edges leave the disc of
radius `r` about `v` for the last time, `TopComb.GraphDrawing.IsExitPoint`; for a straight edge
this is the only point on the circle (`TopComb.GraphDrawing.isExitPoint_iff_of_straight`). The edges
of one colour are consecutive if a connected subset of the circle contains the exit points of these
edges and no exit point of the other edges. This holds for all sufficiently small `r > 0`.

**Proof.** If the statement fails at every vertex, then there are arbitrarily small discs around the
vertices in which it fails. The drawing is changed to a drawing with radii in these discs, with the
same exit points. Then every vertex has at least four corners between edges of different colours.
A region with `k` corners has `k ≥ 3`, since the graph is simple, and at most `2 k - 4` two-coloured
corners. Since the numbers `k` add up to `2 e`, this gives `v + f ≤ e`, contrary to Euler's formula.

A graph with two vertices and four edges between them, with alternating colours, shows that the
graph must be simple.
-/

@[expose] public section

open Set Topology unitInterval TopComb.SphereGraphs

namespace TopComb

universe u v

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

namespace GraphDrawing

/-- The point `y` is **the exit point** of the edge `e` from the disc of radius `r` about its end
`v`: the last point of the edge, seen from `v`, that is on the circle of radius `r`; the rest of the
edge is outside the disc. -/
def IsExitPoint (D : GraphDrawing ends ℂ) (e : E) (v : V) (r : ℝ) (y : ℂ) : Prop :=
  ∃ t, D.arc e t = y ∧ dist y (D.point v) = r ∧
    ((D.arc e 0 = D.point v ∧ ∀ s, t < s → r < dist (D.arc e s) (D.point v)) ∨
      (D.arc e 1 = D.point v ∧ ∀ s, s < t → r < dist (D.arc e s) (D.point v)))

/-- **The exit point of a straight edge** from `v` to `w` is the point of the segment at the
distance `r` from `v`. So for a drawing with straight edges the cyclic order of the exit points is
that of the directions of the edges. -/
theorem isExitPoint_iff_of_straight {D : GraphDrawing ends ℂ} {e : E} {v w : V} (hvw : v ≠ w)
    (he : ∀ t : I, D.arc e t = AffineMap.lineMap (D.point v) (D.point w) (t : ℝ)) {r : ℝ}
    (hr : 0 < r) (hr' : r < dist (D.point v) (D.point w)) {y : ℂ} :
    D.IsExitPoint e v r y ↔
      y = AffineMap.lineMap (D.point v) (D.point w) (r / dist (D.point v) (D.point w)) := by
  have hL : 0 < dist (D.point v) (D.point w) := dist_pos.2 (D.point_injective.ne hvw)
  have hd : ∀ t : I, dist (D.arc e t) (D.point v) = t * dist (D.point v) (D.point w) := fun t => by
    rw [he, dist_lineMap_left, Real.norm_of_nonneg t.2.1]
  constructor
  · rintro ⟨t, rfl, ht, -⟩
    rw [he, ← ht, hd, mul_div_cancel_right₀ _ hL.ne']
  · rintro rfl
    let t : I := ⟨r / dist (D.point v) (D.point w), (div_pos hr hL).le, ((div_lt_one hL).2 hr').le⟩
    have ht : dist (D.arc e t) (D.point v) = r := (hd t).trans (div_mul_cancel₀ _ hL.ne')
    refine ⟨t, he t, (he t) ▸ ht, Or.inl ⟨by simp [he], fun s hs => ?_⟩⟩
    rw [← ht, hd, hd]
    exact mul_lt_mul_of_pos_right hs hL

/-- The middle of the unit interval. -/
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem half_mem : half ∈ Ioo (0 : I) 1 :=
  ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩

private theorem symm_half : σ half = half :=
  Subtype.ext (by change 1 - (1 / 2 : ℝ) = 1 / 2; norm_num)

/-- A radius `r` is small for a vertex `v` if the disc with twice the radius contains no other
vertex, and if the disc of radius `r` meets the first half of an edge only if the edge starts at
`v`, and the second half only if the edge ends at `v`. -/
private def IsSmall (D : GraphDrawing ends ℂ) (v : V) (r : ℝ) : Prop :=
  0 < r ∧ (∀ w, v ≠ w → 2 * r < dist (D.point v) (D.point w)) ∧
    ∀ e t, dist (D.arc e t) (D.point v) ≤ r →
      (D.arc e 0 = D.point v ∧ t < half) ∨ (D.arc e 1 = D.point v ∧ half < t)

private theorem eventually_isSmall [Finite V] [Finite E] (D : GraphDrawing ends ℂ) (v : V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsSmall D v r := by
  have h1 : ∀ w, ∀ᶠ r in 𝓝[>] (0 : ℝ), v ≠ w → 2 * r < dist (D.point v) (D.point w) := by
    intro w
    by_cases h : v = w
    · exact Filter.Eventually.of_forall fun r h' => absurd h h'
    · have h2 : 0 < dist (D.point v) (D.point w) := dist_pos.2 (D.point_injective.ne h)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos h2))] with r hr _
      have : r < dist (D.point v) (D.point w) / 2 := hr
      linarith
  have h2 : ∀ e, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, dist (D.arc e t) (D.point v) ≤ r →
      (D.arc e 0 = D.point v ∧ t < half) ∨ (D.arc e 1 = D.point v ∧ half < t) := by
    intro e
    let U : Set I := {t | (D.arc e 0 = D.point v ∧ t < half) ∨ (D.arc e 1 = D.point v ∧ half < t)}
    have hU : IsOpen U :=
      ((isOpen_const (p := D.arc e 0 = D.point v)).inter isOpen_Iio).union
        ((isOpen_const (p := D.arc e 1 = D.point v)).inter isOpen_Ioi)
    have hK : IsCompact (D.arc e '' Uᶜ) := hU.isClosed_compl.isCompact.image (D.arc e).continuous
    have hp : D.point v ∈ (D.arc e '' Uᶜ)ᶜ := by
      rintro ⟨t, ht, h⟩
      rcases mem_Ioo_or t with h' | rfl | rfl
      · exact D.arc_ne_point e t h' v h
      · exact ht (Or.inl ⟨h, half_mem.1⟩)
      · exact ht (Or.inr ⟨h, half_mem.2⟩)
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hp
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr t ht
    by_contra h'
    exact h (Metric.mem_ball.2 (ht.trans_lt hr)) ⟨t, h', rfl⟩
  filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.2 h1, Filter.eventually_all.2 h2]
    with r h3 h4 h5 using ⟨h3, h4, h5⟩

/-- The last time before the middle at which a curve is on a circle about its initial point. -/
private theorem exists_last (γ : C(I, ℂ)) {r : ℝ} (hr : 0 < r) (h : r < dist (γ half) (γ 0)) :
    ∃ a, 0 < a ∧ a < half ∧ dist (γ a) (γ 0) = r ∧
      ∀ t, a < t → t ≤ half → r < dist (γ t) (γ 0) := by
  have hc : Continuous fun t => dist (γ t) (γ 0) := by fun_prop
  have hS : IsCompact {t : I | t ≤ half ∧ dist (γ t) (γ 0) ≤ r} :=
    (isClosed_Iic.inter (isClosed_le hc continuous_const)).isCompact
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := hS.exists_isGreatest ⟨0, half_mem.1.le, by simpa using hr.le⟩
  have h4 : a < half := h1.lt_of_ne fun h' => (h' ▸ h2).not_gt h
  have h5 : ∀ t, a < t → t ≤ half → r < dist (γ t) (γ 0) := fun t ht ht' => by
    by_contra! h6
    exact (h3 ⟨ht', h6⟩).not_gt ht
  have h6 : dist (γ a) (γ 0) = r := by
    by_contra h6
    obtain ⟨t, ht, h7⟩ := intermediate_value_Icc h4.le hc.continuousOn ⟨h2, h.le⟩
    have h8 : a < t := ht.1.lt_of_ne fun h' => h6 (h' ▸ h7)
    exact (h5 t h8 ht.2).ne' h7
  refine ⟨a, unitInterval.pos_iff_ne_zero.2 ?_, h4, h6, h5⟩
  rintro rfl
  exact hr.ne (by simpa using h6)

/-- For small radii there is a radial cut whose parameters are those of the exit points. -/
private theorem exists_radialCut (D : GraphDrawing ends ℂ) {r : V → ℝ}
    (hr : ∀ v, IsSmall D v (r v)) :
    ∃ C : RadialCut D, C.r = r ∧ ∀ e, C.cut e false < half ∧ half < C.cut e true := by
  have hd : ∀ e v, r v < dist (D.arc e half) (D.point v) := fun e v => by
    by_contra! h
    exact ((hr v).2.2 e half h).elim (fun h => h.2.false) fun h => h.2.false
  have h0 : ∀ e, ∃ a, 0 < a ∧ a < half ∧ (∀ v, D.arc e 0 = D.point v →
      dist (D.arc e a) (D.point v) = r v ∧
        ∀ t, a < t → t ≤ half → r v < dist (D.arc e t) (D.point v)) := by
    intro e
    obtain ⟨v, -, hv⟩ := D.exists_mem_ends e (Or.inl rfl)
    obtain ⟨a, h1, h2, h3, h4⟩ := exists_last (D.arc e) (hr v).1 (hv ▸ hd e v)
    refine ⟨a, h1, h2, fun w hw => ?_⟩
    obtain rfl := D.point_injective (hv.trans hw)
    rw [hv]
    exact ⟨h3, h4⟩
  have h1 : ∀ e, ∃ b, half < b ∧ b < 1 ∧ (∀ v, D.arc e 1 = D.point v →
      dist (D.arc e b) (D.point v) = r v ∧
        ∀ t, t < b → half ≤ t → r v < dist (D.arc e t) (D.point v)) := by
    intro e
    obtain ⟨v, -, hv⟩ := D.exists_mem_ends e (Or.inr rfl)
    obtain ⟨a, h1, h2, h3, h4⟩ := exists_last ((D.arc e).comp ⟨σ, continuous_symm⟩) (hr v).1
      (by simpa [symm_half, ← hv] using hd e v)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, symm_zero, ← hv] at h3 h4
    refine ⟨σ a, by rw [← symm_half]; exact strictAnti_symm h2,
      by rw [← symm_zero]; exact strictAnti_symm h1, fun w hw => ?_⟩
    obtain rfl := D.point_injective (hv.trans hw)
    refine ⟨h3, fun t ht ht' => ?_⟩
    have h5 := h4 (σ t) (by simpa using strictAnti_symm ht)
      (by rw [← symm_half]; exact strictAnti_symm.antitone ht')
    rwa [symm_symm] at h5
  choose a ha0 ha1 ha using h0
  choose b hb0 hb1 hb using h1
  refine ⟨{
    r := r
    cut := fun e d => if d then b e else a e
    r_pos := fun v => (hr v).1
    add_lt_dist := fun v w h => by
      have h2 := (hr v).2.1 w h
      have h3 := (hr w).2.1 v h.symm
      rw [dist_comm] at h3
      linarith
    cut_pos := fun e => by simpa using ha0 e
    cut_lt_cut := fun e => by simpa using (ha1 e).trans (hb0 e)
    cut_lt_one := fun e => by simpa using hb1 e
    dist_cut := fun e d v h => by
      cases d
      · simpa using (ha e v h).1
      · simpa using (hb e v h).1
    lt_dist := fun e t ht v => by
      simp only [Bool.false_eq_true, ite_false, ite_true] at ht
      by_contra! h
      rcases (hr v).2.2 e t h with h2 | h2
      · exact ((ha e v h2.1).2 t ht.1 h2.2.le).not_ge h
      · exact ((hb e v h2.1).2 t ht.2 h2.2.le).not_ge h }, rfl, fun e => ?_⟩
  simpa using ⟨ha1 e, hb0 e⟩

/-- The exit points of an edge without equal ends are the points of its darts on the circles. -/
private theorem isExitPoint_iff {D : GraphDrawing ends ℂ} {r : V → ℝ}
    (hr : ∀ v, IsSmall D v (r v)) {C : RadialCut D} (hC : C.r = r)
    (hC' : ∀ e, C.cut e false < half ∧ half < C.cut e true) {e : E} (he : ¬(ends e).IsDiag) {v : V}
    {y : ℂ} : D.IsExitPoint e v (r v) y ↔
      ∃ d, D.arc e (endParam d) = D.point v ∧ D.arc e (C.cut e d) = y := by
  have hne : ¬(D.arc e 0 = D.point v ∧ D.arc e 1 = D.point v) := fun ⟨h0, h1⟩ => by
    have h2 := D.arc_ends e
    rw [h0, h1] at h2
    refine he ?_
    have h3 : ((ends e).map D.point).IsDiag := h2 ▸ rfl
    exact (Sym2.isDiag_map D.point_injective).1 h3
  subst hC
  constructor
  · rintro ⟨t, rfl, ht, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · refine ⟨false, h0, ?_⟩
      have h2 := C.dist_cut e false v h0
      have h3 : t < half := ((hr v).2.2 e t ht.le).elim (fun h => h.2) fun h => absurd ⟨h0, h.1⟩ hne
      rcases lt_trichotomy (C.cut e false) t with h | h | h
      · exact absurd ht (C.lt_dist e t ⟨h, h3.trans (hC' e).2⟩ v).ne'
      · rw [h]
      · exact absurd h2 (h1 _ h).ne'
    · refine ⟨true, h0, ?_⟩
      have h2 := C.dist_cut e true v h0
      have h3 : half < t := ((hr v).2.2 e t ht.le).elim (fun h => absurd ⟨h.1, h0⟩ hne) fun h => h.2
      rcases lt_trichotomy (C.cut e true) t with h | h | h
      · exact absurd h2 (h1 _ h).ne'
      · rw [h]
      · exact absurd ht (C.lt_dist e t ⟨(hC' e).1.trans h3, h⟩ v).ne'
  · rintro ⟨d, hd, rfl⟩
    refine ⟨_, rfl, C.dist_cut e d v hd, ?_⟩
    cases d
    · refine Or.inl ⟨hd, fun s hs => ?_⟩
      by_contra! h
      have h3 : s < half := ((hr v).2.2 e s h).elim (fun h => h.2) fun h => absurd ⟨hd, h.1⟩ hne
      exact (C.lt_dist e s ⟨hs, h3.trans (hC' e).2⟩ v).not_ge h
    · refine Or.inr ⟨hd, fun s hs => ?_⟩
      by_contra! h
      have h3 : half < s := ((hr v).2.2 e s h).elim (fun h => absurd ⟨h.1, hd⟩ hne) fun h => h.2
      exact (C.lt_dist e s ⟨(hC' e).1.trans h3, hs⟩ v).not_ge h

/-- If there are fewer than four colour changes at a vertex, then an arc of the circle contains the
points of the darts of the first colour, and no point of another dart. -/
private theorem exists_arc [Finite E] {D : GraphDrawing ends ℂ} (C : RadialCut D) (v : V)
    [Fintype (RadialCut.Dart D v)] (c : E → Bool)
    (h : Finset.card {i : RadialCut.Dart D v |
      c i.1.1 ≠ c (next (C.angleAt v) i).1.1} < 4) :
    ∃ A ⊆ Metric.sphere (D.point v) (C.r v), IsPreconnected A ∧
      ∀ i : RadialCut.Dart D v, D.arc i.1.1 (C.cut i.1.1 i.1.2) ∈ A ↔ c i.1.1 = true := by
  by_cases hc : ∃ i : RadialCut.Dart D v, c i.1.1 = true
  · obtain ⟨α, β, hαβ⟩ := exists_Icc_iff_of_card_lt (C.eq_of_isAngle v) (fun i => c i.1.1) h hc
    refine ⟨(fun φ : ℝ => D.point v + C.r v * Complex.exp (φ * Complex.I)) '' Icc α β, ?_,
      isPreconnected_Icc.image _ (by fun_prop), fun i => ?_⟩
    · rintro _ ⟨φ, -, rfl⟩
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (C.r_pos v)]
    · rw [hαβ i]
      obtain ⟨d, rfl⟩ := i
      rw [C.arc_cut_eq d]
      constructor
      · rintro ⟨φ, hφ, h1⟩
        exact ⟨φ, hφ, (exists_int_of_eq (C.r_pos _) (C.r_pos _) h1).2⟩
      · rintro ⟨φ, hφ, k, hk⟩
        refine ⟨φ, hφ, ?_⟩
        change φ = C.angle d + k * (2 * Real.pi) at hk
        simp only
        congr 2
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
        rw [hk]
        push_cast
        ring
  · exact ⟨∅, empty_subset _, isPreconnected_empty, fun i =>
      ⟨fun h => absurd h (notMem_empty _), fun h => absurd ⟨i, h⟩ hc⟩⟩

/-- **Consecutive colours.** Let a finite simple graph with at least one vertex be drawn in the
plane, and let its edges have two colours. Then there is a vertex `v` around which the edges of each
colour are consecutive in the cyclic order induced by the drawing: for all sufficiently small `r >
0` and for each colour `b`, some connected subset of the circle of radius `r` about `v` contains the
exit points of the edges at `v` with the colour `b`, and no exit point of the other edges at `v`. -/
theorem exists_consecutive [Finite V] [Nonempty V] {G : SimpleGraph V}
    (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) ℂ) (c : G.edgeSet → Bool) :
    ∃ v, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∃ A ⊆ Metric.sphere (D.point v) r, IsPreconnected A ∧
      ∀ e y, D.IsExitPoint e v r y → (y ∈ A ↔ c e = b) := by
  classical
  by_contra h
  rw [not_exists] at h
  have := Fintype.ofFinite G.edgeSet
  choose r hr hbad using fun v =>
    ((Filter.not_eventually.1 (h v)).and_eventually (eventually_isSmall D v)).exists
      |>.imp fun _ h => And.symm h
  obtain ⟨C, hC, hC'⟩ := exists_radialCut D hr
  obtain ⟨v, hv⟩ := C.exists_card_lt_four
    (fun h2 F hF => (C.drawing.three_le_ncard_borders (Homeomorph.refl ℂ) h2).1 F hF) c
  refine hbad v fun b => ?_
  obtain ⟨A, hA, hA', h1⟩ := exists_arc C v (fun e => c e == b) (by
    refine lt_of_eq_of_lt (congrArg Finset.card (Finset.filter_congr fun i _ => ?_)) hv
    cases c i.1.1 <;> cases c (next (C.angleAt v) i).1.1 <;> cases b <;> simp)
  refine ⟨A, hC ▸ hA, hA', fun e y hy => ?_⟩
  obtain ⟨d, hd, rfl⟩ := (isExitPoint_iff hr hC hC' (G.not_isDiag_of_mem_edgeSet e.2)).1 hy
  simpa using h1 ⟨(e, d), RadialCut.vertex_eq hd⟩

end GraphDrawing

end TopComb
