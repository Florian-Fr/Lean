module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TopComb.BorsukUlam
public import TopComb.Convex.Kirchberger

@[expose] public section

/-!
# Opposite points of convex bodies with the same image

Two points `x`, `y` of a compact convex set `C` are *opposite* if some linear functional `l ≠ 0`
attains its maximum on `C` at `x` and its minimum at `y`. This file proves the theorems of E. G.
Bajmóczy and I. Bárány, *On a common generalization of Borsuk's and Radon's theorem*, Acta Math.
Acad. Sci. Hungar. 34 (1979), 347–350.

* `exists_opposite_points_setValued`: an upper semicontinuous map from the boundary of `C ⊆ ℝ^(d+1)`
  to the nonempty compact convex subsets of `ℝ^d` has opposite points with intersecting values
  (Theorem 4).
* `exists_opposite_points`: a continuous map from the boundary of `C` to `ℝ^d` identifies two
  opposite points (Theorem 3, and Theorems 2 and 2′ for polytopes). For a ball this is the
  Borsuk–Ulam theorem.
* `exists_disjoint_exposed_faces`: a continuous map from the boundary of a `(d + 1)`-dimensional
  polytope to `ℝ^d` maps points of two disjoint faces to one point (Theorem 1). For a simplex this
  is the topological Radon theorem.
* `exists_mem_image_facets`: the images of the facets of a `(d + 1)`-simplex under a continuous map
  from its boundary to `ℝ^d` have a common point.

The proof applies the Borsuk–Ulam theorem to the maps `u ↦ f (π (t u))`, where `π` is the metric
projection onto `C`, and lets `t` tend to infinity. Set-valued maps are approximated by continuous
maps with a partition of unity.
-/

noncomputable section

open Set Metric Module Filter Topology
open scoped RealInnerProductSpace

namespace TopComb

namespace OppositePoints

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {C : Set V}

/-- The metric projection onto a nonempty compact convex set. -/
theorem exists_projection (hC : IsCompact C) (hc : Convex ℝ C) (hne : C.Nonempty) :
    ∃ π : V → V, Continuous π ∧ (∀ w, π w ∈ C) ∧ ∀ w, ∀ c ∈ C, ⟪w - π w, c - π w⟫ ≤ 0 := by
  have h : ∀ w, ∃ p ∈ C, ∀ c ∈ C, ⟪w - p, c - p⟫ ≤ 0 := fun w => by
    obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hC.isComplete hc w
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hc hp).1 h⟩
  choose π hπ h using h
  refine ⟨π, ?_, hπ, h⟩
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h1 := h a _ (hπ b)
  have h2 := h b _ (hπ a)
  have h3 : ‖π a - π b‖ ^ 2 ≤ ⟪a - b, π a - π b⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have e1 : ⟪a - π a, π b - π a⟫ = -⟪a - π a, π a - π b⟫ := by rw [← inner_neg_right, neg_sub]
    have e2 : ⟪a - b, π a - π b⟫ = ⟪a - π a, π a - π b⟫ + ⟪π a - π b, π a - π b⟫ -
        ⟪b - π b, π a - π b⟫ := by
      rw [← inner_add_left, ← inner_sub_left]
      congr 1
      abel
    linarith
  have h4 := real_inner_le_norm (a - b) (π a - π b)
  by_contra hlt
  push Not at hlt
  have : 0 < ‖π a - π b‖ := (norm_nonneg _).trans_lt hlt
  nlinarith

/-- Points outside the interior are projected to the boundary. -/
theorem projection_mem_frontier {w p : V} (hC : IsClosed C) (hp : p ∈ C)
    (h : ∀ c ∈ C, ⟪w - p, c - p⟫ ≤ 0) (hw : w ∉ interior C) : p ∈ frontier C := by
  rw [hC.frontier_eq]
  refine ⟨hp, fun hpi => hw ?_⟩
  have hcont : Tendsto (fun s : ℝ => p + s • (w - p)) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun s : ℝ => p + s • (w - p) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 hpi)).and
    self_mem_nhdsWithin).exists
  have h1 := h _ hs
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖w - p‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hs0
  have h3 : w - p = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h2 (sq_nonneg _)))
  rwa [sub_eq_zero.1 h3]

end Projection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The convex hull of the values of a set-valued map at distance less than `ε` from a point. -/
def nearHull {X : Type*} [PseudoMetricSpace X] (G : X → Set F) (ε : ℝ) (y : X) : Set F :=
  convexHull ℝ (⋃ x ∈ ball y ε, G x)

/-- A set-valued map has continuous approximate selections. -/
theorem exists_continuous_mem_nearHull {X : Type*} [MetricSpace X] {G : X → Set F}
    (hG : ∀ x, (G x).Nonempty) {ε : ℝ} (hε : 0 < ε) : ∃ g : C(X, F), ∀ y, g y ∈ nearHull G ε y := by
  refine exists_continuous_forall_mem_convex_of_local_const (fun _ => convex_convexHull ℝ _)
    fun x => ?_
  obtain ⟨c, hc⟩ := hG x
  refine ⟨c, ?_⟩
  filter_upwards [ball_mem_nhds x hε] with y hy
  exact subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨x, mem_ball_comm.1 hy, hc⟩)

/-- Approximate values converge to the value of an upper semicontinuous map with convex values. -/
theorem eventually_mem_thickening {X : Type*} [MetricSpace X] {G : X → Set F}
    (hu : UpperHemicontinuous G) (hcv : ∀ x, Convex ℝ (G x)) {a : ℕ → X} {x : X}
    (ha : Tendsto a atTop (𝓝 x)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {v : ℕ → F}
    (hv : ∀ n, v n ∈ nearHull G (ε n) (a n)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, v n ∈ thickening δ (G x) := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    (hu.forall_isOpen x _ isOpen_thickening (self_subset_thickening hδ (G x)))
  filter_upwards [ha.eventually (ball_mem_nhds x (half_pos hη)),
    hε.eventually (gt_mem_nhds (half_pos hη))] with n h1 h2
  refine convexHull_min (iUnion₂_subset fun y hy => h ?_) ((hcv x).thickening δ) (hv n)
  calc dist y x ≤ dist y (a n) + dist (a n) x := dist_triangle _ _ _
    _ < η := by linarith [mem_ball.1 hy, mem_ball.1 h1]

/-- Opposite points with intersecting values, in a Euclidean space. -/
theorem exists_opposite_euclidean [FiniteDimensional ℝ F] {m : ℕ} (hF : finrank ℝ F ≤ m)
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsCompact C) (hc : Convex ℝ C)
    (hne : C.Nonempty) (G : frontier C → Set F) (hu : UpperHemicontinuous G)
    (hG : ∀ x, (G x).Nonempty) (hGc : ∀ x, IsCompact (G x)) (hcv : ∀ x, Convex ℝ (G x)) :
    ∃ u : EuclideanSpace ℝ (Fin (m + 1)), u ≠ 0 ∧ ∃ x y : frontier C,
      (∀ c ∈ C, ⟪u, c⟫ ≤ ⟪u, (x : EuclideanSpace ℝ (Fin (m + 1)))⟫) ∧
      (∀ c ∈ C, ⟪u, (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ ≤ ⟪u, c⟫) ∧ (G x ∩ G y).Nonempty := by
  obtain ⟨π, hπc, hπC, hπ⟩ := exists_projection hC hc hne
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ C ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hC.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hfr : ∀ (n : ℕ) (u : Examples.Sphere m), π ((n + R) • (u : EuclideanSpace ℝ _)) ∈
      frontier C := by
    intro n u
    refine projection_mem_frontier hC.isClosed (hπC _) (hπ _) fun h => ?_
    have h1 := mem_ball_zero_iff.1 (hR (interior_subset h))
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
      Real.norm_of_nonneg (by positivity)] at h1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hstep : ∀ n : ℕ, ∃ (u : Examples.Sphere m) (v : F),
      v ∈ nearHull G (1 / ((n : ℝ) + 1)) ⟨_, hfr n u⟩ ∧
      v ∈ nearHull G (1 / ((n : ℝ) + 1)) ⟨_, hfr n (-u)⟩ := by
    intro n
    obtain ⟨g, hg⟩ := exists_continuous_mem_nearHull hG (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨u, hu⟩ := BorsukUlam.exists_antipodal_eq_finrank hF
      (f := fun u : Examples.Sphere m => g ⟨_, hfr n u⟩)
      (g.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
    exact ⟨u, g ⟨_, hfr n u⟩, hg _, by
      have := hg ⟨_, hfr n (-u)⟩
      rwa [← show g ⟨_, hfr n u⟩ = g ⟨_, hfr n (-u)⟩ from hu] at this⟩
  choose u v hva hvb using hstep
  have : CompactSpace (frontier C) := isCompact_iff_compactSpace.1
    (hC.of_isClosed_subset isClosed_frontier hC.isClosed.frontier_subset)
  obtain ⟨⟨w, x, y⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq
    fun n => ((u n, ⟨_, hfr n (u n)⟩, ⟨_, hfr n (-u n)⟩) :
      Examples.Sphere m × frontier C × frontier C)
  have hw : Tendsto (fun n => u (φ n)) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hlim
  have hx : Tendsto (fun n => (⟨_, hfr (φ n) (u (φ n))⟩ : frontier C)) atTop (𝓝 x) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hy : Tendsto (fun n => (⟨_, hfr (φ n) (-u (φ n))⟩ : frontier C)) atTop (𝓝 y) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hφ' : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hinv : Tendsto (fun n => ((φ n : ℝ) + R)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ R hφ').inv_tendsto_atTop
  have hε : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  -- the limit direction supports `C` at the limit points
  have key : ∀ (s : ℕ → Examples.Sphere m) (s₀ : Examples.Sphere m) (z : frontier C),
      Tendsto s atTop (𝓝 s₀) → Tendsto (fun n => (⟨_, hfr (φ n) (s n)⟩ : frontier C)) atTop (𝓝 z) →
      ∀ c ∈ C, ⟪(s₀ : EuclideanSpace ℝ (Fin (m + 1))), c - z⟫ ≤ 0 := by
    intro s s₀ z hs hz c hcC
    have hs' := (continuous_subtype_val.tendsto _).comp hs
    have hz' := (continuous_subtype_val.tendsto _).comp hz
    have h1 := hs'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := c) |>.sub hz')
    have h2 := hinv.mul (hz'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := c) |>.sub hz'))
    rw [zero_mul] at h2
    refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
    have hpos : 0 < (φ n : ℝ) + R := by positivity
    have h3 := hπ ((φ n + R) • (s n : EuclideanSpace ℝ (Fin (m + 1)))) c hcC
    rw [inner_sub_left, real_inner_smul_left, sub_nonpos] at h3
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact h3
  refine ⟨w, fun h => ?_, x, y, fun c hcC => ?_, fun c hcC => ?_, ?_⟩
  · have := mem_sphere_zero_iff_norm.1 w.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  · have := key _ _ _ hw hx c hcC
    rwa [inner_sub_right, sub_nonpos] at this
  · have := key _ (-w) _ ((continuous_neg.tendsto w).comp hw) hy c hcC
    rw [show ((-w : Examples.Sphere m) : EuclideanSpace ℝ (Fin (m + 1))) = -(w : _) from rfl,
      inner_neg_left, inner_sub_right] at this
    linarith
  · by_contra hem
    obtain ⟨δ, hδ, hdis⟩ := (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hem)
      ).exists_thickenings (hGc x) (hGc y).isClosed
    obtain ⟨n, h1, h2⟩ := ((eventually_mem_thickening hu hcv hx hε (fun n => hva (φ n)) hδ).and
      (eventually_mem_thickening hu hcv hy hε (fun n => hvb (φ n)) hδ)).exists
    exact disjoint_left.1 hdis h1 h2

end OppositePoints

open OppositePoints

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {C : Set E}

/-- **Opposite points for set-valued maps** (Theorem 4 of E. G. Bajmóczy and I. Bárány, *On a common
generalization of Borsuk's and Radon's theorem*, 1979). Let `C` be a nonempty compact convex set in
a space of dimension greater than `dim F`, and let `G` be an upper semicontinuous map from the
boundary of `C` to the nonempty compact convex subsets of `F`. Then some linear functional `l ≠ 0`
attains its maximum on `C` at a point `x` and its minimum at a point `y` of the boundary with `G x ∩
G y ≠ ∅`. -/
theorem exists_opposite_points_setValued (hEF : finrank ℝ F < finrank ℝ E) (hC : IsCompact C)
    (hc : Convex ℝ C) (hne : C.Nonempty) (G : E → Set F) (hu : UpperHemicontinuousOn G (frontier C))
    (hG : ∀ x ∈ frontier C, (G x).Nonempty) (hGc : ∀ x ∈ frontier C, IsCompact (G x))
    (hcv : ∀ x ∈ frontier C, Convex ℝ (G x)) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ ∃ x ∈ frontier C, ∃ y ∈ frontier C,
      x ∈ l.toExposed C ∧ y ∈ (-l).toExposed C ∧ (G x ∩ G y).Nonempty := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := ContinuousLinearEquiv.ofFinrankEq (by simp [hm])
  have hfr : ∀ z ∈ frontier (e '' C), e.symm z ∈ frontier C := fun z hz => by
    rw [← e.coe_toHomeomorph, ← Homeomorph.image_frontier] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa using hx
  obtain ⟨u, hu0, x, y, hx, hy, hxy⟩ := exists_opposite_euclidean (m := m) (by omega)
    (hC.image e.continuous) (hc.linear_image e.toLinearMap) (hne.image e)
    (fun z => G (e.symm z)) (by
      rw [upperHemicontinuous_iff_forall_isOpen]
      intro z U hU hz
      have h1 := hu.forall_isOpen _ (hfr z z.2) U hU hz
      have h2 : Tendsto (fun z : frontier (e '' C) => e.symm z) (𝓝 z)
          (𝓝[frontier C] (e.symm z)) :=
        tendsto_nhdsWithin_iff.2 ⟨(e.symm.continuous.comp continuous_subtype_val).tendsto z,
          Eventually.of_forall fun z => hfr z z.2⟩
      exact h2.eventually h1)
    (fun z => hG _ (hfr z z.2)) (fun z => hGc _ (hfr z z.2)) fun z => hcv _ (hfr z z.2)
  let l : StrongDual ℝ E := (innerSL ℝ u).comp (e : E →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
  have hl : ∀ a, l a = ⟪u, e a⟫ := fun _ => rfl
  have hcl := hC.isClosed.frontier_subset
  refine ⟨l, fun h => hu0 ?_, _, hfr x x.2, _, hfr y y.2, ⟨hcl (hfr x x.2), fun c hcC => ?_⟩,
    ⟨hcl (hfr y y.2), fun c hcC => ?_⟩, hxy⟩
  · have := hl (e.symm u)
    rw [h, e.apply_symm_apply] at this
    exact inner_self_eq_zero.1 this.symm
  · rw [hl, hl, e.apply_symm_apply]
    exact hx _ (mem_image_of_mem e hcC)
  · rw [neg_apply, neg_apply, neg_le_neg_iff, hl, hl,
      e.apply_symm_apply]
    exact hy _ (mem_image_of_mem e hcC)

/-- **A common generalization of the theorems of Borsuk and Radon** (Theorem 3 of E. G. Bajmóczy and
I. Bárány, 1979; for polytopes Theorems 2 and 2′). Let `C` be a nonempty compact convex set in a
space of dimension greater than `dim F`. Every continuous map `f` from the boundary of `C` to `F`
identifies two opposite points: some linear functional `l ≠ 0` attains its maximum on `C` at `x` and
its minimum at `y`, and `f x = f y`. -/
theorem exists_opposite_points (hEF : finrank ℝ F < finrank ℝ E) (hC : IsCompact C)
    (hc : Convex ℝ C) (hne : C.Nonempty) {f : E → F} (hf : ContinuousOn f (frontier C)) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ ∃ x ∈ frontier C, ∃ y ∈ frontier C,
      x ∈ l.toExposed C ∧ y ∈ (-l).toExposed C ∧ f x = f y := by
  obtain ⟨l, hl, x, hx, y, hy, hx', hy', z, hz, hz'⟩ :=
    exists_opposite_points_setValued hEF hC hc hne
    (fun x => {f x}) (fun x hx => upperHemicontinuousWithinAt_singleton_iff.2 (hf x hx))
    (fun _ _ => singleton_nonempty _) (fun _ _ => isCompact_singleton)
    fun _ _ => convex_singleton _
  exact ⟨l, hl, x, hx, y, hy, hx', hy',
    (mem_singleton_iff.1 hz).symm.trans (mem_singleton_iff.1 hz')⟩

omit [FiniteDimensional ℝ E] in
/-- Opposite faces of a convex set with interior points are disjoint. -/
theorem disjoint_toExposed_neg (hi : (interior C).Nonempty) {l : StrongDual ℝ E} (hl : l ≠ 0) :
    Disjoint (l.toExposed C) ((-l).toExposed C) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have hconst : ∀ c ∈ C, l c = l x := fun c hc => le_antisymm (hx.2 c hc) (by
    simpa using hx'.2 c hc)
  obtain ⟨p, hp⟩ := hi
  refine hl (ContinuousLinearMap.ext fun v => ?_)
  have hcont : Tendsto (fun s : ℝ => p + s • v) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun s : ℝ => p + s • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 hp)).and
    self_mem_nhdsWithin).exists
  have h1 := hconst _ hs
  rw [map_add, hconst p (interior_subset hp), map_smul, add_eq_left, smul_eq_mul] at h1
  simpa using (mul_eq_zero.1 h1).resolve_left (ne_of_gt hs0)

/-- **Theorem 1** of E. G. Bajmóczy and I. Bárány, *On a common generalization of Borsuk's and
Radon's theorem* (1979): let `P` be a polytope with interior points in a space of dimension greater
than `dim F`. For every continuous map `f` from the boundary of `P` to `F` there are two disjoint
faces of `P` in the boundary whose images under `f` intersect. The two faces are opposite: they are
the sets where a linear functional attains its maximum and its minimum on `P`. -/
theorem exists_disjoint_exposed_faces (hEF : finrank ℝ F < finrank ℝ E) {s : Set E} (hs : s.Finite)
    (hi : (interior (convexHull ℝ s)).Nonempty) {f : E → F}
    (hf : ContinuousOn f (frontier (convexHull ℝ s))) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧
      Disjoint (l.toExposed (convexHull ℝ s)) ((-l).toExposed (convexHull ℝ s)) ∧
      (f '' (l.toExposed (convexHull ℝ s) ∩ frontier (convexHull ℝ s)) ∩
        f '' ((-l).toExposed (convexHull ℝ s) ∩ frontier (convexHull ℝ s))).Nonempty := by
  obtain ⟨l, hl, x, hx, y, hy, hx', hy', h⟩ := exists_opposite_points hEF
    (hs.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ s) (hi.mono interior_subset) hf
  exact ⟨l, hl, disjoint_toExposed_neg hi hl, f x,
    mem_image_of_mem f ⟨hx', hx⟩, y, ⟨hy', hy⟩, h.symm⟩

/-- **The images of the facets of a simplex have a common point** (E. G. Bajmóczy and I. Bárány,
1979): let `p i`, `i ∈ ι`, be the vertices of a simplex with interior points in a space of dimension
greater than `dim F`. For every continuous map `f` from the boundary of the simplex to `F`, some
point of `F` lies in the image of every facet `conv {p j | j ≠ i}`. -/
theorem exists_mem_image_facets {ι : Type*} [Fintype ι]
    (hEF : finrank ℝ F < finrank ℝ E) (p : ι → E)
    (hi : (interior (convexHull ℝ (range p))).Nonempty) {f : E → F}
    (hf : ContinuousOn f (frontier (convexHull ℝ (range p)))) :
    ∃ z, ∀ i, z ∈ f '' (convexHull ℝ (p '' {j | j ≠ i})) := by
  obtain ⟨l, hl, x, -, y, -, hx, hy, h⟩ := exists_opposite_points hEF
    ((finite_range p).isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    (hi.mono interior_subset) hf
  -- a point of an exposed face is a combination of the vertices in the face
  have key : ∀ (l : StrongDual ℝ E) (x : E), x ∈ l.toExposed (convexHull ℝ (range p)) →
      ∀ i, p i ∉ l.toExposed (convexHull ℝ (range p)) → x ∈ convexHull ℝ (p '' {j | j ≠ i}) := by
    classical
    intro l x hx i hi
    obtain ⟨w, hw0, hw1, hwx⟩ := Kirchberger.exists_weights p Finset.univ (p := x)
      (by simpa using hx.1)
    have hp : ∀ j, p j ∈ convexHull ℝ (range p) := fun j => subset_convexHull ℝ _ (mem_range_self j)
    have hlt : l (p i) < l x := by
      refine lt_of_le_of_ne (hx.2 _ (hp i)) fun h => hi ⟨hp i, fun c hc => ?_⟩
      rw [h]
      exact hx.2 c hc
    have hsum : ∑ j, w j * (l x - l (p j)) = 0 := by
      have : l x = ∑ j, w j * l (p j) := by
        rw [← hwx, map_sum]
        simp only [map_smul, smul_eq_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← this, sub_self]
    have hwi : w i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw0 j) (sub_nonneg.2 (hx.2 _ (hp j)))).1 hsum i (Finset.mem_univ i)
      exact (mul_eq_zero.1 this).resolve_right (sub_pos.2 hlt).ne'
    rw [← hwx, ← Finset.sum_erase Finset.univ (a := i) (by rw [hwi, zero_smul])]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => hw0 j) ?_ fun j hj =>
      subset_convexHull ℝ _ ⟨j, Finset.ne_of_mem_erase hj, rfl⟩
    rw [Finset.sum_erase _ hwi, hw1]
  refine ⟨f x, fun i => ?_⟩
  by_cases hxi : p i ∈ l.toExposed (convexHull ℝ (range p))
  · exact ⟨y, key _ y hy i (disjoint_left.1 (disjoint_toExposed_neg hi hl) hxi), h.symm⟩
  · exact ⟨x, key _ x hx i hxi, rfl⟩

end TopComb
