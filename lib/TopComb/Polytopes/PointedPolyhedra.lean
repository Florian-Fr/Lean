module

public import TopComb.Convex.LinealitySpace
public import TopComb.Convex.VPolyhedron
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.Graph
public import TopComb.Polytopes.IncreasingWalks
public import TopComb.Polytopes.KalaiKleitman
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Pointed polyhedra and their graphs

A polyhedron is pointed if it has a vertex; for a nonempty polyhedron this means that it does not
contain a line. Its graph is `TopComb.Polytopes.graph P`, with the same definition as for polytopes:
the vertices are the extreme points, and the edges are the bounded edges. The edges that are rays do
not belong to the graph.

* `TopComb.Polytopes.IsPointedPolyhedron`, with
  `TopComb.Polytopes.isPointedPolyhedron_iff_linealitySpace` and
  `TopComb.Polytopes.isPolytope_iff_isPointedPolyhedron_and_isBounded`.
* `TopComb.Polytopes.graph_adj_iff_isExtreme`: two vertices are adjacent if and only if the segment
  between them is an extreme subset.
* `TopComb.Polytopes.affineDim_le_ncard_facets_of_mem_extremePoints`: every vertex of a polyhedron
  of dimension `d` lies in at least `d` facets.
* `TopComb.Polytopes.exists_isIncreasing_walk`: **increasing paths to the top** (G. Kalai,
  D. J. Kleitman): if a linear functional is bounded above on the polyhedron, then from every vertex
  an increasing walk with at most `stepBound d n` steps leads to a vertex at which the functional is
  maximal, where `d` is the dimension and `n` the number of facets that contain a higher point.
* `TopComb.Polytopes.connected_graph_of_isPointedPolyhedron`: the graph is connected.
* `TopComb.Polytopes.dist_graph_le_stepBound`: a bound for the distances.

## References

* G. Kalai, D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of polyhedra*,
  Bull. Amer. Math. Soc. 26 (1992), 315–316.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.3.
-/

@[expose] public section

open Set Convex Module

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E} {u v : E}

/-- A **pointed polyhedron**: a polyhedron with a vertex. -/
structure IsPointedPolyhedron (P : Set E) : Prop where
  /-- The set is a polyhedron. -/
  isConvexPolyhedron : TauCeti.IsConvexPolyhedron P
  /-- There is a vertex. -/
  nonempty_extremePoints : (P.extremePoints ℝ).Nonempty

theorem affineMap_add_smul (f : E →ᵃ[ℝ] ℝ) (x w : E) (t : ℝ) :
    f (x + t • w) = f x + t * f.linear w := by
  have h := f.map_vadd x (t • w)
  rwa [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul, add_comm (t • w), add_comm (_ * _)] at h

/-- **A nonempty polyhedron that contains no line has a vertex** (G. M. Ziegler, *Lectures on
Polytopes*, Section 2.1). -/
theorem nonempty_extremePoints_of_linealitySpace_eq_bot (hP : TauCeti.IsConvexPolyhedron P)
    (hne : P.Nonempty) (h : linealitySpace P = ⊥) : (P.extremePoints ℝ).Nonempty := by
  classical
  obtain ⟨n, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.1 hP
  let f : Fin n → (E →ᵃ[ℝ] ℝ) := fun i => (g i).toAffineMap
  have hset : {x | ∀ i, g i x ≤ 0} = {x | ∀ i, f i x ≤ 0} := rfl
  have hrow : {x | ∀ i, f i x ≤ 0} = rowPolyhedron ⊤ f Finset.univ := by
    ext x
    simp [rowPolyhedron]
  rw [hset] at hne h ⊢
  -- a point with the largest number of equations
  let T : E → Finset (Fin n) := fun x => Finset.univ.filter fun i => f i x = 0
  obtain ⟨x, hx, hmin⟩ := (measure fun x => n - (T x).card).wf.has_min _ hne
  refine ⟨x, hx, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, hxyz⟩
  by_contra hyx
  have hw : y - x ≠ 0 := sub_ne_zero.2 hyx
  have hlin : ∀ i, (f i).linear (y - x) = f i y - f i x := fun i => (f i).linear_apply_vsub y x
  have hT : ∀ i, f i x = 0 → (f i).linear (y - x) = 0 := by
    intro i hi
    have h1 : f i x = a • f i y + b • f i z := by rw [← hxyz, Convex.combo_affine_apply hab]
    have h2 : f i y ≤ 0 := hy i
    have h3 : f i z ≤ 0 := hz i
    rw [hi, smul_eq_mul, smul_eq_mul] at h1
    rw [hlin, hi, sub_zero]
    nlinarith [mul_nonneg ha.le (neg_nonneg.2 h2), mul_nonneg hb.le (neg_nonneg.2 h3)]
  obtain ⟨i, hi⟩ : ∃ i, (f i).linear (y - x) ≠ 0 := by
    by_contra! hcon
    refine hw ((Submodule.eq_bot_iff _).1 h _ ?_)
    rw [linealitySpace_setOf_forall_le f hne, Submodule.mem_iInf]
    exact hcon
  have hout : x + ((1 - f i x) / (f i).linear (y - x)) • (y - x) ∉
      rowPolyhedron ⊤ f Finset.univ := by
    intro h'
    have := h'.2 i (Finset.mem_univ i)
    rw [affineMap_add_smul, div_mul_cancel₀ _ hi] at this
    linarith
  obtain ⟨t, -, -, hz', j, -, hj, hjz⟩ := exists_first_row (hrow ▸ hx)
    (AffineSubspace.mem_top ℝ E _)
    hout
  rw [← hrow] at hz'
  refine hmin _ hz' ?_
  have hlt : (T x).card <
      (T (x + t • (x + ((1 - f i x) / (f i).linear (y - x)) • (y - x) - x))).card
      := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨j, ?_, ?_⟩)
    · have hk0 := (Finset.mem_filter.1 hk).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
      rw [add_sub_cancel_left, smul_smul, affineMap_add_smul, hT k hk0, hk0, mul_zero, add_zero]
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hjz⟩
    · intro h'
      have h0 := (Finset.mem_filter.1 h').2
      rw [affineMap_add_smul, hT j h0, h0, mul_zero, add_zero] at hj
      exact hj.false
  have hle := (Finset.card_le_univ (T (x + t • (x + ((1 - f i x) / (f i).linear (y - x)) •
    (y - x) - x)))).trans_eq (Fintype.card_fin n)
  change n - _ < n - _
  omega

/-- **A nonempty polyhedron is pointed if and only if its lineality space is zero.** -/
theorem isPointedPolyhedron_iff_linealitySpace (hP : TauCeti.IsConvexPolyhedron P)
    (hne : P.Nonempty) : IsPointedPolyhedron P ↔ linealitySpace P = ⊥ := by
  refine ⟨fun ⟨_, v, hv⟩ => (Submodule.eq_bot_iff _).2 fun y hy => ?_, fun h =>
    ⟨hP, nonempty_extremePoints_of_linealitySpace_eq_bot hP hne h⟩⟩
  exact eq_zero_of_add_mem_sub_mem hv (by simpa using hy v hv.1 1)
    (by simpa [sub_eq_add_neg] using hy v hv.1 (-1))

variable [FiniteDimensional ℝ E]

/-- **The nonempty polytopes are the bounded pointed polyhedra.** -/
theorem isPolytope_iff_isPointedPolyhedron_and_isBounded (hne : P.Nonempty) :
    IsPolytope P ↔ IsPointedPolyhedron P ∧ Bornology.IsBounded P := by
  constructor
  · intro h
    have h' := isPolytope_iff_isConvexPolyhedron_and_isBounded.1 h
    obtain ⟨v, hv, -⟩ := exists_vertex_max h hne 0
    exact ⟨⟨h'.1, v, hv⟩, h'.2⟩
  · exact fun h => isPolytope_iff_isConvexPolyhedron_and_isBounded.2 ⟨h.1.1, h.2⟩

theorem isPointedPolyhedron_of_isPolytope (hP : IsPolytope P) (hne : P.Nonempty) :
    IsPointedPolyhedron P := ((isPolytope_iff_isPointedPolyhedron_and_isBounded hne).1 hP).1

/-! ### Vertices, edges and facets of a polyhedron -/

omit [FiniteDimensional ℝ E] in
/-- The vertices of a polyhedron are the faces with one point. -/
theorem isFace_singleton_iff_of_isConvexPolyhedron (hP : TauCeti.IsConvexPolyhedron P) :
    IsFace P {v} ↔ v ∈ P.extremePoints ℝ := by
  rw [← isExtreme_singleton]
  exact ⟨fun h => IsExposed.isExtreme h, fun h =>
    h.isExposed_of_isConvexPolyhedron hP (convex_singleton v)⟩

omit [FiniteDimensional ℝ E] in
theorem finite_extremePoints_of_isConvexPolyhedron (hP : TauCeti.IsConvexPolyhedron P) :
    (P.extremePoints ℝ).Finite :=
  (hP.finite_setOf_isExposed.preimage (f := fun v : E => ({v} : Set E))
    singleton_injective.injOn).subset fun _ hv =>
      (isFace_singleton_iff_of_isConvexPolyhedron hP).2 hv

omit [FiniteDimensional ℝ E] in
theorem finite_facets_of_isConvexPolyhedron (hP : TauCeti.IsConvexPolyhedron P) :
    {H | IsFacet P H}.Finite :=
  hP.finite_setOf_isExposed.subset fun _ h => h.1

omit [FiniteDimensional ℝ E] in
/-- **The edges of the graph of a polyhedron**: two vertices are adjacent if and only if the segment
between them is an extreme subset of the polyhedron. -/
theorem graph_adj_iff_isExtreme (hP : TauCeti.IsConvexPolyhedron P) {u v : P.extremePoints ℝ} :
    (graph P).Adj u v ↔ u ≠ v ∧ IsExtreme ℝ P (segment ℝ (u : E) v) :=
  and_congr_right fun _ => ⟨fun h => IsExposed.isExtreme h, fun h =>
    h.isExposed_of_isConvexPolyhedron hP (convex_segment _ _)⟩

omit [FiniteDimensional ℝ E] in
/-- An increasing edge path is an increasing walk in the graph. -/
theorem IncreasingPath.exists_walk (hP : TauCeti.IsConvexPolyhedron P) {c : E →ₗ[ℝ] ℝ} {k : ℕ}
    (h : IncreasingPath P c k u v) (hu : u ∈ P.extremePoints ℝ) :
    ∃ (hv : v ∈ P.extremePoints ℝ) (p : (graph P).Walk ⟨u, hu⟩ ⟨v, hv⟩),
      p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧
        p.length ≤ k := by
  induction h with
  | refl k u => exact ⟨hu, .nil, SimpleGraph.Walk.isIncreasing_nil, Nat.zero_le k⟩
  | @step k u v w hc he _ ih =>
    have hv := mem_extremePoints_of_isExtreme_segment he
    obtain ⟨hw, p, hp, hpl⟩ := ih hv
    have hadj : (graph P).Adj ⟨u, hu⟩ ⟨v, hv⟩ := (graph_adj_iff_isExtreme hP).2
      ⟨fun h => hc.ne (congrArg (fun x : P.extremePoints ℝ => c x) h), he⟩
    exact ⟨hw, .cons hadj p, SimpleGraph.Walk.isIncreasing_cons_iff.2 ⟨hc, hp⟩,
      Nat.succ_le_succ hpl⟩

/-- **A system with one inequality for each facet.** -/
theorem exists_facet_rows (hP : TauCeti.IsConvexPolyhedron P) :
    ∃ g : {H // IsFacet P H} → (E →ᵃ[ℝ] ℝ), (∀ H, H.1 = {x ∈ P | g H x = 0}) ∧
      (P = {x | x ∈ affineSpan ℝ P ∧ ∀ H, g H x ≤ 0}) ∧
        ∀ H, ∃ w ∈ (affineSpan ℝ P).direction, (g H).linear w ≠ 0 := by
  obtain ⟨l, c, h, h'⟩ := exists_facet_inequalities hP
  let g : {H // IsFacet P H} → (E →ᵃ[ℝ] ℝ) := fun H => (functionalSub (l H) (c H)).toAffineMap
  have hg : ∀ H x, g H x = l H x - c H := fun _ _ => rfl
  have h1 : ∀ H : {H // IsFacet P H}, H.1 = {x ∈ P | g H x = 0} := fun H => by
    conv_lhs => rw [h H]
    simp only [hg, sub_eq_zero]
  refine ⟨g, h1, ?_, fun H => ?_⟩
  · conv_lhs => rw [h']
    simp only [hg, sub_nonpos]
  · obtain ⟨hF, ⟨y, hy⟩, hne, -⟩ := H.2
    obtain ⟨x, hx, hxH⟩ : ∃ x ∈ P, x ∉ H.1 := by
      by_contra! hcon
      exact hne (Subset.antisymm hF.subset hcon)
    refine ⟨x - y, AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hx)
      (subset_affineSpan ℝ P (hF.subset hy)), fun h0 => hxH ?_⟩
    have h2 : (g H).linear (x - y) = g H x - g H y := (g H).linear_apply_vsub x y
    rw [h1 H] at hy ⊢
    exact ⟨hx, by rw [h0, hy.2, sub_zero] at h2; exact h2.symm⟩

/-- **Facets at a vertex**: a vertex of a polyhedron of dimension `d` lies in at least `d` facets
(G. M. Ziegler, *Lectures on Polytopes*, p. 84). -/
theorem affineDim_le_ncard_facets_of_mem_extremePoints (hP : TauCeti.IsConvexPolyhedron P)
    (hv : v ∈ P.extremePoints ℝ) : affineDim P ≤ {H | IsFacet P H ∧ v ∈ H}.ncard := by
  classical
  obtain ⟨g, hg, hPg, -⟩ := exists_facet_rows hP
  have hfin := finite_facets_of_isConvexPolyhedron hP
  have := hfin.to_subtype
  have hfin' : {H | IsFacet P H ∧ v ∈ H}.Finite := hfin.subset fun _ h => h.1
  have := hfin'.fintype
  let W := (affineSpan ℝ P).direction
  let φ : W →ₗ[ℝ] ({H | IsFacet P H ∧ v ∈ H} → ℝ) :=
    LinearMap.pi fun H => (g ⟨H.1, H.2.1⟩).linear.domRestrict W
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, hw⟩ h0
    have hker : ∀ H : {H // IsFacet P H}, g H v = 0 → (g H).linear w = 0 := by
      intro H hH
      have hvH : v ∈ H.1 := by
        rw [hg H]
        exact ⟨hv.1, hH⟩
      exact congrFun h0 ⟨H.1, H.2, hvH⟩
    have hv' : ∀ H, g H v ≤ 0 := fun H => by
      have h := hv.1
      rw [hPg] at h
      exact h.2 H
    have hmem : ∀ w' ∈ W, (∀ H, g H v = 0 → (g H).linear w' = 0) →
        ∃ ε : ℝ, 0 < ε ∧ v + ε • w' ∈ P := by
      intro w' hw' h
      obtain ⟨ε, hε, h1⟩ := TauCeti.exists_pos_smul_add_forall_le g hv' fun H hH => (h H hH).le
      refine ⟨ε, hε, ?_⟩
      rw [hPg, add_comm]
      exact ⟨AffineSubspace.vadd_mem_of_mem_direction (W.smul_mem ε hw')
        (subset_affineSpan ℝ P hv.1), h1⟩
    obtain ⟨ε, hε, h1⟩ := hmem w hw hker
    obtain ⟨δ, hδ, h2⟩ := hmem (-w) (W.neg_mem hw) fun H hH => by
      rw [map_neg, hker H hH, neg_zero]
    have h3 := hv.2 h1 h2 ⟨δ / (ε + δ), ε / (ε + δ), by positivity, by positivity,
      by rw [← add_div, add_comm δ, div_self (by positivity)],
      by
        have h4 : (δ / (ε + δ)) • (v + ε • w) + (ε / (ε + δ)) • (v + δ • -w) =
          (δ / (ε + δ) + ε / (ε + δ)) • v +
            (δ / (ε + δ) * ε - ε / (ε + δ) * δ) • w := by module
        have h5 : δ / (ε + δ) + ε / (ε + δ) = 1 := by
          rw [← add_div, add_comm δ, div_self (by positivity)]
        have h6 : δ / (ε + δ) * ε - ε / (ε + δ) * δ = 0 := by ring
        rw [h4, h5, h6, one_smul, zero_smul, add_zero]⟩
    rw [add_eq_left, smul_eq_zero] at h3
    exact Subtype.ext (h3.resolve_left hε.ne')
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  rwa [affineDim, ← direction_affineSpan]

/-! ### Increasing paths to the top -/

/-- **Paths to the top in terms of facets** (G. Kalai, D. J. Kleitman): let `P` be a polyhedron of
dimension `d`, `c` a linear functional and `v` a vertex. If at most `n` facets of `P` contain a
point `x` with `c v < c x`, then an increasing edge path with at most `stepBound d n` steps leads
from `v` to the top. The functional need not be bounded on `P`. -/
theorem reachesTop_of_ncard_facets_le (hP : TauCeti.IsConvexPolyhedron P) (c : E →ₗ[ℝ] ℝ)
    (hv : v ∈ P.extremePoints ℝ) {n : ℕ}
    (hn : {H | IsFacet P H ∧ ∃ x ∈ H, c v < c x}.ncard ≤ n) :
    ReachesTop P c (stepBound (affineDim P) n) v := by
  classical
  obtain ⟨g, hg, hPg, hne⟩ := exists_facet_rows hP
  have hfin := finite_facets_of_isConvexPolyhedron hP
  have := hfin.fintype
  have hrow : P = rowPolyhedron (affineSpan ℝ P) g Finset.univ := by
    conv_lhs => rw [hPg]
    ext x
    simp [rowPolyhedron]
  have h := stepsSuffice_stepBound g c (affineDim P) n (affineSpan ℝ P) Finset.univ
    (by rw [direction_affineSpan, affineDim]) (fun H _ => hne H) v
  rw [← hrow] at h
  refine h hv (le_trans ?_ hn)
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    (hfin.subset fun _ h => h.1)
  intro H hH
  obtain ⟨-, x, hx, hcx, h0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hH)
  exact ⟨H.2, x, by rw [hg H]; exact ⟨hx, h0⟩, hcx⟩

omit [FiniteDimensional ℝ E] in
/-- If the functional is bounded above, then the path to the top ends at a vertex. -/
theorem ReachesTop.exists_isIncreasing_walk (hP : TauCeti.IsConvexPolyhedron P) {c : E →ₗ[ℝ] ℝ}
    (hc : BddAbove (c '' P)) {k : ℕ} (v : P.extremePoints ℝ) (h : ReachesTop P c k v) :
    ∃ m : P.extremePoints ℝ, (∀ x ∈ P, c x ≤ c m) ∧
      ∃ p : (graph P).Walk v m, p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧
        p.length ≤ k := by
  have key : ∃ w, IncreasingPath P c k v w ∧ ∀ x ∈ P, c x ≤ c w := by
    have hv := v.2
    generalize (v : E) = u at h hv
    induction h with
    | top k h => exact ⟨_, .refl _ _, h⟩
    | @ray k u w hcw he =>
      obtain ⟨M, hM⟩ := hc
      have h1 : 0 ≤ (M - c u + 1) / c w := by
        have := hM (mem_image_of_mem c hv.1)
        exact div_nonneg (by linarith) hcw.le
      have h2 := hM (mem_image_of_mem c (he.subset ⟨_, h1, rfl⟩))
      simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hcw.ne'] at h2
      linarith
    | step hcu he _ ih =>
      obtain ⟨w, hw, hmax⟩ := ih (mem_extremePoints_of_isExtreme_segment he)
      exact ⟨w, .step hcu he hw, hmax⟩
  obtain ⟨w, hw, hmax⟩ := key
  obtain ⟨hw', p, hp⟩ := hw.exists_walk hP v.2
  exact ⟨⟨w, hw'⟩, hmax, p, hp⟩

/-- **Increasing paths to the top** (G. Kalai, D. J. Kleitman). Let `P` be a polyhedron of dimension
`d`, `c` a linear functional that is bounded above on `P`, and `v` a vertex. If at most `n` facets
contain a point `x` with `c v < c x`, then an increasing walk with at most `stepBound d n` steps
leads from `v` to a vertex at which `c` is maximal on `P`. -/
theorem exists_isIncreasing_walk (hP : TauCeti.IsConvexPolyhedron P) {c : E →ₗ[ℝ] ℝ}
    (hc : BddAbove (c '' P)) (v : P.extremePoints ℝ) {n : ℕ}
    (hn : {H | IsFacet P H ∧ ∃ x ∈ H, c v < c x}.ncard ≤ n) :
    ∃ m : P.extremePoints ℝ, (∀ x ∈ P, c x ≤ c m) ∧ ∃ p : (graph P).Walk v m,
      p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧ p.length ≤ stepBound (affineDim P) n :=
  (reachesTop_of_ncard_facets_le hP c v.2 hn).exists_isIncreasing_walk hP hc

omit [FiniteDimensional ℝ E] in
/-- A linear functional that is maximal on the polyhedron at a given vertex only. -/
theorem exists_strict_max_of_isConvexPolyhedron (hP : TauCeti.IsConvexPolyhedron P)
    (hv : v ∈ P.extremePoints ℝ) : ∃ l : StrongDual ℝ E, ∀ x ∈ P, x ≠ v → l x < l v := by
  obtain ⟨l, hl⟩ := (isFace_singleton_iff_of_isConvexPolyhedron hP).2 hv ⟨v, rfl⟩
  have hv' : v ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ mem_singleton v
  refine ⟨l, fun x hx hne => (hv'.2 x hx).lt_of_ne fun h => hne ?_⟩
  have : x ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := ⟨hx, fun y hy => h ▸ hv'.2 y hy⟩
  rw [← hl] at this
  exact this

/-- Between two vertices of a polyhedron of dimension `d` with at most `n` facets there is a walk
with at most `stepBound d n` steps. -/
theorem exists_walk_length_le_stepBound (hP : TauCeti.IsConvexPolyhedron P)
    (u v : P.extremePoints ℝ) {n : ℕ} (hn : {H | IsFacet P H}.ncard ≤ n) :
    ∃ p : (graph P).Walk u v, p.length ≤ stepBound (affineDim P) n := by
  obtain ⟨l, hl⟩ := exists_strict_max_of_isConvexPolyhedron hP v.2
  have hle : ∀ x ∈ P, l x ≤ l v := fun x hx => by
    rcases eq_or_ne x v with rfl | h
    · exact le_rfl
    · exact (hl x hx h).le
  obtain ⟨m, hm, p, -, hp⟩ := exists_isIncreasing_walk hP (c := l.toLinearMap)
    ⟨l v, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ u
    ((ncard_le_ncard (sep_subset _ _) (finite_facets_of_isConvexPolyhedron hP)).trans hn)
  obtain rfl : m = v := by
    by_contra h
    exact (hl m m.2.1 fun h' => h (Subtype.ext h')).not_ge (hm v v.2.1)
  exact ⟨p, hp⟩

/-- **The graph of a pointed polyhedron is connected.** -/
theorem connected_graph_of_isPointedPolyhedron (hP : IsPointedPolyhedron P) :
    (graph P).Connected := by
  have : Nonempty (P.extremePoints ℝ) := hP.nonempty_extremePoints.to_subtype
  exact ⟨fun u v => ⟨(exists_walk_length_le_stepBound hP.1 u v le_rfl).choose⟩⟩

/-- A bound for the distances in the graph of a polyhedron. -/
theorem dist_graph_le_stepBound (hP : TauCeti.IsConvexPolyhedron P) (u v : P.extremePoints ℝ)
    {n : ℕ} (hn : {H | IsFacet P H}.ncard ≤ n) :
    (graph P).dist u v ≤ stepBound (affineDim P) n := by
  obtain ⟨p, hp⟩ := exists_walk_length_le_stepBound hP u v hn
  exact (SimpleGraph.dist_le p).trans hp

end TopComb.Polytopes
