module

public import TopComb.Polytopes.GraphDiameter
public import TopComb.Polytopes.PointedPolyhedra
public import TopComb.Polytopes.StepBoundEstimates

/-!
# Diameters and increasing paths of pointed polyhedra

* `TopComb.Polytopes.IsInGeneralPosition P c`: the linear functional `c` separates the vertices of
  the polyhedron `P`, and it is not constant on an unbounded edge. If `c` is bounded above, then its
  maximum is attained at exactly one point, and this point is a vertex
  (`TopComb.Polytopes.IsInGeneralPosition.exists_max`).
* `TopComb.Polytopes.exists_isInGeneralPosition`: for every vertex `u` some functional in general
  position is maximal at `u`.
* `TopComb.Polytopes.maxDiamPolyhedron d n`: the largest diameter `Δ_u(d, n)` of the graph of a
  pointed polyhedron of dimension `d` with at most `n` facets, attained for `d ≤ n`
  (`TopComb.Polytopes.isGreatest_maxDiamPolyhedron`). It is a bound for the polyhedra in every space
  (`TopComb.Polytopes.diam_graph_le_maxDiamPolyhedron`).
* `TopComb.Polytopes.maxIncreasingPolyhedron d n`: the smallest number `H_u(d, n)` such that for
  every pointed polyhedron of dimension `d` with at most `n` facets, every functional in general
  position that is bounded above and every vertex there is an increasing walk with at most
  `H_u(d, n)` steps to the top; `TopComb.Polytopes.maxIncreasingPolytope d n` is the number
  `H(d, n)` for polytopes.
* `TopComb.Polytopes.maxDiam_le_maxDiamPolyhedron`,
  `TopComb.Polytopes.maxDiamPolyhedron_le_maxIncreasingPolyhedron`,
  `TopComb.Polytopes.maxIncreasingPolyhedron_le_stepBound`: **the inequalities**
  `Δ(d, n) ≤ Δ_u(d, n) ≤ H_u(d, n) ≤ stepBound d n`.

## References

* G. Kalai, D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of polyhedra*,
  Bull. Amer. Math. Soc. 26 (1992), 315–316.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.3.
-/

@[expose] public section

open Set Convex Module Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {c : E →ₗ[ℝ] ℝ} {u v : E}

/-! ### Functionals in general position -/

/-- **A linear functional in general position** with respect to a polyhedron: it has different
values at different vertices, and it is not constant on an unbounded edge. -/
structure IsInGeneralPosition (P : Set E) (c : E →ₗ[ℝ] ℝ) : Prop where
  /-- The functional separates the vertices. -/
  injOn : InjOn c (P.extremePoints ℝ)
  /-- The functional is not constant on an unbounded edge. -/
  ne_zero : ∀ u w : E, w ≠ 0 → IsExtreme ℝ P ((fun t : ℝ => u + t • w) '' Ici 0) → c w ≠ 0

/-- A ray is not bounded. -/
theorem not_isBounded_ray {w : E} (hw : w ≠ 0) :
    ¬Bornology.IsBounded ((fun t : ℝ => u + t • w) '' Ici 0) := by
  intro h
  obtain ⟨R, hR⟩ := h.exists_norm_le
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ ⟨0, self_mem_Ici, rfl⟩)
  have h1 := hR _ ⟨(R + ‖u‖ + 1) / ‖w‖, mem_Ici.2 (by positivity), rfl⟩
  have h2 := norm_sub_le (u + ((R + ‖u‖ + 1) / ‖w‖) • w) u
  dsimp only at h1
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hw'.ne'] at h2
  linarith

/-- For a bounded set general position means that the functional separates the vertices. -/
theorem isInGeneralPosition_iff_of_isBounded (hP : Bornology.IsBounded P) :
    IsInGeneralPosition P c ↔ InjOn c (P.extremePoints ℝ) :=
  ⟨fun h => h.injOn, fun h => ⟨h, fun _ _ hw he =>
    (not_isBounded_ray hw (hP.subset he.subset)).elim⟩⟩

variable [FiniteDimensional ℝ E]

/-- **The top is unique**: let `c` be in general position with respect to a pointed polyhedron and
bounded above on it. Then `c` attains its maximum at exactly one point, and this point is a vertex
(G. M. Ziegler, *Lectures on Polytopes*, p. 86). -/
theorem IsInGeneralPosition.exists_max (hP : IsPointedPolyhedron P) (h : IsInGeneralPosition P c)
    (hc : BddAbove (c '' P)) : ∃ m ∈ P.extremePoints ℝ, ∀ x ∈ P, x ≠ m → c x < c m := by
  obtain ⟨v, hv⟩ := hP.nonempty_extremePoints
  obtain ⟨⟨m, hm⟩, hmax, -⟩ := exists_isIncreasing_walk hP.1 hc ⟨v, hv⟩ le_rfl
  refine ⟨m, hm, fun x hx hxm => (hmax x hx).lt_of_ne fun hxc => ?_⟩
  dsimp only at hmax hxc
  -- the face of the maximal points
  let F : Set E := {x ∈ P | ∀ y ∈ P, c y ≤ c x}
  have hF : IsFace P F := fun _ => ⟨c.toContinuousLinearMap, rfl⟩
  have hFe : IsExtreme ℝ P F := IsExposed.isExtreme hF
  have hFc : ∀ y ∈ F, c y = c m := fun y hy => (hmax y hy.1).antisymm (hy.2 m hm.1)
  have hFP : TauCeti.IsConvexPolyhedron F := hFe.isConvexPolyhedron hP.1 (hF.convex hP.1.convex)
  have hmF : m ∈ F := ⟨hm.1, hmax⟩
  have hxF : x ∈ F := ⟨hx, fun y hy => (hmax y hy).trans_eq hxc.symm⟩
  have hmF' : m ∈ F.extremePoints ℝ := by
    rw [hFe.extremePoints_eq]
    exact ⟨hmF, hm⟩
  obtain ⟨l, hl⟩ := exists_strict_max_of_isConvexPolyhedron hFP hmF'
  have hpath := reachesTop_of_ncard_facets_le hFP (-l.toLinearMap) hmF' le_rfl
  generalize stepBound _ _ = k at hpath
  cases hpath with
  | top _ h' =>
    have h1 : -(l x) ≤ -(l m) := h' x hxF
    exact (hl x hxF hxm).not_ge (neg_le_neg_iff.1 h1)
  | ray k hw he =>
    rename_i w
    refine h.ne_zero m w (fun h0 => ?_) (hFe.trans he) ?_
    · rw [h0, map_zero] at hw
      exact hw.false
    · have h1 := hFc _ (he.subset ⟨1, zero_le_one, rfl⟩)
      simpa using h1
  | step hw he _ =>
    rename_i w _
    have hwF := mem_extremePoints_of_isExtreme_segment he
    have hwP := hFe.extremePoints_subset_extremePoints hwF
    rw [h.injOn hwP hm (hFc w hwF.1)] at hw
    exact hw.false

/-- **Functionals in general position with a given top**: for every vertex `u` of a polyhedron there
is a linear functional in general position that is maximal at `u`. -/
theorem exists_isInGeneralPosition (hP : TauCeti.IsConvexPolyhedron P)
    (hu : u ∈ P.extremePoints ℝ) :
    ∃ c : E →ₗ[ℝ] ℝ, IsInGeneralPosition P c ∧ ∀ x ∈ P, c x ≤ c u := by
  obtain ⟨V, Y, hVY⟩ := isVPolyhedron_iff_isConvexPolyhedron.2 hP
  obtain ⟨l, hl⟩ := exists_strict_max_of_isConvexPolyhedron hP hu
  have hVP : ∀ p ∈ V, p ∈ P := fun p hp => by
    rw [hVY]
    exact ⟨p, subset_convexHull ℝ _ hp, 0, zero_mem _, add_zero p⟩
  have hYP : ∀ y ∈ Y, u + y ∈ P := fun y hy => by
    have h := hu.1
    rw [hVY] at h ⊢
    obtain ⟨p, hp, z, hz, rfl⟩ := h
    exact ⟨p, hp, z + y, add_mem hz (Submodule.subset_span hy), (add_assoc p z y).symm⟩
  -- the finitely many vectors on which the functional must not vanish
  let R : Set (Set E) := {F | (Convex ℝ F ∧ IsExtreme ℝ P F) ∧ F.Nontrivial}
  have hRfin : R.Finite := hP.finite_setOf_convex_isExtreme.subset fun _ h => h.1
  have := hRfin.to_subtype
  have := (finite_extremePoints_of_isConvexPolyhedron hP).to_subtype
  let I := {p : P.extremePoints ℝ × P.extremePoints ℝ // p.1 ≠ p.2} ⊕ R
  choose a ha b hb hab using fun F : R => F.2.2
  let d : I → E := Sum.elim (fun p => (p.1.1 : E) - p.1.2) fun F => a F - b F
  have hd : ∀ i, d i ≠ 0 := by
    rintro (p | F)
    · exact sub_ne_zero.2 fun h => p.2 (Subtype.ext h)
    · exact sub_ne_zero.2 (hab F)
  obtain ⟨h, hh⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  have hcont : ∀ x : E, Continuous fun t : ℝ => l x + t * h x := fun x => by fun_prop
  have h1 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), l (d i) + t * h (d i) ≠ 0 := by
    intro i
    rcases eq_or_ne (l (d i)) 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h0, zero_add]
      exact mul_ne_zero (ne_of_gt ht) (hh i)
    · refine nhdsWithin_le_nhds ((hcont (d i)).continuousAt.eventually_ne ?_)
      simpa using h0
  have h2 : ∀ y ∈ Y, ∀ᶠ t in 𝓝[>] (0 : ℝ), l y + t * h y ≤ 0 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact .of_forall fun t => by simp
    · have h3 := hl _ (hYP y hy) fun h => hy0 (add_eq_left.1 h)
      rw [map_add, add_lt_iff_neg_left] at h3
      refine nhdsWithin_le_nhds (((hcont y).continuousAt.eventually_lt continuousAt_const ?_).mono
        fun _ h => h.le)
      simpa using h3
  have h3 : ∀ p ∈ V, ∀ᶠ t in 𝓝[>] (0 : ℝ), l p + t * h p ≤ l u + t * h u := by
    intro p hp
    rcases eq_or_ne p u with rfl | hpu
    · exact .of_forall fun t => le_rfl
    · refine nhdsWithin_le_nhds (((hcont p).continuousAt.eventually_lt (hcont u).continuousAt
        ?_).mono fun _ h => h.le)
      simpa using hl p (hVP p hp) hpu
  obtain ⟨t, ht1, ht2, ht3⟩ := ((eventually_all.2 h1).and (((Finset.eventually_all Y).2 h2).and
    ((Finset.eventually_all V).2 h3))).exists
  refine ⟨l.toLinearMap + t • h, ⟨fun p hp q hq hpq => ?_, fun p w hw he h0 => ?_⟩, fun x hx => ?_⟩
  · by_contra hne
    refine ht1 (.inl ⟨(⟨p, hp⟩, ⟨q, hq⟩), fun h => hne (congrArg Subtype.val h)⟩) ?_
    have : (l.toLinearMap + t • h) (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact this
  · have hconv : Convex ℝ ((fun t : ℝ => p + t • w) '' Ici 0) := by
      have h5 := ((convex_Ici (0 : ℝ)).linear_image (LinearMap.toSpanSingleton ℝ E w)).translate p
      rwa [image_image] at h5
    have hF : (fun t : ℝ => p + t • w) '' Ici 0 ∈ R := by
      refine ⟨⟨hconv, he⟩, p + (0 : ℝ) • w, ⟨0, self_mem_Ici, rfl⟩, p + (1 : ℝ) • w,
        ⟨1, zero_le_one, rfl⟩, fun h => hw ?_⟩
      simpa using h
    obtain ⟨r, -, hr⟩ := ha ⟨_, hF⟩
    obtain ⟨s, -, hs⟩ := hb ⟨_, hF⟩
    refine ht1 (.inr ⟨_, hF⟩) ?_
    have h4 : d (.inr ⟨_, hF⟩) = (r - s) • w := by
      change a ⟨_, hF⟩ - b ⟨_, hF⟩ = _
      rw [← hr, ← hs]
      module
    have : (l.toLinearMap + t • h) (d (.inr ⟨_, hF⟩)) = 0 := by rw [h4, map_smul, h0, smul_zero]
    exact this
  · have hV : ∀ p ∈ convexHull ℝ (V : Set E),
        (l.toLinearMap + t • h) p ≤ (l.toLinearMap + t • h) u := by
      intro p hp
      exact convexHull_min (fun q hq => ht3 q hq)
        (convex_halfSpace_le (l.toLinearMap + t • h).isLinear _) hp
    have hY : ∀ z ∈ PointedCone.hull ℝ (Y : Set E), (l.toLinearMap + t • h) z ≤ 0 := by
      intro z hz
      refine Submodule.span_induction (fun y hy => ht2 y hy) (by simp) ?_ ?_ hz
      · intro y y' _ _ hy hy'
        rw [map_add]
        exact add_nonpos hy hy'
      · rintro ⟨r, hr⟩ y - hy
        change (l.toLinearMap + t • h) (r • y) ≤ 0
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hr hy
    rw [hVY] at hx
    obtain ⟨p, hp, z, hz, rfl⟩ := hx
    rw [map_add]
    linarith [hV p hp, hY z hz]

/-! ### The largest diameter of a pointed polyhedron -/

/-- Distances in the graph of a pointed polyhedron are at most the diameter. -/
theorem dist_le_diam_of_isPointedPolyhedron (hP : IsPointedPolyhedron P)
    (u v : P.extremePoints ℝ) : (graph P).dist u v ≤ (graph P).diam := by
  have := (finite_extremePoints_of_isConvexPolyhedron hP.1).to_subtype
  have : Nonempty (P.extremePoints ℝ) := ⟨u⟩
  exact SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.1 (connected_graph_of_isPointedPolyhedron hP))

/-- The diameter of the graph of a pointed polyhedron is the smallest bound for the distances. -/
theorem diam_graph_le_iff_of_isPointedPolyhedron (hP : IsPointedPolyhedron P) {k : ℕ} :
    (graph P).diam ≤ k ↔ ∀ u v, (graph P).dist u v ≤ k := by
  refine ⟨fun h u v => (dist_le_diam_of_isPointedPolyhedron hP u v).trans h, fun h => ?_⟩
  have := (finite_extremePoints_of_isConvexPolyhedron hP.1).to_subtype
  have : Nonempty (P.extremePoints ℝ) := hP.nonempty_extremePoints.to_subtype
  obtain ⟨u, v, huv⟩ := (graph P).exists_dist_eq_diam
  exact huv ▸ h u v

/-- The diameters of the graphs of the pointed polyhedra of dimension `d` in `ℝ^d` with at most `n`
facets. -/
def polyhedronDiameters (d n : ℕ) : Set ℕ :=
  {k | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPointedPolyhedron P ∧ affineDim P = d ∧
    {H | IsFacet P H}.ncard ≤ n ∧ (graph P).diam = k}

/-- **The largest diameter** `Δ_u(d, n)` of the graph of a pointed polyhedron of dimension `d` with
at most `n` facets. The value is `0` if there is no such polyhedron. -/
noncomputable def maxDiamPolyhedron (d n : ℕ) : ℕ := sSup (polyhedronDiameters d n)

theorem bddAbove_polyhedronDiameters (d n : ℕ) : BddAbove (polyhedronDiameters d n) := by
  refine ⟨stepBound d n, ?_⟩
  rintro _ ⟨P, hP, hd, hn, rfl⟩
  refine (diam_graph_le_iff_of_isPointedPolyhedron hP).2 fun u v => ?_
  exact (dist_graph_le_stepBound hP.1 u v hn).trans_eq (by rw [hd])

/-- `maxDiamPolyhedron d n` is the smallest bound for the diameters of the graphs of the pointed
polyhedra in `ℝ^d`. -/
theorem maxDiamPolyhedron_le_iff {d n k : ℕ} :
    maxDiamPolyhedron d n ≤ k ↔ ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsPointedPolyhedron P →
      affineDim P = d → {H | IsFacet P H}.ncard ≤ n → (graph P).diam ≤ k := by
  constructor
  · intro h P hP hd hn
    exact (le_csSup (bddAbove_polyhedronDiameters d n) ⟨P, hP, hd, hn, rfl⟩).trans h
  · intro h
    refine csSup_le' ?_
    rintro _ ⟨P, hP, hd, hn, rfl⟩
    exact h P hP hd hn

/-- **Polytopes are pointed polyhedra**: `Δ(d, n) ≤ Δ_u(d, n)`. -/
theorem maxDiam_le_maxDiamPolyhedron (d n : ℕ) : maxDiam d n ≤ maxDiamPolyhedron d n := by
  refine maxDiam_le_iff.2 fun P hP hd hn => ?_
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ((diam_graph_le_iff hP (k := 0)).2 fun u => absurd u.2.1 (notMem_empty _)).trans
      (Nat.zero_le _)
  · exact le_csSup (bddAbove_polyhedronDiameters d n)
      ⟨P, isPointedPolyhedron_of_isPolytope hP hne, hd, hn, rfl⟩

/-- The function `Δ_u(d, ·)` is monotone in the number of facets. -/
theorem maxDiamPolyhedron_mono (d : ℕ) : Monotone (maxDiamPolyhedron d) := fun _ _ hmn =>
  maxDiamPolyhedron_le_iff.2 fun _ hP hd hm =>
    maxDiamPolyhedron_le_iff.1 le_rfl _ hP hd (hm.trans hmn)

/-! ### Existence -/

/-- A polyhedron that is given by finitely many inequalities in an affine subspace has at most as
many facets as inequalities. -/
theorem ncard_facets_le_card {ι : Type*} [Finite ι] {g : ι → (E →ᴬ[ℝ] ℝ)} {A : AffineSubspace ℝ E}
    (hP : P = {x | x ∈ A ∧ ∀ i, g i x ≤ 0}) : {H | IsFacet P H}.ncard ≤ Nat.card ι := by
  have h : {H | IsFacet P H} ⊆ range fun i => {x ∈ P | g i x = 0} := by
    intro H hH
    obtain ⟨i, hi⟩ := exists_inequality_of_isFacet hP hH
    exact ⟨i, hi.symm⟩
  refine (ncard_le_ncard h (finite_range _)).trans ?_
  rw [← image_univ]
  exact (ncard_image_le finite_univ).trans_eq (ncard_univ ι)

/-- **The orthant** `{x | 0 ≤ x i for all i}` in `ℝ^d` is a pointed polyhedron of dimension `d` with
at most `d` facets. -/
theorem polyhedronDiameters_nonempty {d n : ℕ} (hn : d ≤ n) :
    (polyhedronDiameters d n).Nonempty := by
  let g : Fin d → (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ) := fun i =>
    functionalSub (-EuclideanSpace.proj i) 0
  have hg : ∀ i x, g i x = -x i := fun i x => by
    change -x i - 0 = -x i
    rw [sub_zero]
  let P : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, g i x ≤ 0}
  have hPeq : P = {x | x ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) ∧ ∀ i, g i x ≤ 0} := by
    ext x
    simp [P]
  have hmem : ∀ x, x ∈ P ↔ ∀ i, 0 ≤ x i := fun x =>
    forall_congr' fun i => by rw [hg, neg_nonpos]
  refine ⟨_, P, ⟨TauCeti.isConvexPolyhedron_setOf_forall g, 0, (hmem 0).2 fun i => le_rfl, ?_⟩,
    ?_, ?_, rfl⟩
  · rintro y hy z hz ⟨a, b, ha, hb, -, h⟩
    ext i
    have h1 : a * y i + b * z i = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w i) h
    have h2 := (hmem y).1 hy i
    have h3 := mul_nonneg hb.le ((hmem z).1 hz i)
    have h4 : a * y i = 0 := le_antisymm (by linarith) (mul_nonneg ha.le h2)
    exact (mul_eq_zero.1 h4).resolve_left ha.ne'
  · have h := affineSpan_eq_of_strict hPeq
      ⟨WithLp.toLp 2 fun _ => 1, AffineSubspace.mem_top _ _ _, fun i => by
        rw [hg]
        simp⟩
    rw [affineDim, ← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin]
  · refine (ncard_facets_le_card hPeq).trans ?_
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **`maxDiamPolyhedron d n` is the largest diameter**, for `d ≤ n`. -/
theorem isGreatest_maxDiamPolyhedron {d n : ℕ} (hn : d ≤ n) :
    IsGreatest (polyhedronDiameters d n) (maxDiamPolyhedron d n) :=
  ⟨Nat.sSup_mem (polyhedronDiameters_nonempty hn) (bddAbove_polyhedronDiameters d n),
    fun _ hk => le_csSup (bddAbove_polyhedronDiameters d n) hk⟩

/-! ### Polyhedra in other spaces -/

section Preimage

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {ψ : E' →ᵃ[ℝ] E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Vertices and injective affine maps. -/
theorem mem_extremePoints_preimage_iff (hψ : Function.Injective ψ) (hP : P ⊆ range ψ) {x : E'} :
    x ∈ (ψ ⁻¹' P).extremePoints ℝ ↔ ψ x ∈ P.extremePoints ℝ := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    intro y hy z hz hyz
    obtain ⟨y, rfl⟩ := hP hy
    obtain ⟨z, rfl⟩ := hP hz
    obtain ⟨a, b, ha, hb, hab, h'⟩ := hyz
    rw [← Convex.combo_affine_apply hab] at h'
    exact congrArg ψ (h hy hz ⟨a, b, ha, hb, hab, hψ h'⟩)
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
    exact hψ (h hy hz ⟨a, b, ha, hb, hab, (Convex.combo_affine_apply hab).symm⟩)

/-- An injective affine map whose range contains `P` induces an isomorphism of the graphs. -/
noncomputable def graphPreimageIso (hψ : Function.Injective ψ) (hP : P ⊆ range ψ) :
    graph (ψ ⁻¹' P) ≃g graph P where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨ψ x, (mem_extremePoints_preimage_iff hψ hP).1 x.2⟩) <| by
    refine ⟨fun x y h => Subtype.ext (hψ (congrArg Subtype.val h)), fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := hP hy.1
    exact ⟨⟨x, (mem_extremePoints_preimage_iff hψ hP).2 hy⟩, rfl⟩
  map_rel_iff' {x y} := by
    have h1 : ((⟨ψ x, (mem_extremePoints_preimage_iff hψ hP).1 x.2⟩ : P.extremePoints ℝ) ≠
        ⟨ψ y, (mem_extremePoints_preimage_iff hψ hP).1 y.2⟩) ↔ x ≠ y :=
      not_congr ⟨fun h => Subtype.ext (hψ (congrArg Subtype.val h)), fun h => by rw [h]⟩
    have h2 : ψ ⁻¹' segment ℝ (ψ x) (ψ y) = segment ℝ (x : E') y := by
      rw [← image_segment, preimage_image_eq _ hψ]
    refine and_congr h1 ⟨fun h => ?_, fun h => ?_⟩
    · have h3 := (isFace_preimage_iff hψ hP h.subset).2 h
      change IsFace _ (ψ ⁻¹' segment ℝ (ψ x) (ψ y)) at h3
      rwa [h2] at h3
    · change IsFace P (segment ℝ (ψ x) (ψ y))
      refine (isFace_preimage_iff hψ hP ?_).1 (h2.symm ▸ h)
      rw [← image_segment]
      exact image_subset_iff.2 h.subset

/-- The preimage of `P` under an injective affine map whose range contains `P` has at most as many
facets as `P`. -/
theorem ncard_facets_preimage_le (hP' : TauCeti.IsConvexPolyhedron P) (hψ : Function.Injective ψ)
    (hP : P ⊆ range ψ) : {H | IsFacet (ψ ⁻¹' P) H}.ncard ≤ {H | IsFacet P H}.ncard := by
  refine ncard_le_ncard_of_injOn (fun H => ψ '' H) ?_ hψ.image_injective.injOn
    (finite_facets_of_isConvexPolyhedron hP')
  rintro H ⟨hH, hne, hHP, hdim⟩
  have hsub : ψ '' H ⊆ P := image_subset_iff.2 hH.subset
  have hpre : ψ ⁻¹' (ψ '' H) = H := preimage_image_eq _ hψ
  refine ⟨(isFace_preimage_iff hψ hP hsub).1 (hpre.symm ▸ hH), hne.image ψ, fun h => hHP ?_, ?_⟩
  · rw [← hpre, h]
  · have h1 := affineDim_preimage hψ (hsub.trans hP)
    rw [hpre] at h1
    rw [← h1, hdim, affineDim_preimage hψ hP]

end Preimage

/-- **`maxDiamPolyhedron d n` is a bound for all pointed polyhedra** of dimension `d` with at most
`n` facets, in every space. -/
theorem diam_graph_le_maxDiamPolyhedron (hP : IsPointedPolyhedron P) {n : ℕ}
    (hn : {H | IsFacet P H}.ncard ≤ n) : (graph P).diam ≤ maxDiamPolyhedron (affineDim P) n := by
  obtain ⟨v, hv⟩ := hP.nonempty_extremePoints
  let L : EuclideanSpace ℝ (Fin (affineDim P)) ≃ₗ[ℝ] vectorSpan ℝ P :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, affineDim])
  let ψ : EuclideanSpace ℝ (Fin (affineDim P)) →ᵃ[ℝ] E :=
    ((vectorSpan ℝ P).subtype ∘ₗ L.toLinearMap).toAffineMap + AffineMap.const ℝ _ v
  have hψv : ∀ y, ψ y = (L y : E) + v := fun y => rfl
  have hψ : Function.Injective ψ := fun a b h => by
    rw [hψv, hψv, add_left_inj] at h
    exact L.injective (Subtype.ext h)
  have hrange : P ⊆ range ψ := fun x hx => by
    refine ⟨L.symm ⟨x - v, vsub_mem_vectorSpan ℝ hx hv.1⟩, ?_⟩
    rw [hψv, L.apply_symm_apply, sub_add_cancel]
  let ψ' : EuclideanSpace ℝ (Fin (affineDim P)) →ᴬ[ℝ] E := ⟨ψ, ψ.continuous_of_finiteDimensional⟩
  obtain ⟨x, hx⟩ := hrange hv.1
  have hpt : IsPointedPolyhedron (ψ ⁻¹' P) :=
    ⟨hP.1.preimage ψ', x, (mem_extremePoints_preimage_iff hψ hrange).2 (hx.symm ▸ hv)⟩
  have h := maxDiamPolyhedron_le_iff.1 le_rfl _ hpt (affineDim_preimage hψ hrange)
    ((ncard_facets_preimage_le hP.1 hψ hrange).trans hn)
  refine (diam_graph_le_iff_of_isPointedPolyhedron hP).2 fun u v => ?_
  rw [← SimpleGraph.Iso.dist_eq (graphPreimageIso hψ hrange).symm]
  exact (dist_le_diam_of_isPointedPolyhedron hpt _ _).trans h

/-! ### Increasing paths -/

/-- The numbers of steps that suffice for all pointed polyhedra of dimension `d` in `ℝ^d` with at
most `n` facets that satisfy the condition `B`, for all functionals in general position that are
bounded above on the polyhedron, and all vertices. -/
def increasingBounds {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)) → Prop) (n : ℕ) : Set ℕ :=
  {k | ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsPointedPolyhedron P → B P → affineDim P = d →
    {H | IsFacet P H}.ncard ≤ n → ∀ c : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, IsInGeneralPosition P c →
      BddAbove (c '' P) → ∀ v : P.extremePoints ℝ, ∃ m : P.extremePoints ℝ, (∀ x ∈ P, c x ≤ c m) ∧
        ∃ p : (graph P).Walk v m, p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧ p.length ≤ k}

/-- **The number `H_u(d, n)`**: the smallest number of steps that suffices for increasing walks to
the top on all pointed polyhedra of dimension `d` with at most `n` facets. -/
noncomputable def maxIncreasingPolyhedron (d n : ℕ) : ℕ :=
  sInf (increasingBounds (d := d) (fun _ => True) n)

/-- **The number `H(d, n)`**: the smallest number of steps that suffices for increasing walks to the
top on all polytopes of dimension `d` with at most `n` facets. -/
noncomputable def maxIncreasingPolytope (d n : ℕ) : ℕ :=
  sInf (increasingBounds (d := d) IsPolytope n)

theorem stepBound_mem_increasingBounds {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)) → Prop) (n : ℕ) :
    stepBound d n ∈ increasingBounds B n := by
  intro P hP _ hd hn c _ hbdd v
  have h := exists_isIncreasing_walk hP.1 hbdd v (n := n)
    ((ncard_le_ncard (sep_subset _ _) (finite_facets_of_isConvexPolyhedron hP.1)).trans hn)
  rwa [hd] at h

theorem maxIncreasingPolyhedron_mem (d n : ℕ) :
    maxIncreasingPolyhedron d n ∈ increasingBounds (d := d) (fun _ => True) n :=
  Nat.sInf_mem ⟨_, stepBound_mem_increasingBounds _ n⟩

theorem maxIncreasingPolytope_mem (d n : ℕ) :
    maxIncreasingPolytope d n ∈ increasingBounds (d := d) IsPolytope n :=
  Nat.sInf_mem ⟨_, stepBound_mem_increasingBounds _ n⟩

/-- **The recursive bound** for `H_u(d, n)`. -/
theorem maxIncreasingPolyhedron_le_stepBound (d n : ℕ) :
    maxIncreasingPolyhedron d n ≤ stepBound d n := Nat.sInf_le (stepBound_mem_increasingBounds _ n)

/-- `H(d, n) ≤ H_u(d, n)`. -/
theorem maxIncreasingPolytope_le_maxIncreasingPolyhedron (d n : ℕ) :
    maxIncreasingPolytope d n ≤ maxIncreasingPolyhedron d n :=
  Nat.sInf_le fun P hP _ => maxIncreasingPolyhedron_mem d n P hP trivial

/-- **Increasing paths bound the diameter**: `Δ_u(d, n) ≤ H_u(d, n)`. -/
theorem maxDiamPolyhedron_le_maxIncreasingPolyhedron (d n : ℕ) :
    maxDiamPolyhedron d n ≤ maxIncreasingPolyhedron d n := by
  refine maxDiamPolyhedron_le_iff.2 fun P hP hd hn =>
    (diam_graph_le_iff_of_isPointedPolyhedron hP).2 fun v u => ?_
  obtain ⟨c, hc, hmax⟩ := exists_isInGeneralPosition hP.1 u.2
  obtain ⟨m, hm, p, -, hp⟩ := maxIncreasingPolyhedron_mem d n P hP trivial hd hn c hc
    ⟨c u, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩ v
  obtain rfl : m = u := Subtype.ext
    (hc.injOn m.2 u.2 ((hmax m m.2.1).antisymm (hm u u.2.1)))
  exact (SimpleGraph.dist_le p).trans hp

theorem maxDiamPolyhedron_le_stepBound (d n : ℕ) : maxDiamPolyhedron d n ≤ stepBound d n :=
  (maxDiamPolyhedron_le_maxIncreasingPolyhedron d n).trans
    (maxIncreasingPolyhedron_le_stepBound d n)

end TopComb.Polytopes
