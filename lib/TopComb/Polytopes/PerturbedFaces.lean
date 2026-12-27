module

public import Mathlib.Analysis.Convex.Caratheodory
public import TopComb.Polytopes.Facets
public import TopComb.Polytopes.GaleConvexPosition
public import TopComb.Polytopes.VertexPerturbation

/-!
# Faces of a polytope and of its small perturbations

Let `p i`, `i ∈ {0, …, N}`, be finitely many points of a finite-dimensional space whose convex hull
`P` has interior points. If the points `q i` are close to the points `p i`, then the boundary of the
convex hull of the `q i` is close to the boundary of `P`.

* `TopComb.Polytopes.eventually_exists_mem_boundaryCx`: a point `x` of the frontier of `P` lies for
  all `q` close to `p` in the convex hull of a set of points `p i`, `i ∈ τ`, such that the points
  `q i`, `i ∈ τ`, lie in a supporting hyperplane of the convex hull of `q`.
* `TopComb.Polytopes.eventually_exists_spanning_mem_boundaryCx`: for a proper face `G` of `P` of
  dimension `k` and for all `q` close to `p` there is such a set `τ` with `k + 1` elements for which
  the points `p i` are affinely independent and span the affine hull of `G`. It can be chosen such
  that their convex hull is not contained in a given closed set that does not contain `G`.

So each face of `P` is represented by a simplex of the same dimension in the boundary of the
perturbed polytope.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Lemma 8.24.
-/

public section

open Set Convex Filter Topology TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Points outside finitely many subspaces -/

/-- A nonempty convex set that is not contained in a closed set `C` and in none of finitely many
affine subspaces has a point outside all of them. -/
theorem exists_mem_notMem_affineSubspaces [FiniteDimensional ℝ E] {ι : Type*} {G C : Set E}
    (hG : Convex ℝ G) (hC : IsClosed C) (hGC : ¬G ⊆ C) (s : Finset ι) (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i ∈ s, ¬G ⊆ A i) : ∃ x ∈ G, x ∉ C ∧ ∀ i ∈ s, x ∉ A i := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨x, hx, hxC⟩ := not_subset.1 hGC
    exact ⟨x, hx, hxC, by simp⟩
  | insert i s hi ih =>
    have hcl : IsClosed (A i : Set E) := (A i).isClosed_of_finiteDimensional
    obtain ⟨x, hx, hxC, hxs⟩ := ih (C := C ∪ A i) (hC.union hcl) (fun hsub => by
      obtain ⟨z, hz, hzC⟩ := not_subset.1 hGC
      have hzA : z ∈ A i := (hsub hz).resolve_left hzC
      obtain ⟨y, hy, hyA⟩ := not_subset.1 (hA i (Finset.mem_insert_self i s))
      -- the points of the segment from `z` to `y` close to `z`
      have hcont : Tendsto (fun t : ℝ => AffineMap.lineMap (k := ℝ) z y t) (𝓝[>] 0) (𝓝 z) := by
        have h1 : Continuous fun t : ℝ => AffineMap.lineMap (k := ℝ) z y t :=
          AffineMap.lineMap_continuous
        have h2 := h1.tendsto 0
        rw [AffineMap.lineMap_apply_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have h1 := hcont.eventually (hC.isOpen_compl.mem_nhds hzC)
      obtain ⟨t, ht, ht0, ht1⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
      have htG : AffineMap.lineMap (k := ℝ) z y t ∈ G :=
        hG.lineMap_mem hz hy ⟨ht0.le, ht1.le⟩
      have htA := (hsub htG).resolve_left ht
      refine hyA ?_
      have h2 := AffineMap.lineMap_mem t⁻¹ hzA htA
      rwa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht0.ne',
        AffineMap.lineMap_apply_one] at h2)
      (fun j hj => hA j (Finset.mem_insert_of_mem hj))
    rw [mem_union, not_or] at hxC
    refine ⟨x, hx, hxC.1, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hxC.2
    · exact hxs j hj

/-! ### Convex hulls of moving points -/

/-- If `x` is not in the convex hull of the points `p i`, `i ∈ τ`, then this holds for all points
and families close to `x` and `p`. -/
theorem eventually_notMem_convexHull {ι : Type*} [Finite ι] {p : ι → E} {τ : Set ι} {x : E}
    (h : x ∉ convexHull ℝ (p '' τ)) :
    ∀ᶠ z : (ι → E) × E in 𝓝 (p, x), z.2 ∉ convexHull ℝ (z.1 '' τ) := by
  have hcl : IsClosed (convexHull ℝ (p '' τ)) :=
    ((τ.toFinite.image p).isCompact_convexHull ℝ).isClosed
  obtain ⟨l, c, hl, hlx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl h
  have h1 : ∀ᶠ z : (ι → E) × E in 𝓝 (p, x), c < l z.2 :=
    (l.continuous.comp continuous_snd).continuousAt.eventually_const_lt hlx
  have h2 : ∀ᶠ z : (ι → E) × E in 𝓝 (p, x), ∀ i ∈ τ, l (z.1 i) < c := by
    refine (eventually_all_finite τ.toFinite).2 fun i hi => ?_
    exact (l.continuous.comp ((continuous_apply i).comp continuous_fst)).continuousAt
      |>.eventually_lt_const (hl _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩))
  filter_upwards [h1, h2] with z hz1 hz2 hz
  have h3 : convexHull ℝ (z.1 '' τ) ⊆ {y | l y < c} :=
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hz2 i hi)
      (convex_halfSpace_lt l.toLinearMap.isLinear c)
  exact lt_asymm hz1 (h3 hz)

/-- **Points in convex position stay in convex position** under small perturbations. -/
theorem _root_.ConvexIndependent.eventually {ι : Type*} [Finite ι] {p : ι → E}
    (h : ConvexIndependent ℝ p) : ∀ᶠ q in 𝓝 p, ConvexIndependent ℝ q := by
  simp only [convexIndependent_iff_notMem_convexHull_sdiff] at h ⊢
  refine eventually_all.2 fun i => eventually_all.2 fun s => ?_
  have h1 := eventually_notMem_convexHull (h i s)
  exact (show Continuous fun q : ι → E => (q, q i) by fun_prop).continuousAt.eventually h1

variable {N : ℕ} {p : Fin (N + 1) → E}

/-- A point of the convex hull of `p` in a face `G` lies in the hull of those points `p i` that
belong to `G`. -/
theorem mem_convexHull_image_inter_of_isFace {ι : Type*} [Finite ι] {p : ι → E} {G : Set E}
    (hG : IsFace (convexHull ℝ (range p)) G) {τ : Set ι} {x : E} (hx : x ∈ G)
    (hxτ : x ∈ convexHull ℝ (p '' τ)) : x ∈ convexHull ℝ (p '' {i ∈ τ | p i ∈ G}) := by
  set S := convexHull ℝ (p '' τ) with hS
  have hSP : S ⊆ convexHull ℝ (range p) := convexHull_mono (image_subset_range p τ)
  have hSpol : IsPolytope S := ⟨(τ.toFinite.image p).toFinset, by rw [Finite.coe_toFinset]⟩
  have hF : IsFace S (S ∩ G) := by
    intro _
    obtain ⟨l, hl⟩ := hG ⟨x, hx⟩
    refine ⟨l, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyG⟩
      rw [hl] at hyG
      exact ⟨hy, fun z hz => hyG.2 z (hSP hz)⟩
    · rintro ⟨hy, hmax⟩
      rw [hl] at hx ⊢
      exact ⟨hy, hSP hy, fun z hz => (hx.2 z hz).trans (hmax x hxτ)⟩
  have h1 : x ∈ S ∩ G := ⟨hxτ, hx⟩
  rw [IsFace.eq_convexHull_extremePoints hSpol hF] at h1
  refine convexHull_mono ?_ h1
  rintro y ⟨hy, -, hyG⟩
  obtain ⟨i, hi, rfl⟩ := extremePoints_convexHull_subset hy
  exact ⟨i, ⟨hi, hyG⟩, rfl⟩

/-- **The frontier of a perturbed polytope.** Let `x` be a point of the frontier of the convex hull
of `p`. For all `q` close to `p` there is a face `τ` of the boundary complex of `q` such that `x`
lies in the convex hull of the points `p i`, `i ∈ τ`. -/
theorem eventually_exists_mem_boundaryCx (hint : (interior (hull p)).Nonempty) {x : E}
    (hx : x ∈ frontier (hull p)) :
    ∀ᶠ q in 𝓝 p, ∃ τ ∈ (boundaryCx q).faces, x ∈ convexHull ℝ (p '' (τ : Set (Fin (N + 1)))) := by
  classical
  have h1 : ∀ᶠ z : (Fin (N + 1) → E) × E in 𝓝 (p, x), ∀ τ : Finset (Fin (N + 1)),
      z.2 ∈ convexHull ℝ (z.1 '' (τ : Set (Fin (N + 1)))) →
        x ∈ convexHull ℝ (p '' (τ : Set (Fin (N + 1)))) := by
    refine eventually_all.2 fun τ => ?_
    by_cases h : x ∈ convexHull ℝ (p '' (τ : Set (Fin (N + 1))))
    · exact Eventually.of_forall fun _ _ => h
    · exact (eventually_notMem_convexHull h).mono fun z hz hz' => absurd hz' hz
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := h1
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff_ball.1 hB
  -- points close to `x` inside and outside of the perturbed hulls
  obtain ⟨w, hw, hwx⟩ := exists_bary_eq p ((isClosed_hull p).frontier_subset hx)
  have h2 : ∀ᶠ q in 𝓝 p, bary q w ∈ Metric.ball x r := by
    have hc : Continuous fun q : Fin (N + 1) → E => bary q w := by
      unfold bary
      fun_prop
    refine hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ?_)
    change bary p w ∈ Metric.ball x r
    rw [hwx]
    exact Metric.mem_ball_self hr
  obtain ⟨z, hz, hzp⟩ : ∃ z ∈ Metric.ball x r, z ∉ hull p := by
    by_contra! hcon
    exact hx.2 (mem_interior.2 ⟨_, hcon, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  have h3 : ∀ᶠ q in 𝓝 p, z ∉ hull q := by
    have h4 : z ∉ convexHull ℝ (p '' univ) := by rwa [image_univ]
    have hc : Continuous fun q : Fin (N + 1) → E => (q, z) := by fun_prop
    have h5 := hc.continuousAt.eventually (eventually_notMem_convexHull h4)
    refine h5.mono fun q hq => ?_
    rwa [image_univ] at hq
  obtain ⟨o, ho⟩ := hint
  have h4 : ∀ᶠ q in 𝓝 p, o ∈ interior (hull q) :=
    eventually_mem_interior_convexHull continuousAt_const ho
  filter_upwards [hA, h2, h3, h4] with q hqA hq2 hq3 hq4
  -- the ball contains a point of the frontier of the perturbed hull
  obtain ⟨y, hy, hyq⟩ : (Metric.ball x r ∩ frontier (hull q)).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, (isClosed_hull q).frontier_eq] at hcon
    have hsub : ∀ y ∈ Metric.ball x r, y ∈ hull q → y ∈ interior (hull q) := fun y hy hyq => by
      by_contra hyi
      exact (hcon ▸ (⟨hy, hyq, hyi⟩ : y ∈ Metric.ball x r ∩ (hull q \ interior (hull q))) :
        y ∈ (∅ : Set E))
    obtain ⟨y, -, hy1, hy2⟩ := (convex_ball x r).isPreconnected (interior (hull q)) (hull q)ᶜ
      isOpen_interior (isClosed_hull q).isOpen_compl
      (fun y hy => (em (y ∈ hull q)).imp (hsub y hy) id)
      ⟨_, hq2, hsub _ hq2 (bary_mem_hull q hw)⟩ ⟨z, hz, hq3⟩
    exact hy2 (interior_subset hy1)
  obtain ⟨v, hv, rfl⟩ := exists_mem_space_of_mem_frontier ⟨o, hq4⟩ hyq
  refine ⟨supp v, hv.2.2, hAB hqA (hrB _ hy) _ ?_⟩
  have hsum : ∀ F : Fin (N + 1) → E, ∑ i, v i • F i = ∑ i ∈ supp v, v i • F i := fun F =>
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [notMem_supp.1 hi, zero_smul]).symm
  rw [bary, hsum]
  change ∑ i ∈ supp v, v i • q i ∈ convexHull ℝ (q '' (supp v : Set (Fin (N + 1))))
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => hv.1 i) ?_
    fun i hi => subset_convexHull ℝ _ (mem_image_of_mem q (Finset.mem_coe.2 hi))
  rw [← hv.2.1]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => notMem_supp.1 hi

/-- A proper face of a polytope with interior points lies in the frontier. -/
theorem subset_frontier_of_isFace {P G : Set E} (hP : IsClosed P) (hG : IsFace P G) (hGP : G ≠ P) :
    G ⊆ frontier P := by
  intro x hx
  obtain ⟨l, hl⟩ := hG ⟨x, hx⟩
  rw [hP.frontier_eq]
  have hx' := hx
  rw [hl] at hx'
  refine ⟨hx'.1, not_mem_interior_of_isMaxOn (ℓ := l) ?_ hx'.2⟩
  rintro rfl
  exact hGP (by rw [hl]; ext y; simp)

variable [FiniteDimensional ℝ E]

/-- **The faces of a polytope and its small perturbations** (G. M. Ziegler, *Lectures on Polytopes*,
Lemma 8.24). Let `G` be a nonempty proper face of the convex hull of the points `p i`, and let `C`
be a closed set that does not contain `G`. For all `q` close to `p` there is a face `σ` of the
boundary complex of `q` such that the points `p i`, `i ∈ σ`, are affinely independent points of `G`
that span the affine hull of `G`, and such that their convex hull is not contained in `C`. -/
theorem eventually_exists_spanning_mem_boundaryCx (hp : Function.Injective p)
    (hint : (interior (hull p)).Nonempty) {G C : Set E} (hG : IsFace (hull p) G)
    (hGP : G ≠ hull p) (hC : IsClosed C) (hGC : ¬G ⊆ C) :
    ∀ᶠ q in 𝓝 p, ∃ σ ∈ (boundaryCx q).faces, (∀ i ∈ σ, p i ∈ G) ∧
      AffineIndependent ℝ (fun i : σ => p i) ∧
      affineSpan ℝ (p '' (σ : Set (Fin (N + 1)))) = affineSpan ℝ G ∧
      ¬convexHull ℝ (p '' (σ : Set (Fin (N + 1)))) ⊆ C := by
  classical
  -- a point of `G` in general position with respect to the points `p i`
  obtain ⟨x, hx, hxC, hxA⟩ := exists_mem_notMem_affineSubspaces
    (hG.convex (convex_convexHull ℝ _)) hC hGC
    (Finset.univ.filter fun σ : Finset (Fin (N + 1)) =>
      ¬G ⊆ affineSpan ℝ (p '' (σ : Set (Fin (N + 1)))))
    (fun σ => affineSpan ℝ (p '' (σ : Set (Fin (N + 1)))))
    (fun σ hσ => (Finset.mem_filter.1 hσ).2)
  have hxfr := subset_frontier_of_isFace (isClosed_hull p) hG hGP hx
  filter_upwards [eventually_exists_mem_boundaryCx hint hxfr] with q ⟨τ, hτ, hxτ⟩
  have h1 := mem_convexHull_image_inter_of_isFace hG hx hxτ
  -- Carathéodory's theorem
  rw [convexHull_eq_union] at h1
  simp only [mem_iUnion] at h1
  obtain ⟨T, hT, hTi, hxT⟩ := h1
  obtain ⟨σ, hσ, rfl⟩ := Finset.subset_set_image_iff.1 hT
  rw [Finset.coe_image] at hxT
  have hσG : ∀ i ∈ σ, p i ∈ G := fun i hi => (hσ hi).2
  have hσne : σ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hxT
  refine ⟨σ, (boundaryCx q).down_closed τ hτ σ (fun i hi => (hσ hi).1) hσne, hσG, ?_, ?_,
    fun h => hxC (h hxT)⟩
  · let e : σ ↪ (σ.image p : Finset E) :=
      ⟨fun i => ⟨p i, Finset.mem_image_of_mem p i.2⟩, fun i j hij =>
        Subtype.ext (hp (congrArg Subtype.val hij))⟩
    exact hTi.comp_embedding e
  · refine le_antisymm (affineSpan_mono ℝ (by rintro _ ⟨i, hi, rfl⟩; exact hσG i hi)) ?_
    rw [affineSpan_le]
    by_contra hcon
    exact hxA σ (Finset.mem_filter.2 ⟨Finset.mem_univ σ, hcon⟩)
      (convexHull_subset_affineSpan _ hxT)

end TopComb.Polytopes
