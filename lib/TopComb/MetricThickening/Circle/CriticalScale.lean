module

public import TopComb.MetricThickening.Circle.CaseTwo
public import TopComb.MetricThickening.Circle.CircleDiameter
public import TopComb.MetricThickening.Circle.FaceCone

@[expose] public section

/-!
# Proposition 30 and `VR^m(S¹; 2π/3) ≃ S³`

Proposition 30 of arXiv:1907.06276: Conjecture 22 holds for `k = 2` at `r = 2π/3`. For
`μ ∈ VR^m(S¹; 2π/3)` and the law `ν` of `ι(p(sm_4(μ)))` (any law `ν` with `sm_4(ν) = p(sm_4(μ))`),
`diam(supp μ ∪ supp ν) = diam(supp μ)` (`diameterConditionAt_two_critical` in the relational form
`DiameterConditionAt 2 (2π/3)`, `diam_support_eq_union_iota_critical` with `ι`).

As in the paper there are two cases.

* The support of `μ` is the vertex set of an equilateral triangle (`arc_or_triangle_of_dist_le`).
  Then `sm_4(μ)` lies on a triangle face of `B_4`, so `p(sm_4(μ)) = sm_4(μ)` and `ν = μ`.
* The support of `μ` lies on an arc `[c, d]` of length at most `2π/3`. Let `F = conv(sm_4(Z))` be
  a proper face of `B_4` containing `x = p(sm_4(μ))` (Corollary 12); the support of `ν` consists
  of points of `Z`. If `Z` lies on the arc, so does the support of `ν`, and the diameter does not
  grow. Otherwise Proposition 28 puts `x` into the cone over the moment points of the support of
  `μ` that lie in `Z`; since `x` is a boundary point, it is a convex combination of them
  (`mem_convexHull_of_mem_hull_of_mem_frontier`), so `ν` is supported in the support of `μ`
  (`exists_law_of_mem_convexHull_two` and the uniqueness of the law).

With Lemma 20 for `k = 2` and Theorem 23, this gives `VR^m(S¹; 2π/3) ≃ S³` (`vrm_two_pi_div_three`).
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips TopComb.Circle Real Set Metric

/-! ### Points of the circle within `2π/3` of one another -/

/-- Two points of the circle whose angles differ by a number in `(2π/3, 4π/3)` are at distance
more than `2π/3`. -/
theorem two_pi_div_three_lt_dist_circlePoint {s t : ℝ} (h₁ : 2 * π / 3 < s - t)
    (h₂ : s - t < 4 * π / 3) :
    2 * π / 3 < dist (GeoSphere.ofSphere (circlePoint s)) (GeoSphere.ofSphere (circlePoint t)) := by
  have hπ := pi_pos
  have habs : |s - t| = s - t := abs_of_pos (by linarith)
  rcases le_or_gt (s - t) π with h | h
  · rw [dist_circlePoint_of_abs_le (by rw [habs]; exact h), habs]
    exact h₁
  · rw [dist_circlePoint_of_pi_le (by rw [habs]; exact h.le) (by rw [habs]; linarith), habs]
    linarith

/-- A finite set of points of `S¹` of pairwise distance at most `2π/3` lies on an arc `[c, d]` of
length at most `2π/3` whose endpoints are among the points, or is contained in the vertex set
`{c, c + 2π/3, c + 4π/3}` of an equilateral triangle. -/
theorem arc_or_triangle_of_dist_le (T : Finset (GeoSphere 1)) (hT : T.Nonempty)
    (hd : ∀ y ∈ T, ∀ y' ∈ T, dist y y' ≤ 2 * π / 3) :
    (∃ τ : GeoSphere 1 → ℝ, ∃ c d : ℝ, d - c ≤ 2 * π / 3 ∧
      (∀ y ∈ T, GeoSphere.ofSphere (circlePoint (τ y)) = y ∧ τ y ∈ Icc c d) ∧
      (∃ y ∈ T, τ y = c) ∧ ∃ y ∈ T, τ y = d) ∨
    ∃ c : ℝ, ∀ y ∈ T, y = GeoSphere.ofSphere (circlePoint c) ∨
      y = GeoSphere.ofSphere (circlePoint (c + 2 * π / 3)) ∨
      y = GeoSphere.ofSphere (circlePoint (c + 4 * π / 3)) := by
  classical
  have hπ := pi_pos
  obtain ⟨y₀, hy₀⟩ := hT
  obtain ⟨a, -, ha⟩ := exists_circlePoint_mem_Ioc 0 y₀
  choose τ hτI hτ using fun y => exists_circlePoint_mem_Ioc a y
  have hdτ : ∀ y ∈ T, ∀ y' ∈ T, dist (GeoSphere.ofSphere (circlePoint (τ y)))
      (GeoSphere.ofSphere (circlePoint (τ y'))) ≤ 2 * π / 3 := fun y hy y' hy' => by
    rw [hτ y, hτ y']
    exact hd y hy y' hy'
  have hnear : ∀ y ∈ T, |τ y - a| ≤ 2 * π / 3 := by
    intro y hy
    have h1 : |τ y - a| ≤ π := abs_le.2 ⟨by linarith [(hτI y).1], by linarith [(hτI y).2]⟩
    have h2 := hd y hy y₀ hy₀
    rwa [← hτ y, ← ha, dist_circlePoint_of_abs_le h1] at h2
  set c := T.inf' ⟨y₀, hy₀⟩ τ
  set d := T.sup' ⟨y₀, hy₀⟩ τ
  have hc : ∀ y ∈ T, c ≤ τ y := fun y hy => Finset.inf'_le τ hy
  have hd' : ∀ y ∈ T, τ y ≤ d := fun y hy => Finset.le_sup' τ hy
  obtain ⟨yc, hyc, hτc⟩ := Finset.exists_mem_eq_inf' ⟨y₀, hy₀⟩ τ
  obtain ⟨yd, hyd, hτd⟩ := Finset.exists_mem_eq_sup' ⟨y₀, hy₀⟩ τ
  by_cases hcd : d - c ≤ 2 * π / 3
  · exact Or.inl ⟨τ, c, d, hcd, fun y hy => ⟨hτ y, hc y hy, hd' y hy⟩, ⟨yc, hyc, hτc.symm⟩,
      ⟨yd, hyd, hτd.symm⟩⟩
  push Not at hcd
  have hca := abs_le.1 (hnear yc hyc)
  have hda := abs_le.1 (hnear yd hyd)
  rw [← hτc] at hca
  rw [← hτd] at hda
  -- `d − c ≥ 4π/3`, so `c = a − 2π/3` and `d = a + 2π/3`
  have hge : 4 * π / 3 ≤ d - c := by
    by_contra hlt
    push Not at hlt
    have := hdτ yd hyd yc hyc
    rw [← hτc, ← hτd] at this
    exact absurd this (not_le.2 (two_pi_div_three_lt_dist_circlePoint hcd hlt))
  have hcv : c = a - 2 * π / 3 := by linarith
  have hdv : d = a + 2 * π / 3 := by linarith
  refine Or.inr ⟨a - 2 * π / 3, fun y hy => ?_⟩
  have hy1 := hc y hy
  have hy2 := hd' y hy
  have hdy := hdτ yd hyd y hy
  have hcy := hdτ y hy yc hyc
  rw [← hτd] at hdy
  rw [← hτc] at hcy
  rcases lt_trichotomy (τ y) a with hlt | heq | hgt
  · -- `τ y = c`
    rcases hy1.lt_or_eq with h | h
    · exact absurd hdy (not_le.2 (two_pi_div_three_lt_dist_circlePoint (by linarith)
        (by linarith)))
    · left
      rw [← hτ y, ← h, hcv]
  · right; left
    rw [← hτ y, heq]
    congr 2
    ring
  · rcases hy2.lt_or_eq with h | h
    · exact absurd hcy (not_le.2 (two_pi_div_three_lt_dist_circlePoint (by linarith)
        (by linarith)))
    · right; right
      rw [← hτ y, h, hdv]
      congr 2
      ring

/-! ### Laws with a given moment point -/

/-- `sm_4` is injective on `S¹`. -/
theorem symMomentGeo_two_injective : Function.Injective (symMomentGeo 2) := by
  intro y y' h
  obtain ⟨s, -, rfl⟩ := exists_circlePoint_mem_Ioc 0 y
  obtain ⟨t, -, rfl⟩ := exists_circlePoint_mem_Ioc 0 y'
  rw [symMomentGeo_circlePoint, symMomentGeo_circlePoint] at h
  rw [circlePoint_congr_angle (angle_eq_of_symTrigMoment_eq (by norm_num) h)]

/-- A point of the convex hull of `sm_4(P)`, `P ⊆ S¹` finite, is `sm_4(μ)` for a law `μ`
supported in `P`. -/
theorem exists_law_of_mem_convexHull_two {P : Finset (GeoSphere 1)}
    {x : EuclideanSpace ℝ (Fin (2 * 2))} (hx : x ∈ convexHull ℝ (symMomentGeo 2 '' P)) :
    ∃ μ : FiniteProbability (GeoSphere 1), μ.weights.support ⊆ P ∧
      (μ.weights.sum fun y a => a • symMomentGeo 2 y) = x := by
  classical
  set sm := symMomentGeo 2
  have hinj : Set.InjOn sm (P : Set (GeoSphere 1)) := symMomentGeo_two_injective.injOn
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  rw [Finset.sum_image hinj] at hw1 hwx
  set W : GeoSphere 1 →₀ ℝ := Finsupp.onFinset P (fun y => if y ∈ P then w (sm y) else 0)
    (fun y hy => by by_contra h; exact hy (ite_eq_right_iff.2 fun h' => absurd h' h))
  have hWV : ∀ y ∈ P, W y = w (sm y) := fun y hy => by simp [W, hy]
  have hW0 : ∀ y, 0 ≤ W y := fun y => by
    simp only [W, Finsupp.onFinset_apply]
    split_ifs with h
    · exact hw0 _ (Finset.mem_image_of_mem _ h)
    · exact le_rfl
  have hWsupp : W.support ⊆ P := Finsupp.support_onFinset_subset
  have htot : W.sum (fun _ a => a) = 1 := by
    rw [Finsupp.sum_of_support_subset W hWsupp (fun _ a => a) fun _ _ => rfl, ← hw1]
    exact Finset.sum_congr rfl hWV
  refine ⟨⟨⟨W, fun y => hW0 y, htot⟩⟩, hWsupp, ?_⟩
  change (W.sum fun y a => a • sm y) = x
  rw [Finsupp.sum_of_support_subset W hWsupp (fun y a => a • sm y) fun _ _ => zero_smul ℝ _,
    ← hwx]
  exact Finset.sum_congr rfl fun y hy => by rw [hWV y hy]

/-- A pointed cone, as a set, is convex. -/
theorem convex_pointedCone_hull {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E) :
    Convex ℝ (PointedCone.hull ℝ A : Set E) := by
  intro u hu v hv a b ha hb _
  exact add_mem ((PointedCone.hull ℝ A).smul_mem ha hu) ((PointedCone.hull ℝ A).smul_mem hb hv)

/-- If `x ∈ ∂B_{2k}` lies in the cone over a subset `A` of a proper face of `B_{2k}`, then it lies
in the convex hull of `A`. -/
theorem mem_convexHull_of_mem_hull_of_mem_frontier {k : ℕ}
    {A F : Set (EuclideanSpace ℝ (Fin (2 * k)))} (hF : IsProperFace (orbitope k) F) (hA : A ⊆ F)
    {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ PointedCone.hull ℝ A)
    (hxf : x ∈ frontier (orbitope k)) : x ∈ convexHull ℝ A := by
  classical
  obtain ⟨c, hcA, hc0, hcx⟩ := PointedCone.mem_hull_set.1 hx
  set K := ∑ e ∈ c.support, c e
  have hKpos : 0 < K := by
    rcases (Finset.sum_nonneg fun e _ => hc0 e : 0 ≤ K).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hc0 e).1 h.symm
      have : x = 0 := by
        rw [← hcx, Finsupp.sum]
        exact Finset.sum_eq_zero fun e he => by rw [hz e he, zero_smul]
      exact OrbitopeBody.zero_notMem_frontier k (this ▸ hxf)
  have hx' : K⁻¹ • x ∈ convexHull ℝ A := by
    rw [← hcx, Finsupp.sum, Finset.smul_sum]
    simp_rw [smul_smul]
    refine (convex_convexHull ℝ A).sum_mem (fun e _ => mul_nonneg (inv_nonneg.2 hKpos.le)
      (hc0 e)) ?_ fun e he => subset_convexHull ℝ A (hcA he)
    rw [← Finset.mul_sum, inv_mul_cancel₀ hKpos.ne']
  have hx'F : K⁻¹ • x ∈ F := convexHull_min hA hF.2.1 hx'
  have h1 := OrbitopeBody.gauge_eq_one_iff.2 (mem_frontier_orbitope_iff.2 ⟨F, hF, hx'F⟩)
  rw [gauge_smul_of_nonneg (inv_nonneg.2 hKpos.le), OrbitopeBody.gauge_eq_one_iff.2 hxf,
    smul_eq_mul, mul_one, inv_eq_one] at h1
  rwa [h1, inv_one, one_smul] at hx'

/-! ### Proposition 30 -/

/-- The diameter of `T ∪ S` is that of `T` if every point of `T ∪ S` lies on an arc `[c, d]`,
`d − c ≤ 2π/3`, whose endpoints are points of `T`. -/
theorem diam_union_eq_of_arc {T S : Set (GeoSphere 1)} (hT : T.Finite) (hS : S.Finite) {c d : ℝ}
    (hcd : d - c ≤ 2 * π / 3) (hc : GeoSphere.ofSphere (circlePoint c) ∈ T)
    (hd : GeoSphere.ofSphere (circlePoint d) ∈ T)
    (h : ∀ y ∈ T ∪ S, ∃ z ∈ Icc c d, GeoSphere.ofSphere (circlePoint z) = y) :
    Metric.diam (T ∪ S) = Metric.diam T := by
  have hπ := pi_pos
  refine le_antisymm (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun y hy y' hy' => ?_)
    (Metric.diam_mono subset_union_left (hT.union hS).isBounded)
  obtain ⟨z, hz, rfl⟩ := h y hy
  obtain ⟨z', hz', rfl⟩ := h y' hy'
  have hcd0 : 0 ≤ d - c := by linarith [hz.1, hz.2]
  have hle : |z - z'| ≤ d - c := abs_sub_le_iff.2 ⟨by linarith [hz.2, hz'.1], by
    linarith [hz.1, hz'.2]⟩
  calc dist _ _ = |z - z'| := dist_circlePoint_of_abs_le (by linarith)
    _ ≤ d - c := hle
    _ = dist (GeoSphere.ofSphere (circlePoint d)) (GeoSphere.ofSphere (circlePoint c)) := by
        rw [dist_circlePoint_of_abs_le (by rw [abs_of_nonneg hcd0]; linarith),
          abs_of_nonneg hcd0]
    _ ≤ Metric.diam T := Metric.dist_le_diam_of_mem hT.isBounded hd hc

/-- **Proposition 30** of arXiv:1907.06276, in the relational form of Conjecture 22: for
`μ ∈ VR^m(S¹; 2π/3)` and every law `ν` of `VR^m(S¹; 2π/3)` with `sm_4(ν) = p(sm_4(μ))`,
`diam(supp μ ∪ supp ν) = diam(supp μ)`. -/
theorem diameterConditionAt_two_critical : DiameterConditionAt 2 (2 * π / 3) := by
  classical
  intro μ ν hν
  have hπ := pi_pos
  set T := μ.weights.support
  set S := ν.weights.support
  set x := radialProj 2 (smExt 2 μ)
  have hr : 2 * π / 3 < 2 * π * ((2 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) + 1) := by
    push_cast
    linarith
  have hxf : x ∈ frontier (orbitope 2) := radialProj_mem_frontier (smExt_ne_zero 2 hr μ)
  have hνx : (ν.weights.sum fun y a => a • symMomentGeo 2 y) = x := hν
  -- if `ν` is supported in `T`, the union is `T`
  have hsub : (∃ P : FiniteProbability (GeoSphere 1), P.weights.support ⊆ T ∧
      (P.weights.sum fun y a => a • symMomentGeo 2 y) = x) →
      Metric.diam ((T : Set (GeoSphere 1)) ∪ S) = Metric.diam (T : Set (GeoSphere 1)) := by
    rintro ⟨P, hPT, hPx⟩
    have hνP : ν.toFiniteProbability = P :=
      (exists_unique_rep_of_mem_frontier_two hxf).unique hνx hPx
    have hST : (S : Set (GeoSphere 1)) ⊆ T := by
      intro y hy
      exact hPT (by rw [← hνP]; exact hy)
    rw [union_eq_left.2 hST]
  have hsmμ : smExt 2 μ ∈ convexHull ℝ (symMomentGeo 2 '' (T : Set (GeoSphere 1))) :=
    smLaw_mem_convexHull 2 μ.toFiniteProbability
  rcases arc_or_triangle_of_dist_le T μ.support_nonempty
      (fun y hy y' hy' => μ.dist_le y hy y' hy') with
    ⟨τ, c, d, hcd, hτT, ⟨yc, hyc, hτc⟩, ⟨yd, hyd, hτd⟩⟩ | ⟨c, hc⟩
  · -- the support of `μ` lies on the arc `[c, d]`
    obtain ⟨F, hF, hxF⟩ := mem_frontier_orbitope_iff.1 hxf
    obtain ⟨Z, hFZ, -, -⟩ := exists_vertices_properFace_two hF
    set n := T.card
    set e : Fin n ≃ T := T.equivFin.symm
    set t : Fin n → ℝ := fun i => τ (e i)
    have ht : ∀ i, t i ∈ Icc c d := fun i => (hτT _ (e i).2).2
    have harc : ∀ i j, t j - t i ≤ 2 * π / 3 := fun i j => by
      linarith [(ht i).1, (ht j).2]
    set s : Fin Z.card → ℝ := fun j => (Z.equivFin.symm j : ℝ)
    have hrange : range s = (Z : Set ℝ) := by
      ext u
      constructor
      · rintro ⟨j, rfl⟩
        exact (Z.equivFin.symm j).2
      · intro hu
        exact ⟨Z.equivFin ⟨u, hu⟩, by simp [s]⟩
    have hFsub : convexHull ℝ (symTrigMoment 2 '' (Z : Set ℝ)) ⊆ orbitope 2 := by
      rw [← hFZ]
      exact hF.2.2.1.subset
    -- the support of `ν` consists of points of `Z`
    have hSZ : ∀ y ∈ S, ∃ u ∈ Z, GeoSphere.ofSphere (circlePoint u) = y := by
      intro y hy
      have hyF := symMomentGeo_mem_of_isExtreme 2 hF.2.2.1 ν.toFiniteProbability
        (by change smExt 2 ν ∈ F; rw [hν]; exact hxF) hy
      obtain ⟨τy, -, rfl⟩ := exists_circlePoint_mem_Ioc 0 y
      rw [symMomentGeo_circlePoint, hFZ] at hyF
      obtain ⟨u, hu, he⟩ := symTrigMoment_mem_of_mem_convexHull hFsub hyF
      exact ⟨u, hu, by rw [circlePoint_congr_angle
        (angle_eq_of_symTrigMoment_eq (by norm_num) he)]⟩
    have hTarc : ∀ y ∈ T, ∃ z ∈ Icc c d, GeoSphere.ofSphere (circlePoint z) = y :=
      fun y hy => ⟨τ y, (hτT y hy).2, (hτT y hy).1⟩
    have hcT : GeoSphere.ofSphere (circlePoint c) ∈ (T : Set (GeoSphere 1)) := by
      rw [← hτc, (hτT yc hyc).1]
      exact hyc
    have hdT : GeoSphere.ofSphere (circlePoint d) ∈ (T : Set (GeoSphere 1)) := by
      rw [← hτd, (hτT yd hyd).1]
      exact hyd
    by_cases hout : ∃ j, ∀ i i', ∀ z ∈ Icc (t i) (t i'), (s j : Real.Angle) ≠ z
    · -- Proposition 28
      have h28 := cone_inter_eq_common_vertices_of_arc t harc s
        (by rw [hrange, ← hFZ]; exact hF.2.2.1) hout
      set W := {z ∈ range t | ∃ j, (s j : Real.Angle) = z}
      have hxs : x ∈ (PointedCone.hull ℝ (symTrigMoment 2 '' range s) : Set _) := by
        rw [hrange]
        exact convexHull_min PointedCone.subset_hull (convex_pointedCone_hull _)
          (hFZ ▸ hxF)
      have hTt : symMomentGeo 2 '' (T : Set (GeoSphere 1)) ⊆ symTrigMoment 2 '' range t := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨t (e.symm ⟨y, hy⟩), mem_range_self _, ?_⟩
        simp only [t, Equiv.apply_symm_apply]
        rw [← symMomentGeo_circlePoint, (hτT y hy).1]
      have hxt : x ∈ (PointedCone.hull ℝ (symTrigMoment 2 '' range t) : Set _) := by
        have h := convexHull_min PointedCone.subset_hull (convex_pointedCone_hull _)
          (convexHull_mono hTt hsmμ)
        exact (PointedCone.hull ℝ (symTrigMoment 2 '' range t)).smul_mem
          (inv_nonneg.2 (gauge_nonneg _)) h
      have hxW : x ∈ PointedCone.hull ℝ (symTrigMoment 2 '' W) := by
        have hmem : x ∈ (PointedCone.hull ℝ (symTrigMoment 2 '' range s) : Set _) ∩
            PointedCone.hull ℝ (symTrigMoment 2 '' range t) := ⟨hxs, hxt⟩
        rw [h28] at hmem
        exact hmem
      have hWF : symTrigMoment 2 '' W ⊆ F := by
        rintro _ ⟨z, ⟨-, j, hj⟩, rfl⟩
        rw [← symTrigMoment_congr hj, hFZ]
        exact subset_convexHull ℝ _ ⟨s j, hrange ▸ mem_range_self j, rfl⟩
      have hxconv := mem_convexHull_of_mem_hull_of_mem_frontier hF hWF hxW hxf
      have hWT : symTrigMoment 2 '' W ⊆ symMomentGeo 2 '' (T : Set (GeoSphere 1)) := by
        rintro _ ⟨z, ⟨⟨i, rfl⟩, -⟩, rfl⟩
        refine ⟨e i, (e i).2, ?_⟩
        rw [← (hτT _ (e i).2).1, symMomentGeo_circlePoint]
      exact hsub (exists_law_of_mem_convexHull_two (convexHull_mono hWT hxconv))
    · -- every point of `Z` lies on the arc
      push Not at hout
      refine diam_union_eq_of_arc T.finite_toSet S.finite_toSet hcd hcT hdT fun y hy => ?_
      rcases hy with hy | hy
      · exact hTarc y hy
      · obtain ⟨u, hu, rfl⟩ := hSZ y hy
        obtain ⟨i, i', z, hz, hzu⟩ := hout (Z.equivFin ⟨u, hu⟩)
        simp only [s, Equiv.symm_apply_apply] at hzu
        exact ⟨z, ⟨(ht i).1.trans hz.1, hz.2.trans (ht i').2⟩,
          by rw [circlePoint_congr_angle hzu.symm]⟩
  · -- the support of `μ` is contained in the vertex set of a triangle
    have htri : symMomentGeo 2 '' (T : Set (GeoSphere 1)) ⊆ {symTrigMoment 2 c,
        symTrigMoment 2 (c + 2 * π / 3), symTrigMoment 2 (c + 4 * π / 3)} := by
      rintro _ ⟨y, hy, rfl⟩
      rcases hc y hy with rfl | rfl | rfl <;> rw [symMomentGeo_circlePoint] <;> simp
    have hfr : smExt 2 μ ∈ frontier (orbitope 2) :=
      mem_frontier_orbitope_iff.2 ⟨_, (isProperFace_triangle_two c).1, convexHull_mono htri hsmμ⟩
    exact hsub ⟨μ.toFiniteProbability, subset_rfl, by
      change smExt 2 μ = radialProj 2 (smExt 2 μ)
      rw [radialProj_of_mem_frontier hfr]⟩

/-- **Proposition 30** of arXiv:1907.06276, as printed: for `μ ∈ VR^m(S¹; 2π/3)`,
`diam(supp μ) = diam(supp μ ∪ supp(ι ∘ p ∘ sm_4(μ)))`. -/
theorem diam_support_eq_union_iota_critical (μ : MetricThickening (GeoSphere 1) (2 * π / 3)) :
    Metric.diam (↑μ.weights.support : Set (GeoSphere 1)) =
      Metric.diam ((↑μ.weights.support : Set (GeoSphere 1)) ∪
        ↑(iota 2 (radialProj 2 (smExt 2 μ))).weights.support) :=
  (diam_union_iota_eq (by push_cast; linarith [pi_pos]) (fun _ hx => smExt_iota_two hx)
    diameterConditionAt_two_critical μ).symm

/-- **`VR^m(S¹; 2π/3) ≃ S³`** (Section 5 of arXiv:1907.06276): the metric thickening of the
circle at scale `2π/3` is homotopy equivalent to the `3`-sphere. -/
theorem vrm_two_pi_div_three :
    Nonempty (ContinuousMap.HomotopyEquiv (MetricThickening (GeoSphere 1) (2 * π / 3))
      (Examples.Sphere 3)) :=
  homotopyEquiv_of_diameterConditionAt (k := 2) (by norm_num) faceScale_two.le
    (by push_cast; linarith [pi_pos]) continuousOn_iota_two (fun _ hx => smExt_iota_two hx)
    diameterConditionAt_two_critical

end TopComb.CircleThickening
