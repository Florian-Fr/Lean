module

public import TopComb.CurvatureOfGluings.Bouquets
public import TopComb.LengthSpaces.Patchwork

/-!
# Shortest digons in compact spaces with an upper curvature bound

Let `X` be a compact space of curvature at most `κ` in which points at distance less than `π / √κ`
are joined by a shortest path. If `X` is not a CAT(κ) space, then there are two points `x`, `y` at
distance less than `π / √κ` with two different shortest paths between them. The infimum `r` of the
distances of such points is positive and attained (`exists_minimal_digon`), and `X` is a CAT(κ₀)
space for the number `κ₀ > κ` with `π / √κ₀ = r`.

## References

* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999.
-/

@[expose] public section

open Real Set Metric Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.CurvatureOfGluings

/-! ### The model plane -/

section Model

variable {κ μ : ℝ}

/-- The curvature `κ₀ = (π / r) ^ 2`, for which `π / √κ₀ = r`. -/
theorem sqrt_sq_pi_div {r : ℝ} (hr : 0 < r) : √((π / r) ^ 2) = π / r :=
  sqrt_sq (by positivity)

theorem sqrt_sq_pi_div_mul_lt_iff {r t : ℝ} (hr : 0 < r) : √((π / r) ^ 2) * t < π ↔ t < r := by
  rw [sqrt_sq_pi_div hr, div_mul_eq_mul_div, div_lt_iff₀ hr, mul_lt_mul_iff_right₀ pi_pos]

theorem lt_sq_pi_div {r : ℝ} (hr : 0 < r) (h : √κ * r < π) : κ < (π / r) ^ 2 := by
  have h1 : √κ < π / r := (lt_div_iff₀ hr).2 h
  exact (Real.sqrt_lt' (by positivity)).1 h1

/-- For an isosceles triangle with the base `δ` and the legs `s`. -/
theorem compHav_isosceles (κ δ s : ℝ) : compHav κ δ s s =
    curvatureSine κ (δ / 2) * curvatureSine κ (s - δ / 2) /
      (curvatureSine κ δ * curvatureSine κ s) := by
  rw [compHav]
  congr 3 <;> ring

/-- Two isosceles triangles with a common base `δ` on different sides of the base and with legs of
total length `s + t < π / √κ`: the sum of the angles at a vertex is less than `π`. -/
theorem compHav_add_compHav_lt_one {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (hst : √κ * (s + t) < π) (hδ' : √κ * δ < π) :
    compHav κ δ s s + compHav κ δ t t < 1 := by
  have h0 := sqrt_nonneg κ
  have p1 : 0 < curvatureSine κ s := sn_pos hs (by nlinarith)
  have p2 : 0 < curvatureSine κ t := sn_pos ht (by nlinarith)
  have p3 : 0 < curvatureSine κ δ := sn_pos hδ hδ'
  have p4 : 0 < curvatureSine κ (s + t) := sn_pos (by linarith) hst
  have p5 : 0 < curvatureSine κ (δ / 2) := sn_pos (by linarith) (by nlinarith)
  have e1 : curvatureSine κ δ = 2 * curvatureSine κ (δ / 2) * curvatureCosine κ (δ / 2) := by
    have := sn_add κ (δ / 2) (δ / 2)
    rw [add_halves] at this
    rw [this]; ring
  have p6 : 0 < curvatureCosine κ (δ / 2) := by
    rw [e1] at p3
    exact pos_of_mul_pos_right p3 (by positivity)
  rw [compHav_isosceles, compHav_isosceles, e1, sn_sub, sn_sub, div_add_div _ _ (by positivity)
    (by positivity), div_lt_one (by positivity), ← sub_pos]
  have key : 2 * curvatureSine κ (δ / 2) * curvatureCosine κ (δ / 2) * curvatureSine κ s *
      (2 * curvatureSine κ (δ / 2) * curvatureCosine κ (δ / 2) * curvatureSine κ t) -
      (curvatureSine κ (δ / 2) * (curvatureSine κ s * curvatureCosine κ (δ / 2) -
        curvatureCosine κ s * curvatureSine κ (δ / 2)) *
        (2 * curvatureSine κ (δ / 2) * curvatureCosine κ (δ / 2) * curvatureSine κ t) +
      2 * curvatureSine κ (δ / 2) * curvatureCosine κ (δ / 2) * curvatureSine κ s *
        (curvatureSine κ (δ / 2) * (curvatureSine κ t * curvatureCosine κ (δ / 2) -
        curvatureCosine κ t * curvatureSine κ (δ / 2)))) =
      2 * curvatureSine κ (δ / 2) ^ 3 * curvatureCosine κ (δ / 2) * curvatureSine κ (s + t) := by
    rw [sn_add]; ring
  rw [key]
  positivity

end Model

/-! ### Small balls -/

section Balls

variable {X : Type*} [MetricSpace X] {κ κ' : ℝ}

/-- In a proper CAT(κ') space of curvature at most `κ` closed balls of a radius less than
`π / (2 √κ')` are CAT(κ) spaces. -/
theorem isCATSpace_closedBall_of_curvatureLE [ProperSpace X] [IsCATSpace κ' X] [CurvatureLE κ X]
    {p : X} {s : ℝ} (hs : √κ' * s < π / 2) : IsCATSpace κ ↥(closedBall p s) := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hE (x : ↥(closedBall p s)) : False :=
      absurd (dist_nonneg.trans (mem_closedBall.1 x.2)) (not_le.2 hs0)
    exact ⟨⟨fun {x} => (hE x).elim, fun {x} => (hE x).elim⟩⟩
  have hd (x y : ↥(closedBall p s)) : √κ' * dist x y < π := by
    have h1 : dist (x : X) y ≤ 2 * s := by
      linarith [dist_triangle_right (x : X) y p, mem_closedBall.1 x.2, mem_closedBall.1 y.2]
    have := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg κ')
    rw [Subtype.dist_eq]
    linarith
  have hseg (x y : ↥(closedBall p s)) : ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧
      MapsTo γ (Icc 0 1) (closedBall p s) := by
    have hcat := IsCATSpace.isCATOn (κ := κ') (univ : Set X)
    obtain ⟨γ, hγ⟩ := hcat.exists_isGeodesicSegment (mem_univ (x : X)) (mem_univ (y : X)) (hd x y)
    refine ⟨γ, hγ, fun t ht => ?_⟩
    have h1 : dist p x ≤ s := by rw [dist_comm]; exact x.2
    have h2 : dist p y ≤ s := by rw [dist_comm]; exact y.2
    rw [mem_closedBall, dist_comm]
    refine hcat.dist_le_of_between (mem_univ _) (mem_univ _) (mem_univ _) (hγ.dist_add_dist ht)
      h1 h2 hs.le ?_
    have h3 : dist (x : X) y + dist (y : X) p + dist p x ≤ 4 * s := by
      linarith [dist_triangle_left (x : X) y p, dist_comm (y : X) p]
    have := mul_le_mul_of_nonneg_left h3 (sqrt_nonneg κ')
    linarith
  have hconv : MetricCones.IsMetricallyConvex (closedBall p s) :=
    MetricCones.isMetricallyConvex_iff_isGeodesicSegment.2 fun x hx y hy => hseg ⟨x, hx⟩ ⟨y, hy⟩
  have : CurvatureLE κ ↥(closedBall p s) := ModelSpaces.curvatureLE_of_isMetricallyConvex hconv
  have : CompactSpace ↥(closedBall p s) := isCompact_iff_compactSpace.1 (isCompact_closedBall p s)
  refine isCATSpace_of_properSpace (fun x y m m' _ h h' e => ?_) fun x y _ => ?_
  · exact Subtype.ext (IsCATSpace.uniqueBelow (κ := κ') (x : X) y m m' (hd x y) h h' e)
  · obtain ⟨γ, hγ, hm⟩ := hseg x y
    exact exists_isGeodesicSegment_subtype hγ hm

/-- In a compact space of curvature at most `κ` the comparison holds in all balls of a certain
radius. -/
theorem exists_forall_isCATOn_ball [CompactSpace X] [CurvatureLE κ X] :
    ∃ ρ > 0, ∀ p : X, IsCATOn κ (ball p ρ) := by
  choose U hU h using CurvatureLE.exists_isCATOn (κ := κ) (X := X)
  obtain ⟨δ, hδ, h'⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X))
    (c := fun p => interior (U p)) isCompact_univ (fun _ => isOpen_interior)
    fun p _ => mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (hU p)⟩
  refine ⟨δ, hδ, fun p => ?_⟩
  obtain ⟨q, hq⟩ := h' p (mem_univ p)
  exact (h q).mono (hq.trans interior_subset)

end Balls

/-! ### Digons -/

section Digons

variable {X : Type*} [MetricSpace X] {κ κ' : ℝ}

/-- Two different points `c`, `c'` in the middle between `x` and `y` cannot be arbitrarily near to
each other. -/
private theorem not_near [ProperSpace X] [IsCATSpace κ' X] [CurvatureLE κ X] {ρ : ℝ}
    (hρ : ∀ p : X, IsCATOn κ (ball p ρ)) {x y c c' : X} {d : ℝ} (hd : 0 < d) (hκ : √κ * d < π)
    (hxc : dist x c = d / 2) (hcy : dist c y = d / 2) (hxc' : dist x c' = d / 2)
    (hcy' : dist c' y = d / 2) (hxy : dist x y = d) (hne : c ≠ c') (hδ : dist c c' < ρ)
    (hδd : dist c c' < d / 8) (hκ' : √κ' * (d / 4 + dist c c') < π / 2) : False := by
  have hδ0 := dist_pos.2 hne
  set δ := dist c c' with hδdef
  have h0 := sqrt_nonneg κ
  have h0' := sqrt_nonneg κ'
  have hρ0 : 0 < ρ := hδ0.trans hδ
  have hcat' := IsCATSpace.isCATOn (κ := κ') (univ : Set X)
  have hdκ' : √κ' * (d / 2) < π := by nlinarith
  -- one side
  have side {z : X} (hz : dist z c = d / 2) (hz' : dist z c' = d / 2) {h : ℝ} (hh : 0 < h)
      (hhd : h ≤ d / 2) : ∃ w, dist z w + dist w c = dist z c ∧ dist w c = h ∧
        compAngle κ δ h (dist c' w) ≤ compAngle κ δ (d / 2) (d / 2) := by
    obtain ⟨γ, hγ⟩ := hcat'.exists_isGeodesicSegment (mem_univ z) (mem_univ c) (by rwa [hz])
    have hm := hγ.dist_half
    set p := γ (1 / 2) with hp
    have ht : 1 - h / (d / 2) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · rw [sub_nonneg, div_le_one (by positivity)]; exact hhd
      · rw [sub_le_self_iff]; positivity
    have h1 := hγ.dist_apply_target ht
    have hw := hγ.dist_add_dist ht
    set w := γ (1 - h / (d / 2)) with hwdef
    rw [hz] at h1
    have h1 : dist w c = h := by rw [h1]; field_simp; ring
    have := isCATSpace_closedBall_of_curvatureLE (κ := κ) (p := p) hκ'
    have mz : z ∈ closedBall p (d / 4 + δ) := by rw [mem_closedBall]; linarith [hm.1]
    have mc : c ∈ closedBall p (d / 4 + δ) := by
      rw [mem_closedBall, dist_comm]; linarith [hm.2]
    have mc' : c' ∈ closedBall p (d / 4 + δ) := by
      rw [mem_closedBall]
      linarith [hm.2, dist_triangle_right c' p c, dist_comm c c']
    have mw : w ∈ closedBall p (d / 4 + δ) := by
      rw [mem_closedBall]
      have h2 := hγ.dist_eq _ ht (1 / 2) (by constructor <;> norm_num)
      rw [← hwdef, ← hp, hz] at h2
      rw [h2]
      have : |1 - h / (d / 2) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      nlinarith
    refine ⟨w, hw, h1, ?_⟩
    have key := (IsCATSpace.isCATOn (κ := κ) (univ : Set ↥(closedBall p (d / 4 + δ)))).compAngle_le
      (p := ⟨c, mc⟩) (a := ⟨z, mz⟩) (a' := ⟨w, mw⟩) (b := ⟨c', mc'⟩) (mem_univ _) (mem_univ _)
      (mem_univ _)
      (by
        simp only [Subtype.dist_eq]
        linarith [dist_comm c w, dist_comm w z, dist_comm c z])
      (by
        simp only [Subtype.dist_eq]
        rw [dist_comm c z, hz, hz', dist_comm c' c, ← hδdef]
        nlinarith)
      (by simpa only [Subtype.dist_eq] using hδ0)
      (by simp only [Subtype.dist_eq]; rw [dist_comm, h1]; exact hh)
    simp only [Subtype.dist_eq] at key
    rw [dist_comm c w, h1, dist_comm c z, hz, hz', ← hδdef, dist_comm w c'] at key
    rwa [compAngle_comm κ δ, compAngle_comm κ δ]
  -- both sides together
  obtain ⟨h, hh, hhρ, hhd⟩ : ∃ h, 0 < h ∧ h < ρ ∧ h ≤ d / 4 :=
    ⟨min (ρ / 2) (d / 4), by positivity, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  obtain ⟨u, hu, huc, hu'⟩ := side hxc hxc' hh (by linarith)
  obtain ⟨v, hv, hvc, hv'⟩ := side (z := y) (by rwa [dist_comm]) (by rwa [dist_comm]) hh
    (by linarith)
  have huv : dist u c + dist c v = dist u v := by
    refine le_antisymm ?_ (dist_triangle _ _ _)
    have h1 := dist_triangle4 x u v y
    rw [dist_comm y v, dist_comm v c, dist_comm y c, hcy] at hv
    rw [hxc] at hu
    linarith [dist_comm v y]
  have huc' : dist c u = h := by rwa [dist_comm]
  have hvc' : dist c v = h := by rwa [dist_comm]
  have h3 := (hρ c).pi_le_add (x := u) (y := v) (z := c') (m := c) (by rwa [mem_ball, huc])
    (by rwa [mem_ball, hvc]) (by rwa [mem_ball, dist_comm]) huv (by
      have a1 := dist_triangle v c c'
      have a2 := dist_triangle c' c u
      have a3 : dist u v = 2 * h := by linarith
      rw [dist_comm c' c, huc', ← hδdef] at a2
      rw [hvc, ← hδdef] at a1
      have : dist u v + dist v c' + dist c' u ≤ 2 * d := by linarith
      nlinarith) (by rwa [huc]) (by rwa [hvc']) (by rwa [dist_comm])
  rw [dist_comm c' c, ← hδdef, huc, hvc'] at h3
  have hT : IsModelTriangle κ δ (d / 2) (d / 2) :=
    ⟨by linarith, by linarith, by linarith, by nlinarith⟩
  have h4 := (pi_le_compAngle_add_iff hT hT).1 (h3.trans (add_le_add hu' hv'))
  exact h4.not_gt (compHav_add_compHav_lt_one hδ0 (by linarith) (by linarith)
    (by rwa [add_halves]) (by nlinarith))

/-- Points `x`, `y` at distance `d`, and two different points `m`, `m'` at the same distance from
`x` that lie between them. -/
private def IsDigon (d : ℝ) (x y m m' : X) : Prop :=
  dist x y = d ∧ dist x m + dist m y = d ∧ dist x m' + dist m' y = d ∧ dist x m = dist x m' ∧ m ≠ m'

private theorem IsDigon.symm {d : ℝ} {x y m m' : X} (h : IsDigon d x y m m') :
    IsDigon d y x m m' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rwa [dist_comm], ?_, ?_, ?_, h5⟩ <;>
    linarith [dist_comm y m, dist_comm y m', dist_comm m x, dist_comm m' x]

/-- The points in the middle of a digon whose length is less than twice the minimum. -/
private theorem IsDigon.exists_middle {r d : ℝ} (hr : ∀ d' < r, ∀ x y m m' : X,
      ¬ IsDigon d' x y m m') (hseg : ∀ x y : X, dist x y ≤ d → ∃ γ : ℝ → X, IsGeodesicSegment γ x y)
    (hd : d < 2 * r) (hd0 : 0 < d) {x y m m' : X} (h : IsDigon d x y m m') :
    ∃ c c', dist x c = d / 2 ∧ dist c y = d / 2 ∧ dist x c' = d / 2 ∧ dist c' y = d / 2 ∧
      c ≠ c' := by
  -- a point in the middle of a shortest path through `m`
  have mid {x y m : X} (h1 : dist x y = d) (h2 : dist x m + dist m y = d) :
      ∃ c, dist x c = d / 2 ∧ dist c y = d / 2 ∧ (dist x m ≤ d / 2 → dist x m + dist m c = d / 2) ∧
        (d / 2 ≤ dist x m → dist c m + dist m y = d / 2) := by
    obtain ⟨γ, hγ⟩ := hseg x m (by linarith [dist_nonneg (x := m) (y := y)])
    obtain ⟨σ, hσ⟩ := hseg m y (by linarith [dist_nonneg (x := x) (y := m)])
    obtain ⟨τ, hτ, t, ht, rfl⟩ := exists_isGeodesicSegment_through hγ hσ (by rw [h2, h1])
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨τ (1 / 2), by rw [hτ.dist_half.1, h1], by rw [hτ.dist_half.2, h1], fun h3 => ?_,
      fun h3 => ?_⟩
    · rw [hτ.dist_source_apply ht, h1] at h3 ⊢
      rw [hτ.dist_eq _ ht _ hh, h1, abs_sub_comm, abs_of_nonneg (by nlinarith)]
      ring
    · rw [hτ.dist_source_apply ht, h1] at h3
      rw [hτ.dist_eq _ hh _ ht, hτ.dist_apply_target ht, h1, abs_sub_comm,
        abs_of_nonneg (by nlinarith)]
      ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c, c1, c2, c3, c4⟩ := mid h1 h2
  obtain ⟨c', c1', c2', c3', c4'⟩ := mid h1 h3
  refine ⟨c, c', c1, c2, c1', c2', ?_⟩
  rintro rfl
  rcases le_total (dist x m) (d / 2) with h | h
  · exact hr (d / 2) (by linarith) x c m m' ⟨c1, c3 h, c3' (h4 ▸ h), h4, h5⟩
  · refine hr (d / 2) (by linarith) c y m m' ⟨c2, c4 h, c4' (h4 ▸ h), ?_, h5⟩
    linarith [c4 h, c4' (h4 ▸ h)]

/-- **The shortest digon.** Let `X` be a compact space of curvature at most `κ` in which points at
distance less than `π / √κ` are joined by a shortest path. If `X` is not a CAT(κ) space, then there
is a number `r > 0` with `r < π / √κ` such that `X` is a CAT(κ₀) space for the number `κ₀` with
`π / √κ₀ = r` and there are two points at distance `r` with two different midpoints. -/
theorem exists_minimal_digon [CompactSpace X] [CurvatureLE κ X]
    (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y)
    (h : ¬ IsCATSpace κ X) : ∃ r > 0, √κ * r < π ∧ IsCATSpace ((π / r) ^ 2) X ∧
      ∃ x y c c' : X, dist x y = r ∧ dist x c = r / 2 ∧ dist c y = r / 2 ∧ dist x c' = r / 2 ∧
        dist c' y = r / 2 ∧ c ≠ c' := by
  have h0 := sqrt_nonneg κ
  let S : Set ℝ := {d | √κ * d < π ∧ ∃ x y m m' : X, IsDigon d x y m m'}
  have hS : S.Nonempty := by
    by_contra hS
    refine h (isCATSpace_of_properSpace (fun x y m m' hd h1 h2 h3 => ?_) hseg)
    by_contra hne
    exact hS ⟨dist x y, hd, x, y, m, m', rfl, h1, h2, h3, hne⟩
  obtain ⟨ρ, hρ, hball⟩ := exists_forall_isCATOn_ball (κ := κ) (X := X)
  have hSρ : ∀ d ∈ S, ρ ≤ d := by
    rintro d ⟨hd, x, y, m, m', h1, h2, h3, h4, h5⟩
    by_contra! hlt
    refine h5 (dist_eq_zero.1 ((hball x).dist_eq_zero_of_between (mem_ball_self hρ) ?_ ?_ ?_
      (h3.trans h1.symm) (h2.trans h1.symm) h4.symm))
    · rwa [mem_ball, dist_comm, h1]
    · rw [mem_ball, dist_comm]
      linarith [dist_nonneg (x := m) (y := y)]
    · rwa [h1]
  have hbdd : BddBelow S := ⟨ρ, hSρ⟩
  set r := sInf S with hrdef
  have hr : 0 < r := hρ.trans_le (le_csInf hS hSρ)
  have hrκ : √κ * r < π := by
    obtain ⟨d, hd⟩ := hS
    exact (mul_le_mul_of_nonneg_left (csInf_le hbdd hd) h0).trans_lt hd.1
  have hmin : ∀ d < r, ∀ x y m m' : X, ¬ IsDigon d x y m m' := fun d hd x y m m' h =>
    notMem_of_lt_csInf hd hbdd ⟨(mul_le_mul_of_nonneg_left hd.le h0).trans_lt hrκ, x, y, m, m', h⟩
  have hκ := lt_sq_pi_div hr hrκ
  have : CurvatureLE ((π / r) ^ 2) X := CurvatureLE.mono_curvature (κ := κ) hκ.le
  have hcat : IsCATSpace ((π / r) ^ 2) X := by
    refine isCATSpace_of_properSpace (fun x y m m' hd h1 h2 h3 => ?_) fun x y hd => hseg x y ?_
    · by_contra hne
      exact hmin _ ((sqrt_sq_pi_div_mul_lt_iff hr).1 hd) x y m m' ⟨rfl, h1, h2, h3, hne⟩
    · exact (mul_le_mul_of_nonneg_left ((sqrt_sq_pi_div_mul_lt_iff hr).1 hd).le h0).trans_lt hrκ
  refine ⟨r, hr, hrκ, hcat, ?_⟩
  -- a sequence of digons
  obtain ⟨d, -, hd, hdS⟩ := exists_seq_tendsto_sInf hS hbdd
  have hdr (n : ℕ) : r ≤ d n := csInf_le hbdd (hdS n)
  have hq (n : ℕ) : ∃ q : X × X × X × X, d n < 2 * r → dist q.1 q.2.1 = d n ∧
      dist q.1 q.2.2.1 = d n / 2 ∧ dist q.2.2.1 q.2.1 = d n / 2 ∧ dist q.1 q.2.2.2 = d n / 2 ∧
        dist q.2.2.2 q.2.1 = d n / 2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    obtain ⟨hdκ, x, y, m, m', hdig⟩ := hdS n
    by_cases hlt : d n < 2 * r
    · obtain ⟨c, c', hc⟩ := hdig.exists_middle hmin (fun x y hxy => hseg x y
        ((mul_le_mul_of_nonneg_left hxy h0).trans_lt hdκ)) hlt (hr.trans_le (hdr n))
      exact ⟨⟨x, y, c, c'⟩, fun _ => ⟨hdig.1, hc⟩⟩
    · exact ⟨⟨x, x, x, x⟩, fun h => absurd h hlt⟩
  choose q hq using hq
  obtain ⟨⟨x, y, c, c'⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (q n)
  have hd' : Tendsto (fun n => d (φ n)) atTop (𝓝 r) := hd.comp hφ.tendsto_atTop
  have l1 : Tendsto (fun n => (q (φ n)).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have l2' := (continuous_snd.tendsto _).comp hlim
  have l2 : Tendsto (fun n => (q (φ n)).2.1) atTop (𝓝 y) := (continuous_fst.tendsto _).comp l2'
  have l3' := (continuous_snd.tendsto _).comp l2'
  have l3 : Tendsto (fun n => (q (φ n)).2.2.1) atTop (𝓝 c) := (continuous_fst.tendsto _).comp l3'
  have l4 : Tendsto (fun n => (q (φ n)).2.2.2) atTop (𝓝 c') := (continuous_snd.tendsto _).comp l3'
  have ev : ∀ᶠ n in atTop, d (φ n) < 2 * r := (tendsto_order.1 hd').2 _ (by linarith)
  have hdh := hd'.div_const 2
  refine ⟨x, y, c, c', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (l1.dist l2)
      (hd'.congr' (ev.mono fun n hn => (hq _ hn).1.symm))
  · exact tendsto_nhds_unique (l1.dist l3)
      (hdh.congr' (ev.mono fun n hn => (hq _ hn).2.1.symm))
  · exact tendsto_nhds_unique (l3.dist l2)
      (hdh.congr' (ev.mono fun n hn => (hq _ hn).2.2.1.symm))
  · exact tendsto_nhds_unique (l1.dist l4)
      (hdh.congr' (ev.mono fun n hn => (hq _ hn).2.2.2.1.symm))
  · exact tendsto_nhds_unique (l4.dist l2)
      (hdh.congr' (ev.mono fun n hn => (hq _ hn).2.2.2.2.1.symm))
  · rintro rfl
    have hδ : Tendsto (fun n => dist (q (φ n)).2.2.1 (q (φ n)).2.2.2) atTop (𝓝 0) := by
      simpa using l3.dist l4
    have hdκ : Tendsto (fun n => √κ * d (φ n)) atTop (𝓝 (√κ * r)) := hd'.const_mul _
    have hsum : Tendsto (fun n => √((π / r) ^ 2) * (d (φ n) / 4 +
        dist (q (φ n)).2.2.1 (q (φ n)).2.2.2)) atTop (𝓝 (π / 4)) := by
      have := ((hd'.div_const 4).add hδ).const_mul √((π / r) ^ 2)
      rwa [add_zero, show √((π / r) ^ 2) * (r / 4) = π / 4 by
        rw [sqrt_sq_pi_div hr]; field_simp] at this
    obtain ⟨n, h1, h2, h3, h4, h5⟩ := (ev.and (((tendsto_order.1 hδ).2 ρ hρ).and
      (((tendsto_order.1 hδ).2 (r / 8) (by positivity)).and
        (((tendsto_order.1 hdκ).2 π hrκ).and
          ((tendsto_order.1 hsum).2 (π / 2) (by linarith [pi_pos])))))).exists
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hq _ h1
    exact not_near hball (hr.trans_le (hdr _)) h4 e2 e3 e4 e5 e1 e6 h2
      (h3.trans_le (by linarith [hdr (φ n)])) h5

end Digons

end TopComb.CurvatureOfGluings
