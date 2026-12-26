module

public import TopComb.LengthSpaces.TriangleGluing

/-!
# The patchwork of Alexandrov

Let `X` be a space of curvature at most `κ` in which any two points at distance less than `π / √κ`
are joined by a unique shortest path. If these shortest paths depend continuously on their end
points, then `X` is a CAT(κ) space (`isCATSpace_of_continuousOn`). For proper spaces the continuity
follows from the uniqueness (`isCATSpace_of_properSpace`).

For the proof a triangle is divided by shortest paths from one vertex to the points of the opposite
side, and these thin triangles are divided into small triangles, for which the comparison holds by
assumption. The triangles are then put together again by the gluing lemmas in
`TopComb.LengthSpaces.TriangleGluing`. The argument is due to A. D. Alexandrov; see M. Bridson, A.
Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Chapter II.4, and D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.2.

* `TriangleLE κ x y z`: the angle condition at the three vertices; `TriangleLE.glue`: the gluing of
  two triangles.
* `isCATSpace_of_continuousOn`, `isCATSpace_of_properSpace`
-/

@[expose] public section

open Real Set Filter TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X] {κ : ℝ} {x y z c p : X}

/-- The angle condition for the three angles of a triangle. -/
structure TriangleLE (κ : ℝ) (x y z : X) : Prop where
  left : AngleLE κ x y z
  middle : AngleLE κ y x z
  right : AngleLE κ z x y

theorem TriangleLE.swap (h : TriangleLE κ x y z) : TriangleLE κ y x z :=
  ⟨h.middle, h.left, h.right.symm⟩

theorem TriangleLE.rotate (h : TriangleLE κ x y z) : TriangleLE κ y z x :=
  ⟨h.middle.symm, h.right.symm, h.left⟩

/-- **Shortest paths are unique below `π / √κ`**: a point between `x` and `y` is determined by its
distance from `x`. -/
def UniqueBelow (κ : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y m m' : X, √κ * dist x y < π → dist x m + dist m y = dist x y →
    dist x m' + dist m' y = dist x y → dist x m = dist x m' → m = m'

/-- Uniqueness in CAT(κ) spaces. -/
theorem IsCATSpace.uniqueBelow [IsCATSpace κ X] : UniqueBelow κ X := fun _ _ _ _ hd h h' e =>
  (dist_eq_zero.1 ((IsCATSpace.isCATOn (κ := κ) univ).dist_eq_zero_of_between (mem_univ _)
  (mem_univ _)
    (mem_univ _) hd h h' e)).symm

section Glue

variable (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y)
  (huniq : UniqueBelow κ X)
include hseg huniq

private theorem glue_left (hc : dist x c + dist c z = dist x z) (h₁ : TriangleLE κ x y c)
    (h₂ : TriangleLE κ c y z) : AngleLE κ x y z := by
  rcases (dist_nonneg (x := x) (y := c)).eq_or_lt with h0 | h0
  · rw [dist_eq_zero.1 h0.symm]; exact h₂.left
  intro γ η hγ hη g0 g0' g1 g1' hy hz hper
  have hT := isModelTriangle_dist_left hper
  have hs : dist x c ∈ Icc 0 (dist x z) := ⟨h0.le, by linarith [dist_nonneg (x := c) (y := z)]⟩
  have d1 := hη.dist_zero hs
  have d2 := hη _ hs _ ⟨dist_nonneg, le_rfl⟩
  rw [g0'] at d1
  rw [g1', abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at d2
  exact h₁.left.trans_foot hc (fun hz' hy' =>
    pi_le_triangleAngle_add hseg hc (by rwa [dist_comm]) hz' hy' hper
    h₁.right h₂.left.symm) hper h0 hy hγ hη g0 g0' g1 (huniq x z _ _ hT.lt₂ (by linarith) hc d1)

/-- **Gluing of two triangles.** If the angle condition holds for `xyc` and `cyz` and `c` lies
between `x` and `z`, then it holds for `xyz`. -/
theorem TriangleLE.glue (hc : dist x c + dist c z = dist x z) (h₁ : TriangleLE κ x y c)
    (h₂ : TriangleLE κ c y z) : TriangleLE κ x y z := by
  refine ⟨glue_left hseg huniq hc h₁ h₂, ?_, ?_⟩
  · intro γ η hγ hη g0 g0' g1 g1' hx hz hper
    refine AngleLE.add_apex hseg hc h₁.middle h₂.middle.symm (fun hx' hz' hy' =>
      pi_le_triangleAngle_add hseg hc hx' hz' hy' ?_ h₁.right h₂.left.symm) γ η hγ hη g0 g0' g1 g1'
      hx hz hper
    refine lt_of_eq_of_lt ?_ hper
    rw [dist_comm x y, dist_comm z x, dist_comm y z]; ring
  · refine (glue_left hseg huniq (x := z) (c := c) (z := x) ?_ h₂.swap.rotate.rotate
      h₁.swap.rotate.rotate).symm
    rw [dist_comm z c, dist_comm c x, dist_comm z x]; linarith

end Glue

/-- Small triangles in a space of curvature at most `κ` satisfy the angle condition. -/
theorem CurvatureLE.exists_nhds_triangleLE [CurvatureLE κ X] (p : X) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, TriangleLE κ x y z := by
  obtain ⟨r, hr, hU⟩ := CurvatureLE.exists_ball (κ := κ) p
  refine ⟨Metric.ball p (r / 4), Metric.ball_mem_nhds p (by positivity), fun x hx y hy z hz => ?_⟩
  have key {x y z : X} (hx : x ∈ Metric.ball p (r / 4)) (hy : y ∈ Metric.ball p (r / 4))
      (hz : z ∈ Metric.ball p (r / 4)) : AngleLE κ x y z := by
    have hm {x y : X} (hx : x ∈ Metric.ball p (r / 4)) (hy : y ∈ Metric.ball p (r / 4)) (m : X)
        (hm : dist x m + dist m y = dist x y) : m ∈ Metric.ball p r := by
      rw [Metric.mem_ball] at *
      linarith [dist_triangle_right x y p, dist_triangle_left m p x, dist_nonneg (x := m) (y := y)]
    exact hU.angleLE_of_between (hm hx hy) (hm hx hz)
  exact ⟨key hx hy hz, key hy hx hz, key hz hx hy⟩

private noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  rw [clamp, min_eq_right ht.2, max_eq_right ht.1]

private theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- **The patchwork of Alexandrov.** Let `X` be a space of curvature at most `κ`, and let `G x y` be
a geodesic segment from `x` to `y` for all points at distance less than `π / √κ`. If these segments
are unique and `G p y t` depends continuously on `y` and `t`, then `X` is a CAT(κ) space. -/
theorem isCATSpace_of_continuousOn [CurvatureLE κ X] (huniq : UniqueBelow κ X) (G : X → X → ℝ → X)
    (hG : ∀ x y : X, √κ * dist x y < π → IsGeodesicSegment (G x y) x y)
    (hcont : ∀ p : X, ContinuousOn (fun q : X × ℝ => G p q.1 q.2)
    ({y | √κ * dist p y < π} ×ˢ Icc 0 1)) :
    IsCATSpace κ X := by
  have hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y := fun x y h =>
    ⟨_, hG x y h⟩
  refine isCATSpace_of_angleLE hseg fun p y z => ?_
  intro γ η hγ hη g0 g0' g1 g1' hy hz hper
  suffices h : TriangleLE κ y p z from h.middle γ η hγ hη g0 g0' g1 g1' hy hz hper
  have hT := isModelTriangle_dist_left hper
  obtain ⟨σ, hσ⟩ := hseg y z hT.lt₃
  have hlt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : √κ * dist p (σ s) < π := by
    have h1 := hσ.dist_add_dist hs
    have h2 := dist_triangle p y (σ s)
    have h3 := dist_triangle p z (σ s)
    rw [dist_comm z (σ s)] at h3
    have h4 := mul_le_mul_of_nonneg_left (show 2 * dist p (σ s) ≤ dist p y + dist y z + dist z p by
      linarith [dist_comm z p]) (sqrt_nonneg κ)
    linarith
  -- the map of the unit square
  let F : ℝ × ℝ → X := fun q => G p (σ (clamp q.1)) (clamp q.2)
  have hF : Continuous F := by
    refine (hcont p).comp_continuous (f := fun q : ℝ × ℝ => (σ (clamp q.1), clamp q.2)) ?_
      fun q => ⟨hlt _ (clamp_mem _), clamp_mem _⟩
    exact (hσ.continuousOn.comp_continuous (continuous_clamp.comp continuous_fst) fun q =>
      clamp_mem _).prodMk
      (continuous_clamp.comp continuous_snd)
  choose V hV hVT using CurvatureLE.exists_nhds_triangleLE (κ := κ) (X := X)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (c := fun v => F ⁻¹' interior (V v)) (isCompact_Icc.prod isCompact_Icc)
    (fun v => isOpen_interior.preimage hF)
    fun q _ => mem_iUnion.2 ⟨F q, mem_interior_iff_mem_nhds.2 (hV (F q))⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  let u : ℕ → ℝ := fun i => i / N
  have hu {i : ℕ} (hi : i ≤ n + 1) : u i ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN0).2 (by rw [hN]; exact_mod_cast hi)⟩
  have hstep (i : ℕ) : u (i + 1) - u i = 1 / N := by simp only [u]; push_cast; ring
  have hustep (i : ℕ) : u i ≤ u (i + 1) := by linarith [hstep i, show 0 < 1 / N by positivity]
  -- small triangles
  have small {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) {a b c : ℝ × ℝ}
      (ha : a = (u j, u i) ∨ a = (u (j + 1), u i) ∨ a = (u j, u (i + 1)) ∨ a =
      (u (j + 1), u (i + 1)))
      (hb : b = (u j, u i) ∨ b = (u (j + 1), u i) ∨ b = (u j, u (i + 1)) ∨ b =
      (u (j + 1), u (i + 1)))
      (hc : c = (u j, u i) ∨ c = (u (j + 1), u i) ∨ c = (u j, u (i + 1)) ∨ c =
      (u (j + 1), u (i + 1))) :
      TriangleLE κ (F a) (F b) (F c) := by
    obtain ⟨v, hv⟩ := hleb (u j, u i) ⟨hu (by lia), hu (by lia)⟩
    have hnear (k : ℕ) : dist (u (k + 1)) (u k) < δ := by
      rw [Real.dist_eq, hstep, abs_of_pos (by positivity)]; exact hn
    have mem {a : ℝ × ℝ} (ha : a = (u j, u i) ∨ a = (u (j + 1), u i) ∨ a = (u j, u (i + 1)) ∨
        a = (u (j + 1), u (i + 1))) : F a ∈ V v := by
      refine interior_subset (hv ?_)
      rw [Metric.mem_ball]
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp only [Prod.dist_eq, dist_self, max_lt_iff, hnear, hδ, and_self]
    exact hVT v _ (mem ha) _ (mem hb) _ (mem hc)
  -- points on the segments from `p`
  have hbet {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n + 1) :
      dist p (F (u j, u i)) + dist (F (u j, u i)) (F (u j, u (i + 1))) =
      dist p (F (u j, u (i + 1))) := by
    have hg := hG p (σ (u j)) (hlt _ (hu hj))
    have e₁ := hu (i := i) (by lia)
    have e₂ := hu (i := i + 1) (by lia)
    simp only [F, clamp_eq (hu hj), clamp_eq e₁, clamp_eq e₂]
    rw [hg.dist_source_apply e₁, hg.dist_source_apply e₂, hg.dist_eq _ e₁ _ e₂, abs_sub_comm,
      abs_of_nonneg (by linarith [hustep i])]
    ring
  -- thin triangles
  have thin {j : ℕ} (hj : j ≤ n) : ∀ i ≤ n + 1,
    TriangleLE κ p (F (u j, u i)) (F (u (j + 1), u i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 {j : ℕ} (hj : j ≤ n + 1) : F (u j, u 0) = p := by
        have : u 0 = 0 := by simp [u]
        simp only [F, clamp_eq (hu hj), clamp_eq (hu (i := 0) (by lia))]
        rw [this, (hG p (σ (u j)) (hlt _ (hu hj))).source]
      rw [h0 (by lia), h0 (by lia)]
      have : AngleLE κ p p p := fun _ _ _ _ _ _ _ _ h =>
        absurd h (by rw [dist_self]; exact lt_irrefl 0)
      exact ⟨this, this, this⟩
    | succ i ih =>
      intro hi
      have hi' : i ≤ n := by lia
      have h1 : TriangleLE κ p (F (u (j + 1), u i)) (F (u j, u (i + 1))) :=
        .glue hseg huniq (hbet hi' (by lia)) (ih (by lia)).swap.rotate
          (small hi' hj (by simp) (by simp) (by simp))
      exact .glue hseg huniq (hbet hi' (by lia)) h1.swap.rotate
        (small hi' hj (by simp) (by simp) (by simp))
  have hF1 {j : ℕ} (hj : j ≤ n + 1) : F (u j, u (n + 1)) = σ (u j) := by
    have : u (n + 1) = 1 := by simp only [u]; rw [hN]; push_cast; exact div_self (by positivity)
    simp only [F, clamp_eq (hu hj), clamp_eq (hu (i := n + 1) le_rfl)]
    rw [this, (hG p (σ (u j)) (hlt _ (hu hj))).target]
  have strip {j : ℕ} (hj : j ≤ n) : TriangleLE κ p (σ (u j)) (σ (u (j + 1))) := by
    have := thin hj (n + 1) le_rfl
    rwa [hF1 (by lia), hF1 (by lia)] at this
  have u0 : σ (u 0) = y := by simp only [u, Nat.cast_zero, zero_div, hσ.source]
  have u1 : σ (u (n + 1)) = z := by
    have : u (n + 1) = 1 := by simp only [u]; rw [hN]; push_cast; exact div_self (by positivity)
    rw [this, hσ.target]
  have fan : ∀ j ≤ n, TriangleLE κ y p (σ (u (j + 1))) := by
    intro j
    induction j with
    | zero => intro hj; have := strip hj; rw [u0] at this; exact this.swap
    | succ j ih =>
      intro hj
      refine .glue hseg huniq ?_ (ih (by lia)) (strip hj).swap
      have e₁ := hu (i := j + 1) (by lia)
      have e₂ := hu (i := j + 1 + 1) (by lia)
      rw [hσ.dist_source_apply e₁, hσ.dist_source_apply e₂, hσ.dist_eq _ e₁ _ e₂, abs_sub_comm,
        abs_of_nonneg (by linarith [hustep (j + 1)])]
      ring
  rw [← u1]
  exact fan n le_rfl

/-- **The patchwork of Alexandrov in proper spaces.** A proper space of curvature at most `κ` in
which any two points at distance less than `π / √κ` are joined by a unique shortest path is a CAT(κ)
space. -/
theorem isCATSpace_of_properSpace [ProperSpace X] [CurvatureLE κ X] (huniq : UniqueBelow κ X)
    (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) :
    IsCATSpace κ X := by
  have hseg' : ∀ x y : X, ∃ γ : ℝ → X, √κ * dist x y < π → IsGeodesicSegment γ x y := fun x y => by
    by_cases h : √κ * dist x y < π
    · obtain ⟨γ, hγ⟩ := hseg x y h; exact ⟨γ, fun _ => hγ⟩
    · exact ⟨fun _ => x, fun h' => absurd h' h⟩
  choose G hG using hseg'
  refine isCATSpace_of_continuousOn huniq G hG fun p => ?_
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  have hy : √κ * dist p y < π := hy
  -- the values stay in a compact ball, and every cluster point is `G p y t`
  have ev : ∀ᶠ q : X × ℝ in 𝓝[{y | √κ * dist p y < π} ×ˢ Icc 0 1] (y, t),
      G p q.1 q.2 ∈ Metric.closedBall p (dist p y + 1) := by
    have h1 : ∀ᶠ q : X × ℝ in 𝓝 (y, t), dist p q.1 < dist p y + 1 :=
      (tendsto_order.1 ((by fun_prop : Continuous fun q : X × ℝ => dist p q.1).tendsto (y, t))).2 _
      (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q h2 h3
    rw [Metric.mem_closedBall, dist_comm, (hG p q.1 h3.1).dist_source_apply h3.2]
    nlinarith [h3.2.1, h3.2.2, dist_nonneg (x := p) (y := q.1)]
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun g hg => ?_
  obtain ⟨m, -, hm⟩ := (isCompact_closedBall p (dist p y + 1)).ultrafilter_le_nhds
    (g.map fun q : X × ℝ => G p q.1 q.2)
    (le_principal_iff.2 (Filter.mem_map.2 (hg ev)))
  have hm : Tendsto (fun q : X × ℝ => G p q.1 q.2) g (𝓝 m) := hm
  have hq : Tendsto id (g : Filter (X × ℝ)) (𝓝 (y, t)) := hg.trans nhdsWithin_le_nhds
  have hq1 : Tendsto Prod.fst (g : Filter (X × ℝ)) (𝓝 y) := (continuous_fst.tendsto _).comp hq
  have hq2 : Tendsto Prod.snd (g : Filter (X × ℝ)) (𝓝 t) := (continuous_snd.tendsto _).comp hq
  have hs := hg self_mem_nhdsWithin
  have e₁ : dist p m = t * dist p y := by
    refine tendsto_nhds_unique (tendsto_const_nhds.dist hm)
      ((hq2.mul (tendsto_const_nhds.dist hq1)).congr' ?_)
    filter_upwards [hs] with q h3
    rw [(hG p q.1 h3.1).dist_source_apply h3.2]
  have e₂ : dist m y = (1 - t) * dist p y := by
    refine tendsto_nhds_unique (hm.dist hq1)
      (((tendsto_const_nhds.sub hq2).mul (tendsto_const_nhds.dist hq1)).congr' ?_)
    filter_upwards [hs] with q h3
    rw [(hG p q.1 h3.1).dist_apply_target h3.2]
  have hg' := hG p y hy
  have : m = G p y t := huniq p y _ _ hy (by rw [e₁, e₂]; ring) (hg'.dist_add_dist ht)
    (by rw [e₁, hg'.dist_source_apply ht])
  rw [this] at hm
  exact hm

end TopComb.LengthSpaces
