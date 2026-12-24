module

public import TopComb.Cech.DoubleCoverBoundary
public import TopComb.TransformationGroups.KnotSpacePush

@[expose] public section

/-!
# Functions to the circle that wind once around a point of a surface

A function `w` from a space to the circle that is continuous off a point `a` has a singularity of
index one at `a` if it has no continuous `p`-th root near `a` for `p ≥ 2`
(`TopComb.Surface.IsWindingAt`).

* `TopComb.Surface.windingModel`: the model on the plane, constant off a triangle with the singular
  point as a vertex.
* `TopComb.Surface.eventually_exists_homeomorph`: homeomorphisms that move a point to a near one.
* `TopComb.Surface.exists_isWindingAt`: on a connected surface with nonempty boundary, every
  interior point is a singularity of index one of a function to the circle. Near the boundary the
  model extends by a constant, and homeomorphisms move every interior point there.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb.Surface

/-! ### The model in the plane -/

/-- The function `ℝ² → S¹` that is `1` off the triangle with vertices `(1, 0)`, `(0, ±1)` and on
the segment `p₁ = s (1 - p₀)`, `-1 ≤ s ≤ 1`, of the triangle is `exp (π i (1 + s))`. It is
continuous off the point `(1, 0)`, around which it has degree one. -/
def windingModel (p : EuclideanSpace ℝ (Fin 2)) : Circle :=
  if 1 - p 0 ≤ |p 1| then 1 else Circle.exp (Real.pi * (1 + p 1 / (1 - p 0)))

theorem windingModel_of_le {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 0 ≤ |p 1|) :
    windingModel p = 1 := ite_eq_left h

theorem windingModel_eq {p : EuclideanSpace ℝ (Fin 2)} (h : 0 < 1 - p 0) :
    windingModel p = Circle.exp (Real.pi * (1 + max (-1) (min 1 (p 1 / (1 - p 0))))) := by
  rw [windingModel]
  split_ifs with h1
  · rcases abs_cases (p 1) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : 1 ≤ p 1 / (1 - p 0) := (one_le_div h).2 (h2 ▸ h1)
      rw [min_eq_left h4, max_eq_right (by norm_num), show Real.pi * (1 + 1) = 2 * Real.pi by ring,
        Circle.exp_two_pi]
    · have h4 : p 1 / (1 - p 0) ≤ -1 := by
        rw [div_le_iff₀ h]
        linarith
      rw [min_eq_right (h4.trans (by norm_num)), max_eq_left h4]
      simp
  · obtain ⟨h2, h3⟩ := abs_lt.1 (not_le.1 h1)
    rw [min_eq_right ((div_le_one h).2 h3.le), max_eq_right]
    rw [le_div_iff₀ h]
    linarith

theorem continuousAt_windingModel {p : EuclideanSpace ℝ (Fin 2)} (h : ¬(p 0 = 1 ∧ p 1 = 0)) :
    ContinuousAt windingModel p := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => q 0 := by fun_prop
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => q 1 := by fun_prop
  rcases lt_or_ge 0 (1 - p 0) with hp | hp
  · have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) =>
        Circle.exp (Real.pi * (1 + max (-1) (min 1 (q 1 / (1 - q 0)))))) p := by
      refine Circle.exp.continuous.continuousAt.comp ?_
      have := h1.continuousAt.div (continuous_const.sub h0).continuousAt hp.ne'
      exact continuousAt_const.mul (continuousAt_const.add
        (continuousAt_const.max (continuousAt_const.min this)))
    refine h2.congr ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_const.sub h0)).mem_nhds hp] with q hq
    exact (windingModel_eq hq).symm
  · have hp' : 1 - p 0 < |p 1| := by
      rcases hp.lt_or_eq with hp | hp
      · exact hp.trans_le (abs_nonneg _)
      · rw [hp]
        exact abs_pos.2 fun h3 => h ⟨by linarith, h3⟩
    refine continuousAt_const.congr (f := fun _ => 1) ?_
    filter_upwards [(isOpen_lt (continuous_const.sub h0) h1.abs).mem_nhds hp'] with q hq
    exact (windingModel_of_le (le_of_lt hq)).symm

/-- A function on an interval with values in the `p`-th roots of unity is constant. -/
theorem eq_of_pow_eq_one {p : ℕ} (hp : p ≠ 0) {f : ℝ → Circle} (hf : ContinuousOn f (Icc (-1) 1))
    (h : ∀ s ∈ Icc (-1 : ℝ) 1, f s ^ p = 1) : f 1 = f (-1) := by
  have hfin : ({z : Circle | z ^ p = 1}).Finite := by
    refine Set.Finite.of_finite_image (f := ((↑) : Circle → ℂ)) ?_ Subtype.val_injective.injOn
    refine (Polynomial.nthRoots p (1 : ℂ)).toFinset.finite_toSet.subset ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hp)] using congrArg ((↑) : Circle → ℂ) hz
  exact isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete hf h
    (by norm_num) (by norm_num)

/-- **The model has degree one**: near its singular point it has no `p`-th root for `p ≥ 2`. -/
theorem windingModel_no_root {N : Set (EuclideanSpace ℝ (Fin 2))} (hN : N ∈ 𝓝 !₂[(1 : ℝ), 0])
    {p : ℕ} (hp : 2 ≤ p) {R : EuclideanSpace ℝ (Fin 2) → Circle}
    (hR : ContinuousOn R (N \ {!₂[(1 : ℝ), 0]}))
    (h : ∀ q ∈ N \ {!₂[(1 : ℝ), 0]}, R q ^ p = windingModel q) : False := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < ε := ⟨ε / 4, by linarith, by linarith⟩
  have hmem : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      !₂[1 + δ * a, δ * b] ∈ N := fun a b ha hb => hεN <| by
    rw [mem_ball, EuclideanSpace.dist_eq]
    rw [Real.sqrt_lt' hε]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    simp
    have := (sq_le_one_iff_abs_le_one a).2 ha
    have := (sq_le_one_iff_abs_le_one b).2 hb
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_left ‹a ^ 2 ≤ 1› (sq_nonneg δ),
      mul_le_mul_of_nonneg_left ‹b ^ 2 ≤ 1› (sq_nonneg δ)]
  have hp0 : p ≠ 0 := by omega
  -- the segment through the triangle
  let β : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => !₂[1 + δ * (-1), δ * s]
  have hβ : Continuous β := by fun_prop
  have hβm : ∀ s ∈ Icc (-1 : ℝ) 1, β s ∈ N \ {!₂[(1 : ℝ), 0]} := fun s hs =>
    ⟨hmem _ _ (by norm_num) (abs_le.2 hs), fun h => by
      have := congrFun (congrArg WithLp.ofLp h) 0
      simp [β] at this
      linarith⟩
  -- the path around the singular point outside of the triangle
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => !₂[1 + δ * (1 - 2 * |s|), δ * s]
  have hγ : Continuous γ := by fun_prop
  have hγm : ∀ s ∈ Icc (-1 : ℝ) 1, γ s ∈ N \ {!₂[(1 : ℝ), 0]} := fun s hs => by
    have h1 := abs_le.2 hs
    refine ⟨hmem _ _ (abs_le.2 ⟨by linarith, by linarith [abs_nonneg s]⟩) h1, fun h => ?_⟩
    have h2 := congrFun (congrArg WithLp.ofLp h) 0
    have h3 := congrFun (congrArg WithLp.ofLp h) 1
    simp [γ, hδ.ne'] at h2 h3
    rw [h3] at h2
    simp at h2
  have h1 := eq_of_pow_eq_one hp0 (f := fun s => R (γ s)) (hR.comp hγ.continuousOn hγm)
    fun s hs => by
      rw [h _ (hγm s hs)]
      refine windingModel_of_le ?_
      have := abs_le.2 hs
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_of_pos hδ]
      nlinarith
  have h2 := eq_of_pow_eq_one hp0 (f := fun s => R (β s) * Circle.exp (-(Real.pi * (1 + s) / p)))
    ((hR.comp hβ.continuousOn hβm).mul (by fun_prop)) fun s hs => by
      have h3 : windingModel (β s) = Circle.exp (Real.pi * (1 + s)) := by
        rw [windingModel_eq (by simp [β, hδ])]
        have : (β s) 1 / (1 - (β s) 0) = s := by
          simp [β, hδ.ne']
        rw [this, min_eq_right hs.2, max_eq_right hs.1]
      have h4 : Circle.exp (-(Real.pi * (1 + s) / p)) ^ p = Circle.exp (-(Real.pi * (1 + s))) := by
        rw [← Circle.exp_nsmul]
        congr 1
        rw [nsmul_eq_mul]
        field_simp
      rw [mul_pow, h _ (hβm s hs), h3, h4, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  have h3 : β 1 = γ 1 := by simp [β, γ]; ring
  have h4 : β (-1) = γ (-1) := by simp [β, γ]; ring
  simp only [h3, h4, h1, mul_right_inj] at h2
  rw [show -(Real.pi * (1 + -1) / (p : ℝ)) = 0 by simp, Circle.exp_zero, Circle.exp_eq_one] at h2
  obtain ⟨n, hn⟩ := h2
  have hp' : (0 : ℝ) < p := by positivity
  have h5 : (n : ℝ) * p = -1 := by
    field_simp at hn
    nlinarith [Real.pi_pos]
  have h6 : n * (p : ℤ) = -1 := by exact_mod_cast h5
  have h7 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (-n) (by linarith : (p : ℤ) * -n = 1))
  omega

/-! ### Moving points -/

section Push

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local pushes**: in a Hausdorff space a point with a neighbourhood homeomorphic to `ℝᵐ` is
moved to every near point by a homeomorphism. -/
theorem eventually_exists_homeomorph {φ : E → X} (hφ : IsOpenEmbedding φ) :
    ∀ᶠ y in 𝓝 (φ 0), ∃ h : X ≃ₜ X, h (φ 0) = y := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  filter_upwards [hφ.isOpenMap.image_mem_nhds (ball_mem_nhds (0 : E) one_pos)]
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_ball_zero_iff] at hp
  have hbij := bijective_push (c := (0 : E)) hp 1
  let f : X → X := fun x => if h : ∃ v, φ v = x then φ (push 0 p 1 1 h.choose) else x
  have hf : ∀ v, f (φ v) = φ (push 0 p 1 1 v) := fun v => by
    have h : ∃ w, φ w = φ v := ⟨v, rfl⟩
    simp only [f, dite_eq_left h]
    rw [hφ.injective h.choose_spec]
  have hf' : ∀ x, x ∉ φ '' ball 0 1 → f x = x := fun x hx => by
    by_cases h : ∃ v, φ v = x
    · obtain ⟨v, rfl⟩ := h
      rw [hf, push_of_le one_pos]
      by_contra h1
      exact hx ⟨v, by simpa using not_le.1 h1, rfl⟩
    · exact dite_eq_right h
  have hfr : ∀ x, f x ∈ range φ → x ∈ range φ := fun x hx => by
    by_contra h
    exact h (by rwa [hf' x fun ⟨v, _, hv⟩ => h ⟨v, hv⟩] at hx)
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ φ '' closedBall 0 1
    · obtain ⟨v, -, rfl⟩ := hx
      refine hφ.continuousAt_iff.1 ?_
      have h1 : f ∘ φ = φ ∘ push 0 p 1 1 := funext hf
      rw [h1]
      exact (hφ.continuous.comp ((continuous_push 0 p 1).comp
        (continuous_id.prodMk continuous_const))).continuousAt
    · refine continuousAt_id.congr ?_
      filter_upwards [((isCompact_closedBall (0 : E) 1).image hφ.continuous).isClosed.isOpen_compl
        |>.mem_nhds hx] with y hy
      exact (hf' y fun hy' => hy (image_mono ball_subset_closedBall hy')).symm
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      by_cases hx : x ∈ range φ
      · obtain ⟨v, rfl⟩ := hx
        have h1 : f y ∈ range φ := hxy ▸ (hf v ▸ mem_range_self _)
        obtain ⟨w, rfl⟩ := hfr y h1
        rw [hf, hf] at hxy
        rw [hbij.1 (hφ.injective hxy)]
      · have hy : y ∉ range φ := fun ⟨w, hw⟩ => hx (hfr x (hxy ▸ hw ▸ (hf w ▸ mem_range_self _)))
        rwa [hf' x fun ⟨v, _, hv⟩ => hx ⟨v, hv⟩, hf' y fun ⟨v, _, hv⟩ => hy ⟨v, hv⟩] at hxy
    · intro y
      by_cases hy : y ∈ range φ
      · obtain ⟨v, rfl⟩ := hy
        obtain ⟨w, rfl⟩ := hbij.2 v
        exact ⟨φ w, hf w⟩
      · exact ⟨y, hf' y fun ⟨v, _, hv⟩ => hy ⟨v, hv⟩⟩
  have hcl : IsClosedMap f := fun A hA => by
    have h1 : f '' A = f '' (A ∩ φ '' closedBall 0 1) ∪ (A \ φ '' ball 0 1) := by
      refine (image_mono (t := A ∩ φ '' closedBall 0 1 ∪ A \ φ '' ball 0 1) fun x hx => ?_).antisymm
        ?_ |>.trans ?_
      · by_cases h : x ∈ φ '' ball 0 1
        exacts [.inl ⟨hx, image_mono ball_subset_closedBall h⟩, .inr ⟨hx, h⟩]
      · exact image_mono (union_subset inter_subset_left sdiff_subset)
      · rw [image_union]
        congr 1
        exact (image_congr (g := id) fun x (hx : x ∈ A \ φ '' ball 0 1) => hf' x hx.2).trans
          (image_id _)
    rw [h1]
    refine (((((isCompact_closedBall (0 : E) 1).image hφ.continuous).inter_left hA).image
      hcont).isClosed).union (hA.sdiff (hφ.isOpenMap _ isOpen_ball))
  refine ⟨(Equiv.ofBijective f hfb).toHomeomorphOfContinuousClosed hcont hcl, ?_⟩
  change f (φ 0) = φ p
  rw [hf, push_center, zero_add]

end Push

/-! ### Functions with a singularity of index one -/

section Winding

variable {X : Type*} [TopologicalSpace X]

/-- **A singularity of index one**: a function `w : X → S¹`, continuous off `a`, that has no
continuous `p`-th root on a punctured neighbourhood of `a`, for all `p ≥ 2`. -/
structure IsWindingAt (w : X → Circle) (a : X) : Prop where
  continuousOn : ContinuousOn w {a}ᶜ
  no_root : ∀ N ∈ 𝓝 a, ∀ p : ℕ, 2 ≤ p → ∀ R : X → Circle, ContinuousOn R (N \ {a}) →
    ¬∀ y ∈ N \ {a}, R y ^ p = w y

theorem IsWindingAt.comp_homeomorph {w : X → Circle} {a : X} (h : IsWindingAt w a) (e : X ≃ₜ X) :
    IsWindingAt (w ∘ e.symm) (e a) where
  continuousOn := h.continuousOn.comp e.symm.continuous.continuousOn fun y hy hy' =>
    hy (by rw [← e.apply_symm_apply y, mem_singleton_iff.1 hy']; rfl)
  no_root N hN p hp R hR hRw := by
    have hm : ∀ y ∈ e ⁻¹' N \ {a}, e y ∈ N \ {e a} := fun y hy =>
      ⟨hy.1, fun h1 => hy.2 (e.injective h1)⟩
    refine h.no_root (e ⁻¹' N) (e.continuous.continuousAt hN) p hp (R ∘ e)
      (hR.comp e.continuous.continuousOn hm) fun y hy => ?_
    rw [Function.comp_apply, hRw _ (hm y hy), Function.comp_apply, e.symm_apply_apply]

/-- Near a boundary point, all points off the boundary are singularities of index one. -/
theorem eventually_exists_isWindingAt [T2Space X] {b : X} (hb : b ∈ manifoldBoundary X 1) :
    ∀ᶠ y in 𝓝 b, y ∉ manifoldBoundary X 1 → ∃ w : X → Circle, IsWindingAt w y := by
  classical
  obtain ⟨c, hbc, hb0⟩ := mem_manifoldBoundary_iff_exists_chart.1 hb
  have hval : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    (isClosed_le (f := fun _ => (0 : ℝ)) (g := fun u : EuclideanSpace ℝ (Fin 2) => u 0)
      continuous_const (by fun_prop)).isClosedEmbedding_subtypeVal
  obtain ⟨r, hr, hrc⟩ : ∃ r > 0, Subtype.val ⁻¹' closedBall (c b).1 r ⊆ c.target := by
    have h1 := c.open_target.mem_nhds (c.map_source hbc)
    rw [hval.isInducing.nhds_eq_comap] at h1
    obtain ⟨r, hr, h2⟩ := (nhds_basis_closedBall.comap _).mem_iff.1 h1
    exact ⟨r, hr, h2⟩
  filter_upwards [c.open_source.mem_nhds hbc, ((hval.continuous.continuousAt (x := c b)).comp
    (c.continuousAt hbc)).preimage_mem_nhds
      (ball_mem_nhds _ (by positivity : 0 < r / 4))] with y hyc hyr hyb
  have hcoord : ∀ (u v : EuclideanSpace ℝ (Fin 2)) i, |u i - v i| ≤ dist u v := fun u v i => by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (u - v) i
  set q := c y with hq
  have hyr' : dist q.1 (c b).1 < r / 4 := hyr
  have hq0 : 0 < q.1 0 := q.2.lt_of_ne fun h =>
    hyb (mem_manifoldBoundary_iff_exists_chart.2 ⟨c, hyc, h.symm⟩)
  set δ := q.1 0 with hδ
  -- the coordinates in which the chart of `y` is `(1, 0)`
  let g : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2) := fun z =>
    !₂[z.1 0 / δ, (z.1 1 - q.1 1) / δ]
  have hv0 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 0).comp hval.continuous
  have hv1 : Continuous fun z : EuclideanHalfSpace 2 => z.1 1 :=
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 1).comp hval.continuous
  have hg : Continuous g := by
    have h1 := hv0.div_const δ
    have h2 := (hv1.sub continuous_const).div_const δ
      (f := fun z : EuclideanHalfSpace 2 => z.1 1 - q.1 1)
    fun_prop
  let w : X → Circle := fun x => if x ∈ c.source then windingModel (g (c x)) else 1
  have hws : ∀ x ∈ c.source, w x = windingModel (g (c x)) := fun x hx => ite_eq_left hx
  let K : Set X := c.symm '' (Subtype.val ⁻¹' closedBall (c b).1 r)
  have hK : IsClosed K := ((hval.isCompact_preimage
    (isCompact_closedBall _ _)).image_of_continuousOn (c.continuousOn_symm.mono hrc)).isClosed
  have hwK : ∀ x ∉ K, w x = 1 := fun x hx => by
    by_cases hxc : x ∈ c.source
    · rw [hws x hxc]
      refine windingModel_of_le (not_lt.1 fun h1 => hx ⟨c x, ?_, c.left_inv hxc⟩)
      have h2 : |(c x).1 1 - q.1 1| < δ - (c x).1 0 := by
        have h3 : |((c x).1 1 - q.1 1) / δ| < 1 - (c x).1 0 / δ := by simpa [g] using h1
        rw [abs_div, abs_of_pos hq0, div_lt_iff₀ hq0] at h3
        field_simp at h3
        linarith
      have h4 : 0 ≤ (c x).1 0 := (c x).2
      have h5 := hcoord q.1 (c b).1 0
      have h6 := hcoord q.1 (c b).1 1
      rw [hb0, sub_zero, abs_of_pos hq0] at h5
      change dist (c x).1 (c b).1 ≤ r
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      refine (Real.sqrt_le_left hr.le).2 ?_
      rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, hb0, sub_zero]
      have h7 : |(c x).1 1 - (c b).1 1| ≤ r / 2 := by
        refine (abs_sub_le _ (q.1 1) _).trans ?_
        linarith
      have h8 := sq_le_sq' (abs_le.1 h7).1 (abs_le.1 h7).2
      have h9 : (c x).1 0 ≤ r / 2 := by linarith [abs_nonneg ((c x).1 1 - q.1 1)]
      nlinarith
    · exact ite_eq_right hxc
  refine ⟨w, fun x hx => ContinuousAt.continuousWithinAt ?_, fun N hN p hp R hR hRw => ?_⟩
  · by_cases hxc : x ∈ c.source
    · have h1 : ContinuousAt (fun x => windingModel (g (c x))) x := by
        refine ContinuousAt.comp (f := fun x => g (c x)) (continuousAt_windingModel ?_)
          (hg.continuousAt.comp (c.continuousAt hxc))
        rintro ⟨h1, h2⟩
        refine hx (c.injOn hxc hyc (Subtype.ext ?_))
        have h3 : (c x).1 0 / δ = 1 := h1
        have h4 : ((c x).1 1 - q.1 1) / δ = 0 := h2
        rw [div_eq_one_iff_eq hq0.ne'] at h3
        rw [div_eq_zero_iff, or_iff_left hq0.ne', sub_eq_zero] at h4
        ext i
        fin_cases i
        exacts [h3, h4]
      refine h1.congr ?_
      filter_upwards [c.open_source.mem_nhds hxc] with z hz
      exact (hws z hz).symm
    · have hxK : x ∉ K := fun ⟨z, hz, h⟩ => hxc (h ▸ c.map_target (hrc hz))
      refine continuousAt_const.congr (f := fun _ => 1) ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
      exact (hwK z hz).symm
  · let ι : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2 := fun u =>
      ⟨!₂[max 0 (δ * u 0), q.1 1 + δ * u 1], by simp⟩
    have hι : Continuous ι := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hι1 : ι !₂[(1 : ℝ), 0] = q := by
      refine Subtype.ext ?_
      ext i
      fin_cases i
      · simp only [ι]
        simpa [← hδ] using hq0.le
      · simp [ι]
    have hgι : ∀ u : EuclideanSpace ℝ (Fin 2), 0 < u 0 → g (ι u) = u := fun u hu => by
      ext i
      fin_cases i
      · simp only [g, ι]
        simp [max_eq_right (mul_pos hq0 hu).le, hq0.ne']
      · simp [g, ι, hq0.ne']
    have hιt : ι !₂[(1 : ℝ), 0] ∈ c.target := hι1 ▸ c.map_source hyc
    let N' : Set (EuclideanSpace ℝ (Fin 2)) :=
      {u | ι u ∈ c.target ∧ c.symm (ι u) ∈ N ∧ 0 < u 0}
    have hcι : ContinuousAt (c.symm ∘ ι) !₂[(1 : ℝ), 0] :=
      (c.continuousAt_symm hιt).comp hι.continuousAt
    have hN' : N' ∈ 𝓝 !₂[(1 : ℝ), 0] := by
      filter_upwards [hι.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hιt),
        hcι.preimage_mem_nhds (by rwa [Function.comp_apply, hι1, hq, c.left_inv hyc]),
        (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun u : EuclideanSpace ℝ (Fin 2) => u 0)
          continuous_const (by fun_prop)).mem_nhds (by simp)] with u h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hm : ∀ u ∈ N' \ {!₂[(1 : ℝ), 0]}, c.symm (ι u) ∈ N \ {y} := fun u hu =>
      ⟨hu.1.2.1, fun h1 => hu.2 (by
        have h2 : ι u = ι !₂[(1 : ℝ), 0] := by
          rw [hι1, hq, ← mem_singleton_iff.1 h1, c.right_inv hu.1.1]
        rw [mem_singleton_iff, ← hgι u hu.1.2.2, h2, hgι _ (by simp)])⟩
    refine windingModel_no_root hN' hp (R := R ∘ c.symm ∘ ι) (hR.comp ?_ hm) fun u hu => ?_
    · exact c.continuousOn_symm.comp hι.continuousOn fun u hu => hu.1.1
    · rw [Function.comp_apply, Function.comp_apply, hRw _ (hm u hu),
        hws _ (c.map_target hu.1.1), c.right_inv hu.1.1, hgι u hu.1.2.2]

/-- **Singularities of index one on surfaces with boundary**: every interior point `a` of a
connected surface with nonempty boundary is a singularity of index one of a function to the circle,
continuous off `a`. (On a closed surface the sum of the indices is zero.) -/
theorem exists_isWindingAt [T2Space X] [PreconnectedSpace X]
    (h : IsManifoldWithBoundaryOfDim X 1) (hb : (manifoldBoundary X 1).Nonempty) {a : X}
    (ha : a ∉ manifoldBoundary X 1) : ∃ w : X → Circle, IsWindingAt w a := by
  let S : Set X := {x | x ∉ manifoldBoundary X 1 → ∃ w : X → Circle, IsWindingAt w x}
  -- interior points are moved to near points
  have hpush : ∀ x ∉ manifoldBoundary X 1, ∀ᶠ y in 𝓝 x, ∃ e : X ≃ₜ X, e x = y := fun x hx => by
    obtain ⟨φ, hφ, v, rfl⟩ := (Cech.isLocallyEuclidean_iff.1
      (Cech.isLocallyEuclidean_compl_manifoldBoundary h) ⟨x, hx⟩).map
        (isClosed_manifoldBoundary h).isOpen_compl.isOpenEmbedding_subtypeVal
    have h1 := eventually_exists_homeomorph (φ := fun u => φ (u + v))
      (hφ.comp (Homeomorph.addRight v).isOpenEmbedding)
    simpa only [zero_add] using h1
  have hS : IsClopen S := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      obtain ⟨hx1, hx2⟩ : x ∉ manifoldBoundary X 1 ∧ ¬∃ w : X → Circle, IsWindingAt w x := by
        simpa [S] using hx
      filter_upwards [hpush x hx1, (isClosed_manifoldBoundary h).isOpen_compl.mem_nhds hx1]
      rintro _ ⟨e, rfl⟩ hy hyS
      obtain ⟨w, hw⟩ := hyS hy
      exact hx2 ⟨_, by simpa using hw.comp_homeomorph e.symm⟩
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      by_cases hx1 : x ∈ manifoldBoundary X 1
      · exact eventually_exists_isWindingAt hx1
      · filter_upwards [hpush x hx1]
        rintro _ ⟨e, rfl⟩ _
        obtain ⟨w, hw⟩ := hx hx1
        exact ⟨_, hw.comp_homeomorph e⟩
  obtain ⟨b, hb⟩ := hb
  exact (hS.eq_univ ⟨b, fun h => absurd hb h⟩ ▸ mem_univ a : a ∈ S) ha

/-- Every point of the plane is a singularity of index one. -/
theorem exists_isWindingAt_of_homeomorph (e : EuclideanSpace ℝ (Fin 2) ≃ₜ X) (a : X) :
    ∃ w : X → Circle, IsWindingAt w a := by
  let e' : EuclideanSpace ℝ (Fin 2) ≃ₜ X :=
    (Homeomorph.addRight (e.symm a - !₂[(1 : ℝ), 0])).trans e
  have ha : e' !₂[(1 : ℝ), 0] = a := by simp [e']
  refine ⟨windingModel ∘ e'.symm, fun y hy => ?_, fun N hN p hp R hR hRw => ?_⟩
  · refine (ContinuousAt.comp (continuousAt_windingModel fun h => hy ?_)
      e'.symm.continuous.continuousAt).continuousWithinAt
    rw [mem_singleton_iff, ← ha, ← e'.symm_apply_eq]
    ext i
    fin_cases i
    exacts [h.1, h.2]
  · have hm : ∀ u ∈ e' ⁻¹' N \ {!₂[(1 : ℝ), 0]}, e' u ∈ N \ {a} := fun u hu =>
      ⟨hu.1, fun h => hu.2 (e'.injective (h.trans ha.symm))⟩
    refine windingModel_no_root (e'.continuous.continuousAt (ha.symm ▸ hN)) hp (R := R ∘ e')
      (hR.comp e'.continuous.continuousOn hm) fun u hu => ?_
    rw [Function.comp_apply, hRw _ (hm u hu), Function.comp_apply, e'.symm_apply_apply]

end Winding

end TopComb.Surface
