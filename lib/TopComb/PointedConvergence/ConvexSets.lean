module

public import TopComb.PointedConvergence.Cones
public import Mathlib.Topology.Algebra.AsymptoticCone
public import Mathlib.Analysis.Normed.Affine.AsymptoticCone

/-!
# Tangent cones and asymptotic cones of convex sets

Let `K` be a convex set in a normed space `E` of finite dimension and `p ∈ K`. The dilated sets
`c (K - p)`, `c > 0`, increase with `c`. The closure of their union is the tangent cone of the
convex set at `p`, and for closed `K` their intersection is its asymptotic cone, which is the set of
the vectors `v` with `p + t v ∈ K` for all `t ≥ 0`. These sets, with the metric of `E` and the point
`0`, are the Gromov–Hausdorff tangent cone and the Gromov–Hausdorff asymptotic cone of `K`.

## Main results

* `tendstoPointed_subtype`: subsets of a metric space that contain a point `q` and converge on all
  balls to a set `B` converge to `B` as pointed spaces.
* `isTangentCone_convex`, `isAsymptoticCone_convex`.
* `iInter_dilation_eq`, `iInter_dilation_eq_asymptoticCone`: descriptions of the intersection.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 7.1.1, 7.1.2 and
  Exercises 8.2.5, 8.2.9
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence

namespace TopComb.PointedConvergence

/-- **Convergence of sets on balls.** Let `A i` and `B` be subsets of a metric space that contain
`q`. Suppose that for all `r` and `ε > 0` eventually every point of `A i` in the ball of radius `r`
about `q` is `ε`-close to `B`, and every point of `B` in this ball is `ε`-close to `A i`. Then the
pointed spaces `(A i, q)` converge to `(B, q)`. -/
theorem tendstoPointed_subtype {E : Type*} [PseudoMetricSpace E] {ι : Type*} {l : Filter ι}
    {A : ι → Set E} {B : Set E} {q : E} (hqA : ∀ i, q ∈ A i) (hqB : q ∈ B)
    (h1 : ∀ r, ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ A i ∩ closedBall q r, ∃ y ∈ B, dist x y ≤ ε)
    (h2 : ∀ r, ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ B ∩ closedBall q r, ∃ x ∈ A i, dist x y ≤ ε) :
    TendstoPointed (fun i ↦ (⟨q, hqA i⟩ : A i)) l (⟨q, hqB⟩ : B) := by
  classical
  refine tendstoPointed_of_forall_ge 4 0 fun r hr ε hε _ ↦ ?_
  filter_upwards [h1 r ε hε, h2 r ε hε] with i hi hi'
  have hex (x : A i) (hx : x ∈ closedBall (⟨q, hqA i⟩ : A i) r) : ∃ y : B, dist (x : E) y ≤ ε :=
    let ⟨y, hy, hxy⟩ := hi x ⟨x.2, hx⟩
    ⟨⟨y, hy⟩, hxy⟩
  have : Nonempty B := ⟨⟨q, hqB⟩⟩
  choose! f hf using hex
  have h0 := hf _ (mem_closedBall_self hr)
  refine ⟨Function.update f ⟨q, hqA i⟩ ⟨q, hqB⟩, ?_⟩
  convert IsPointedApprox.of_dist_base_le (f := f) (p := (⟨q, hqA i⟩ : A i)) (q := (⟨q, hqB⟩ : B))
    (r := r) (ε := 2 * ε) ?_ (fun x hx x' hx' ↦ ?_) (fun y hy ↦ ?_) using 1
  · ring
  · rw [dist_comm]
    exact h0.trans (by linarith)
  · have h3 := hf x hx
    have h4 := hf x' hx'
    have h5 := dist_triangle4 (x : E) (f x) (f x') x'
    have h6 := dist_triangle4 (f x : E) x x' (f x')
    rw [dist_comm (f x' : E)] at h5
    rw [dist_comm (f x : E) x] at h6
    exact abs_le.2 ⟨by rw [Subtype.dist_eq, Subtype.dist_eq]; linarith,
      by rw [Subtype.dist_eq, Subtype.dist_eq]; linarith⟩
  · have hy' : dist (y : E) q ≤ r - 2 * (2 * ε) := hy
    obtain ⟨x, hx, hxy⟩ := hi' y ⟨y.2, mem_closedBall.2 (by linarith)⟩
    have hxr : dist x q ≤ r := by linarith [dist_triangle x y q]
    refine ⟨⟨x, hx⟩, hxr, ?_⟩
    rw [Subtype.dist_eq]
    linarith [hf ⟨x, hx⟩ hxr, dist_triangle_left (f ⟨x, hx⟩ : E) y x]

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {p : E}

/-- The set `c (K - p)`: the image of `K` under the homothety with centre `p` and factor `c`,
translated to the origin. -/
def dilation (K : Set E) (p : E) (c : ℝ) : Set E := (fun x ↦ c • (x - p)) '' K

theorem zero_mem_dilation (hp : p ∈ K) (c : ℝ) : (0 : E) ∈ dilation K p c := ⟨p, hp, by simp⟩

theorem mem_dilation_iff {c : ℝ} (hc : 0 < c) {v : E} :
    v ∈ dilation K p c ↔ p + c⁻¹ • v ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hx
  · exact fun h ↦ ⟨_, h, by simp [smul_smul, mul_inv_cancel₀ hc.ne']⟩

/-- The dilated sets of a convex set increase with the factor. -/
theorem dilation_mono (hK : Convex ℝ K) (hp : p ∈ K) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    dilation K p c ⊆ dilation K p d := fun v hv ↦ by
  have hd := hc.trans_le hcd
  rw [mem_dilation_iff hd]
  rw [mem_dilation_iff hc] at hv
  have h1 := hK.add_smul_sub_mem hp hv
    (⟨by positivity, (div_le_one hd).2 hcd⟩ : c / d ∈ Icc (0 : ℝ) 1)
  convert h1 using 2
  rw [add_sub_cancel_left, smul_smul]
  congr 1
  field_simp

/-- The scaled space `c K` with the point `p` is isometric to `c (K - p)` with the point `0`. -/
theorem pointedIsometric_dilation (hp : p ∈ K) {c : ℝ} (hc : 0 < c) :
    PointedIsometric (toScaled c (⟨p, hp⟩ : K))
      (⟨0, zero_mem_dilation hp c⟩ : dilation K p c) := by
  let f (x : ScaledSpace c K) : dilation K p c :=
    ⟨c • (((toScaled c).symm x : K) - p), mem_image_of_mem _ ((toScaled c).symm x).2⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨toScaled c ⟨x, hx⟩, rfl⟩
  have hiso : Isometry f := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_scaledSpace, Subtype.dist_eq, Subtype.dist_eq, dist_smul₀, dist_sub_right,
      Real.norm_eq_abs]
  have hinj : Function.Injective f := fun x y hxy ↦ (toScaled c).symm.injective <| Subtype.ext <| by
    simpa [f, hc.ne'] using congrArg Subtype.val hxy
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hf⟩, hiso⟩, Subtype.ext (by
    change c • (p - p) = 0
    rw [sub_self, smul_zero])⟩

/-- **The tangent cone of a convex set.** For a convex set `K` in a normed space of finite dimension
and `p ∈ K` let `T` be the closure of the union of the sets `c (K - p)`, `c > 0`. Then `(T, 0)` is
the Gromov–Hausdorff tangent cone of `K` at `p` (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 8.2.5). -/
theorem isTangentCone_convex [FiniteDimensional ℝ E] (hK : Convex ℝ K) (hp : p ∈ K) :
    IsTangentCone (⟨p, hp⟩ : K)
      (⟨0, subset_closure (mem_iUnion₂.2 ⟨1, one_pos, zero_mem_dilation hp 1⟩)⟩ :
        closure (⋃ c > (0 : ℝ), dilation K p c)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine TendstoPointed.congr (p := fun c ↦
    (⟨0, zero_mem_dilation hp c⟩ : dilation K p c)) (tendstoPointed_subtype _ _ ?_ ?_)
    ((eventually_gt_atTop 0).mono fun c hc ↦ pointedIsometric_dilation hp hc)
  · intro r ε hε
    filter_upwards [eventually_gt_atTop 0] with c hc x hx
    exact ⟨x, subset_closure (mem_iUnion₂.2 ⟨c, hc, hx.1⟩), by rw [dist_self]; exact hε.le⟩
  · intro r ε hε
    set T := closure (⋃ c > (0 : ℝ), dilation K p c)
    have hT : IsCompact (T ∩ closedBall 0 r) :=
      (isCompact_closedBall 0 r).inter_left isClosed_closure
    obtain ⟨t, htT, ht, hcov⟩ := totallyBounded_iff_subset.1 hT.totallyBounded
      _ (dist_mem_uniformity (half_pos hε))
    -- each point of the net is close to a point of one of the dilated sets
    have hex (y : E) (hy : y ∈ t) : ∀ᶠ c : ℝ in atTop, ∃ x ∈ dilation K p c, dist x y ≤ ε / 2 := by
      obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.1 (htT hy).1 (ε / 2) (half_pos hε)
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
      filter_upwards [eventually_ge_atTop d] with c hc
      exact ⟨x, dilation_mono hK hp hd hc hxd, by rw [dist_comm]; exact hxy.le⟩
    filter_upwards [ht.eventually_all.2 hex] with c hc y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
    obtain ⟨x, hx, hxz⟩ := hc z hz
    have hyz' : dist y z < ε / 2 := hyz
    exact ⟨x, hx, by linarith [dist_triangle_right x y z]⟩

/-- The intersection of the sets `c (K - p)` consists of the directions of the rays from `p` that
are contained in `K`. -/
theorem iInter_dilation_eq (hp : p ∈ K) :
    ⋂ c > (0 : ℝ), dilation K p c = {v | ∀ t ≥ (0 : ℝ), p + t • v ∈ K} := by
  ext v
  simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h t ht ↦ ?_, fun h c hc ↦ (mem_dilation_iff hc).2 (h _ (inv_nonneg.2 hc.le))⟩
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hp
  · simpa using (mem_dilation_iff (inv_pos.2 ht)).1 (h _ (inv_pos.2 ht))

/-- **The asymptotic cone of a closed convex set.** For a closed convex set `K` in a normed space of
finite dimension and `p ∈ K` the intersection of the sets `c (K - p)`, `c > 0`, with the point `0`
is the Gromov–Hausdorff asymptotic cone of `K` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 8.2.9). -/
theorem isAsymptoticCone_convex [FiniteDimensional ℝ E] (hK : Convex ℝ K) (hKc : IsClosed K)
    (hp : p ∈ K) :
    IsAsymptoticCone (⟨p, hp⟩ : K)
      (⟨0, mem_iInter₂.2 fun c _ ↦ zero_mem_dilation hp c⟩ : ↥(⋂ c > (0 : ℝ), dilation K p c)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine TendstoPointed.congr (p := fun c ↦
    (⟨0, zero_mem_dilation hp c⟩ : dilation K p c)) (tendstoPointed_subtype _ _ ?_ ?_)
    (eventually_mem_nhdsWithin.mono fun c hc ↦ pointedIsometric_dilation hp hc)
  · intro r ε hε
    set B := ⋂ c > (0 : ℝ), dilation K p c
    let V (c : Ioi (0 : ℝ)) : Set E := dilation K p c ∩ closedBall 0 r
    have hcl (c : ℝ) (hc : 0 < c) : IsClosed (dilation K p c) := by
      have h : dilation K p c = (fun v ↦ p + c⁻¹ • v) ⁻¹' K := ext fun v ↦ mem_dilation_iff hc
      rw [h]
      exact hKc.preimage (by fun_prop)
    have hdir : Directed (· ⊇ ·) V := fun c d ↦
      ⟨⟨min c d, lt_min c.2 d.2⟩,
        inter_subset_inter_left _ (dilation_mono hK hp (lt_min c.2 d.2) (min_le_left _ _)),
        inter_subset_inter_left _ (dilation_mono hK hp (lt_min c.2 d.2) (min_le_right _ _))⟩
    have hsub : (⋂ c, V c) ⊆ thickening ε B := fun x hx ↦ by
      refine self_subset_thickening hε _ (mem_iInter₂.2 fun c hc ↦ ?_)
      exact (mem_iInter.1 hx ⟨c, hc⟩).1
    obtain ⟨d, hd⟩ := exists_subset_nhds_of_isCompact hdir
      (fun c ↦ (isCompact_closedBall 0 r).inter_left (hcl c c.2))
      (isOpen_thickening.mem_nhdsSet.2 hsub)
    filter_upwards [Ioc_mem_nhdsGT d.2] with c hc x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1
      (hd ⟨dilation_mono hK hp hc.1 hc.2 hx.1, hx.2⟩)
    exact ⟨y, hy, hxy.le⟩
  · intro r ε hε
    filter_upwards [self_mem_nhdsWithin] with c hc y hy
    exact ⟨y, mem_iInter₂.1 hy.1 c hc, by rw [dist_self]; exact hε.le⟩

/-- The asymptotic cone in the sense of Mathlib of a closed convex set is the intersection of the
sets `c (K - p)`. -/
theorem iInter_dilation_eq_asymptoticCone (hK : Convex ℝ K) (hKc : IsClosed K) (hp : p ∈ K) :
    ⋂ c > (0 : ℝ), dilation K p c = asymptoticCone ℝ K := by
  rw [iInter_dilation_eq hp]
  ext v
  refine ⟨fun h ↦ ?_, fun hv t ht ↦ ?_⟩
  · rw [mem_asymptoticCone_iff]
    have h1 := (tendsto_id (α := ℝ) (x := atTop)).atTop_smul_const_tendsto_asymptoticNhds v
    have h2 := h1.asymptoticNhds_vadd_const p
    refine h2.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa [vadd_eq_add, add_comm] using h t ht
  · have h1 := hK.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hKc ht hv hp
    simpa [vadd_eq_add, add_comm] using h1

end Convex

end TopComb.PointedConvergence
