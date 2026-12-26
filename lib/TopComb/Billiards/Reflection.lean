module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

/-!
# Reflection in the boundary of a convex set

A point moves in a Euclidean space along a segment with unit velocity `u`, hits a convex set `C` at
a point `w` of its boundary, and leaves with unit velocity `v`. The law of reflection says that `v`
is the mirror image of `u` in a hyperplane that supports `C` at `w` (`ReflectsAt C w u v`). If the
boundary of `C` is smooth then this hyperplane is the tangent plane.

The law of reflection is a condition on the length of broken lines: the broken line from `x` through
`w` to `y` is reflected at `w`, or is straight, if and only if `w` is the point of `C` for which the
sum of the distances from `x` and `y` is minimal (`isMinOn_dist_add_dist_iff_reflectsAt`). No
smoothness is needed.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.4.

## Main definitions

* `IsOuterNormal C w ν`: `ν` is a unit vector and `C` is in the half-space `⟪ν, z - w⟫ ≤ 0`.
* `ReflectsAt C w u v`: the law of reflection at a point `w` of `C`.
* `IsSmoothAt C w`: there is exactly one outer normal at `w`.

## Main results

* `eq_or_reflectsAt_iff`: for unit vectors `u` and `v`, no deflection or reflection means
  `0 ≤ ⟪u - v, z - w⟫` for all points `z` of `C`.
* `isMinOn_dist_add_dist_iff_reflectsAt`: reflection means minimal length.
* `IsSmoothAt.reflectsAt_iff`: at a smooth point of the boundary the law of reflection says that
  the velocities have the same projection onto the tangent plane.
* `isSmoothAt_of_hasGradientAt`: the points of a regular level of a differentiable function are
  smooth.
-/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace TopComb.Billiards

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {u v w x y ν : E}

/-! ### Outer normals -/

/-- A unit vector `ν` is an **outer normal** of the set `C` at `w` if `C` is contained in the
half-space of the points `z` with `⟪ν, z - w⟫ ≤ 0`. -/
structure IsOuterNormal (C : Set E) (w ν : E) : Prop where
  /-- Outer normals have length one. -/
  norm_eq : ‖ν‖ = 1
  /-- The set is on the inner side of the hyperplane. -/
  inner_le : ∀ z ∈ C, ⟪ν, z - w⟫ ≤ 0

theorem IsOuterNormal.mono {D : Set E} (h : IsOuterNormal C w ν) (hD : D ⊆ C) :
    IsOuterNormal D w ν :=
  ⟨h.norm_eq, fun z hz ↦ h.inner_le z (hD hz)⟩

/-- An outer normal at `w` is strictly negative on the directions into the interior. -/
theorem IsOuterNormal.inner_lt_of_mem_interior (h : IsOuterNormal C w ν) {z : E}
    (hz : z ∈ interior C) : ⟪ν, z - w⟫ < 0 := by
  have h1 : Tendsto (fun s : ℝ ↦ z + s • ν) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ ↦ z + s • ν := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 hz)).and
    self_mem_nhdsWithin).exists
  have := h.inner_le _ hs
  rw [add_sub_right_comm, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    h.norm_eq] at this
  have hs0 : (0 : ℝ) < s := hs0
  linarith

/-- A point with an outer normal is not in the interior. -/
theorem IsOuterNormal.notMem_interior (h : IsOuterNormal C w ν) : w ∉ interior C := fun hw ↦ by
  simpa using h.inner_lt_of_mem_interior hw

/-- A point of the boundary of a convex set with interior points has an outer normal. -/
theorem exists_isOuterNormal [CompleteSpace E] (hC : Convex ℝ C) (hne : (interior C).Nonempty)
    (hw : w ∉ interior C) : ∃ ν, IsOuterNormal C w ν := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hw
  set g := (InnerProductSpace.toDual ℝ E).symm f with hg
  have hgf (z : E) : ⟪g, z⟫ = f z := InnerProductSpace.toDual_symm_apply
  obtain ⟨p, hp⟩ := hne
  have hg0 : g ≠ 0 := by
    intro h0
    have := hf p hp
    rw [← hgf, ← hgf, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  refine ⟨‖g‖⁻¹ • g, norm_smul_inv_norm hg0, fun z hz ↦ ?_⟩
  have hz' : z ∈ closure (interior C) := by
    rw [hC.closure_interior_eq_closure_of_nonempty_interior ⟨p, hp⟩]
    exact subset_closure hz
  have : f z ≤ f w :=
    closure_minimal (fun a ha ↦ (hf a ha).le) (isClosed_le f.continuous continuous_const) hz'
  rw [real_inner_smul_left, inner_sub_right, hgf, hgf]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-! ### The law of reflection -/

/-- **The law of reflection**: a point that arrives at the point `w` of the convex set `C` with the
velocity `u` leaves it with the velocity `v`. There is a hyperplane that supports `C` at `w`, with
outer normal `ν`, such that `v` is the mirror image of `u`. The point arrives from the outer side.
-/
def ReflectsAt (C : Set E) (w u v : E) : Prop :=
  w ∈ C ∧ ∃ ν, IsOuterNormal C w ν ∧ ⟪ν, u⟫ < 0 ∧ (ℝ ∙ ν)ᗮ.reflection u = v

theorem reflection_eq_sub (hν : ‖ν‖ = 1) (u : E) :
    (ℝ ∙ ν)ᗮ.reflection u = u - (2 * ⟪ν, u⟫) • ν := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hν]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, neg_sub, two_nsmul, two_mul,
    add_smul]

namespace ReflectsAt

theorem mem (h : ReflectsAt C w u v) : w ∈ C := h.1

theorem norm_eq (h : ReflectsAt C w u v) : ‖v‖ = ‖u‖ := by
  obtain ⟨ν, -, -, rfl⟩ := h.2
  exact LinearIsometryEquiv.norm_map _ _

theorem ne (h : ReflectsAt C w u v) : u ≠ v := by
  obtain ⟨ν, hν, hu, rfl⟩ := h.2
  rw [reflection_eq_sub hν.norm_eq, ne_eq, eq_comm, sub_eq_self, smul_eq_zero, not_or]
  exact ⟨by linarith, fun h0 ↦ by simp [h0] at hu⟩

theorem notMem_interior (h : ReflectsAt C w u v) : w ∉ interior C := by
  obtain ⟨ν, hν, -⟩ := h.2
  exact hν.notMem_interior

/-- After the reflection the point moves away from `C`. -/
theorem exists_inner_pos (h : ReflectsAt C w u v) :
    ∃ ν, IsOuterNormal C w ν ∧ 0 < ⟪ν, v⟫ := by
  obtain ⟨ν, hν, hu, rfl⟩ := h.2
  refine ⟨ν, hν, ?_⟩
  rw [reflection_eq_sub hν.norm_eq, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hν.norm_eq]
  linarith

/-- After the reflection the point does not return to `C` along the same line. -/
theorem add_smul_notMem (h : ReflectsAt C w u v) {s : ℝ} (hs : 0 < s) : w + s • v ∉ C := fun h' ↦ by
  obtain ⟨ν, hν, hv⟩ := h.exists_inner_pos
  have := hν.inner_le _ h'
  rw [add_sub_cancel_left, inner_smul_right] at this
  exact absurd (mul_pos hs hv) this.not_gt

/-- The difference of the velocities points into `C`. -/
theorem inner_nonneg (h : ReflectsAt C w u v) {z : E} (hz : z ∈ C) : 0 ≤ ⟪u - v, z - w⟫ := by
  obtain ⟨ν, hν, hu, rfl⟩ := h.2
  rw [reflection_eq_sub hν.norm_eq, sub_sub_cancel, real_inner_smul_left]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hν.inner_le z hz)

/-- The time-reversed motion is reflected as well. -/
theorem symm (h : ReflectsAt C w u v) : ReflectsAt C w (-v) (-u) := by
  obtain ⟨ν, hν, hu, rfl⟩ := h.2
  refine ⟨h.1, ν, hν, ?_, ?_⟩
  · rw [reflection_eq_sub hν.norm_eq, inner_neg_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hν.norm_eq]
    linarith
  · rw [map_neg, Submodule.reflection_reflection]

end ReflectsAt

/-- For unit vectors `u` and `v`, the law of reflection, or `u = v`, means that `u - v` has
nonnegative scalar products with all directions from `w` into `C`. -/
theorem eq_or_reflectsAt_iff (hw : w ∈ C) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u = v ∨ ReflectsAt C w u v) ↔ ∀ z ∈ C, 0 ≤ ⟪u - v, z - w⟫ := by
  refine ⟨?_, fun h ↦ or_iff_not_imp_left.2 fun huv ↦ ?_⟩
  · rintro (rfl | h) z hz
    · simp
    · exact h.inner_nonneg hz
  have h0 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have hn : 0 < ‖v - u‖ := norm_pos_iff.2 h0
  have heq : ⟪v - u, u⟫ = -(‖v - u‖ ^ 2 / 2) := by
    have := norm_sub_sq_real v u
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hu, hv] at this
    rw [hu]
    linarith
  have hneg : ⟪v - u, u⟫ < 0 := by
    rw [heq]
    exact neg_neg_of_pos (by positivity)
  have hν : ‖‖v - u‖⁻¹ • (v - u)‖ = 1 := norm_smul_inv_norm h0
  refine ⟨hw, ‖v - u‖⁻¹ • (v - u), ⟨hν, fun z hz ↦ ?_⟩, ?_, ?_⟩
  · rw [real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [← neg_sub u v, inner_neg_left]
    exact neg_nonpos.2 (h z hz)
  · rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg (by positivity) hneg
  · rw [reflection_eq_sub hν, real_inner_smul_left, heq, smul_smul]
    have : 2 * (‖v - u‖⁻¹ * -(‖v - u‖ ^ 2 / 2)) * ‖v - u‖⁻¹ = -1 := by field_simp
    rw [this, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

/-! ### Reflection and minimal length -/

/-- First-order upper bound for the norm. -/
theorem norm_smul_add_smul_le {r s : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1) (d : E) :
    ‖r • u + s • d‖ ≤ r + s * ⟪u, d⟫ + s ^ 2 * (‖d‖ ^ 2 / (2 * r)) := by
  have h1 : ‖r • u + s • d‖ ^ 2 = r ^ 2 + 2 * r * s * ⟪u, d⟫ + s ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right, hu,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have e : r + s * ⟪u, d⟫ + s ^ 2 * (‖d‖ ^ 2 / (2 * r)) =
      r / 2 + ‖r • u + s • d‖ ^ 2 / (2 * r) := by
    rw [h1]
    field_simp
    ring
  rw [e, ← sub_nonneg]
  have : r / 2 + ‖r • u + s • d‖ ^ 2 / (2 * r) - ‖r • u + s • d‖ =
      (r - ‖r • u + s • d‖) ^ 2 / (2 * r) := by
    field_simp
    ring
  rw [this]
  positivity

/-- **Reflection and minimal length.** Let `w` be a point of a convex set `C`, and let `u` and `v`
be the directions of the segments from `x` to `w` and from `w` to `y`. Among the points `z` of `C`
the sum of the distances from `x` and `y` is minimal at `w` if and only if `u = v` or the broken
line `x w y` satisfies the law of reflection at `w`. -/
theorem isMinOn_dist_add_dist_iff_reflectsAt (hC : Convex ℝ C) (hw : w ∈ C) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : w - x = r • u) (hy : y - w = s • v) :
    IsMinOn (fun z ↦ dist x z + dist z y) C w ↔ u = v ∨ ReflectsAt C w u v := by
  rw [eq_or_reflectsAt_iff hw hu hv]
  have e1 : dist x w = r := by
    rw [dist_comm, dist_eq_norm, hx, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  have e2 : dist w y = s := by
    rw [dist_comm, dist_eq_norm, hy, norm_smul, hv, mul_one, Real.norm_of_nonneg hs.le]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · set K := ‖z - w‖ ^ 2 / (2 * r) + ‖z - w‖ ^ 2 / (2 * s)
    have key (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : 0 ≤ ⟪u - v, z - w⟫ + t * K := by
      have hm : w + t • (z - w) ∈ C := hC.add_smul_sub_mem hw hz ⟨ht.le, ht1⟩
      have h1 : dist x w + dist w y ≤ dist x (w + t • (z - w)) + dist (w + t • (z - w)) y := h hm
      have h2 : dist x (w + t • (z - w)) ≤
          r + t * ⟪u, z - w⟫ + t ^ 2 * (‖z - w‖ ^ 2 / (2 * r)) := by
        rw [dist_comm, dist_eq_norm, add_sub_right_comm, hx]
        exact norm_smul_add_smul_le hr hu _
      have h3 : dist (w + t • (z - w)) y ≤
          s + -t * ⟪v, z - w⟫ + (-t) ^ 2 * (‖z - w‖ ^ 2 / (2 * s)) := by
        rw [dist_comm, dist_eq_norm, ← sub_sub, hy, sub_eq_add_neg, ← neg_smul]
        exact norm_smul_add_smul_le hs hv _
      have h4 : 0 ≤ t * (⟪u - v, z - w⟫ + t * K) := by
        rw [inner_sub_left]
        simp only [K]
        linarith
      exact nonneg_of_mul_nonneg_right h4 ht
    have hlim : Tendsto (fun t : ℝ ↦ ⟪u - v, z - w⟫ + t * K) (𝓝[>] 0) (𝓝 ⟪u - v, z - w⟫) := by
      have : Continuous fun t : ℝ ↦ ⟪u - v, z - w⟫ + t * K := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht.1 ht.2
  · have h1 : ⟪u, z - x⟫ ≤ dist x z := by
      rw [dist_comm, dist_eq_norm]
      simpa [hu] using real_inner_le_norm u (z - x)
    have h2 : ⟪v, y - z⟫ ≤ dist z y := by
      rw [dist_comm, dist_eq_norm]
      simpa [hv] using real_inner_le_norm v (y - z)
    have h3 := h z hz
    have e3 : z - x = r • u + (z - w) := by rw [← hx]; abel
    have e4 : y - z = s • v - (z - w) := by rw [← hy]; abel
    rw [e3, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu] at h1
    rw [e4, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv] at h2
    rw [inner_sub_left] at h3
    show dist x w + dist w y ≤ dist x z + dist z y
    rw [e1, e2]
    linarith

/-! ### Smooth points of the boundary -/

/-- The set `C` is **smooth** at the point `w` of its boundary if it has exactly one outer normal
there. The hyperplane orthogonal to it is the tangent plane. -/
def IsSmoothAt (C : Set E) (w : E) : Prop := ∃! ν, IsOuterNormal C w ν

/-- At a smooth point `w` of a convex set, the directions on the inner side of the tangent plane
lead into the interior. -/
theorem IsSmoothAt.eventually_mem_interior [CompleteSpace E] (h : IsSmoothAt C w) (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) (hw : w ∈ C) (hν : IsOuterNormal C w ν) {d : E}
    (hd : ⟪ν, d⟫ < 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), w + s • d ∈ interior C := by
  obtain ⟨s, hs, hsC⟩ : ∃ s : ℝ, 0 < s ∧ w + s • d ∈ interior C := by
    by_contra! hcon
    have hconv : Convex ℝ ((fun s : ℝ ↦ w + s • d) '' Ici 0) := by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
      obtain rfl : b = 1 - a := by linarith
      refine ⟨a * s + (1 - a) * t, add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht), ?_⟩
      dsimp only
      module
    have hdis : Disjoint (interior C) ((fun s : ℝ ↦ w + s • d) '' Ici 0) := by
      rw [Set.disjoint_left]
      rintro _ hz ⟨s, hs, rfl⟩
      rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
      · exact hν.notMem_interior (by simpa using hz)
      · exact hcon s hs hz
    obtain ⟨f, c, hf1, hf2⟩ := geometric_hahn_banach_open hC.interior isOpen_interior hconv hdis
    set g := (InnerProductSpace.toDual ℝ E).symm f with hg
    have hgf (z : E) : ⟪g, z⟫ = f z := InnerProductSpace.toDual_symm_apply
    have hcw : c ≤ f w := by simpa using hf2 w ⟨0, by simp, by simp⟩
    obtain ⟨p, hp⟩ := hne
    have hg0 : g ≠ 0 := by
      intro h0
      have := (hf1 p hp).trans_le hcw
      rw [← hgf, ← hgf, h0, inner_zero_left, inner_zero_left] at this
      exact lt_irrefl _ this
    have hle (z) (hz : z ∈ C) : f z ≤ c := by
      have hz' : z ∈ closure (interior C) := by
        rw [hC.closure_interior_eq_closure_of_nonempty_interior ⟨p, hp⟩]
        exact subset_closure hz
      exact closure_minimal (fun a ha ↦ (hf1 a ha).le)
        (isClosed_le f.continuous continuous_const) hz'
    have hn : IsOuterNormal C w (‖g‖⁻¹ • g) := by
      refine ⟨norm_smul_inv_norm hg0, fun z hz ↦ ?_⟩
      rw [real_inner_smul_left, inner_sub_right, hgf, hgf]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hle z hz])
    have hfd : 0 ≤ f d := by
      have := hf2 (w + (1 : ℝ) • d) ⟨1, by simp, rfl⟩
      rw [one_smul, map_add] at this
      linarith [hle w hw]
    rw [h.unique hν hn, real_inner_smul_left, hgf] at hd
    exact absurd hd (not_lt.2 (by positivity))
  filter_upwards [Ioc_mem_nhdsGT hs] with t ht
  have hsub := hC.openSegment_closure_interior_subset_interior (subset_closure hw) hsC
  rcases ht.2.eq_or_lt with rfl | hts
  · exact hsC
  refine hsub ⟨1 - t / s, t / s, sub_pos.2 ((div_lt_one hs).2 hts), div_pos ht.1 hs, by ring, ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hs.ne', ← add_assoc, ← add_smul]
  simp

/-- **The law of reflection at a smooth point.** Let `w` be a smooth point of the boundary of a
convex set `C` with outer normal `ν`, and let `u ≠ v` be unit vectors such that the points `w - s u`
with small `s > 0` are not in the interior of `C`. Then the law of reflection says that `u` and `v`
have the same projection onto the tangent plane. -/
theorem IsSmoothAt.reflectsAt_iff [CompleteSpace E] (h : IsSmoothAt C w) (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) (hw : w ∈ C) (hν : IsOuterNormal C w ν) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : u ≠ v) (hout : ∃ᶠ s in 𝓝[>] (0 : ℝ), w - s • u ∉ interior C) :
    ReflectsAt C w u v ↔ (ℝ ∙ ν)ᗮ.starProjection u = (ℝ ∙ ν)ᗮ.starProjection v := by
  have key : (ℝ ∙ ν)ᗮ.starProjection u = (ℝ ∙ ν)ᗮ.starProjection v ↔ ∃ c : ℝ, c • ν = u - v := by
    rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
  rw [key]
  constructor
  · rintro ⟨-, ν', hν', -, rfl⟩
    rw [h.unique hν hν']
    exact ⟨2 * ⟪ν', u⟫, by rw [reflection_eq_sub hν'.norm_eq, sub_sub_cancel]⟩
  · rintro ⟨c, hc⟩
    have hv' : v = u - c • ν := by rw [hc]; abel
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact huv (by simpa using hv'.symm)
    have hcu : c = 2 * ⟪ν, u⟫ := by
      have h1 := norm_sub_sq_real u (c • ν)
      rw [← hv', hu, hv, norm_smul, hν.norm_eq, inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_comm] at h1
      exact mul_left_cancel₀ hc0 (by linarith)
    refine ⟨hw, ν, hν, lt_of_not_ge fun hge ↦ ?_, by rw [reflection_eq_sub hν.norm_eq, ← hcu, hv']⟩
    have hpos : 0 < ⟪ν, u⟫ := hge.lt_of_ne fun h0 ↦ hc0 (by rw [hcu, ← h0, mul_zero])
    have := h.eventually_mem_interior hC hne hw hν (d := -u) (by rw [inner_neg_right]; linarith)
    refine hout (this.mono fun s hs ↦ not_not.2 ?_)
    simpa [sub_eq_add_neg] using hs

/-- A vector `ν` with `⟪ν, d⟫ ≤ 0` for all `d` with `⟪g, d⟫ < 0` is a nonnegative multiple of `g`.
-/
theorem exists_smul_eq_of_forall_inner_nonpos {g : E} (hg : g ≠ 0)
    (h : ∀ d, ⟪g, d⟫ < 0 → ⟪ν, d⟫ ≤ 0) : ∃ c : ℝ, 0 ≤ c ∧ c • g = ν := by
  have hg2 : 0 < ⟪g, g⟫ := real_inner_self_pos.2 hg
  have h1 (d : E) (hd : ⟪g, d⟫ = 0) : ⟪ν, d⟫ ≤ 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ ⟪ν, d - t • g⟫) (𝓝[>] 0) (𝓝 ⟪ν, d⟫) := by
      have : Continuous fun t : ℝ ↦ ⟪ν, d - t • g⟫ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine h _ ?_
    rw [inner_sub_right, hd, inner_smul_right, zero_sub]
    exact neg_neg_of_pos (mul_pos ht hg2)
  have h2 : ν ∈ (ℝ ∙ g)ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro d hd
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hd
    rw [real_inner_comm]
    refine le_antisymm (h1 d hd) ?_
    have := h1 (-d) (by rw [inner_neg_right, hd, neg_zero])
    rwa [inner_neg_right, neg_nonpos] at this
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at h2
  obtain ⟨c, rfl⟩ := h2
  refine ⟨c, ?_, rfl⟩
  have := h (-g) (by rw [inner_neg_right]; linarith)
  rw [inner_neg_right, real_inner_smul_left, neg_nonpos] at this
  exact nonneg_of_mul_nonneg_left this hg2

/-- **Regular levels are smooth.** If near `w` the points with `f z < f w` are in the convex set `C`
with interior points, `w` is not an interior point, and `f` has a gradient `g ≠ 0` at `w`, then `C`
is smooth at `w`. -/
theorem isSmoothAt_of_hasGradientAt [CompleteSpace E] (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) (hw : w ∉ interior C) {f : E → ℝ} {g : E}
    (hf : HasGradientAt f g w) (hg : g ≠ 0) (hfC : ∀ᶠ z in 𝓝 w, f z < f w → z ∈ C) :
    IsSmoothAt C w := by
  have key (ν : E) (hν : IsOuterNormal C w ν) : ν = ‖g‖⁻¹ • g := by
    obtain ⟨c, hc, rfl⟩ := exists_smul_eq_of_forall_inner_nonpos (ν := ν) hg fun d hd ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ f (w + s • d)) ⟪g, d⟫ 0 := by
        have h2 : HasDerivAt (fun s : ℝ ↦ w + s • d) d 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
        have h3 : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (w + (0 : ℝ) • d) := by
          simpa using hf.hasFDerivAt
        simpa [Function.comp_def] using h3.comp_hasDerivAt 0 h2
      have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), f (w + s • d) < f w := by
        have := (h1.hasDerivWithinAt (s := Ioi 0)).limsup_slope_le' (by simp) hd
        filter_upwards [this, self_mem_nhdsWithin] with s hs hs0
        rw [slope_def_field, sub_zero, zero_smul, add_zero, div_lt_iff₀ hs0, zero_mul] at hs
        linarith
      have h5 : Tendsto (fun s : ℝ ↦ w + s • d) (𝓝[>] 0) (𝓝 w) := by
        have : Continuous fun s : ℝ ↦ w + s • d := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
        ((h4.and (h5.eventually hfC)).and self_mem_nhdsWithin).exists
      have := hν.inner_le _ (hs2 hs1)
      rw [add_sub_cancel_left, inner_smul_right] at this
      exact nonpos_of_mul_nonpos_right this hs0
    have h6 := hν.norm_eq
    rw [norm_smul, Real.norm_of_nonneg hc] at h6
    rw [eq_inv_of_mul_eq_one_left h6]
  obtain ⟨ν, hν⟩ := exists_isOuterNormal hC hne hw
  exact ⟨ν, hν, fun ν' hν' ↦ (key ν' hν').trans (key ν hν).symm⟩

end TopComb.Billiards
