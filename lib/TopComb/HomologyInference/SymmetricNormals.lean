module

public import TopComb.HomologyInference.UnionBalls
public import Mathlib.Analysis.Calculus.TangentCone.Defs

/-!
# Reconstruction of sets without boundary from a union of balls

For a submanifold `X` of `ℝᵈ` without boundary the density condition of
`TopComb.HomologyInference.UnionBalls` can be weakened: if `X` has reach at least `τ`, then a normal
vector at a point and its negative both point to an empty ball of radius `τ`. The proof uses of a
submanifold only that its tangent cones are symmetric, `v ↦ -v`.

* `HasSymmetricTangents X`: the tangent cone of `X` at every point of `X` contains with a vector its
  negative. Here the tangent cone is Mathlib's `posTangentConeAt`: the limits of `c n • d n` with
  `c n ≥ 0`, `d n → 0` and `p + d n ∈ X`.
* `exists_mem_posTangentConeAt`: **Federer's estimate for tangents.** If `X` has reach at least `τ`
  and `p, x ∈ X`, then there is a tangent vector `v` at `p` with `‖x - p - v‖ ≤ ‖x - p‖² / (2 τ)`.
* `neg_inner_sub_proj_le`: if the tangent cones are symmetric, then the exterior-ball inequality
  holds also for the opposite normal vectors.
* `deformsOnto_thickening_of_hasSymmetricTangents`: reconstruction from a sample with noise, under
  two inequalities for the radius.
* `deformsOnto_thickening_of_hasSymmetricTangents_of_le`: a suitable radius exists if
  `ε² + (4 √2 - 5) τ² ≤ (τ - η)²`; for a sample without noise (`η = 0`) this is `ε ≤ (2 - √2) τ`.

The range of `ε` and `η` is the one of D. Attali, H. Dal Poz Kouřimská, C. Fillmore, I. Ghosh,
A. Lieutier, E. Stephenson and M. Wintraecken, arXiv:2206.10485, who assume also `η ≤ ε` and show by
examples in dimension at least three that for `η ≤ ε` it cannot be enlarged. For images of smooth
embeddings see `TopComb.HomologyInference.SmoothEmbedding`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace TopComb.HomologyInference

variable {d : ℕ} {X S : Set (EuclideanSpace ℝ (Fin d))} {τ α ε η : ℝ}

/-- The tangent cones of `X` are symmetric: with a tangent vector `v` at a point `p ∈ X` also `-v`
is a tangent vector. This holds for submanifolds without boundary, and for open sets. -/
def HasSymmetricTangents (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p ∈ X, ∀ v ∈ posTangentConeAt X p, -v ∈ posTangentConeAt X p

/-- The distance of a point of the segment between `p, x ∈ X` from `X`. -/
theorem dist_lineMap_proj_mul_le (h : HasReachAtLeast X τ) {p x : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ X) (hx : x ∈ X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htτ : t * dist x p < τ) :
    dist (AffineMap.lineMap p x t) (h.proj (AffineMap.lineMap p x t)) * (2 * τ - t * dist x p) ≤
      t * dist x p ^ 2 := by
  set z : EuclideanSpace ℝ (Fin d) := AffineMap.lineMap p x t with hz
  have hzp : dist z p = t * dist x p := dist_lineMap_proj x p ht.1
  have hzt : z ∈ thickening τ X := mem_thickening_iff.2 ⟨p, hp, hzp.trans_lt htτ⟩
  have h1 := h.normal_inequality hzt hp
  have h2 := h.normal_inequality hzt hx
  have h3 := h.proj_dist_le hzt hp
  set q := h.proj z
  rw [hzp] at h3
  have hd : 0 ≤ t * dist x p := mul_nonneg ht.1 dist_nonneg
  rcases (dist_nonneg : 0 ≤ dist z q).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact mul_nonneg ht.1 (sq_nonneg _)
  -- the weighted sum of the two exterior-ball inequalities
  have hsum : ⟪z - q, z - q⟫ = (1 - t) * ⟪z - q, p - q⟫ + t * ⟪z - q, x - q⟫ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    congr 1
    rw [hz, AffineMap.lineMap_apply_module]
    module
  have hsq : (1 - t) * dist p q ^ 2 + t * dist x q ^ 2 =
      dist z q ^ 2 + t * (1 - t) * dist x p ^ 2 := by
    have e := sq_dist_lineMap p x q t
    have e1 := sq_dist_lineMap p x q 1
    rw [AffineMap.lineMap_apply_one] at e1
    rw [← hz] at e
    rw [dist_comm p q]
    linear_combination t * e1 - e
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm] at hsum
  have hmain : 2 * τ * dist z q ^ 2 ≤ dist z q * (dist z q ^ 2 + t * (1 - t) * dist x p ^ 2) := by
    rw [← hsq, hsum]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h2 ht.1]
  have hdiv : 2 * τ * dist z q ≤ dist z q ^ 2 + t * (1 - t) * dist x p ^ 2 := by
    refine le_of_mul_le_mul_left ?_ h0
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 h0.le, mul_nonneg (mul_nonneg ht.1 ht.1)
    (sq_nonneg (dist x p))]

/-- **Tangent vectors of a set of positive reach.** If `X` has reach at least `τ > 0` and
`p, x ∈ X`, then `X` has a tangent vector `v` at `p` with `2 τ ‖x - p - v‖ ≤ ‖x - p‖²`. After
H. Federer, *Curvature measures* (1959). -/
theorem exists_mem_posTangentConeAt (h : HasReachAtLeast X τ) (hτ : 0 < τ)
    {p x : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) (hx : x ∈ X) :
    ∃ v ∈ posTangentConeAt X p, 2 * τ * ‖x - p - v‖ ≤ dist x p ^ 2 := by
  set ℓ := dist x p with hℓ
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun t => AffineMap.lineMap p x t
  let q : ℝ → EuclideanSpace ℝ (Fin d) := fun t => h.proj (z t)
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hU0 : Tendsto id (U : Filter ℝ) (𝓝 (0 : ℝ)) := hU.trans nhdsWithin_le_nhds
  have hmul : Tendsto (fun t : ℝ => t * ℓ) U (𝓝 0) := by simpa using hU0.mul_const ℓ
  have hev : ∀ᶠ t in (U : Filter ℝ), 0 < t ∧ t ≤ 1 ∧ t * ℓ < τ := by
    have h0 : ∀ᶠ t in (U : Filter ℝ), 0 < t := hU self_mem_nhdsWithin
    exact h0.and ((hU0.eventually (Iic_mem_nhds one_pos)).and
      (hmul.eventually (Iio_mem_nhds hτ)))
  -- the difference quotients are close to `x - p`
  have hbd : ∀ᶠ t in (U : Filter ℝ), ‖x - p - t⁻¹ • (q t - p)‖ * (2 * τ - t * ℓ) ≤ ℓ ^ 2 := by
    filter_upwards [hev] with t ⟨ht, ht1, htτ⟩
    have h1 := dist_lineMap_proj_mul_le h hp hx ⟨ht.le, ht1⟩ htτ
    have h2 : x - p - t⁻¹ • (q t - p) = t⁻¹ • (z t - q t) := by
      have hzt : z t = p + t • (x - p) := by
        simp only [z, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      rw [hzt, show p + t • (x - p) - q t = t • (x - p) - (q t - p) by abel,
        smul_sub t⁻¹ (t • (x - p)), smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, ← dist_eq_norm, mul_assoc,
      inv_mul_le_iff₀ ht]
    exact h1
  have hcpt : ∀ᶠ t in (U : Filter ℝ),
      t⁻¹ • (q t - p) ∈ closedBall (x - p) (ℓ ^ 2 / τ) := by
    filter_upwards [hbd, hev] with t ht ⟨_, _, htτ⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm, le_div_iff₀ hτ]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans ht
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (x - p) (ℓ ^ 2 / τ)).ultrafilter_le_nhds'
    (U.map fun t : ℝ => t⁻¹ • (q t - p)) hcpt
  have hv' : Tendsto (fun t : ℝ => t⁻¹ • (q t - p)) U (𝓝 v) := hv
  refine ⟨v, ?_, ?_⟩
  · refine mem_tangentConeAt_of_seq (U : Filter ℝ) (fun t => Real.toNNReal t⁻¹)
      (fun t => q t - p) ?_ ?_ ?_
    · have := hU0.smul hv'
      rw [zero_smul] at this
      refine this.congr' ?_
      filter_upwards [hev] with t ⟨ht, _⟩
      simp [smul_smul, mul_inv_cancel₀ ht.ne']
    · filter_upwards [hev] with t ⟨ht, ht1, htτ⟩
      rw [add_sub_cancel]
      refine h.proj_mem (mem_thickening_iff.2 ⟨p, hp, ?_⟩)
      exact (dist_lineMap_proj x p ht.le).trans_lt htτ
    · refine hv'.congr' ?_
      filter_upwards [hev] with t ⟨ht, _⟩
      rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 ht.le)]
  · have h1 : Tendsto (fun t : ℝ => ‖x - p - t⁻¹ • (q t - p)‖ * (2 * τ - t * ℓ)) U
        (𝓝 (‖x - p - v‖ * (2 * τ - 0))) :=
      (tendsto_const_nhds.sub hv').norm.mul (tendsto_const_nhds.sub hmul)
    have := le_of_tendsto h1 hbd
    linarith

/-- The angle between a normal vector and a tangent vector is at least a right angle. -/
theorem inner_sub_proj_posTangentConeAt_nonpos (h : HasReachAtLeast X τ)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ thickening τ X)
    (hv : v ∈ posTangentConeAt X (h.proj u)) : ⟪u - h.proj u, v⟫ ≤ 0 := by
  have hτ : 0 < τ := dist_nonneg.trans_lt (h.proj_dist_lt hu)
  obtain ⟨ι, l, hl, c, e, he, hmem, hce⟩ := exists_fun_of_mem_tangentConeAt hv
  have h1 : Tendsto (fun n => 2 * τ * ⟪u - h.proj u, c n • e n⟫) l
      (𝓝 (2 * τ * ⟪u - h.proj u, v⟫)) := (tendsto_const_nhds.inner hce).const_mul _
  have h2 : Tendsto (fun n => dist u (h.proj u) * (‖c n • e n‖ * ‖e n‖)) l
      (𝓝 (dist u (h.proj u) * (‖v‖ * ‖(0 : EuclideanSpace ℝ (Fin d))‖))) :=
    (hce.norm.mul he.norm).const_mul _
  have h3 : 2 * τ * ⟪u - h.proj u, v⟫ ≤ dist u (h.proj u) *
      (‖v‖ * ‖(0 : EuclideanSpace ℝ (Fin d))‖) := by
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hmem] with n hn
    have := h.normal_inequality hu hn
    rw [add_sub_cancel_left, dist_eq_norm (h.proj u + e n), add_sub_cancel_left] at this
    have hc : ‖((c n : NNReal) : ℝ)‖ = c n := Real.norm_of_nonneg (c n).2
    rw [NNReal.smul_def, real_inner_smul_right, norm_smul, hc]
    calc _ = (c n : ℝ) * (2 * τ * ⟪u - h.proj u, e n⟫) := by ring
      _ ≤ (c n : ℝ) * (dist u (h.proj u) * ‖e n‖ ^ 2) := mul_le_mul_of_nonneg_left this (c n).2
      _ = _ := by ring
  rw [norm_zero, mul_zero, mul_zero] at h3
  exact nonpos_of_mul_nonpos_right h3 (by positivity)

/-- **The opposite normal vector.** Let `X` be a set of reach at least `τ` with symmetric tangent
cones. If `p` is the nearest point of `u`, then the exterior-ball inequality holds also for the
vector `p - u`. -/
theorem neg_inner_sub_proj_le (h : HasReachAtLeast X τ) (hX : HasSymmetricTangents X)
    {u x : EuclideanSpace ℝ (Fin d)} (hu : u ∈ thickening τ X) (hx : x ∈ X) :
    2 * τ * ⟪h.proj u - u, x - h.proj u⟫ ≤ ‖h.proj u - u‖ * dist x (h.proj u) ^ 2 := by
  have hτ : 0 < τ := dist_nonneg.trans_lt (h.proj_dist_lt hu)
  have hp := h.proj_mem hu
  obtain ⟨v, hv, hvx⟩ := exists_mem_posTangentConeAt h hτ hp hx
  have h1 := inner_sub_proj_posTangentConeAt_nonpos h hu (hX _ hp v hv)
  set p := h.proj u
  have h2 : ⟪p - u, x - p⟫ = ⟪p - u, x - p - v⟫ + ⟪u - p, -v⟫ := by
    rw [inner_neg_right, ← inner_neg_left, neg_sub, ← inner_add_right, sub_add_cancel]
  calc 2 * τ * ⟪p - u, x - p⟫ ≤ 2 * τ * (‖p - u‖ * ‖x - p - v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [real_inner_le_norm (p - u) (x - p - v)]
    _ = ‖p - u‖ * (2 * τ * ‖x - p - v‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hvx (norm_nonneg _)

/-- For a set with symmetric tangent cones, the part of the open offset of radius `α` is contained
in the offset of the sample of radius `r`. -/
theorem thickening_subset_of_hasSymmetricTangents (h : HasReachAtLeast X τ)
    (hX : HasSymmetricTangents X) {r : ℝ} (hr : 0 < r) (hα : 0 < α) (hατ : α ≤ τ) (hητ : η ≤ τ)
    (hXS : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η)
    (hc : α ^ 2 + ε ^ 2 + α / τ * (ε ^ 2 + τ ^ 2 - (τ - η) ^ 2) ≤ r ^ 2) :
    thickening α X ⊆ thickening r S := by
  intro u hu
  have hτ : 0 < τ := hα.trans_le hατ
  have hut := thickening_mono hατ X hu
  obtain ⟨x₀, hx₀, hux₀⟩ := mem_thickening_iff.1 hu
  have ha := (h.proj_dist_le hut hx₀).trans_lt hux₀
  obtain ⟨s, hs, hps⟩ := hXS _ (h.proj_mem hut)
  obtain ⟨x, hx, hsx⟩ := hS s hs
  have hη : 0 ≤ η := dist_nonneg.trans hsx
  have hn := inner_le_of_dist_le (hsx.trans hητ) (neg_inner_sub_proj_le h hX hut hx)
  have e := sq_dist_lineMap (h.proj u) u s 1
  rw [AffineMap.lineMap_apply_one] at e
  set p := h.proj u
  have hneg : ⟪p - u, s - p⟫ = -⟪u - p, s - p⟫ := by rw [← inner_neg_left, neg_sub]
  rw [hneg, ← dist_eq_norm, dist_comm p u] at hn
  rw [dist_comm p s] at hps
  set a := dist u p
  have ha0 : 0 ≤ a := dist_nonneg
  have hL : dist s p ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg hps 2
  have hA : (τ - η) ^ 2 ≤ (τ - dist s x) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 hητ) (by linarith) 2
  have hB : 0 ≤ ε ^ 2 + τ ^ 2 - (τ - η) ^ 2 := by
    have : (τ - η) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hητ) (by linarith) 2
    linarith [sq_nonneg ε]
  have h1 : -2 * ⟪u - p, s - p⟫ ≤ a / τ * (ε ^ 2 + τ ^ 2 - (τ - η) ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hL (neg_le_neg hA)) ha0]
  have h2 : a / τ * (ε ^ 2 + τ ^ 2 - (τ - η) ^ 2) ≤ α / τ * (ε ^ 2 + τ ^ 2 - (τ - η) ^ 2) := by
    gcongr
  have h3 : a ^ 2 < α ^ 2 := pow_lt_pow_left₀ ha ha0 two_ne_zero
  refine mem_thickening_iff.2 ⟨s, hs, (sq_lt_sq₀ dist_nonneg hr.le).1 ?_⟩
  linarith

/-- **Reconstruction of a set without boundary from a sample.** Let `X` be a set of reach at least
`τ` whose tangent cones are symmetric, for example a submanifold without boundary. Let `S` be a set
such that every point of `X` has distance at most `ε` from a point of `S` and every point of `S` has
distance at most `η ≤ τ` from a point of `X`. If there is an `α ∈ (0, τ]` with
`α² + ε² + (α / τ) (ε² + τ² - (τ - η)²) ≤ r² ≤ (τ - η)² - (τ - α)²`, then the union of the open
balls of radius `r > 0` about the points of `S` deformation retracts to `X`.

After D. Attali et al., arXiv:2206.10485. -/
theorem deformsOnto_thickening_of_hasSymmetricTangents (h : HasReachAtLeast X τ)
    (hX : HasSymmetricTangents X) {r : ℝ} (hr : 0 < r) (hα : 0 < α) (hατ : α ≤ τ) (hητ : η ≤ τ)
    (hXS : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η)
    (hc : α ^ 2 + ε ^ 2 + α / τ * (ε ^ 2 + τ ^ 2 - (τ - η) ^ 2) ≤ r ^ 2)
    (hrτ : r ^ 2 ≤ (τ - η) ^ 2 - (τ - α) ^ 2) :
    DeformsOnto (thickening r S) X := by
  have hcov := thickening_subset_of_hasSymmetricTangents h hX hr hα hατ hητ hXS hS hc
  rw [thickening_eq_biUnion_ball (E := S)] at hcov ⊢
  refine deformsOnto_iUnion_ball h hα (r := fun _ => r) (fun _ _ => hr.le) (fun s hs => ?_) hcov
  obtain ⟨x, hx, hsx⟩ := hS s hs
  refine ⟨x, hx, hsx.trans hητ, hrτ.trans (sub_le_sub_right ?_ _)⟩
  exact pow_le_pow_left₀ (sub_nonneg.2 hητ) (by linarith) 2

/-- **Reconstruction of a set without boundary, the condition on density and noise.** Let `X` be a
set of reach at least `τ > 0` whose tangent cones are symmetric, for example a submanifold without
boundary. Let `S` be a set such that every point of `X` has distance at most `ε` from a point of `S`
and every point of `S` has distance at most `η ≤ τ` from a point of `X`. If
`ε² + (4 √2 - 5) τ² ≤ (τ - η)²`, then the union of the open balls of radius
`r = √((τ - η)² - (6 - 4 √2) τ²)` about the points of `S` deformation retracts to `X`.

This is the condition of D. Attali et al., arXiv:2206.10485, for submanifolds. -/
theorem deformsOnto_thickening_of_hasSymmetricTangents_of_le (h : HasReachAtLeast X τ)
    (hX : HasSymmetricTangents X) (hτ : 0 < τ) (hητ : η ≤ τ)
    (hXS : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η)
    (hc : ε ^ 2 + (4 * √2 - 5) * τ ^ 2 ≤ (τ - η) ^ 2) :
    DeformsOnto (thickening (√((τ - η) ^ 2 - (6 - 4 * √2) * τ ^ 2)) S) X := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hlo : 1.4 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √2 < 1.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hr : 0 < (τ - η) ^ 2 - (6 - 4 * √2) * τ ^ 2 := by nlinarith [sq_nonneg ε]
  refine deformsOnto_thickening_of_hasSymmetricTangents h hX (Real.sqrt_pos.2 hr)
    (α := (√2 - 1) * τ) (mul_pos (by linarith) hτ) (mul_le_of_le_one_left hτ.le (by linarith)) hητ
    hXS hS ?_ ?_
  · rw [Real.sq_sqrt hr.le, mul_div_cancel_right₀ _ hτ.ne']
    have h3 := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 2)
    nlinarith
  · rw [Real.sq_sqrt hr.le]
    nlinarith

/-- **Reconstruction of a set without boundary from a sample in it.** Let `X` be a set of reach at
least `τ > 0` whose tangent cones are symmetric, for example a submanifold without boundary. Let
`S ⊆ X` be such that every point of `X` has distance at most `ε ≤ (2 - √2) τ` from a point of `S`.
Then the union of the open balls of radius `√(4 √2 - 5) τ` about the points of `S` deformation
retracts to `X`. -/
theorem deformsOnto_thickening_of_hasSymmetricTangents_of_subset (h : HasReachAtLeast X τ)
    (hX : HasSymmetricTangents X) (hτ : 0 < τ) (hε : 0 ≤ ε) (hSX : S ⊆ X)
    (hXS : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) (hc : ε ≤ (2 - √2) * τ) :
    DeformsOnto (thickening (√(4 * √2 - 5) * τ) S) X := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hlo : 1.4 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have key := deformsOnto_thickening_of_hasSymmetricTangents_of_le h hX (ε := ε) (η := 0) hτ hτ.le
    hXS (fun s hs => ⟨s, hSX hs, by simp⟩) (by
      have := pow_le_pow_left₀ hε hc 2
      nlinarith)
  rwa [show (τ - 0) ^ 2 - (6 - 4 * √2) * τ ^ 2 = (4 * √2 - 5) * τ ^ 2 by ring,
    Real.sqrt_mul (by linarith), Real.sqrt_sq hτ.le] at key

end TopComb.HomologyInference
