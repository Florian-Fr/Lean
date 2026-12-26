module

public import TopComb.PointedConvergence.Balls
public import TopComb.MetricConvergence.ScaledSpace

/-!
# Tangent cones and asymptotic cones of metric spaces

Let `p` be a point of a metric space `X`, and let `c X` be the space `X` with all distances
multiplied by `c`. The **Gromov–Hausdorff tangent cone** of `X` at `p` is the limit of the pointed
spaces `(c X, p)` for `c → ∞`, and the **Gromov–Hausdorff asymptotic cone** of `X` is the limit for
`c → 0`, `c > 0`, if the limit exists. Here both are predicates on a pointed space `(C, o)`; the
uniqueness of the limit in the class of complete spaces is the uniqueness theorem for pointed
convergence.

## Main definitions

* `IsScaleInvariant o`: for every `c > 0` the spaces `(c C, o)` and `(C, o)` are isometric.
* `IsTangentCone p o`, `IsAsymptoticCone p o`.

## Main results

* `TendstoPointed.scaled`, `TendstoPointed.scaled_of_tendsto`: scaling of convergent families.
* `IsTangentCone.isScaleInvariant`, `IsAsymptoticCone.isScaleInvariant`; conversely a scale
  invariant space is its own tangent cone and asymptotic cone (`IsScaleInvariant.isTangentCone`,
  `IsScaleInvariant.isAsymptoticCone`), in particular a normed space.
* `isTangentCone_subtype_iff`: the tangent cone depends only on a neighbourhood of the point.
* `isTangentCone_of_almost_isometry`: tangent cones by maps that are nearly isometric near a point.
* `IsAsymptoticCone.of_sublinear`: maps that change distances by a sublinear amount give the same
  asymptotic cones.
* `isAsymptoticCone_iff_base`, `isAsymptoticCone_iff_of_correspondenceEGHDist_ne_top`: the
  asymptotic cone does not depend on the base point, and spaces at finite Gromov–Hausdorff distance
  have the same asymptotic cones.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.2
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence
open scoped ENNReal

namespace TopComb.PointedConvergence

/-! ### Scaling of convergent families -/

section Scaling

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {p : X} {q : Y} {f : X → Y}
  {r ε c : ℝ}

theorem toScaled_mem_closedBall_iff (c : ℝ) {x : X} :
    toScaled c x ∈ closedBall (toScaled c p) r ↔ |c| * dist x p ≤ r := Iff.rfl

/-- An approximation on the ball of radius `r` with error `ε` is, for the scaled spaces, an
approximation on the ball of radius `|c| r` with error `|c| ε`. -/
theorem IsPointedApprox.mapScaled (hf : IsPointedApprox r ε p q f) (hc : c ≠ 0) :
    IsPointedApprox (|c| * r) (|c| * ε) (toScaled c p) (toScaled c q) (mapScaled c f) := by
  have hc' : 0 < |c| := abs_pos.2 hc
  refine ⟨by rw [mapScaled_toScaled, hf.map_base], (toScaled c).surjective.forall.2 fun x hx ↦
    (toScaled c).surjective.forall.2 fun x' hx' ↦ ?_, (toScaled c).surjective.forall.2
    fun y hy ↦ ?_⟩
  · rw [toScaled_mem_closedBall_iff, mul_le_mul_iff_right₀ hc'] at hx hx'
    rw [mapScaled_toScaled, mapScaled_toScaled, dist_toScaled, dist_toScaled, ← mul_sub, abs_mul,
      abs_abs]
    exact mul_le_mul_of_nonneg_left (hf.abs_dist_sub_le hx hx') hc'.le
  · rw [toScaled_mem_closedBall_iff, ← mul_sub, mul_le_mul_iff_right₀ hc'] at hy
    obtain ⟨x, hx, hxy⟩ := hf.exists_dist_le hy
    refine ⟨toScaled c x, ?_, ?_⟩
    · rw [toScaled_mem_closedBall_iff, mul_le_mul_iff_right₀ hc']
      exact hx
    · rw [mapScaled_toScaled, dist_toScaled]
      exact mul_le_mul_of_nonneg_left hxy hc'.le

theorem PointedIsometric.scaled (h : PointedIsometric p q) (c : ℝ) :
    PointedIsometric (toScaled c p) (toScaled c q) :=
  let ⟨e, he⟩ := h
  ⟨scaledCongr c e, by rw [scaledCongr_toScaled, he]⟩

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}

/-- **Scaling of convergent families.** If `(X i, p i)` converges to `(Y, q)` and `c ≠ 0`, then
`(c X i, p i)` converges to `(c Y, q)` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 8.2.3). -/
theorem TendstoPointed.scaled (h : TendstoPointed p l q) (hc : c ≠ 0) :
    TendstoPointed (fun i ↦ toScaled c (p i)) l (toScaled c q) := fun r ε hε ↦ by
  have hc' : 0 < |c| := abs_pos.2 hc
  filter_upwards [h (r / |c|) (ε / |c|) (by positivity)] with i ⟨f, hf⟩
  refine ⟨mapScaled c f, ?_⟩
  convert hf.mapScaled hc using 1 <;> field_simp

/-- If the factors `c i` converge to `d ≠ 0`, then `(c i X i, p i)` converges to `(d Y, q)`. -/
theorem TendstoPointed.scaled_of_tendsto (h : TendstoPointed p l q) {c : ι → ℝ} {d : ℝ}
    (hc : Tendsto c l (𝓝 d)) (hd : d ≠ 0) :
    TendstoPointed (fun i ↦ toScaled (c i) (p i)) l (toScaled d q) := by
  have hd' : 0 < |d| := abs_pos.2 hd
  refine (h.scaled hd).of_approx fun r ε hε ↦ ?_
  have hR : 0 < 4 * (|r| + 1) / |d| := by positivity
  filter_upwards [hc.eventually (closedBall_mem_nhds d (half_pos hd')),
    hc.eventually (closedBall_mem_nhds d (div_pos hε hR))] with i h1 h2
  rw [Real.dist_eq] at h1 h2
  have h3 : |d| ≤ 2 * |c i| := by
    linarith [abs_sub_abs_le_abs_sub d (c i), abs_sub_comm d (c i)]
  have h4 : |(|c i| - |d|)| ≤ ε / (4 * (|r| + 1) / |d|) := (abs_abs_sub_abs_le _ _).trans h2
  have h5 : 0 < |c i| := by linarith
  -- distances that are at most `2 (|r| + 1)` in one of the metrics
  have key (a : ℝ) (ha : 0 ≤ a) (h : |c i| * a ≤ 2 * |r| ∨ |d| * a ≤ |r|) :
      |(|d| * a - |c i| * a)| ≤ ε := by
    have h6 : |d| * a ≤ 4 * (|r| + 1) := by
      rcases h with h | h
      · nlinarith [abs_nonneg r]
      · nlinarith [abs_nonneg r]
    have h7 : a ≤ 4 * (|r| + 1) / |d| := by rwa [le_div_iff₀' hd']
    rw [← sub_mul, abs_mul, abs_of_nonneg ha, abs_sub_comm]
    calc |(|c i| - |d|)| * a ≤ ε / (4 * (|r| + 1) / |d|) * (4 * (|r| + 1) / |d|) := by gcongr
      _ = ε := by field_simp
  refine ⟨fun x ↦ toScaled d ((toScaled (c i)).symm x), rfl,
    (toScaled (c i)).surjective.forall.2 fun x hx ↦
      (toScaled (c i)).surjective.forall.2 fun x' hx' ↦ ?_,
    (toScaled d).surjective.forall.2 fun y hy ↦ ⟨toScaled (c i) y, ?_, ?_⟩⟩
  · rw [toScaled_mem_closedBall_iff] at hx hx'
    simp only [Equiv.symm_apply_apply, dist_toScaled]
    refine key _ dist_nonneg (.inl ?_)
    have := mul_le_mul_of_nonneg_left (dist_triangle_right x x' (p i)) h5.le
    linarith [le_abs_self r]
  · rw [toScaled_mem_closedBall_iff] at hy ⊢
    have := (abs_le.1 (key _ dist_nonneg (.inr (by linarith [le_abs_self r])))).1
    linarith
  · simp only [Equiv.symm_apply_apply, dist_self]
    exact hε.le

end Scaling

/-! ### Scale invariant spaces, tangent cones, asymptotic cones -/

section Definitions

variable {X C D : Type*} [PseudoMetricSpace X] [PseudoMetricSpace C] [PseudoMetricSpace D] {p : X}
  {o : C} {o' : D}

/-- A pointed space `(C, o)` is **scale invariant** if for every `c > 0` the scaled space `(c C, o)`
is isometric to `(C, o)` as a pointed space. (These are the cones of D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 8.2.1.) -/
def IsScaleInvariant (o : C) : Prop := ∀ c : ℝ, 0 < c → PointedIsometric (toScaled c o) o

/-- The pointed space `(C, o)` is a **Gromov–Hausdorff tangent cone** of `X` at `p`: the scaled
spaces `(c X, p)` converge to `(C, o)` for `c → ∞`. The space `C` is unique up to a pointed isometry
if it is required to be complete and `X` is proper (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Definition 8.2.2). -/
def IsTangentCone (p : X) (o : C) : Prop := TendstoPointed (fun c : ℝ ↦ toScaled c p) atTop o

/-- The pointed space `(C, o)` is a **Gromov–Hausdorff asymptotic cone** of `X`: the scaled spaces
`(c X, p)` converge to `(C, o)` for `c → 0`, `c > 0`. This does not depend on `p`
(`isAsymptoticCone_iff_base`) (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 8.2.7). -/
def IsAsymptoticCone (p : X) (o : C) : Prop := TendstoPointed (fun c : ℝ ↦ toScaled c p) (𝓝[>] 0) o

/-- A space is a tangent cone if and only if it is a limit for every sequence of factors that tends
to infinity. -/
theorem isTangentCone_iff_seq : IsTangentCone p o ↔ ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
    TendstoPointed (fun n ↦ toScaled (u n) p) atTop o := tendstoPointed_iff_seq

/-- A space is an asymptotic cone if and only if it is a limit for every sequence of positive
factors that tends to zero. -/
theorem isAsymptoticCone_iff_seq : IsAsymptoticCone p o ↔ ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) →
    (∀ n, 0 < u n) → TendstoPointed (fun n ↦ toScaled (u n) p) atTop o := by
  refine ⟨fun h u hu hu0 ↦ h.comp (tendsto_nhdsWithin_iff.2 ⟨hu, .of_forall hu0⟩), fun h ↦
    tendstoPointed_iff_seq.2 fun u hu ↦ ?_⟩
  obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 hu
  -- change the finitely many members that are not positive
  let v (n : ℕ) : ℝ := if 0 < u n then u n else 1
  have hv (n : ℕ) : 0 < v n := by
    by_cases hn : 0 < u n
    · simpa only [v, ite_eq_left hn] using hn
    · simpa only [v, ite_eq_right hn] using one_pos
  have huv : u =ᶠ[atTop] v := h2.mono fun n hn ↦ (ite_eq_left hn).symm
  refine (h v (h1.congr' huv) hv).congr (huv.mono fun n hn ↦ ?_)
  rw [hn]
  exact .refl _

/-- Asymptotic cones with factors `1 / R`, `R → ∞`. -/
theorem isAsymptoticCone_iff_inv :
    IsAsymptoticCone p o ↔ TendstoPointed (fun R : ℝ ↦ toScaled R⁻¹ p) atTop o := by
  refine ⟨fun h ↦ h.comp tendsto_inv_atTop_nhdsGT_zero, fun h ↦ ?_⟩
  have := h.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine TendstoPointed.congr this (.of_forall fun c ↦ ?_)
  rw [inv_inv]
  exact .refl _

theorem IsTangentCone.congr (h : IsTangentCone p o) (ho : PointedIsometric o o') :
    IsTangentCone p o' := h.congr_limit ho

theorem IsAsymptoticCone.congr (h : IsAsymptoticCone p o) (ho : PointedIsometric o o') :
    IsAsymptoticCone p o' := h.congr_limit ho

theorem IsScaleInvariant.congr (h : IsScaleInvariant o) (ho : PointedIsometric o o') :
    IsScaleInvariant o' := fun c hc ↦ ((ho.symm.scaled c).trans (h c hc)).trans ho

/-- **Scale invariant spaces are their own tangent cones.** -/
theorem IsScaleInvariant.isTangentCone (h : IsScaleInvariant o) : IsTangentCone o o :=
  (tendstoPointed_const atTop o).congr ((eventually_gt_atTop 0).mono h)

/-- **Scale invariant spaces are their own asymptotic cones.** -/
theorem IsScaleInvariant.isAsymptoticCone (h : IsScaleInvariant o) : IsAsymptoticCone o o :=
  (tendstoPointed_const (𝓝[>] 0) o).congr (eventually_mem_nhdsWithin.mono h)

private theorem frequently_ne_zero_atTop : ∃ᶠ c : ℝ in atTop, c ≠ 0 :=
  ((eventually_gt_atTop 0).mono fun _ h ↦ h.ne').frequently

private theorem frequently_ne_zero_nhdsGT : ∃ᶠ c : ℝ in 𝓝[>] 0, c ≠ 0 :=
  Eventually.frequently (eventually_mem_nhdsWithin.mono fun _ h ↦ (h : (0 : ℝ) < _).ne')

/-- The complete tangent cones of proper spaces are proper. -/
theorem IsTangentCone.properSpace [ProperSpace X] [CompleteSpace C] (h : IsTangentCone p o) :
    ProperSpace C :=
  TendstoPointed.properSpace h (frequently_ne_zero_atTop.mono fun _ hc ↦
    have := NeZero.mk hc
    inferInstance)

/-- The complete asymptotic cones of proper spaces are proper. -/
theorem IsAsymptoticCone.properSpace [ProperSpace X] [CompleteSpace C] (h : IsAsymptoticCone p o) :
    ProperSpace C :=
  TendstoPointed.properSpace h (frequently_ne_zero_nhdsGT.mono fun _ hc ↦
    have := NeZero.mk hc
    inferInstance)

end Definitions

section Metric

variable {X C D : Type*} [PseudoMetricSpace X] [MetricSpace C] [MetricSpace D] {p : X}
  {o : C} {o' : D}

/-- **Uniqueness of the tangent cone**, for a proper and a complete one. -/
theorem IsTangentCone.pointedIsometric [ProperSpace C] [CompleteSpace D] (h : IsTangentCone p o)
    (h' : IsTangentCone p o') : PointedIsometric o o' :=
  TendstoPointed.pointedIsometric h h'

/-- **Uniqueness of the asymptotic cone**, for a proper and a complete one. -/
theorem IsAsymptoticCone.pointedIsometric [ProperSpace C] [CompleteSpace D]
    (h : IsAsymptoticCone p o) (h' : IsAsymptoticCone p o') : PointedIsometric o o' :=
  TendstoPointed.pointedIsometric h h'

/-- A limit of scaled spaces along a filter that is invariant under multiplication by all positive
numbers is scale invariant. -/
private theorem isScaleInvariant_of_tendsto [ProperSpace C] {l : Filter ℝ} [l.NeBot]
    (hl : ∀ a : ℝ, 0 < a → Tendsto (fun c ↦ a * c) l l)
    (h : TendstoPointed (fun c : ℝ ↦ toScaled c p) l o) : IsScaleInvariant o := fun a ha ↦ by
  have := NeZero.mk ha.ne'
  have h1 : TendstoPointed (fun c : ℝ ↦ toScaled (a * c) p) l o := h.comp (hl a ha)
  have h2 : TendstoPointed (fun c : ℝ ↦ toScaled (a * c) p) l (toScaled a o) :=
    (h.scaled ha.ne').congr (.of_forall fun c ↦
      PointedIsometric.symm ⟨scaledScaled a c, scaledScaled_toScaled a c p⟩)
  exact h2.pointedIsometric h1

/-- **The tangent cone is a cone**: a proper tangent cone is scale invariant (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, p. 275). -/
theorem IsTangentCone.isScaleInvariant [ProperSpace C] (h : IsTangentCone p o) :
    IsScaleInvariant o :=
  isScaleInvariant_of_tendsto (fun _ ha ↦ tendsto_id.const_mul_atTop ha) h

/-- **The asymptotic cone is a cone**: a proper asymptotic cone is scale invariant. -/
theorem IsAsymptoticCone.isScaleInvariant [ProperSpace C] (h : IsAsymptoticCone p o) :
    IsScaleInvariant o := by
  refine isScaleInvariant_of_tendsto (fun a ha ↦ tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) h
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul a)
  · exact eventually_mem_nhdsWithin.mono fun c hc ↦ mul_pos ha hc

end Metric

/-! ### Normed spaces -/

section Normed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normed spaces are scale invariant. -/
theorem isScaleInvariant_zero : IsScaleInvariant (0 : E) := fun c hc ↦
  PointedIsometric.symm ⟨normedScaled hc.ne', by simp⟩

/-- A normed space is its own tangent cone, at every point. -/
theorem isTangentCone_normedSpace (x : E) : IsTangentCone x (0 : E) :=
  TendstoPointed.congr (isScaleInvariant_zero (E := E)).isTangentCone
    (.of_forall fun c ↦ PointedIsometric.scaled ⟨IsometryEquiv.subRight x, by simp⟩ c)

/-- A normed space is its own asymptotic cone. -/
theorem isAsymptoticCone_normedSpace (x : E) : IsAsymptoticCone x (0 : E) :=
  TendstoPointed.congr (isScaleInvariant_zero (E := E)).isAsymptoticCone
    (.of_forall fun c ↦ PointedIsometric.scaled ⟨IsometryEquiv.subRight x, by simp⟩ c)

end Normed

/-! ### Local maps and tangent cones -/

section Local

variable {X Y C : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace C] {p : X}
  {q : Y} {o : C}

/-- **Almost isometric maps near a point.** Suppose that for every `ε > 0` there are a map
`f : X → Y` with `f p = q` and a radius `ρ > 0` such that
`|d(f x, f x') - d(x, x')| ≤ ε (d(x, p) + d(x', p))` for `x`, `x'` in the ball of radius `ρ` about
`p`, and such that the image of every ball about `p` is a neighbourhood of `q`, with
`d(x, p) ≤ (1 + ε) d(f x, q)` for the preimages. Then every tangent cone of `Y` at `q` is a tangent
cone of `X` at `p`. -/
theorem IsTangentCone.of_almost_isometry (h : IsTangentCone q o)
    (hf : ∀ ε > 0, ∃ f : X → Y, ∃ ρ > 0, f p = q ∧
      (∀ x ∈ closedBall p ρ, ∀ x' ∈ closedBall p ρ,
        |dist (f x) (f x') - dist x x'| ≤ ε * (dist x p + dist x' p)) ∧
      ∀ y ∈ closedBall q ρ, ∃ x, dist x p ≤ (1 + ε) * dist y q ∧ f x = y) :
    IsTangentCone p o := by
  refine TendstoPointed.of_approx h fun r ε hε ↦ ?_
  obtain ⟨f, ρ, hρ, h0, h1, h2⟩ := hf (ε / (2 * (|r| + 1))) (by positivity)
  have hr : 0 < 2 * (|r| + 1) := by positivity
  filter_upwards [eventually_ge_atTop ((|r| + 1) / ρ), eventually_gt_atTop 0] with c hc hc0
  rw [div_le_iff₀ hρ] at hc
  have hsub {x : X} (hx : c * dist x p ≤ r) : x ∈ closedBall p ρ := by
    rw [mem_closedBall]
    refine le_of_mul_le_mul_left ?_ hc0
    linarith [le_abs_self r]
  refine ⟨mapScaled c f, by rw [mapScaled_toScaled, h0], (toScaled c).surjective.forall.2 fun x hx ↦
    (toScaled c).surjective.forall.2 fun x' hx' ↦ ?_, (toScaled c).surjective.forall.2
    fun y hy ↦ ?_⟩
  · rw [toScaled_mem_closedBall_iff, abs_of_pos hc0] at hx hx'
    rw [mapScaled_toScaled, mapScaled_toScaled, dist_toScaled, dist_toScaled, ← mul_sub, abs_mul,
      abs_abs, abs_of_pos hc0]
    refine (mul_le_mul_of_nonneg_left (h1 x (hsub hx) x' (hsub hx')) hc0.le).trans ?_
    have h3 : c * dist x p + c * dist x' p ≤ 2 * (|r| + 1) := by linarith [le_abs_self r]
    calc c * (ε / (2 * (|r| + 1)) * (dist x p + dist x' p))
        = ε / (2 * (|r| + 1)) * (c * dist x p + c * dist x' p) := by ring
      _ ≤ ε / (2 * (|r| + 1)) * (2 * (|r| + 1)) := by gcongr
      _ = ε := by field_simp
  · rw [toScaled_mem_closedBall_iff, abs_of_pos hc0] at hy
    have hy' : y ∈ closedBall q ρ := by
      rw [mem_closedBall]
      refine le_of_mul_le_mul_left ?_ hc0
      linarith [le_abs_self r]
    obtain ⟨x, hx, rfl⟩ := h2 y hy'
    refine ⟨toScaled c x, ?_, by rw [mapScaled_toScaled, dist_self]; exact hε.le⟩
    rw [toScaled_mem_closedBall_iff, abs_of_pos hc0]
    have h3 := mul_le_mul_of_nonneg_left hx hc0.le
    have h4 : ε / (2 * (|r| + 1)) * (c * dist (f x) q) ≤ ε / (2 * (|r| + 1)) * (2 * (|r| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self r, abs_nonneg r]) (by positivity)
    rw [div_mul_cancel₀ _ hr.ne'] at h4
    have h5 : c * ((1 + ε / (2 * (|r| + 1))) * dist (f x) q) =
        c * dist (f x) q + ε / (2 * (|r| + 1)) * (c * dist (f x) q) := by ring
    linarith

/-- **The tangent cone is a local invariant**: a subset that contains a neighbourhood of `p` has the
same tangent cones at `p` as the whole space (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, p. 275). -/
theorem isTangentCone_subtype_iff {s : Set X} (hp : p ∈ s) (hs : s ∈ 𝓝 p) :
    IsTangentCone (⟨p, hp⟩ : s) o ↔ IsTangentCone p o := by
  classical
  obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  refine ⟨fun h ↦ h.of_almost_isometry fun ε hε ↦ ?_, fun h ↦ h.of_almost_isometry fun ε hε ↦ ?_⟩
  · let f (x : X) : s := if hx : x ∈ s then ⟨x, hx⟩ else ⟨p, hp⟩
    have hf {x : X} (hx : x ∈ s) : (f x : X) = x := by simp only [f, dite_eq_left hx]
    refine ⟨f, ρ, hρ, Subtype.ext (hf hp), fun x hx x' hx' ↦ ?_, fun y hy ↦ ⟨y, ?_,
      Subtype.ext (hf y.2)⟩⟩
    · rw [Subtype.dist_eq, hf (hsub hx), hf (hsub hx'), sub_self, abs_zero]
      positivity
    · rw [Subtype.dist_eq]
      exact le_mul_of_one_le_left dist_nonneg (by linarith)
  · refine ⟨Subtype.val, ρ, hρ, rfl, fun x hx x' hx' ↦ ?_, fun y hy ↦ ⟨⟨y, hsub hy⟩, ?_, rfl⟩⟩
    · rw [← Subtype.dist_eq, sub_self, abs_zero]
      positivity
    · rw [Subtype.dist_eq]
      exact le_mul_of_one_le_left dist_nonneg (by linarith)

end Local

/-! ### Large-scale maps and asymptotic cones -/

section Coarse

variable {X Y C : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace C]

/-- **Maps with sublinear distortion.** Let `f : X → Y` be a map such that for every `ε > 0` there
is a constant `K` with `|d(f x, f x') - d(x, x')| ≤ ε (d(x, p) + d(x', p)) + K`, and such that for
every point `y` there is a point `x` with `d(f x, y) ≤ ε d(y, q) + K`. Then every asymptotic cone of
`Y` is an asymptotic cone of `X`. -/
theorem IsAsymptoticCone.of_sublinear {p : X} {q : Y} {o : C} (h : IsAsymptoticCone q o)
    {f : X → Y} (hf : ∀ ε > 0, ∃ K, (∀ x x',
      |dist (f x) (f x') - dist x x'| ≤ ε * (dist x p + dist x' p) + K) ∧
      ∀ y, ∃ x, dist (f x) y ≤ ε * dist y q + K) : IsAsymptoticCone p o := by
  classical
  refine TendstoPointed.of_approx h fun r₀ ε₀ hε₀ ↦ ?_
  -- it suffices to consider small errors and large radii
  set r := max r₀ 1
  have hr : 1 ≤ r := le_max_right _ _
  set ε := min (ε₀ / 4) 1
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε : ε ≤ ε₀ / 4 := min_le_left _ _
  set δ := ε / (8 * r) with hδdef
  have hδ : 0 < δ := by positivity
  have hδr : δ * r = ε / 8 := by rw [hδdef]; field_simp
  have hδ1 : δ ≤ 1 / 8 := by nlinarith
  obtain ⟨K, h1, h2⟩ := hf δ hδ
  have hK : 0 ≤ K := by simpa using h1 p p
  have hlim : ∀ᶠ c : ℝ in 𝓝[>] 0, c * (2 * K + dist (f p) q) ≤ ε / 8 := by
    have h3 : Tendsto (fun c : ℝ ↦ c * (2 * K + dist (f p) q)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (2 * K + dist (f p) q))
    exact h3.eventually_le_const (by positivity)
  filter_upwards [hlim, self_mem_nhdsWithin] with c hc hc0
  have hc0 : 0 < c := hc0
  have hcK : 0 ≤ c * K := by positivity
  have hcp : 0 ≤ c * dist (f p) q := by positivity
  have hc' : 2 * (c * K) + c * dist (f p) q ≤ ε / 8 := by linarith
  refine ⟨_, (IsPointedApprox.of_dist_base_le (f := mapScaled c f) (ε := ε) (r := r)
    (p := toScaled c p) (q := toScaled c q) ?_ ?_ ?_).mono (le_max_left _ _) (by linarith)
      (by positivity)⟩
  · rw [mapScaled_toScaled, dist_toScaled, abs_of_pos hc0]
    linarith
  · refine (toScaled c).surjective.forall.2 fun x hx ↦ (toScaled c).surjective.forall.2
      fun x' hx' ↦ ?_
    rw [toScaled_mem_closedBall_iff, abs_of_pos hc0] at hx hx'
    rw [mapScaled_toScaled, mapScaled_toScaled, dist_toScaled, dist_toScaled, ← mul_sub, abs_mul,
      abs_abs, abs_of_pos hc0]
    refine (mul_le_mul_of_nonneg_left (h1 x x') hc0.le).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hx hx') hδ.le
    linarith
  · refine (toScaled c).surjective.forall.2 fun y hy ↦ ?_
    rw [toScaled_mem_closedBall_iff, abs_of_pos hc0] at hy
    obtain ⟨x, hx⟩ := h2 y
    have h3 := mul_le_mul_of_nonneg_left hx hc0.le
    have h4 : δ * (c * dist y q) ≤ ε / 8 := by
      rw [← hδr]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h5 : c * dist (f x) y ≤ ε / 4 := by linarith
    refine ⟨toScaled c x, ?_, by
      rw [mapScaled_toScaled, dist_toScaled, abs_of_pos hc0]; linarith⟩
    rw [toScaled_mem_closedBall_iff, abs_of_pos hc0]
    have h6 := mul_le_mul_of_nonneg_left (abs_le.1 (h1 x p)).1 hc0.le
    rw [dist_self, add_zero] at h6
    have h7 := mul_le_mul_of_nonneg_left (dist_triangle4 (f x) y q (f p)) hc0.le
    rw [dist_comm q (f p)] at h7
    by_contra! hcon
    nlinarith

/-- An `ε`-isometry `X → Y` transfers asymptotic cones, for all base points. -/
theorem IsAsymptoticCone.of_isApproxIsometry {q : Y} {o : C} (h : IsAsymptoticCone q o) {f : X → Y}
    {ε : ℝ} (hf : IsApproxIsometry ε f) (p : X) : IsAsymptoticCone p o :=
  h.of_sublinear (f := f) fun δ hδ ↦ ⟨ε, fun x x' ↦ (hf.abs_dist_sub_le x x').trans
    (le_add_of_nonneg_left (by positivity)), fun y ↦ (hf.exists_dist_le y).imp fun _ hx ↦
      hx.trans (le_add_of_nonneg_left (by positivity))⟩

/-- **The asymptotic cone does not depend on the base point** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 8.2.8). -/
theorem isAsymptoticCone_iff_base (p p' : X) {o : C} :
    IsAsymptoticCone p o ↔ IsAsymptoticCone p' o :=
  ⟨fun h ↦ h.of_isApproxIsometry (isApproxIsometry_id le_rfl) p',
    fun h ↦ h.of_isApproxIsometry (isApproxIsometry_id le_rfl) p⟩

private theorem exists_isApproxIsometry_of_ne_top (h : correspondenceEGHDist X Y ≠ ⊤) :
    ∃ (f : X → Y) (ε : ℝ), IsApproxIsometry ε f := by
  obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt (X := X) (Y := Y)
    (ε := (correspondenceEGHDist X Y).toReal + 1) (by
      rw [ENNReal.lt_ofReal_iff_toReal_lt h]
      exact lt_add_one _)
  exact ⟨f, _, hf⟩

/-- **Spaces at finite Gromov–Hausdorff distance have the same asymptotic cones**, for all base
points (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.10). -/
theorem isAsymptoticCone_iff_of_correspondenceEGHDist_ne_top (h : correspondenceEGHDist X Y ≠ ⊤)
    (p : X) (q : Y) {o : C} : IsAsymptoticCone p o ↔ IsAsymptoticCone q o := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · obtain ⟨f, ε, hf⟩ := exists_isApproxIsometry_of_ne_top (X := Y) (Y := X)
      (by rwa [correspondenceEGHDist_comm] at h)
    exact hX.of_isApproxIsometry hf q
  · obtain ⟨f, ε, hf⟩ := exists_isApproxIsometry_of_ne_top h
    exact hY.of_isApproxIsometry hf p

/-- A space at finite Gromov–Hausdorff distance from a scale invariant space, for example from a
normed space, has this space as its asymptotic cone (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 8.2.10). -/
theorem IsScaleInvariant.isAsymptoticCone_of_correspondenceEGHDist_ne_top {o : C}
    (ho : IsScaleInvariant o) (h : correspondenceEGHDist X C ≠ ⊤) (p : X) :
    IsAsymptoticCone p o :=
  (isAsymptoticCone_iff_of_correspondenceEGHDist_ne_top h p o).2 ho.isAsymptoticCone

/-- The asymptotic cone of a bounded space is a point. -/
theorem isAsymptoticCone_of_boundedSpace [BoundedSpace X] (p : X) :
    IsAsymptoticCone p PUnit.unit.{1} := by
  refine IsScaleInvariant.isAsymptoticCone_of_correspondenceEGHDist_ne_top (fun c _ ↦
    ⟨⟨(toScaled c).symm, fun x y ↦ by simp [Subsingleton.elim x y]⟩, rfl⟩) ?_ p
  have : Nonempty X := ⟨p⟩
  exact correspondenceEGHDist_ne_top

end Coarse

end TopComb.PointedConvergence
