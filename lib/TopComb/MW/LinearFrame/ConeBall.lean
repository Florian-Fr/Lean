module

public import TopComb.PLTop.DiskCone
public import TopComb.PLTop.PLVocab

@[expose] public section

/-!
# The cone over a PL sphere from a generic apex is a PL ball (LF-D, §5.1, `D̄` for `k = 1`)

BLUEPRINT-LINEAR-FRAME §5.1 (Rev. 1, G-D̄). The up part of `D̄` is the cone from a generic apex
over a PL 2-sphere. The kit's `eventually_generic_isPLBallIn_coneOver` (`Disk.lean`) treats only
closed curves, through polar coordinates on the square. This file proves the statement in every
dimension, through the **homogeneous extension** over the sup-norm ball:

`coneMap a φ x = a + ‖x‖ (φ(x / ‖x‖) − a)`.

On the cone over a facet `{ε x_j = 1}` of the cube, `‖x‖ = ε x_j` is linear, so the map is affine
on the cone over every cell where `φ` is affine.

* `TopComb.MW.LinearFrame.isPiecewiseAffineOn_coneMap`: `φ` PL on the sphere ⇒ `coneMap a φ` PL on the
  ball.
* `TopComb.MW.LinearFrame.injOn_coneMap`: injective if `φ` is, `a ∉ φ(S)` and `a` is on no line through
  two image points.
* `TopComb.MW.LinearFrame.image_coneMap`: the image is `coneOver a (φ '' S)`.
* `TopComb.MW.LinearFrame.isPLBallIn_coneOver_of_sphere`: hence the cone is an embedded PL `m`-ball.

## References

* the MWPos note `BLUEPRINT-LINEAR-FRAME` (unpublished) §5.1; 2612.02152 `PLTop/Disk.lean`, `PLTop/GenericCone.lean`.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.LinearFrame

variable {m d : ℕ}

/-- The homogeneous (cone) extension of `φ` from the sup-norm sphere, with apex `a`. -/
def coneMap (a : Fin d → ℝ) (φ : (Fin m → ℝ) → Fin d → ℝ) (x : Fin m → ℝ) : Fin d → ℝ :=
  AffineMap.lineMap a (φ (‖x‖⁻¹ • x)) ‖x‖

theorem coneMap_zero (a : Fin d → ℝ) (φ : (Fin m → ℝ) → Fin d → ℝ) : coneMap a φ 0 = a := by
  simp [coneMap]

theorem norm_inv_smul_of_ne {x : Fin m → ℝ} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- The sign `±1` of a facet. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- On the cone over the facet `{sgn b · x_j = 1}`: `‖x‖ = sgn b · x_j`. -/
theorem norm_eq_of_facet {x : Fin m → ℝ} {j : Fin m} {b : Bool}
    (h : ∀ l, x l - sgn b * x j ≤ 0 ∧ -x l - sgn b * x j ≤ 0) : ‖x‖ = sgn b * x j := by
  have hj := h j
  have habs : |x j| ≤ sgn b * x j := abs_le.2 ⟨by linarith [hj.2], by linarith [hj.1]⟩
  have h0 : 0 ≤ sgn b * x j := (abs_nonneg _).trans habs
  refine le_antisymm ((pi_norm_le_iff_of_nonneg h0).2 fun l => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [(h l).2], by linarith [(h l).1]⟩
  · refine le_trans ?_ (norm_le_pi_norm x j)
    rw [Real.norm_eq_abs]
    cases b <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] <;>
      [exact neg_le_abs _; exact le_abs_self _]

/-- **The cone extension is PL**: if `φ` is piecewise affine on the unit sphere of the sup norm
(`m ≥ 1`), then `coneMap a φ` is piecewise affine on the unit ball. -/
theorem isPiecewiseAffineOn_coneMap (hm : 1 ≤ m) (a : Fin d → ℝ) {φ : (Fin m → ℝ) → Fin d → ℝ}
    (hφ : TauCeti.IsPiecewiseAffineOn φ (sphere 0 1)) :
    TauCeti.IsPiecewiseAffineOn (coneMap a φ) (closedBall 0 1) := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hφ
  choose N g hg using fun i => TauCeti.isConvexPolyhedron_iff.1 (hC i)
  -- the facet constraints and the scaled cell constraints
  let F₁ : Fin m → Bool → Fin m → ((Fin m → ℝ) →ᴬ[ℝ] ℝ) := fun j b l =>
    (ContinuousLinearMap.proj l - sgn b • ContinuousLinearMap.proj j :
      (Fin m → ℝ) →L[ℝ] ℝ).toContinuousAffineMap
  let F₂ : Fin m → Bool → Fin m → ((Fin m → ℝ) →ᴬ[ℝ] ℝ) := fun j b l =>
    (-ContinuousLinearMap.proj l - sgn b • ContinuousLinearMap.proj j :
      (Fin m → ℝ) →L[ℝ] ℝ).toContinuousAffineMap
  let F₃ : (i : Fin n) → Fin m → Bool → Fin (N i) → ((Fin m → ℝ) →ᴬ[ℝ] ℝ) := fun i j b h =>
    ((g i h).contLinear + (g i h 0 * sgn b) • ContinuousLinearMap.proj j :
      (Fin m → ℝ) →L[ℝ] ℝ).toContinuousAffineMap
  let cell : Fin n × Fin m × Bool → Set (Fin m → ℝ) := fun q =>
    ({x | ∀ l, F₁ q.2.1 q.2.2 l x ≤ 0} ∩ {x | ∀ l, F₂ q.2.1 q.2.2 l x ≤ 0}) ∩
      {x | ∀ h, F₃ q.1 q.2.1 q.2.2 h x ≤ 0}
  let Aff : Fin n × Fin m × Bool → ((Fin m → ℝ) →ᴬ[ℝ] (Fin d → ℝ)) := fun q =>
    ContinuousAffineMap.const ℝ _ a + ((A q.1).contLinear +
      (ContinuousLinearMap.toSpanSingleton ℝ (A q.1 0 - a)).comp
        (sgn q.2.2 • ContinuousLinearMap.proj q.2.1)).toContinuousAffineMap
  have hF₁ : ∀ j b l x, F₁ j b l x = x l - sgn b * x j := fun j b l x => by simp [F₁]
  have hF₂ : ∀ j b l x, F₂ j b l x = -x l - sgn b * x j := fun j b l x => by simp [F₂]
  have hF₃ : ∀ i j b h x, F₃ i j b h x = (g i h).contLinear x + g i h 0 * (sgn b * x j) :=
    fun i j b h x => by simp [F₃, mul_assoc]
  have hgapp : ∀ i h (y : Fin m → ℝ), g i h y = (g i h).contLinear y + g i h 0 := fun i h y => by
    have e := (g i h).contLinear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at e
    rw [e]; abel
  have hAapp : ∀ i (y : Fin m → ℝ), A i y = (A i).contLinear y + A i 0 := fun i y => by
    have e := (A i).contLinear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at e
    rw [e]; abel
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin n × Fin m × Bool) (C := cell)
    (A := Aff) (fun q => ((TauCeti.isConvexPolyhedron_setOf_forall _).inter
      (TauCeti.isConvexPolyhedron_setOf_forall _)).inter
      (TauCeti.isConvexPolyhedron_setOf_forall _)) ?_ ?_
  · -- cover
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (show (fun _ => (1 : ℝ)) ∈ sphere (0 : Fin m → ℝ) 1 by
        rw [mem_sphere_zero_iff_norm]
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]))
      refine mem_iUnion.2 ⟨(i, ⟨0, hm⟩, true), ⟨⟨fun l => ?_, fun l => ?_⟩, fun h => ?_⟩⟩ <;>
        simp [hF₁, hF₂, hF₃]
    · -- a coordinate realizing the norm
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun l => ‖x l‖₊)
      have hjn : ‖x‖ = |x j| := by
        rw [Pi.norm_def, hj]; simp
      set b : Bool := decide (0 ≤ x j)
      have hsb : sgn b * x j = ‖x‖ := by
        rw [hjn]
        by_cases h0 : 0 ≤ x j
        · simp [b, sgn, h0, abs_of_nonneg h0]
        · simp [b, sgn, h0, abs_of_neg (not_le.1 h0)]
      have ht : 0 < ‖x‖ := norm_pos_iff.2 hx0
      set y := ‖x‖⁻¹ • x
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_sphere_zero_iff_norm.2 (norm_inv_smul_of_ne hx0)))
      refine mem_iUnion.2 ⟨(i, j, b), ⟨⟨fun l => ?_, fun l => ?_⟩, fun h => ?_⟩⟩
      · show F₁ j b l x ≤ 0
        rw [hF₁, hsb]
        have := (norm_le_pi_norm x l).trans_eq rfl
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self (x l)]
      · show F₂ j b l x ≤ 0
        rw [hF₂, hsb]
        have := norm_le_pi_norm x l
        rw [Real.norm_eq_abs] at this
        linarith [neg_le_abs (x l)]
      · show F₃ i j b h x ≤ 0
        have hyC : g i h y ≤ 0 := by
          have := hi
          rw [hg i] at this
          exact this h
        rw [hgapp, map_smul, smul_eq_mul] at hyC
        rw [hF₃, hsb]
        have := mul_nonpos_of_nonneg_of_nonpos ht.le hyC
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
        linarith
  · -- the formula on each cell
    rintro ⟨i, j, b⟩ x ⟨hx, ⟨hx1, hx2⟩, hx3⟩
    have hfac : ∀ l, x l - sgn b * x j ≤ 0 ∧ -x l - sgn b * x j ≤ 0 := fun l =>
      ⟨(hF₁ j b l x) ▸ hx1 l, (hF₂ j b l x) ▸ hx2 l⟩
    have hn := norm_eq_of_facet hfac
    have hAff : Aff (i, j, b) x = a + (A i).contLinear x + (sgn b * x j) • (A i 0 - a) := by
      simp [Aff, mul_comm, smul_smul, add_assoc]
    rw [hAff]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [coneMap_zero]
    have ht : 0 < ‖x‖ := norm_pos_iff.2 hx0
    set y := ‖x‖⁻¹ • x with hy
    have hyS : y ∈ sphere (0 : Fin m → ℝ) 1 := mem_sphere_zero_iff_norm.2 (norm_inv_smul_of_ne hx0)
    have hyC : y ∈ C i := by
      rw [hg i]
      intro h
      have h3 : F₃ i j b h x ≤ 0 := hx3 h
      rw [hF₃, ← hn] at h3
      rw [hgapp, hy, map_smul, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 ht.le)
      have key : ‖x‖⁻¹ * ((g i h).contLinear x + g i h 0 * ‖x‖) =
          ‖x‖⁻¹ * (g i h).contLinear x + g i h 0 := by field_simp
      rw [mul_zero, key] at this
      exact this
    have hφy : φ y = A i y := heq i ⟨hyS, hyC⟩
    simp only [coneMap]
    rw [← hy, hφy, hAapp, hy, map_smul, AffineMap.lineMap_apply_module', ← hn]
    rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    module

theorem smul_inv_smul_norm (x : Fin m → ℝ) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- **The cone extension is injective** if `φ` is injective on the sphere, the apex is not an
image point, and the apex lies on no line through two distinct image points. -/
theorem injOn_coneMap {a : Fin d → ℝ} {φ : (Fin m → ℝ) → Fin d → ℝ}
    (hφi : InjOn φ (sphere 0 1)) (ha0 : ∀ y ∈ sphere (0 : Fin m → ℝ) 1, φ y ≠ a)
    (hsec : ∀ y ∈ sphere (0 : Fin m → ℝ) 1, ∀ y' ∈ sphere (0 : Fin m → ℝ) 1, φ y ≠ φ y' →
      ∀ r : ℝ, AffineMap.lineMap (φ y) (φ y') r ≠ a) :
    InjOn (coneMap a φ) (closedBall 0 1) := by
  intro x _ x' _ hxx
  simp only [coneMap, AffineMap.lineMap_apply_module'] at hxx
  set t := ‖x‖
  set t' := ‖x'‖
  set y := t⁻¹ • x
  set y' := t'⁻¹ • x'
  have heq : t • (φ y - a) = t' • (φ y' - a) := by
    rw [smul_sub, smul_sub]; linear_combination (norm := module) hxx
  rcases eq_or_ne x 0 with hx | hx <;> rcases eq_or_ne x' 0 with hx' | hx'
  · rw [hx, hx']
  · exfalso
    have ht : t = 0 := by simp [t, hx]
    rw [ht, zero_smul] at heq
    have ht' : t' ≠ 0 := norm_ne_zero_iff.2 hx'
    have := (smul_eq_zero.1 heq.symm).resolve_left ht'
    exact ha0 y' (mem_sphere_zero_iff_norm.2 (norm_inv_smul_of_ne hx')) (sub_eq_zero.1 this)
  · exfalso
    have ht' : t' = 0 := by simp [t', hx']
    rw [ht', zero_smul] at heq
    have ht : t ≠ 0 := norm_ne_zero_iff.2 hx
    have := (smul_eq_zero.1 heq).resolve_left ht
    exact ha0 y (mem_sphere_zero_iff_norm.2 (norm_inv_smul_of_ne hx)) (sub_eq_zero.1 this)
  · have hyS : y ∈ sphere (0 : Fin m → ℝ) 1 := mem_sphere_zero_iff_norm.2 (norm_inv_smul_of_ne hx)
    have hy'S : y' ∈ sphere (0 : Fin m → ℝ) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_inv_smul_of_ne hx')
    have ht : t ≠ 0 := norm_ne_zero_iff.2 hx
    by_cases hz : φ y = φ y'
    · have hyy : y = y' := hφi hyS hy'S hz
      rw [hz] at heq
      have hne : φ y' - a ≠ 0 := sub_ne_zero.2 (ha0 y' hy'S)
      have htt : t = t' := by
        have h := sub_eq_zero.2 heq
        rw [← sub_smul] at h
        exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hne)
      rw [← smul_inv_smul_norm x, ← smul_inv_smul_norm x']
      change t • y = t' • y'
      rw [htt, hyy]
    · exfalso
      by_cases htt : t = t'
      · rw [htt] at heq
        have ht' : t' ≠ 0 := htt ▸ ht
        have := smul_right_injective _ ht' heq
        exact hz (sub_left_injective this)
      · have hd : t - t' ≠ 0 := sub_ne_zero.2 htt
        refine hsec y hyS y' hy'S hz (-t' / (t - t')) ?_
        rw [AffineMap.lineMap_apply_module']
        have h2 : (t - t') • a = t • φ y - t' • φ y' := by
          rw [smul_sub, smul_sub] at heq
          rw [sub_smul]
          linear_combination (norm := module) -heq
        apply smul_right_injective _ hd
        simp only
        have hcoef : (t - t') * (-t' / (t - t')) = -t' := by field_simp
        rw [h2, smul_add, smul_smul, smul_sub, hcoef]
        module

/-- **The image of the cone extension is the cone** over the image of the sphere. -/
theorem image_coneMap (hm : 1 ≤ m) (a : Fin d → ℝ) (φ : (Fin m → ℝ) → Fin d → ℝ) :
    coneMap a φ '' closedBall 0 1 = coneOver a (φ '' sphere 0 1) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · have y₀ : (fun _ => (1 : ℝ)) ∈ sphere (0 : Fin m → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
      exact ⟨φ _, mem_image_of_mem φ y₀, 0, ⟨le_rfl, zero_le_one⟩, by simp [coneMap_zero]⟩
    · exact ⟨φ (‖x‖⁻¹ • x), mem_image_of_mem φ (mem_sphere_zero_iff_norm.2
        (norm_inv_smul_of_ne hx0)), ‖x‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hx⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    refine ⟨t • y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, hy1, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
    · have hn : ‖t • y‖ = t := by
        rw [norm_smul, hy1, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rcases ht.1.eq_or_lt with rfl | htp
      · simp [coneMap]
      · simp only [coneMap, hn]
        rw [smul_smul, inv_mul_cancel₀ htp.ne', one_smul]

/-- The affine map `x ↦ 2x − 1` from the unit cube `[0,1]^m` onto the sup-norm ball. -/
def cubeToBall (m : ℕ) : (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) :=
  ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin m → ℝ) (fun _ : Fin m => (-1 : ℝ))

theorem cubeToBall_apply (x : Fin m → ℝ) : cubeToBall m x = fun i => 2 * x i - 1 := by
  ext i
  simp [cubeToBall, sub_eq_add_neg]

theorem image_cubeToBall : cubeToBall m '' unitCube m = closedBall 0 1 := by
  ext y
  simp only [mem_image, unitCube, mem_Icc, mem_closedBall_zero_iff, cubeToBall_apply]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩ i
    rw [Real.norm_eq_abs, abs_le]
    have a0 : 0 ≤ x i := h0 i
    have a1 : x i ≤ 1 := h1 i
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · intro hy
    refine ⟨fun i => (y i + 1) / 2, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · have := abs_le.1 ((Real.norm_eq_abs _).symm ▸ hy i)
      show (0 : ℝ) ≤ (y i + 1) / 2
      linarith [this.1]
    · have := abs_le.1 ((Real.norm_eq_abs _).symm ▸ hy i)
      show (y i + 1) / 2 ≤ 1
      linarith [this.2]
    · ext i; ring

theorem injective_cubeToBall : Function.Injective (cubeToBall m) := by
  intro x x' h
  ext i
  have := congr_fun h i
  rw [cubeToBall_apply, cubeToBall_apply] at this
  linarith

/-- **The cone over a PL sphere is an embedded PL ball**: if `φ` is PL and injective on the
sup-norm sphere of `ℝ^m` (`m ≥ 1`), and the apex `a` is not an image point and lies on no line
through two distinct image points, then `coneOver a (φ '' S)` is an embedded PL `m`-ball. -/
theorem isPLBallIn_coneOver_of_sphere (hm : 1 ≤ m) {a : Fin d → ℝ}
    {φ : (Fin m → ℝ) → Fin d → ℝ} (hφ : TauCeti.IsPiecewiseAffineOn φ (sphere 0 1))
    (hφi : InjOn φ (sphere 0 1)) (ha0 : ∀ y ∈ sphere (0 : Fin m → ℝ) 1, φ y ≠ a)
    (hsec : ∀ y ∈ sphere (0 : Fin m → ℝ) 1, ∀ y' ∈ sphere (0 : Fin m → ℝ) 1, φ y ≠ φ y' →
      ∀ r : ℝ, AffineMap.lineMap (φ y) (φ y') r ≠ a) :
    IsPLBallIn m (coneOver a (φ '' sphere 0 1)) := by
  have hmaps : MapsTo (cubeToBall m) (unitCube m) (closedBall 0 1) := fun x hx =>
    image_cubeToBall ▸ mem_image_of_mem _ hx
  refine ⟨coneMap a φ ∘ cubeToBall m, ?_, ?_, ?_⟩
  · exact (isPiecewiseAffineOn_coneMap hm a hφ).comp
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _) hmaps
  · exact (injOn_coneMap hφi ha0 hsec).comp injective_cubeToBall.injOn hmaps
  · rw [image_comp, image_cubeToBall, image_coneMap hm]

/-! ### A generic apex -/

/-- The facet hyperplane `{x | x_j = sgn b}` of the sup-norm cube. -/
def facet (j : Fin m) (b : Bool) : AffineSubspace ℝ (Fin m → ℝ) :=
  AffineSubspace.mk' (Pi.single j (sgn b)) (LinearMap.ker (LinearMap.proj j))

theorem mem_facet {j : Fin m} {b : Bool} {x : Fin m → ℝ} : x ∈ facet j b ↔ x j = sgn b := by
  simp [facet, AffineSubspace.mem_mk', sub_eq_zero]

theorem finrank_facet_direction (j : Fin m) (b : Bool) :
    finrank ℝ (facet j b).direction + 1 = m := by
  rw [facet, AffineSubspace.direction_mk']
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)
  have hr : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨Pi.single j c, by simp⟩
  rw [hr, finrank_top, finrank_self, finrank_fin_fun] at h
  omega

/-- Every point of the sup-norm unit sphere lies on a facet. -/
theorem exists_facet (hm : 1 ≤ m) {y : Fin m → ℝ} (hy : y ∈ sphere (0 : Fin m → ℝ) 1) :
    ∃ j b, y ∈ facet j b := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => ‖y l‖₊)
  have hjn : ‖y‖ = |y j| := by rw [Pi.norm_def, hj]; simp
  rw [mem_sphere_zero_iff_norm, hjn] at hy
  refine ⟨j, decide (0 ≤ y j), mem_facet.2 ?_⟩
  by_cases h0 : 0 ≤ y j
  · simp [sgn, h0, ← hy, abs_of_nonneg h0]
  · simp [sgn, h0]
    rw [abs_of_neg (not_le.1 h0)] at hy
    linarith

/-- **The cone from a generic apex over a PL sphere is an embedded PL ball** (`2m ≤ d`): the apex
avoids the joins of the images of pairs of facet pieces (dimension `≤ 2(m − 1) + 1 < d`). For
`m = 3` (the up part of `D̄`, `k = 1`) this needs `d ≥ 6`. -/
theorem eventually_generic_isPLBallIn_coneOver_sphere (hm : 1 ≤ m) (hmd : 2 * m ≤ d)
    {φ : (Fin m → ℝ) → Fin d → ℝ} (hφ : TauCeti.IsPiecewiseAffineOn φ (sphere 0 1))
    (hφi : InjOn φ (sphere 0 1)) :
    ∀ᶠ a in genericFilter (Fin d → ℝ), IsPLBallIn m (coneOver a (φ '' sphere 0 1)) := by
  classical
  obtain ⟨n, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hφ
  set Q : Fin n × Fin m × Bool → AffineSubspace ℝ (Fin d → ℝ) := fun q =>
    (facet q.2.1 q.2.2).map (A q.1 : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
  have hQ : ∀ q, finrank ℝ (Q q).direction + 1 ≤ m := fun q => by
    simp only [Q]
    rw [AffineSubspace.map_direction]
    have := Submodule.finrank_map_le (A q.1 : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear
      (facet q.2.1 q.2.2).direction
    have := finrank_facet_direction q.2.1 q.2.2
    omega
  -- each image point lies in some `Q`
  have hmemQ : ∀ y ∈ sphere (0 : Fin m → ℝ) 1, ∃ q, φ y ∈ Q q := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy)
    obtain ⟨j, b, hjb⟩ := exists_facet hm hy
    exact ⟨(i, j, b), by rw [heq i ⟨hy, hi⟩]; exact AffineSubspace.mem_map_of_mem _ hjb⟩
  have hd : finrank ℝ (Fin d → ℝ) = d := finrank_fin_fun ℝ
  have h1 : ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ q, a ∉ Q q := by
    refine Filter.eventually_all.2 fun q => eventually_genericFilter_not_mem _ fun htop => ?_
    have := hQ q
    rw [htop, finrank_top, hd] at this
    omega
  have h2 : ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ q q', a ∉ Q q ⊔ Q q' := by
    refine Filter.eventually_all.2 fun q => Filter.eventually_all.2 fun q' =>
      eventually_genericFilter_not_mem _ fun htop => ?_
    have h := finrank_direction_sup_le (Q q) (Q q')
    rw [htop, finrank_top, hd] at h
    have := hQ q
    have := hQ q'
    omega
  filter_upwards [h1, h2] with a ha1 ha2
  refine isPLBallIn_coneOver_of_sphere hm hφ hφi (fun y hy hya => ?_) fun y hy y' hy' _ r hr => ?_
  · obtain ⟨q, hq⟩ := hmemQ y hy
    exact ha1 q (hya ▸ hq)
  · obtain ⟨q, hq⟩ := hmemQ y hy
    obtain ⟨q', hq'⟩ := hmemQ y' hy'
    exact ha2 q q' (hr ▸ AffineMap.lineMap_mem r (le_sup_left (a := Q q) (b := Q q') hq)
      (le_sup_right (a := Q q) (b := Q q') hq'))

end TopComb.MW.LinearFrame
