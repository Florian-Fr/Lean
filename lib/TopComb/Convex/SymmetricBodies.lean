module

public import Mathlib.Analysis.Convex.Gauge
public import TopComb.FinslerVolume.NormVolume
public import PaperLib.Geometry.Convex.Polar
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TopComb.Convex.InscribedEllipsoids

/-!
# Symmetric convex bodies and norms

A symmetric convex body `K` in a real normed space is a compact convex set with `K = -K` and
interior points. It is the closed unit ball of the norm `x ↦ gauge K x`, and every norm on a
finite-dimensional space arises in this way. This module collects the passage in both directions:
the gauge as a seminorm (`IsSymmetricBody.seminorm`), inclusions between bodies and balls as
inequalities, linear images, sections by subspaces, and the polar body, whose norm is the dual norm.

## Main definitions

* `TopComb.IsSymmetricBody K`: the set `K` is a symmetric convex body.
* `TopComb.IsSymmetricBody.seminorm`: its norm.

## Main results

* `TopComb.IsSymmetricBody.mem_iff_gauge_le_one`: `K` is the closed unit ball of its norm.
* `TopComb.isSymmetricBody_unitBall`: the unit ball of a norm is a symmetric convex body.
* `TopComb.IsSymmetricBody.preimage_subtype`: sections by subspaces.
* `TopComb.IsSymmetricBody.oneSidedPolar`, `TopComb.IsSymmetricBody.abs_inner_le`: the polar body.
* `TopComb.IsSymmetricBody.exists_linearEquiv_norm_le_gauge`: John's lemma for the norm of a
  symmetric convex body.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Sections 13.4 and 14.4
-/

@[expose] public section

open Module Set Metric Topology
open scoped RealInnerProductSpace

namespace TopComb

/-- A **symmetric convex body** is a compact convex set that is symmetric about the origin and has
interior points. -/
structure IsSymmetricBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    Prop where
  convex : Convex ℝ K
  isCompact : IsCompact K
  neg_mem : ∀ x ∈ K, -x ∈ K
  interior_nonempty : (interior K).Nonempty

namespace IsSymmetricBody

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K L : Set E}

theorem zero_mem_interior (hK : IsSymmetricBody K) : (0 : E) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.interior_nonempty
  have h1 : -x ∈ interior K := by
    have h2 : interior K ⊆ (fun y ↦ -y) ⁻¹' interior K := fun y hy ↦
      mem_interior.2 ⟨(fun y ↦ -y) ⁻¹' interior K,
        fun z hz ↦ by simpa using hK.neg_mem _ (interior_subset hz),
        isOpen_interior.preimage continuous_neg, by simpa using hy⟩
    exact h2 hx
  have h3 := hK.convex.interior hx h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using h3

theorem mem_nhds (hK : IsSymmetricBody K) : K ∈ 𝓝 (0 : E) :=
  mem_interior_iff_mem_nhds.1 hK.zero_mem_interior

theorem zero_mem (hK : IsSymmetricBody K) : (0 : E) ∈ K := interior_subset hK.zero_mem_interior

theorem absorbent (hK : IsSymmetricBody K) : Absorbent ℝ K := absorbent_nhds_zero hK.mem_nhds

theorem balanced (hK : IsSymmetricBody K) : Balanced ℝ K := by
  rintro a ha _ ⟨x, hx, rfl⟩
  have h1 : |a| ≤ 1 := by simpa using ha
  have h2 := hK.convex hx (hK.neg_mem x hx) (a := (1 + a) / 2) (b := (1 - a) / 2)
    (by linarith [(abs_le.1 h1).1]) (by linarith [(abs_le.1 h1).2]) (by ring)
  convert h2 using 1
  module

/-- The norm whose closed unit ball is the symmetric convex body `K`; its value at `x` is
`gauge K x`. -/
noncomputable def seminorm (hK : IsSymmetricBody K) : Seminorm ℝ E :=
  gaugeSeminorm hK.balanced hK.convex hK.absorbent

@[simp]
theorem seminorm_apply (hK : IsSymmetricBody K) (x : E) : hK.seminorm x = gauge K x := rfl

/-- A symmetric convex body is the closed unit ball of its norm. -/
theorem mem_iff_gauge_le_one (hK : IsSymmetricBody K) {x : E} : x ∈ K ↔ gauge K x ≤ 1 := by
  rw [gauge_le_one_iff_mem_closure hK.convex hK.mem_nhds, hK.isCompact.isClosed.closure_eq]

theorem closedBall_seminorm (hK : IsSymmetricBody K) : hK.seminorm.closedBall 0 1 = K := by
  ext x
  rw [Seminorm.mem_closedBall_zero, seminorm_apply, hK.mem_iff_gauge_le_one]

theorem gauge_eq_zero_iff (hK : IsSymmetricBody K) {x : E} : gauge K x = 0 ↔ x = 0 :=
  gauge_eq_zero hK.absorbent (NormedSpace.isVonNBounded_iff ℝ |>.2 hK.isCompact.isBounded)

theorem isDefinite_seminorm (hK : IsSymmetricBody K) : FinslerVolume.IsDefinite hK.seminorm :=
  fun _ hv ↦ hK.gauge_eq_zero_iff.1 hv

theorem gauge_smul (hK : IsSymmetricBody K) (t : ℝ) (x : E) :
    gauge K (t • x) = |t| * gauge K x := by
  simpa using map_smul_eq_mul hK.seminorm t x

theorem gauge_add_le (hK : IsSymmetricBody K) (x y : E) :
    gauge K (x + y) ≤ gauge K x + gauge K y := map_add_le_add hK.seminorm x y

theorem continuous_gauge (hK : IsSymmetricBody K) : Continuous (gauge K) :=
  _root_.continuous_gauge hK.convex hK.mem_nhds

/-- Every vector is its norm times a point of `K`. -/
theorem exists_mem_smul_eq (hK : IsSymmetricBody K) (x : E) : ∃ y ∈ K, gauge K x • y = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, hK.zero_mem, by simp⟩
  have h0 : gauge K x ≠ 0 := fun h ↦ hx (hK.gauge_eq_zero_iff.1 h)
  refine ⟨(gauge K x)⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
  rw [hK.mem_iff_gauge_le_one, hK.gauge_smul, abs_of_nonneg (inv_nonneg.2 (gauge_nonneg x)),
    inv_mul_cancel₀ h0]

/-- Inclusion of symmetric convex bodies in terms of their norms. -/
theorem subset_iff_gauge_le (hK : IsSymmetricBody K) (hL : IsSymmetricBody L) :
    K ⊆ L ↔ ∀ x, gauge L x ≤ gauge K x :=
  ⟨fun h x ↦ gauge_mono hK.absorbent h x, fun h x hx ↦
    hL.mem_iff_gauge_le_one.2 ((h x).trans (hK.mem_iff_gauge_le_one.1 hx))⟩

/-- The ball of radius `r` lies in `K` if and only if `r ‖x‖_K ≤ ‖x‖` for all `x`. -/
theorem closedBall_subset_iff (hK : IsSymmetricBody K) {r : ℝ} (hr : 0 < r) :
    closedBall 0 r ⊆ K ↔ ∀ x, r * gauge K x ≤ ‖x‖ := by
  refine ⟨fun h x ↦ mul_gauge_le_norm (ball_subset_closedBall.trans h), fun h x hx ↦ ?_⟩
  rw [hK.mem_iff_gauge_le_one]
  have h1 := (h x).trans (mem_closedBall_zero_iff.1 hx)
  exact le_of_mul_le_mul_left (h1.trans_eq (mul_one r).symm) hr

/-- The body `K` lies in the ball of radius `R ≥ 0` if and only if `‖x‖ ≤ R ‖x‖_K` for all `x`. -/
theorem subset_closedBall_iff (hK : IsSymmetricBody K) {R : ℝ} (hR : 0 ≤ R) :
    K ⊆ closedBall 0 R ↔ ∀ x, ‖x‖ ≤ R * gauge K x := by
  constructor
  · intro h x
    obtain ⟨y, hy, hxy⟩ := hK.exists_mem_smul_eq x
    conv_lhs => rw [← hxy, norm_smul, Real.norm_of_nonneg (gauge_nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 (h hy)) (gauge_nonneg x)
  · exact fun h x hx ↦ mem_closedBall_zero_iff.2 ((h x).trans
      (mul_le_of_le_one_right hR (hK.mem_iff_gauge_le_one.1 hx)))

/-- The preimage of a symmetric convex body under an injective linear map from a finite-dimensional
space is a symmetric convex body. -/
theorem preimage [FiniteDimensional ℝ F] (hK : IsSymmetricBody K) {A : F →L[ℝ] E}
    (hA : Function.Injective A) : IsSymmetricBody (A ⁻¹' K) where
  convex := hK.convex.linear_preimage (A : F →ₗ[ℝ] E)
  isCompact := (LinearMap.isClosedEmbedding_of_injective (f := (A : F →ₗ[ℝ] E))
    (LinearMap.ker_eq_bot.2 hA)).isCompact_preimage hK.isCompact
  neg_mem x hx := by simpa using hK.neg_mem _ hx
  interior_nonempty := ⟨0, preimage_interior_subset_interior_preimage A.continuous (by
    simpa using hK.zero_mem_interior)⟩

theorem _root_.TopComb.gauge_preimage_apply (K : Set E) (A : F →L[ℝ] E) (x : F) :
    gauge (A ⁻¹' K) x = gauge K (A x) := by
  simp only [gauge_def', mem_preimage, map_smul]

/-- The section of a symmetric convex body by a subspace is a symmetric convex body in the subspace.
Its norm is the restriction of the norm of `K`, see `TopComb.gauge_preimage_subtype`. -/
theorem preimage_subtype (hK : IsSymmetricBody K) (L : Submodule ℝ E) [FiniteDimensional ℝ L] :
    IsSymmetricBody ((↑) ⁻¹' K : Set L) :=
  hK.preimage (A := L.subtypeL) L.injective_subtype

theorem _root_.TopComb.gauge_preimage_subtype (K : Set E) (L : Submodule ℝ E) (x : L) :
    gauge ((↑) ⁻¹' K : Set L) x = gauge K x := gauge_preimage_apply K L.subtypeL x

/-- The image of a symmetric convex body under an invertible linear map is a symmetric convex
body. -/
theorem image (hK : IsSymmetricBody K) (A : E ≃L[ℝ] F) : IsSymmetricBody (A '' K) where
  convex := hK.convex.linear_image (A : E →ₗ[ℝ] F)
  isCompact := hK.isCompact.image A.continuous
  neg_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK.neg_mem x hx, map_neg A x⟩
  interior_nonempty := by
    have h := A.toHomeomorph.image_interior K
    exact (show A '' interior K = interior (A '' K) from h) ▸ hK.interior_nonempty.image A

theorem _root_.TopComb.gauge_image_apply (K : Set E) (A : E ≃L[ℝ] F) (x : E) :
    gauge (A '' K) (A x) = gauge K x := by
  have h := gauge_preimage_apply (A '' K) (A : E →L[ℝ] F) x
  rw [ContinuousLinearEquiv.coe_coe, preimage_image_eq K A.injective] at h
  exact h.symm

/-- The closed unit ball of a norm on a finite-dimensional space is a symmetric convex body. -/
theorem _root_.TopComb.isSymmetricBody_unitBall [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : FinslerVolume.IsDefinite p) : IsSymmetricBody {x | p x ≤ 1} := by
  obtain ⟨a, ha, b, -, hab⟩ := hp.exists_bounds
  have hc : Continuous p := hp.continuous
  refine ⟨?_, ?_, fun x hx ↦ by simpa using hx, ?_⟩
  · simpa [Seminorm.closedBall_zero_eq] using p.convex_closedBall 0 1
  · have : ProperSpace E := FiniteDimensional.proper_real E
    refine (isCompact_closedBall (0 : E) a⁻¹).of_isClosed_subset
      (isClosed_le hc continuous_const) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, inv_eq_one_div, le_div_iff₀' ha]
    exact (hab x).1.trans hx
  · exact ⟨0, mem_interior.2 ⟨{x | p x < 1}, fun x (hx : p x < 1) ↦ hx.le,
      isOpen_lt hc continuous_const, by simp⟩⟩

theorem _root_.TopComb.gauge_unitBall (p : Seminorm ℝ E) (x : E) :
    gauge {x | p x ≤ 1} x = p x := by
  refine le_antisymm ?_ ?_
  · have h := gauge_mono (p.absorbent_ball_zero one_pos)
      (show p.ball 0 1 ⊆ {x | p x ≤ 1} from fun y hy ↦ (p.mem_ball_zero.1 hy).le) x
    rwa [p.gauge_ball] at h
  · rw [gauge_def']
    refine le_csInf ⟨p x + 1, ?_, ?_⟩ ?_
    · have := apply_nonneg p x
      exact show 0 < p x + 1 by linarith
    · have h0 : 0 < p x + 1 := by linarith [apply_nonneg p x]
      change p ((p x + 1)⁻¹ • x) ≤ 1
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h0]
      linarith
    · rintro t ⟨ht, hx⟩
      have ht0 : 0 < t := ht
      have hx1 : p (t⁻¹ • x) ≤ 1 := hx
      rwa [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ht0,
        mul_one] at hx1

end Normed

/-! ### Euclidean spaces: polar bodies and John's lemma -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K L : Set E}

/-- A symmetric convex body as an element of Mathlib's type of convex bodies. -/
def toConvexBody (hK : IsSymmetricBody K) : ConvexBody E :=
  ⟨K, hK.convex, hK.isCompact, ⟨0, hK.zero_mem⟩⟩

/-- The polar `{y | ⟪x, y⟫ ≤ 1 for all x ∈ K}` of a symmetric convex body is a symmetric convex
body. -/
theorem oneSidedPolar (hK : IsSymmetricBody K) :
    IsSymmetricBody (InnerProductSpace.oneSidedPolar K) where
  convex := InnerProductSpace.convex_oneSidedPolar K
  isCompact := hK.toConvexBody.isCompact_oneSidedPolar hK.zero_mem_interior
  neg_mem y hy := by
    rw [InnerProductSpace.mem_oneSidedPolar] at hy ⊢
    intro x hx
    simpa using hy (-x) (hK.neg_mem x hx)
  interior_nonempty := by
    have h0 : (0 : E) ∈ interior (hK.toConvexBody : Set E) := hK.zero_mem_interior
    have h := hK.toConvexBody.zero_mem_interior_polarBody h0
    rw [ConvexBody.coe_polarBody] at h
    exact ⟨0, h⟩

/-- The norm of the polar body is the dual norm. -/
theorem mem_oneSidedPolar_iff (hK : IsSymmetricBody K) {y : E} :
    y ∈ InnerProductSpace.oneSidedPolar K ↔ ∀ x, ⟪x, y⟫ ≤ gauge K x := by
  rw [InnerProductSpace.mem_oneSidedPolar]
  refine ⟨fun hy x ↦ ?_, fun h x hx ↦ (h x).trans (hK.mem_iff_gauge_le_one.1 hx)⟩
  obtain ⟨z, hz, hxz⟩ := hK.exists_mem_smul_eq x
  conv_lhs => rw [← hxz, real_inner_smul_left]
  exact mul_le_of_le_one_right (gauge_nonneg x) (hy z hz)

/-- `|⟪x, y⟫| ≤ ‖x‖_K ‖y‖_{K°}` for a symmetric convex body `K` and its polar body `K°`. -/
theorem abs_inner_le (hK : IsSymmetricBody K) (x y : E) :
    |⟪x, y⟫| ≤ gauge K x * gauge (InnerProductSpace.oneSidedPolar K) y := by
  have key (x : E) : ⟪x, y⟫ ≤ gauge K x * gauge (InnerProductSpace.oneSidedPolar K) y := by
    obtain ⟨z, hz, hyz⟩ := hK.oneSidedPolar.exists_mem_smul_eq y
    conv_lhs => rw [← hyz, real_inner_smul_right, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK.mem_oneSidedPolar_iff.1 hz x) (gauge_nonneg y)
  refine abs_le'.2 ⟨key x, ?_⟩
  have h := key (-x)
  rwa [inner_neg_left, gauge_neg hK.neg_mem] at h

theorem oneSidedPolar_oneSidedPolar [CompleteSpace E] (hK : IsSymmetricBody K) :
    InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar K) = K :=
  InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hK.isCompact.isClosed
    hK.convex hK.zero_mem

/-- Polarity reverses inclusions of symmetric convex bodies. -/
theorem oneSidedPolar_subset_iff [CompleteSpace E] (hK : IsSymmetricBody K)
    (hL : IsSymmetricBody L) :
    InnerProductSpace.oneSidedPolar L ⊆ InnerProductSpace.oneSidedPolar K ↔ K ⊆ L := by
  refine ⟨fun h ↦ ?_, fun h ↦ InnerProductSpace.oneSidedPolar_antitone h⟩
  have h1 := InnerProductSpace.oneSidedPolar_antitone h
  rwa [hK.oneSidedPolar_oneSidedPolar, hL.oneSidedPolar_oneSidedPolar] at h1

/-- **John's lemma for norms.** For the norm `x ↦ gauge K x` of a symmetric convex body `K` in an
`n`-dimensional Euclidean space there is an invertible linear map `A` with
`‖x‖_K ≤ ‖A x‖ ≤ √n ‖x‖_K` for all `x`. -/
theorem exists_linearEquiv_norm_le_gauge [FiniteDimensional ℝ E] (hK : IsSymmetricBody K) :
    ∃ A : E ≃L[ℝ] E, ∀ x, gauge K x ≤ ‖A x‖ ∧ ‖A x‖ ≤ √(finrank ℝ E) * gauge K x := by
  obtain ⟨A, h1, h2⟩ := exists_linearEquiv_closedBall_subset_image hK.convex hK.isCompact
    hK.neg_mem hK.interior_nonempty
  have hAK := hK.image A
  refine ⟨A, fun x ↦ ⟨?_, ?_⟩⟩
  · have h3 := (hAK.closedBall_subset_iff one_pos).1 h1 (A x)
    rwa [one_mul, gauge_image_apply] at h3
  · have h3 := (hAK.subset_closedBall_iff (Real.sqrt_nonneg _)).1 h2 (A x)
    rwa [gauge_image_apply] at h3

end Euclidean

end IsSymmetricBody

end TopComb
