module

public import TopComb.NonpositiveCurvatureGroups.GeodesicPaths
public import TopComb.NonpositiveCurvatureGroups.MinimalDisplacement
public import TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop
import TopComb.MetricCoverings.CompleteSpaces

/-!
# Closed geodesics in free homotopy classes

A **closed geodesic** of length `l > 0` in a metric space is a geodesic `γ : ℝ → X`, parametrized by
arc length, with `γ (t + l) = γ t` (`IsClosedGeodesic l γ`). It gives a map `h.circleMap` from the
circle to `X`. Two maps from the circle are freely homotopic if they are joined by a path in
`C(Circle, X)` (`Joined`).

Let `X` be a complete length space of nonpositive curvature with finite distances.

* `IsClosedGeodesic.exists_isAxis`, `isClosedGeodesic_of_isAxis`: closed geodesics of `X` are the
  projections of the axes of the elements of the fundamental group in the universal covering.
* `IsClosedGeodesic.ofReal_le_eVariationOn`: **a closed geodesic is a shortest loop in its free
  homotopy class**. In particular it is not contractible
  (`IsClosedGeodesic.circleMap_notMem_contractibleLoops`).
* `IsClosedGeodesic.length_eq_of_joined`, `IsClosedGeodesic.exists_flatAnnulus`: two closed
  geodesics in the same free homotopy class have the same length, and they bound a flat annulus.
* `IsClosedGeodesic.exists_eq_comp_add_of_joined`: if the curvature is at most `κ < 0`, then a free
  homotopy class contains at most one closed geodesic, up to a shift of the parameter.
* `exists_isClosedGeodesic_joined`: if `X` is compact, then every free homotopy class, except the
  class of the constant maps, contains a closed geodesic.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 9.3, proof of
  Theorem 9.3.3.
* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Chapter II.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces TopComb.MetricCoverings
open TopComb.HadamardSpaces TopComb.FlatQuadrangles
open scoped ENNReal

namespace TopComb.NonpositiveCurvatureGroups

/-! ### Free homotopies of loops -/

section FreeHomotopy

variable {X : Type*} [TopologicalSpace X]

/-- Two loops are freely homotopic if and only if the first one is homotopic to `δ · ℓ₁ · δ⁻¹` for a
path `δ` between the base points. -/
theorem joined_toCircle_iff_exists {x y : X} {ℓ₀ : Path x x} {ℓ₁ : Path y y} :
    Joined ℓ₀.toCircle ℓ₁.toCircle ↔
      ∃ δ : Path x y, ℓ₀.Homotopic ((δ.trans ℓ₁).trans δ.symm) := by
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := Path.exists_trans_homotopic_trans_of_homotopicWith
      ((Path.joined_toCircle_iff_homotopicWith ℓ₀ ℓ₁).1 h)
    refine ⟨δ, Path.Homotopic.Quotient.eq.1 ?_⟩
    have h1 := congrArg (·.trans (.mk δ.symm)) (Path.Homotopic.Quotient.eq.2 hδ)
    simpa [Path.Homotopic.Quotient.trans_assoc] using h1
  · rintro ⟨δ, hδ⟩
    exact hδ.joined_toCircle.trans (Path.joined_toCircle_trans_trans_symm δ ℓ₁)

/-- The element of the fundamental group given by the loop `χ · ℓ · χ⁻¹`. -/
noncomputable def conjClass {x₀ q : X} (χ : Path x₀ q) (ℓ : Path q q) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (.mk ((χ.trans ℓ).trans χ.symm))

theorem conjClass_eq_iff {x₀ q : X} {χ : Path x₀ q} {ℓ : Path q q} {g : FundamentalGroup X x₀} :
    conjClass χ ℓ = g ↔ g⁻¹ • (⟨q, .mk χ⟩ : UniversalCover x₀) =
      ⟨q, (Path.Homotopic.Quotient.mk χ).trans (.mk ℓ)⟩ := by
  rw [UniversalCover.inv_smul_mk, mk_eq_mk_iff]
  constructor
  · rintro rfl
    change (((Path.Homotopic.Quotient.mk χ).trans (.mk ℓ)).trans (.mk χ.symm)).trans (.mk χ) = _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro h
    refine congrArg FundamentalGroup.fromPath (a₂ := g.toPath)
      (trans_right_cancel (w := .mk χ) (Eq.trans ?_ h.symm))
    change (((Path.Homotopic.Quotient.mk χ).trans (.mk ℓ)).trans (.mk χ.symm)).trans (.mk χ) = _
    simp [Path.Homotopic.Quotient.trans_assoc]

end FreeHomotopy

/-! ### Closed geodesics -/

section Definition

variable {X : Type*} [PseudoMetricSpace X] {l : ℝ} {γ : ℝ → X}

/-- A **closed geodesic** of length `l > 0`: a geodesic `γ : ℝ → X`, parametrized by arc length,
with period `l`. The number `l` need not be the smallest period. -/
structure IsClosedGeodesic (l : ℝ) (γ : ℝ → X) : Prop where
  /-- The length is positive. -/
  pos : 0 < l
  /-- The geodesic is periodic. -/
  periodic : Function.Periodic γ l
  /-- The curve is a geodesic, parametrized by arc length. -/
  isLocalGeodesicOn : IsLocalGeodesicOn γ univ

namespace IsClosedGeodesic

theorem continuous (h : IsClosedGeodesic l γ) : Continuous γ :=
  continuousOn_univ.1 h.isLocalGeodesicOn.continuousOn

/-- A closed geodesic as a loop at `γ 0`, parametrized on `[0, 1]`. -/
def path (h : IsClosedGeodesic l γ) : Path (γ 0) (γ 0) where
  toFun t := γ (l * t)
  continuous_toFun := h.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simpa using h.periodic 0

theorem path_apply (h : IsClosedGeodesic l γ) (t : unitInterval) : h.path t = γ (l * t) := rfl

/-- A closed geodesic as a map from the circle. -/
noncomputable def circleMap (h : IsClosedGeodesic l γ) : C(Circle, X) := h.path.toCircle

/-- The map from the circle takes `exp (2 π i t)` to `γ (l t)`. -/
theorem circleMap_exp (h : IsClosedGeodesic l γ) (t : ℝ) :
    h.circleMap (Circle.exp (2 * Real.pi * t)) = γ (l * t) := by
  have h1 : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * Int.fract t) :=
    Circle.exp_eq_exp.2 ⟨⌊t⌋, by linear_combination (2 * Real.pi) * (Int.floor_add_fract t).symm⟩
  have h2 := h.path.toCircle_exp ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [h1]
  refine h2.trans ?_
  rw [path_apply, ← h.periodic.int_mul ⌊t⌋]
  congr 1
  linear_combination l * Int.floor_add_fract t

/-- A shift of the parameter of a closed geodesic. -/
theorem comp_add (h : IsClosedGeodesic l γ) (a : ℝ) : IsClosedGeodesic l fun t => γ (t + a) where
  pos := h.pos
  periodic t := by
    change γ (t + l + a) = γ (t + a)
    rw [add_right_comm, h.periodic]
  isLocalGeodesicOn t _ := by
    obtain ⟨ε, hε, h1⟩ := h.isLocalGeodesicOn (t + a) (mem_univ _)
    refine ⟨ε, hε, fun u hu v hv => ?_⟩
    have key {w : ℝ} (hw : w ∈ univ ∩ ball t ε) : w + a ∈ univ ∩ ball (t + a) ε :=
      ⟨mem_univ _, by simpa using hw.2⟩
    rw [h1 _ (key hu) _ (key hv), add_sub_add_right_eq_sub]

end IsClosedGeodesic

end Definition

/-! ### Closed geodesics and axes -/

section Complete

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] {κ : ℝ}

/-- **The projection of an axis is a closed geodesic**, if the translation length is positive. -/
theorem isClosedGeodesic_of_isAxis [SemilocallySimplyConnectedSpace X] {x₀ : X}
    {g : FundamentalGroup X x₀} {l : ℝ} (hl : 0 < l) {σ : ℝ → UniversalCover x₀}
    (hσ : IsAxis (g • · : UniversalCover x₀ → UniversalCover x₀) l σ) :
    IsClosedGeodesic l fun t => (σ t).proj where
  pos := hl
  periodic t := by
    change (σ (t + l)).proj = (σ t).proj
    rw [← hσ.apply_eq, UniversalCover.proj_smul]
  isLocalGeodesicOn := (isLocalGeodesicOn_comp_iff (isLocalIsometry_proj x₀)
    hσ.isometry.continuous.continuousOn).2
      (IsShortestOn.isLocalGeodesicOn fun u _ v _ => by rw [hσ.isometry.dist_eq, Real.dist_eq])

/-- The projection of an axis of `g⁻¹` is a closed geodesic in the free homotopy class of `g`. -/
theorem conjClass_path_of_isAxis [SemilocallySimplyConnectedSpace X] {x₀ : X}
    {g : FundamentalGroup X x₀} {l : ℝ} (hl : 0 < l) {σ : ℝ → UniversalCover x₀}
    (hσ : IsAxis (g⁻¹ • · : UniversalCover x₀ → UniversalCover x₀) l σ) {χ : Path x₀ (σ 0).proj}
    (hχ : .mk χ = (σ 0).path) : conjClass χ (isClosedGeodesic_of_isAxis hl hσ).path = g := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have h1 := hσ.apply_eq 0
  rw [zero_add] at h1
  let Γ : Path (σ 0) (g⁻¹ • σ 0) := ⟨⟨fun t => σ (l * t),
    hσ.isometry.continuous.comp (by fun_prop)⟩, by simp, by simp [h1]⟩
  rw [conjClass_eq_iff, hχ]
  exact (mk_trans_map_proj Γ).symm

variable [CompleteSpace X] [CurvatureLE κ X]

/-- **Closed geodesics lift to axes**: let `γ` be a closed geodesic of length `l` in a complete
length space of nonpositive curvature, let `χ` be a path from `x₀` to `γ 0`, and let `g` be the
class of the loop `χ · γ · χ⁻¹`. The lift of `γ` that starts at the point given by `χ` is an axis of
`g⁻¹` with translation length `l`. -/
theorem IsClosedGeodesic.exists_isAxis [SemilocallySimplyConnectedSpace X] (hκ : κ ≤ 0) {l : ℝ}
    {γ : ℝ → X} (h : IsClosedGeodesic l γ) {x₀ : X} (χ : Path x₀ (γ 0)) :
    ∃ σ : ℝ → UniversalCover x₀,
      IsAxis ((conjClass χ h.path)⁻¹ • · : UniversalCover x₀ → UniversalCover x₀) l σ ∧
        σ 0 = ⟨γ 0, .mk χ⟩ ∧ ∀ t, (σ t).proj = γ t := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have := isCATZeroSpace_universalCover hκ x₀
  set g := conjClass χ h.path with hg
  have hcov := isCoveringMap_proj x₀
  obtain ⟨σ, ⟨h0, hσ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨γ, h.continuous⟩ 0
    (⟨γ 0, .mk χ⟩ : UniversalCover x₀) rfl
  have hproj (t : ℝ) : (σ t).proj = γ t := congrFun hσ t
  have hgeo : IsLocalGeodesicOn σ univ :=
    (isLocalGeodesicOn_comp_iff (isLocalIsometry_proj x₀) σ.continuous.continuousOn).1
      (by rw [hσ]; exact h.isLocalGeodesicOn)
  have hiso : Isometry σ := Isometry.of_dist_eq fun u v => by
    rw [dist_eq_of_isConstSpeedGeodesicOn ordConnected_univ (isConstSpeedGeodesicOn_one.2 hgeo) u
      (mem_univ _) v (mem_univ _), one_mul, Real.dist_eq]
  -- the lift ends at the image of the initial point
  have h1 : g⁻¹ • σ 0 = σ l := by
    obtain ⟨Γ, hΓ⟩ := exists_path_map_proj_eq (⟨γ 0, .mk χ⟩ : UniversalCover x₀) h.path
    have h2 : (Γ : unitInterval → UniversalCover x₀) = fun t : unitInterval => σ (l * t) :=
      hcov.eq_of_comp_eq Γ.continuous (σ.continuous.comp (by fun_prop))
        (funext fun t => (hΓ t).trans (hproj _).symm) 0 (by simp [h0])
    have h3 : Γ 1 = σ l := by rw [h2]; simp
    rw [h0, ← h3, Γ.target]
    exact conjClass_eq_iff.1 hg.symm
  refine ⟨σ, ⟨hiso, congrFun ?_⟩, h0, hproj⟩
  refine hcov.eq_of_comp_eq ((isometry_smul _ g⁻¹).continuous.comp σ.continuous)
    (σ.continuous.comp (by fun_prop)) (funext fun t => ?_) 0 (by simpa using h1)
  change (g⁻¹ • σ t).proj = (σ (t + l)).proj
  rw [UniversalCover.proj_smul, hproj, hproj, h.periodic]

/-- The length of a closed geodesic, as a loop, is `l`. -/
theorem IsClosedGeodesic.eVariationOn_path (hκ : κ ≤ 0) {l : ℝ} {γ : ℝ → X}
    (h : IsClosedGeodesic l γ) : eVariationOn h.path univ = ENNReal.ofReal l := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  obtain ⟨σ, hσ, h0, h1⟩ := h.exists_isAxis hκ (Path.refl _)
  let Γ : Path (σ 0) (σ l) := ⟨⟨fun t => σ (l * t), hσ.isometry.continuous.comp (by fun_prop)⟩,
    by simp, by simp⟩
  have hdist : dist (σ 0) (σ l) = l := by
    rw [hσ.isometry.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos h.pos]
  have h2 : IsGeodesicSegment Γ.extend (σ 0) (σ l) := by
    refine ⟨Γ.extend_zero, Γ.extend_one, fun u hu v hv => ?_⟩
    rw [Γ.extend_apply hu, Γ.extend_apply hv, hdist]
    change dist (σ (l * u)) (σ (l * v)) = _
    rw [hσ.isometry.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos h.pos, mul_comm]
  have h3 := eVariationOn_path_proj Γ
  rw [← Γ.eVariationOn_extend, h2.eVariationOn_eq, edist_dist, hdist] at h3
  rw [← h3]
  exact congrArg (eVariationOn · univ) (funext fun t => (h1 _).symm)

/-- **A closed geodesic is a shortest loop in its free homotopy class**, in a complete length space
of nonpositive curvature. -/
theorem IsClosedGeodesic.ofReal_le_eVariationOn (hκ : κ ≤ 0) {l : ℝ} {γ : ℝ → X}
    (h : IsClosedGeodesic l γ) {f : C(Circle, X)} (hf : Joined f h.circleMap) :
    ENNReal.ofReal l ≤ eVariationOn f.toBasedLoop univ := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  rw [← f.toBasedLoop_toCircle] at hf
  obtain ⟨δ, hδ⟩ := joined_toCircle_iff_exists.1 hf.symm
  obtain ⟨σ, hσ, -⟩ := h.exists_isAxis hκ (Path.refl (γ 0))
  -- the class of `f`, moved to the base point `γ 0`, is the class of `γ`
  have hg : conjClass (Path.refl (γ 0)) h.path = conjClass δ f.toBasedLoop := by
    refine congrArg FundamentalGroup.fromPath (Eq.trans ?_ (Path.Homotopic.Quotient.eq.2 hδ))
    simp
  rw [hg] at hσ
  have h1 := hσ.abs_le_dist (isometry_smul _ _) (⟨f 1, .mk δ⟩ : UniversalCover (γ 0))
  rw [abs_of_pos h.pos] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [← edist_dist]
  change edist (⟨f 1, .mk δ⟩ : UniversalCover (γ 0))
    ((conjClass δ f.toBasedLoop)⁻¹ • ⟨f 1, .mk δ⟩) ≤ _
  rw [conjClass_eq_iff.1 rfl]
  exact edist_mk_trans_le (⟨f 1, .mk δ⟩ : UniversalCover (γ 0)) f.toBasedLoop

/-- **Closed geodesics are not contractible** in a complete length space of nonpositive curvature.
-/
theorem IsClosedGeodesic.circleMap_notMem_contractibleLoops (hκ : κ ≤ 0) {l : ℝ} {γ : ℝ → X}
    (h : IsClosedGeodesic l γ) : h.circleMap ∉ contractibleLoops X := by
  intro h0
  obtain ⟨q, hq⟩ := mem_contractibleLoops_iff.1 h0
  have h1 := h.ofReal_le_eVariationOn hκ hq.symm
  have hcon (t) : (ContinuousMap.const Circle q).toBasedLoop t = q := by
    have h2 := Path.toCircle_unitToCircle (ContinuousMap.const Circle q).toBasedLoop t
    rwa [ContinuousMap.toBasedLoop_toCircle, eq_comm] at h2
  rw [eVariationOn.constant_on (by rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩; rw [hcon, hcon]),
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  exact h.pos.not_ge h1

/-! ### Two closed geodesics in one class -/

/-- Freely homotopic closed geodesics lift to axes of the same element of the fundamental group. -/
theorem IsClosedGeodesic.exists_isAxis_isAxis [SemilocallySimplyConnectedSpace X] (hκ : κ ≤ 0)
    {l₁ l₂ : ℝ} {γ₁ γ₂ : ℝ → X} (h₁ : IsClosedGeodesic l₁ γ₁) (h₂ : IsClosedGeodesic l₂ γ₂)
    (h : Joined h₁.circleMap h₂.circleMap) :
    ∃ (g : FundamentalGroup X (γ₁ 0)) (σ₁ σ₂ : ℝ → UniversalCover (γ₁ 0)),
      IsAxis (g • · : UniversalCover (γ₁ 0) → UniversalCover (γ₁ 0)) l₁ σ₁ ∧
      IsAxis (g • · : UniversalCover (γ₁ 0) → UniversalCover (γ₁ 0)) l₂ σ₂ ∧
      (∀ t, (σ₁ t).proj = γ₁ t) ∧ ∀ t, (σ₂ t).proj = γ₂ t := by
  obtain ⟨δ, hδ⟩ := joined_toCircle_iff_exists.1 h
  obtain ⟨σ₁, hσ₁, -, hp₁⟩ := h₁.exists_isAxis hκ (Path.refl (γ₁ 0))
  obtain ⟨σ₂, hσ₂, -, hp₂⟩ := h₂.exists_isAxis hκ δ
  have hg : conjClass (Path.refl (γ₁ 0)) h₁.path = conjClass δ h₂.path := by
    refine congrArg FundamentalGroup.fromPath (Eq.trans ?_ (Path.Homotopic.Quotient.eq.2 hδ))
    simp
  exact ⟨_, σ₁, σ₂, hg ▸ hσ₁, hσ₂, hp₁, hp₂⟩

/-- **Closed geodesics in the same free homotopy class have the same length**, in a complete length
space of nonpositive curvature. -/
theorem IsClosedGeodesic.length_eq_of_joined (hκ : κ ≤ 0) {l₁ l₂ : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsClosedGeodesic l₁ γ₁) (h₂ : IsClosedGeodesic l₂ γ₂)
    (h : Joined h₁.circleMap h₂.circleMap) : l₁ = l₂ := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  obtain ⟨g, σ₁, σ₂, hσ₁, hσ₂, -⟩ := h₁.exists_isAxis_isAxis hκ h₂ h
  have h1 := hσ₁.abs_eq_abs (isometry_smul _ g) hσ₂
  rwa [abs_of_pos h₁.pos, abs_of_pos h₂.pos] at h1

/-- **Uniqueness of closed geodesics** in curvature at most `κ < 0`: two closed geodesics in the
same free homotopy class of a complete length space agree up to a shift of the parameter. -/
theorem IsClosedGeodesic.exists_eq_comp_add_of_joined (hκ : κ < 0) {l₁ l₂ : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsClosedGeodesic l₁ γ₁) (h₂ : IsClosedGeodesic l₂ γ₂)
    (h : Joined h₁.circleMap h₂.circleMap) : ∃ a, ∀ t, γ₁ t = γ₂ (t + a) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have := isCATZeroSpace_universalCover hκ.le (γ₁ 0)
  have := curvatureLE_universalCover (γ₁ 0) κ
  obtain rfl := h₁.length_eq_of_joined hκ.le h₂ h
  obtain ⟨g, σ₁, σ₂, hσ₁, hσ₂, hp₁, hp₂⟩ := h₁.exists_isAxis_isAxis hκ.le h₂ h
  obtain ⟨a, ha⟩ := hσ₁.exists_eq_comp_add hκ (isometry_smul _ g) h₁.pos.ne' hσ₂
  exact ⟨a, fun t => by rw [← hp₁, ha, hp₂]⟩

/-- **Freely homotopic closed geodesics bound a flat annulus**: in a complete length space of
nonpositive curvature let `γ₁` and `γ₂` be closed geodesics in the same free homotopy class, of
length `l`. There is a map `Ψ` from a strip `ℝ × [0, w]` that preserves distances locally, has
period `l` in the first coordinate, and maps the boundary lines to `γ₁` and to a shift of `γ₂`. For
`w = 0` the geodesics agree up to the shift. -/
theorem IsClosedGeodesic.exists_flatAnnulus (hκ : κ ≤ 0) {l : ℝ} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsClosedGeodesic l γ₁) (h₂ : IsClosedGeodesic l γ₂)
    (h : Joined h₁.circleMap h₂.circleMap) :
    ∃ (w : ℝ) (hw : 0 ≤ w) (a : ℝ) (Ψ : WithLp 2 (ℝ × Icc 0 w) → X),
      (∀ x, ∃ ε > 0, ∀ y ∈ ball x ε, ∀ z ∈ ball x ε, dist (Ψ y) (Ψ z) = dist y z) ∧
      (∀ t s, Ψ (WithLp.toLp 2 (t + l, s)) = Ψ (WithLp.toLp 2 (t, s))) ∧
      (∀ t, Ψ (WithLp.toLp 2 (t, ⟨0, left_mem_Icc.2 hw⟩)) = γ₁ t) ∧
      ∀ t, Ψ (WithLp.toLp 2 (t, ⟨w, right_mem_Icc.2 hw⟩)) = γ₂ (t + a) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have := isCATZeroSpace_universalCover hκ (γ₁ 0)
  have : IsCATSpace 0 (UniversalCover (γ₁ 0)) := isCATSpace_zero_iff.2 this
  obtain ⟨g, σ₁, σ₂, hσ₁, hσ₂, hp₁, hp₂⟩ := h₁.exists_isAxis_isAxis hκ h₂ h
  obtain ⟨w, hw, a, Φ, hΦ, -, h3, h4⟩ :=
    hσ₁.exists_flatStrip (isometry_smul _ g) h₁.pos.ne' hσ₂
  refine ⟨w, hw, a, fun x => (Φ x).proj, fun x => ?_, fun t s => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨U, hU, -, h5⟩ := isLocalIsometry_proj (γ₁ 0) (Φ x)
    obtain ⟨ε, hε, h6⟩ := Metric.mem_nhds_iff.1 (hΦ.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨ε, hε, fun y hy z hz => by
      rw [dist_edist, h5 _ (h6 hy) _ (h6 hz), hΦ.edist_eq, ← dist_edist]⟩
  · -- `g` maps the segment at `t` to the segment at `t + l`
    have hd (t : ℝ) (s s' : Icc (0 : ℝ) w) :
        dist (Φ (WithLp.toLp 2 (t, s))) (Φ (WithLp.toLp 2 (t, s'))) = |(s : ℝ) - s'| := by
      rw [hΦ.dist_eq, WithLp.prod_dist_eq_add (by simp)]
      change (dist t t ^ (2 : ℝ) + dist s s' ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = dist s s'
      rw [dist_self, Real.zero_rpow two_ne_zero, zero_add, Real.rpow_ofNat, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq dist_nonneg]
    have e0 : g • Φ (WithLp.toLp 2 (t, ⟨0, left_mem_Icc.2 hw⟩)) =
        Φ (WithLp.toLp 2 (t + l, ⟨0, left_mem_Icc.2 hw⟩)) := by
      rw [h3, h3]; exact hσ₁.apply_eq t
    have e1 : g • Φ (WithLp.toLp 2 (t, ⟨w, right_mem_Icc.2 hw⟩)) =
        Φ (WithLp.toLp 2 (t + l, ⟨w, right_mem_Icc.2 hw⟩)) := by
      rw [h4, h4, add_right_comm]; exact hσ₂.apply_eq (t + a)
    have h5 : g • Φ (WithLp.toLp 2 (t, s)) = Φ (WithLp.toLp 2 (t + l, s)) := by
      have hs := s.2
      refine (dist_eq_zero.1 ((IsCATSpace.isCATOn (κ := 0) univ).dist_eq_zero_of_between
        (mem_univ (Φ (WithLp.toLp 2 (t + l, ⟨0, left_mem_Icc.2 hw⟩))))
        (mem_univ (Φ (WithLp.toLp 2 (t + l, ⟨w, right_mem_Icc.2 hw⟩)))) (mem_univ _)
        (by simp [Real.pi_pos]) ?_ ?_ ?_)).symm
      · rw [← e0, ← e1, dist_smul, dist_smul, dist_smul, hd, hd, hd]
        simp only
        rw [abs_of_nonpos (by linarith [hs.1]), abs_of_nonpos (by linarith [hs.2]),
          abs_of_nonpos (by linarith)]
        ring
      · rw [hd, hd, hd]
        simp only
        rw [abs_of_nonpos (by linarith [hs.1]), abs_of_nonpos (by linarith [hs.2]),
          abs_of_nonpos (by linarith)]
        ring
      · rw [hd, ← e0, dist_smul, hd]
    change (Φ (WithLp.toLp 2 (t + l, s))).proj = _
    rw [← h5, UniversalCover.proj_smul]
  · exact (congrArg UniversalCover.proj (h3 t)).trans (hp₁ t)
  · exact (congrArg UniversalCover.proj (h4 t)).trans (hp₂ _)

omit [CompleteSpace X] in
/-- **Existence of closed geodesics**: in a compact length space of nonpositive curvature every free
homotopy class of loops, except the class of the constant maps, contains a closed geodesic. By
`IsClosedGeodesic.ofReal_le_eVariationOn` it is a shortest loop of the class. -/
theorem exists_isClosedGeodesic_joined [CompactSpace X] (hκ : κ ≤ 0) {f : C(Circle, X)}
    (hf : f ∉ contractibleLoops X) :
    ∃ (l : ℝ) (γ : ℝ → X) (h : IsClosedGeodesic l γ), Joined f h.circleMap := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  set g : FundamentalGroup X (f 1) := FundamentalGroup.fromPath (.mk f.toBasedLoop)
  have hg : g ≠ 1 := fun h => hf (mem_contractibleLoops_iff.2 ⟨f 1, by
    have h1 : f.toBasedLoop.Homotopic (Path.refl _) :=
      Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h)
    have h2 := h1.joined_toCircle
    rw [f.toBasedLoop_toCircle] at h2
    convert h2 using 1
    ext1 z
    obtain ⟨t, rfl⟩ := unitToCircle_surjective z
    rw [Path.toCircle_unitToCircle]
    rfl⟩)
  obtain ⟨l, hl, σ, hσ⟩ := exists_isAxis_fundamentalGroup hκ (inv_ne_one.2 hg)
  obtain ⟨χ, hχ⟩ := Path.Homotopic.Quotient.mk_surjective (σ 0).path
  refine ⟨l, _, isClosedGeodesic_of_isAxis hl hσ, ?_⟩
  refine (Eq.symm f.toBasedLoop_toCircle ▸ .refl _ : Joined f f.toBasedLoop.toCircle).trans ?_
  exact joined_toCircle_iff_exists.2 ⟨χ, Path.Homotopic.Quotient.eq.1
    (congrArg FundamentalGroup.toPath (conjClass_path_of_isAxis hl hσ hχ)).symm⟩

end Complete

end TopComb.NonpositiveCurvatureGroups
