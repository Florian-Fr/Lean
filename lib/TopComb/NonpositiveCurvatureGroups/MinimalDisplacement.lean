module

public import TopComb.NonpositiveCurvatureGroups.Asphericity
public import TopComb.QuasiIsometries.CocompactActions
public import TopComb.FlatQuadrangles.Axes

/-!
# Minimal displacement and axes

Let a group `G` act by isometries on a proper metric space `E`, such that an orbit is a net and only
finitely many elements move a point by at most `r`, for every `r`.

* `exists_isMinOn_displacement`: for every `g ∈ G` the displacement `d(y, g y)` attains its minimum.
* `exists_isAxis_of_free`: if `E` is a CAT(0) space and the action is free, then every `g ≠ 1` has
  an axis through each point of minimal displacement, and its translation length is positive.

For a compact length space `X` that is semilocally simply connected, the fundamental group acts in
this way on the universal covering: `properSpace_universalCover`,
`exists_forall_exists_dist_smul_le_universalCover`, `finite_displacementSet_universalCover`. If `X`
has nonpositive curvature, then every nontrivial element of the fundamental group has an axis
(`exists_isAxis_fundamentalGroup`).

Compare M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Section II.6.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces TopComb.MetricCoverings
open TopComb.QuasiIsometries TopComb.FlatQuadrangles

namespace TopComb.NonpositiveCurvatureGroups

/-! ### Cocompact groups of isometries -/

section Groups

variable {G E : Type*} [Group G] [MetricSpace E] [MulAction G E] [IsIsometricSMul G E]

/-- **The minimal displacement is attained**: let `G` act by isometries on a proper space such that
the orbit of `x` is a net and only finitely many elements move `x` by at most `r`, for every `r`.
Then for every `g` the function `y ↦ d(y, g y)` has a minimum. -/
theorem exists_isMinOn_displacement [ProperSpace E] {x : E}
    (hD : ∃ D : ℝ, ∀ y : E, ∃ g : G, dist (g • x) y ≤ D)
    (hfin : ∀ r : ℝ, (displacementSet G x r).Finite) (g : G) :
    ∃ y, IsMinOn (fun y : E => dist y (g • y)) univ y := by
  obtain ⟨D, hD⟩ := hD
  have hD0 : 0 ≤ D := by
    obtain ⟨h, hh⟩ := hD x
    exact dist_nonneg.trans hh
  set C := dist x (g • x)
  -- the conjugates of `g` that move `x` by a bounded distance
  let S : Set G := {a | a ∈ displacementSet G x (2 * D + C) ∧ ∃ h : G, a = h * g * h⁻¹}
  have hS : S.Finite := (hfin _).subset fun a ha => ha.1
  have hgS : g ∈ S := ⟨show dist x (g • x) ≤ 2 * D + C by linarith, 1, by simp⟩
  have hmin (a : G) : ∃ y ∈ closedBall x D, IsMinOn (fun y => dist y (a • y)) (closedBall x D) y :=
    (isCompact_closedBall x D).exists_isMinOn ⟨x, mem_closedBall_self hD0⟩
      (continuous_id.dist (isometry_smul E a).continuous).continuousOn
  choose m hm hmin using hmin
  obtain ⟨a, ⟨-, h, rfl⟩, hamin⟩ :=
    exists_min_image S (fun a => dist (m a) (a • m a)) hS ⟨g, hgS⟩
  have key (h : G) (z : E) : dist (h • z) ((h * g * h⁻¹) • h • z) = dist z (g • z) := by
    rw [smul_smul, inv_mul_cancel_right, mul_smul, dist_smul]
  -- a point with displacement at most `C` is moved into the ball
  have hle (z : E) (hz : dist z (g • z) ≤ C) :
      dist (m (h * g * h⁻¹)) ((h * g * h⁻¹) • m (h * g * h⁻¹)) ≤ dist z (g • z) := by
    obtain ⟨b, hb⟩ := hD z
    have hbz : b⁻¹ • z ∈ closedBall x D := by
      rwa [mem_closedBall', ← dist_smul b, smul_inv_smul]
    have hd : dist (b⁻¹ • z) ((b⁻¹ * g * b⁻¹⁻¹) • b⁻¹ • z) = dist z (g • z) := key b⁻¹ z
    have hbS : b⁻¹ * g * b⁻¹⁻¹ ∈ S := by
      refine ⟨show dist x ((b⁻¹ * g * b⁻¹⁻¹) • x) ≤ 2 * D + C from ?_, b⁻¹, rfl⟩
      have h1 := dist_triangle4 x (b⁻¹ • z) ((b⁻¹ * g * b⁻¹⁻¹) • b⁻¹ • z) ((b⁻¹ * g * b⁻¹⁻¹) • x)
      rw [dist_smul, hd] at h1
      linarith [mem_closedBall.1 hbz, mem_closedBall'.1 hbz]
    exact (hamin _ hbS).trans ((hmin _ hbz).trans_eq hd)
  refine ⟨h⁻¹ • m (h * g * h⁻¹), fun z _ => ?_⟩
  have h1 := key h (h⁻¹ • m (h * g * h⁻¹))
  rw [smul_inv_smul] at h1
  change dist (h⁻¹ • m (h * g * h⁻¹)) (g • h⁻¹ • m (h * g * h⁻¹)) ≤ dist z (g • z)
  rw [← h1]
  rcases le_total (dist z (g • z)) C with hz | hz
  · exact hle z hz
  · exact (hle x le_rfl).trans hz

/-- **Existence of axes**: let `G` act freely by isometries on a proper CAT(0) space such that the
orbit of `x` is a net and only finitely many elements move `x` by at most `r`, for every `r`. Then
every `g ≠ 1` has an axis with positive translation length. -/
theorem exists_isAxis_of_free [ProperSpace E] [IsCATZeroSpace E] {x : E}
    (hfree : ∀ (g : G) (x : E), g • x = x → g = 1)
    (hD : ∃ D : ℝ, ∀ y : E, ∃ g : G, dist (g • x) y ≤ D)
    (hfin : ∀ r : ℝ, (displacementSet G x r).Finite) {g : G} (hg : g ≠ 1) :
    ∃ l > 0, ∃ γ, IsAxis (g • · : E → E) l γ := by
  obtain ⟨y, hy⟩ := exists_isMinOn_displacement hD hfin g
  have h0 : 0 < dist y (IsometryEquiv.constSMul g y) :=
    dist_pos.2 fun h => hg (hfree g y h.symm)
  obtain ⟨γ, hγ, -⟩ := exists_isAxis_of_isMinOn (g := IsometryEquiv.constSMul g) hy h0
  exact ⟨_, h0, γ, hγ⟩

end Groups

/-! ### Compact spaces -/

section Compact

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompactSpace X]

section UniversalCover

variable [SemilocallySimplyConnectedSpace X] (x₀ : X)

/-- **The universal covering of a compact length space is proper.** -/
theorem properSpace_universalCover : ProperSpace (UniversalCover x₀) :=
  properSpace_of_completeSpace

/-- The orbits of the fundamental group of a compact length space are nets in the universal
covering. -/
theorem exists_forall_exists_dist_smul_le_universalCover (x : UniversalCover x₀) :
    ∃ D : ℝ, ∀ y : UniversalCover x₀, ∃ g : FundamentalGroup X x₀, dist (g • x) y ≤ D := by
  obtain ⟨C, hC⟩ := (boundedSpace_iff (α := X)).1 inferInstance
  refine ⟨C + 1, fun y => ?_⟩
  have h := (isMetricOrbitMap_proj x₀).edist_eq y x
  have h1 : edist y.proj x.proj < ENNReal.ofReal (C + 1) := by
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 ((hC _ _).trans_lt (lt_add_one C))
  rw [h, iInf_lt_iff] at h1
  obtain ⟨g, hg⟩ := h1
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_comm] at hg
  exact ⟨g, hg.le⟩

/-- Only finitely many elements of the fundamental group of a compact length space move a point of
the universal covering by at most `r`. -/
theorem finite_displacementSet_universalCover (x : UniversalCover x₀) (r : ℝ) :
    (displacementSet (FundamentalGroup X x₀) x r).Finite := by
  have := properSpace_universalCover x₀
  obtain ⟨D, hD⟩ := exists_forall_exists_dist_smul_le_universalCover x₀ x
  have : CompactSpace
      (MulAction.orbitRel.Quotient (FundamentalGroup X x₀) (UniversalCover x₀)) := by
    refine ⟨((isCompact_closedBall x D).image continuous_quotient_mk').of_isClosed_subset
      isClosed_univ fun y _ => ?_⟩
    induction y using Quotient.inductionOn with | h y => ?_
    obtain ⟨g, hg⟩ := hD y
    refine ⟨g⁻¹ • y, ?_, Quotient.sound (MulAction.mem_orbit y g⁻¹)⟩
    rwa [mem_closedBall', ← dist_smul g, smul_inv_smul]
  refine finite_displacementSet_of_compactSpace_quotient (fun y => ?_) (fun y => ?_) x r
  · obtain ⟨ε, hε, h⟩ := exists_pos_forall_le_dist_smul_universalCover y
    exact ⟨ε, hε, fun g hg => h g fun h1 => hg (by rw [h1, one_smul])⟩
  · refine (finite_singleton 1).subset fun g hg => eq_one_of_smul_eq g y hg

end UniversalCover

/-- **Every nontrivial element of the fundamental group of a compact space of nonpositive curvature
has an axis** in the universal covering, with positive translation length. -/
theorem exists_isAxis_fundamentalGroup {κ : ℝ} (hκ : κ ≤ 0) [CurvatureLE κ X]
    [SemilocallySimplyConnectedSpace X] {x₀ : X} {g : FundamentalGroup X x₀} (hg : g ≠ 1) :
    ∃ l > 0, ∃ γ, IsAxis (g • · : UniversalCover x₀ → UniversalCover x₀) l γ :=
  have := properSpace_universalCover x₀
  have := isCATZeroSpace_universalCover hκ x₀
  let x : UniversalCover x₀ := UniversalCover.basepointLift x₀
  exists_isAxis_of_free eq_one_of_smul_eq (exists_forall_exists_dist_smul_le_universalCover x₀ x)
    (finite_displacementSet_universalCover x₀ x) hg

end Compact

end TopComb.NonpositiveCurvatureGroups
