module

public import TopComb.QuasiIsometries.SvarcMilnor

/-!
# Left-invariant metrics on groups

A left-invariant metric on a group whose balls are finite, and in which any two points have a
midpoint up to a bounded error, is bi-Lipschitz equivalent to every word metric given by a finite
generating set; the group is finitely generated (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 8.3.22). This is the lemma of Švarc and Milnor for the action of
the group on itself.

A left-invariant metric is a metric on `G` with `IsIsometricSMul G G`.
-/

@[expose] public section

open Set Metric Group

namespace TopComb.QuasiIsometries

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
  (hball : ∀ r : ℝ, (closedBall (1 : G) r).Finite)

include hball

omit [IsIsometricSMul G G] in
theorem finite_displacementSet_one (r : ℝ) : (displacementSet G (1 : G) r).Finite :=
  (hball r).subset fun g hg ↦ by
    rw [mem_displacementSet, smul_eq_mul, mul_one] at hg
    rwa [mem_closedBall']

omit [IsIsometricSMul G G] hball in
theorem exists_forall_exists_dist_smul_one_le :
    ∃ D : ℝ, ∀ y : G, ∃ g : G, dist (g • (1 : G)) y ≤ D := ⟨0, fun y ↦ ⟨y, by simp⟩⟩

omit [IsIsometricSMul G G] hball in
theorem dist_pos_smul_one (g : G) (hg : g ≠ 1) : 0 < dist (1 : G) (g • 1) := by
  simpa using hg.symm

variable {C : ℝ} (hmid : ∀ x y : G, ∃ z, dist x z ≤ dist x y / 2 + C ∧ dist z y ≤ dist x y / 2 + C)

include hmid

/-- A group with a left-invariant metric whose balls are finite and in which any two points have a
midpoint up to a bounded error is finitely generated. -/
theorem group_fg_of_exists_approx_midpoint : Group.FG G :=
  have := isLargeScaleGeodesic_of_exists_approx_midpoint hmid
  group_fg_of_finite_displacementSet exists_forall_exists_dist_smul_one_le
    (finite_displacementSet_one hball)

/-- **Left-invariant metrics with approximate midpoints are bi-Lipschitz equivalent to word
metrics** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.3.22).
-/
theorem exists_wordDist_le_and_dist_le_of_exists_approx_midpoint {S : Set G} (hS : S.Finite)
    (hS' : Subgroup.closure S = ⊤) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ g h : G, wordDist S g h ≤ K * dist g h ∧ dist g h ≤ K * wordDist S g h := by
  have := isLargeScaleGeodesic_of_exists_approx_midpoint hmid
  simpa using exists_wordDist_le_and_dist_smul_le exists_forall_exists_dist_smul_one_le
    (finite_displacementSet_one hball) dist_pos_smul_one hS hS'

end TopComb.QuasiIsometries
