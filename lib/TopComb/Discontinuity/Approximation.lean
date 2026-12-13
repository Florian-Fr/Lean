module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Tactic.Linarith

/-!
# Equivariant local convex approximation

A downward-closed invariant family of subsets of a metric space determines a positive
invariant Lipschitz radius, provided every point has a ball in the family. Continuous local
convex selection and averaging over a finite group then approximate an arbitrary equivariant
function by a continuous equivariant map. At each point the approximation lies in the convex
hull of the function on a ball in the family. This is the approximation used for the sphere-map
bounds of arXiv:2511.07636.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped BigOperators Topology

namespace TopComb.Discontinuity

variable {X E G : Type*} [MetricSpace X]

private def goodBallRadii (Good : Set X → Prop) (x : X) : Set ℝ :=
  {r | 0 < r ∧ r ≤ 1 ∧ Good (ball x r)}

private def goodBallRadius (Good : Set X → Prop) (x : X) : ℝ :=
  sSup (goodBallRadii Good x)

private theorem goodBallRadii_bddAbove (Good : Set X → Prop) (x : X) :
    BddAbove (goodBallRadii Good x) :=
  ⟨1, fun _ hr => hr.2.1⟩

private theorem goodBallRadii_nonempty (Good : Set X → Prop)
    (hmono : ∀ ⦃U V : Set X⦄, U ⊆ V → Good V → Good U)
    (hlocal : ∀ x, ∃ r > 0, Good (ball x r)) (x : X) :
    (goodBallRadii Good x).Nonempty := by
  obtain ⟨r, hr, hgood⟩ := hlocal x
  exact ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _,
    hmono (ball_subset_ball (min_le_left _ _)) hgood⟩

private theorem goodBallRadius_pos (Good : Set X → Prop)
    (hmono : ∀ ⦃U V : Set X⦄, U ⊆ V → Good V → Good U)
    (hlocal : ∀ x, ∃ r > 0, Good (ball x r)) (x : X) :
    0 < goodBallRadius Good x := by
  obtain ⟨r, hr⟩ := goodBallRadii_nonempty Good hmono hlocal x
  exact hr.1.trans_le (le_csSup (goodBallRadii_bddAbove Good x) hr)

private theorem goodBallRadius_le_add_dist (Good : Set X → Prop)
    (hmono : ∀ ⦃U V : Set X⦄, U ⊆ V → Good V → Good U)
    (hlocal : ∀ x, ∃ r > 0, Good (ball x r)) (x y : X) :
    goodBallRadius Good x ≤ goodBallRadius Good y + dist x y := by
  apply csSup_le (goodBallRadii_nonempty Good hmono hlocal x)
  intro r hr
  have hy := goodBallRadius_pos Good hmono hlocal y
  by_cases hrd : r ≤ dist x y
  · linarith
  · have hpos : 0 < r - dist x y := sub_pos.mpr (lt_of_not_ge hrd)
    have hsmall : r - dist x y ≤ 1 := by
      have := dist_nonneg (x := x) (y := y)
      linarith [hr.2.1]
    have hsub : ball y (r - dist x y) ⊆ ball x r := by
      apply ball_subset_ball'
      rw [dist_comm y x]
      exact sub_add_cancel r (dist x y) |>.le
    have hle := le_csSup (goodBallRadii_bddAbove Good y)
      (show r - dist x y ∈ goodBallRadii Good y from
        ⟨hpos, hsmall, hmono hsub hr.2.2⟩)
    change r - dist x y ≤ goodBallRadius Good y at hle
    linarith

private theorem goodBallRadius_lipschitz (Good : Set X → Prop)
    (hmono : ∀ ⦃U V : Set X⦄, U ⊆ V → Good V → Good U)
    (hlocal : ∀ x, ∃ r > 0, Good (ball x r)) :
    LipschitzWith 1 (goodBallRadius Good) :=
  LipschitzWith.of_le_add (goodBallRadius_le_add_dist Good hmono hlocal)

private theorem goodBallRadius_half_good (Good : Set X → Prop)
    (hmono : ∀ ⦃U V : Set X⦄, U ⊆ V → Good V → Good U)
    (hlocal : ∀ x, ∃ r > 0, Good (ball x r)) (x : X) :
    Good (ball x (goodBallRadius Good x / 2)) := by
  have hpos := goodBallRadius_pos Good hmono hlocal x
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup
    (goodBallRadii_nonempty Good hmono hlocal x)
    (show goodBallRadius Good x / 2 < goodBallRadius Good x by linarith)
  exact hmono (ball_subset_ball hlt.le) hr.2.2

variable [Group G] [MulAction G X] [IsIsometricSMul G X]

private theorem goodBallRadius_smul (Good : Set X → Prop)
    (hinv : ∀ (g : G) (U : Set X), Good U → Good ((g • ·) '' U))
    (g : G) (x : X) : goodBallRadius Good (g • x) = goodBallRadius Good x := by
  have hball (a : G) (z : X) (r : ℝ) :
      ((a • ·) : X → X) '' ball z r = ball (a • z) r :=
    (IsometryEquiv.constSMul a).image_ball z r
  unfold goodBallRadius
  congr 1
  ext r
  constructor
  · intro hr
    refine ⟨hr.1, hr.2.1, ?_⟩
    have h := hinv g⁻¹ (ball (g • x) r) hr.2.2
    simpa only [hball, inv_smul_smul] using h
  · intro hr
    refine ⟨hr.1, hr.2.1, ?_⟩
    have h := hinv g (ball x r) hr.2.2
    rwa [hball] at h

variable [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivariant local convex approximation on metric spaces, used for the sphere-map bounds
of arXiv:2511.07636. The family `Good` is downward closed, invariant under the finite group,
and contains a ball about every point. The function being approximated need not be continuous.
-/
theorem exists_continuous_equivariant_mem_convexHull_goodBall
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (f : X → E)
    (hf : ∀ (g : G) (x : X), f (g • x) = ρ g (f x))
    (Good : Set X → Prop)
    (hmono : ∀ ⦃U V : Set X⦄, U ⊆ V → Good V → Good U)
    (hinv : ∀ (g : G) (U : Set X), Good U → Good ((g • ·) '' U))
    (hlocal : ∀ x, ∃ r > 0, Good (ball x r)) :
    ∃ h : C(X, E), (∀ (g : G) (x : X), h (g • x) = ρ g (h x)) ∧
      ∀ x, ∃ r > 0, Good (ball x r) ∧ h x ∈ convexHull ℝ (f '' ball x r) := by
  classical
  let t (x : X) : Set E := convexHull ℝ (f '' ball x (goodBallRadius Good x / 2))
  have ht (x : X) : Convex ℝ (t x) := convex_convexHull ℝ _
  have hconst (x : X) : ∃ c : E, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    refine ⟨f x, ?_⟩
    have hpos := goodBallRadius_pos Good hmono hlocal x
    filter_upwards [ball_mem_nhds x (show 0 < goodBallRadius Good x / 4 by linarith)]
      with y hy
    have hd : dist x y < goodBallRadius Good x / 4 := by
      simpa only [mem_ball, dist_comm] using hy
    have hle := (goodBallRadius_lipschitz Good hmono hlocal).le_add_mul x y
    simp only [NNReal.coe_one, one_mul] at hle
    apply subset_convexHull ℝ _
    exact ⟨x, show dist x y < goodBallRadius Good y / 2 by linarith, rfl⟩
  obtain ⟨h₀, hh₀⟩ := exists_continuous_forall_mem_convex_of_local_const ht hconst
  let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have hw₀ : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw₁ : ∑ _g : G, w = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let h : X → E := fun x => ∑ g : G, w • ρ g (h₀ (g⁻¹ • x))
  have hcont : Continuous h := by
    apply continuous_finsetSum
    intro g _
    exact ((ρ g).continuous.comp (h₀.continuous.comp
      (isometry_smul X g⁻¹).continuous)).const_smul w
  have heq (a : G) (x : X) : h (a • x) = ρ a (h x) := by
    change (∑ g : G, w • ρ g (h₀ (g⁻¹ • (a • x)))) =
      ρ a (∑ g : G, w • ρ g (h₀ (g⁻¹ • x)))
    rw [map_sum]
    calc
      _ = ∑ g : G, w • ρ (a * g) (h₀ ((a * g)⁻¹ • (a • x))) :=
        (Equiv.sum_comp (Equiv.mulLeft a)
          (fun g => w • ρ g (h₀ (g⁻¹ • (a • x))))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        simp only [mul_inv_rev, mul_smul, inv_smul_smul, map_mul,
          LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.map_smul]
  have hmem (x : X) : h x ∈ t x := by
    apply (ht x).sum_mem (fun _ _ => hw₀) hw₁
    intro g _
    have hm : ρ g (h₀ (g⁻¹ • x)) ∈
        (ρ g).toLinearEquiv.toLinearMap '' t (g⁻¹ • x) :=
      ⟨h₀ (g⁻¹ • x), hh₀ (g⁻¹ • x), rfl⟩
    dsimp only [t] at hm
    rw [(ρ g).toLinearEquiv.toLinearMap.image_convexHull] at hm
    apply convexHull_mono ?_ hm
    rintro z ⟨v, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨g • y, ?_, hf g y⟩
    have hd : dist (g • y) x = dist y (g⁻¹ • x) := by
      simpa only [smul_inv_smul] using dist_smul g y (g⁻¹ • x)
    simpa only [mem_ball, hd, goodBallRadius_smul Good hinv] using hy
  refine ⟨⟨h, hcont⟩, heq, fun x => ?_⟩
  exact ⟨goodBallRadius Good x / 2, half_pos (goodBallRadius_pos Good hmono hlocal x),
    goodBallRadius_half_good Good hmono hlocal x, hmem x⟩

end TopComb.Discontinuity
