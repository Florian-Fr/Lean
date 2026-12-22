module

public import MetricReconstruction.PositiveReach
public import TopComb.MetricThickening.ReachBall
import Mathlib.Tactic.Linarith

/-!
# Čech metric thickenings of Euclidean sets of positive reach

Adams–Mirth, arXiv:1709.02492, Lemmas 4.2–4.4 and Theorem 4.5.
The scale here is the ball radius r (the paper uses 2r). The same center works
after adjoining the projection of the weighted mean. This gives the strong
deformation retraction simultaneously for ambient and intrinsic centers,
with either open or closed balls.
-/

@[expose] public section

noncomputable section

open TopComb Set
open scoped Classical ContinuousMap

namespace MetricReconstruction.PositiveReach

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} {X Y : Set (E d)} {τ r : ℝ} {P : ℝ → Prop}

/-- A Čech face on X has a center in Y satisfying the distance condition P. -/
def cechWithCenters (X Y : Set (E d)) (P : ℝ → Prop) : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ y ∈ Y, ∀ x ∈ σ, P (dist y (x : E d))}
  isRelLowerSet_faces := fun _ ⟨hσ, y, hy, hd⟩ =>
    ⟨hσ, fun _ hsub hne => ⟨hne, y, hy, fun x hx => hd x (hsub hx)⟩⟩

/-- Ambient open balls. -/
abbrev ambientCechLt (X : Set (E d)) (r : ℝ) :=
  cechWithCenters X univ (· < r)

/-- Ambient closed balls. -/
abbrev ambientCechLe (X : Set (E d)) (r : ℝ) :=
  cechWithCenters X univ (· ≤ r)

theorem mem_ambientCechLt {σ : Finset X} : σ ∈ ambientCechLt X r ↔
    σ.Nonempty ∧ ∃ y : E d, ∀ x ∈ σ, y ∈ Metric.ball (x : E d) r := by
  change (σ.Nonempty ∧ ∃ y ∈ @univ (E d), ∀ x ∈ σ, dist y (x : E d) < r) ↔ _
  simp only [mem_univ, true_and, Metric.mem_ball]

theorem mem_ambientCechLe {σ : Finset X} : σ ∈ ambientCechLe X r ↔
    σ.Nonempty ∧ ∃ y : E d, ∀ x ∈ σ, y ∈ Metric.closedBall (x : E d) r := by
  change (σ.Nonempty ∧ ∃ y ∈ @univ (E d), ∀ x ∈ σ, dist y (x : E d) ≤ r) ↔ _
  simp only [mem_univ, true_and, Metric.mem_closedBall]

theorem cechWithCenters_lt_eq (X : Set (E d)) (r : ℝ) :
    cechWithCenters X X (· < r) = cechLt X r := by
  ext σ
  constructor
  · rintro ⟨hn, y, hy, hd⟩
    exact ⟨hn, ⟨y, hy⟩, hd⟩
  · rintro ⟨hn, y, hd⟩
    exact ⟨hn, y, y.2, hd⟩

/-- The repository definition uses closures of intrinsic open balls. Below
the reach these agree with intrinsic closed balls. -/
theorem cechWithCenters_le_eq (h : HasReachAtLeast X τ) (hr : 0 < r) (hrt : r < τ) :
    cechWithCenters X X (· ≤ r) = cechLe X r := by
  ext σ
  change σ ∈ cechWithCenters X X (· ≤ r) ↔ σ ∈ cechLe X r
  rw [mem_cechLe]
  simp only [h.closure_ball_eq_closedBall hr hrt, Metric.mem_closedBall]
  constructor
  · rintro ⟨hn, y, hy, hd⟩
    exact ⟨hn, ⟨y, hy⟩, hd⟩
  · rintro ⟨hn, y, hd⟩
    exact ⟨hn, y, y.2, hd⟩

/-- The mean is in the tube. Its projection still satisfies the original
distance condition at the very same center. -/
theorem cech_mean_projection (h : HasReachAtLeast X τ)
    (hzero : P 0) (hdown : ∀ {a b}, a ≤ b → P b → P a) (hbelow : ∀ {a}, P a → a < τ)
    (μ : FiniteProbability X) (y : E d) (hd : ∀ x ∈ μ.weights.support, P (dist y (x : E d))) :
    mean μ ∈ Metric.thickening τ X ∧ P (dist y (h.proj (mean μ))) := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image μ.weights.support
    (fun x => dist y (x : E d)) μ.support_nonempty
  let f (x : X) := (x : E d)
  have hx : ∀ x ∈ μ.weights.support, f x ∈ X := fun x _ => x.2
  have hw : ∀ x ∈ μ.weights.support, 0 ≤ μ.weights x := fun x _ => μ.nonneg x
  have hz : ∑ x ∈ μ.weights.support, μ.weights x • f x = mean μ := rfl
  have hτ := hbelow hzero
  have hbound : ∑ x ∈ μ.weights.support, μ.weights x * dist (f x) y ^ 2 ≤ dist y (a : E d) ^ 2 :=
    calc
      _ ≤ ∑ x ∈ μ.weights.support, μ.weights x * dist y (a : E d) ^ 2 := by
        apply Finset.sum_le_sum
        intro x hxs
        rw [dist_comm (f x)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hmax x hxs) 2) (μ.nonneg x)
      _ = _ := by rw [← Finset.sum_mul, show ∑ i ∈ μ.weights.support, μ.weights i = 1 from μ.total, one_mul]
  have hm := hbound.trans_lt ((sq_lt_sq₀ dist_nonneg hτ.le).mpr (hbelow (hd a ha)))
  refine ⟨HasReachAtLeast.mean_mem_thickening_of_moment_lt hτ hx hw μ.total hz hm,
    hdown ?_ (hd a ha)⟩
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((h.proj_dist_sq_le_moment hτ hx hw μ.total hz hm).trans hbound)

/-- A strong deformation retraction onto the Dirac copy of X via the projection
of the mean, recording also that the image can be adjoined to the support. -/
def CechDeformation (h : HasReachAtLeast X τ) (K : PreAbstractSimplicialComplex X) : Prop :=
  ∃ (hv : ∀ x : X, {x} ∈ K) (e : ComplexThickening K ≃ₕ X),
    (∀ μ, (e.toFun μ : E d) = h.proj (mean μ.1)) ∧
    (∀ μ, μ.1.weights.support ∪ {e.toFun μ} ∈ K) ∧
    (∀ x, e.invFun x = ComplexThickening.diracMap hv x) ∧
    Function.LeftInverse e.toFun e.invFun ∧
    (ContinuousMap.id _).HomotopicRel (e.invFun.comp e.toFun) (range e.invFun)

/-- A common retraction theorem for any allowed set of centers containing X
and any downward-closed radius condition below the reach. -/
theorem cech_deformation (h : HasReachAtLeast X τ) (hXY : X ⊆ Y)
    (hzero : P 0) (hdown : ∀ {a b}, a ≤ b → P b → P a) (hbelow : ∀ {a}, P a → a < τ) :
    CechDeformation h (cechWithCenters X Y P) := by
  let K := cechWithCenters X Y P
  have hv (x : X) : {x} ∈ K := by
    refine ⟨Finset.singleton_nonempty x, x, hXY x.2, ?_⟩
    intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    rwa [dist_self]
  have ht (μ : ComplexThickening K) : mean μ.1 ∈ Metric.thickening τ X := by
    obtain ⟨_, y, _, hd⟩ := μ.2
    exact (cech_mean_projection h hzero hdown hbelow μ.1 y hd).1
  let g : C(ComplexThickening K, X) :=
    { toFun := fun μ => ⟨h.proj (mean μ.1), h.proj_mem (ht μ)⟩
      continuous_toFun := by
        have hc : Continuous (fun μ : ComplexThickening K => mean μ.1) :=
          (FiniteProbability.continuous_barycenter X).comp continuous_subtype_val
        exact (h.continuousOn_proj.comp_continuous hc ht).subtype_mk _ }
  have hg (x : X) : g (ComplexThickening.diracMap hv x) = x := by
    apply Subtype.ext
    change h.proj (mean (FiniteProbability.dirac x)) = (x : E d)
    rw [mean, FiniteProbability.linearExtVec_dirac]
    exact h.proj_eq_self (hbelow hzero) x.2
  have hstar (μ : ComplexThickening K) : μ.1.weights.support ∪ {g μ} ∈ K := by
    obtain ⟨_, y, hy, hd⟩ := μ.2
    refine ⟨⟨_, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩, y, hy, ?_⟩
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hd a ha
    · obtain rfl := Finset.mem_singleton.mp ha
      exact (cech_mean_projection h hzero hdown hbelow μ.1 y hd).2
  obtain ⟨e, he, hi, hleft, hrel⟩ := exists_equiv_of_star hv g hg hstar
  exact ⟨hv, e, fun μ => by rw [he]; rfl, fun μ => by rw [he]; exact hstar μ,
    hi, hleft, hrel⟩

/-- Theorem 4.5 for open ambient balls. -/
theorem adams_mirth_theorem_4_5_ambient_lt (h : HasReachAtLeast X τ)
    (hr : 0 < r) (hrt : r < τ) : CechDeformation h (ambientCechLt X r) :=
  cech_deformation h (subset_univ X) hr (fun hab hb => hab.trans_lt hb)
    (fun ha => ha.trans hrt)

/-- Theorem 4.5 for closed ambient balls. -/
theorem adams_mirth_theorem_4_5_ambient_le (h : HasReachAtLeast X τ)
    (hr : 0 < r) (hrt : r < τ) : CechDeformation h (ambientCechLe X r) :=
  cech_deformation h (subset_univ X) hr.le (fun hab hb => hab.trans hb)
    (fun ha => ha.trans_lt hrt)

/-- Theorem 4.5 for open intrinsic balls. -/
theorem adams_mirth_theorem_4_5_intrinsic_lt (h : HasReachAtLeast X τ)
    (hr : 0 < r) (hrt : r < τ) : CechDeformation h (cechLt X r) := by
  rw [← cechWithCenters_lt_eq X r]
  exact cech_deformation h (Set.Subset.refl _) hr (fun hab hb => hab.trans_lt hb)
    (fun ha => ha.trans hrt)

/-- Theorem 4.5 for closed intrinsic balls. -/
theorem adams_mirth_theorem_4_5_intrinsic_le (h : HasReachAtLeast X τ)
    (hr : 0 < r) (hrt : r < τ) : CechDeformation h (cechLe X r) := by
  rw [← cechWithCenters_le_eq h hr hrt]
  exact cech_deformation h (Set.Subset.refl _) hr.le (fun hab hb => hab.trans hb)
    (fun ha => ha.trans_lt hrt)

end MetricReconstruction.PositiveReach
