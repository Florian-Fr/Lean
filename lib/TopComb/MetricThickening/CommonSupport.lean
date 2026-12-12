module

public import TopComb.MetricThickening.Cost
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Transport on a common finite support

Matching the common mass at each point and transporting only the remaining mass
bounds Wasserstein distance by the diameter times the sum of coordinate differences.
This estimate makes finite simplices map continuously to metric thickenings.
-/

noncomputable section

open scoped BigOperators

namespace TopComb.FiniteProbability

namespace Coupling

variable {X Y : Type*} {μ : FiniteProbability X} {ν : FiniteProbability Y}

/-- A coupling represented on any finite sets containing the two supports. -/
def ofFinsets (s : Finset X) (t : Finset Y)
    (hμ : μ.weights.support ⊆ s) (hν : ν.weights.support ⊆ t)
    (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ t)
    (hr : ∀ x, ∑ y ∈ t, w x y = μ.weights x)
    (hc : ∀ y, ∑ x ∈ s, w x y = ν.weights y) : Coupling μ ν where
  weights := Finsupp.onFinset (s ×ˢ t) (fun p => w p.1 p.2)
    (fun p hp => Finset.mem_product.mpr (hs p.1 p.2 hp))
  nonneg p := hw p.1 p.2
  fst_eq := by
    classical
    ext x
    rw [Finsupp.mapDomain_apply, Finsupp.sum_onFinset _ _ _ _ (by simp)]
    simp only [Finset.sum_product, Finsupp.single_apply]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hx
    · exact hr x
    · exact (Finsupp.notMem_support_iff.mp (fun h => hx (hμ h))).symm
  snd_eq := by
    classical
    ext y
    rw [Finsupp.mapDomain_apply, Finsupp.sum_onFinset _ _ _ _ (by simp)]
    simp only [Finset.sum_product, Finsupp.single_apply]
    simp_rw [Finset.sum_ite_eq']
    split_ifs with hy
    · exact hc y
    · simp [Finsupp.notMem_support_iff.mp (fun h => hy (hν h))]

end Coupling

variable {X : Type*} [MetricSpace X]

/-- The finite transport bound on a common support. -/
theorem wasserstein1_le_mul_sum_abs (μ ν : FiniteProbability X) {s : Finset X} {D : ℝ}
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hμ : μ.weights.support ⊆ s) (hν : ν.weights.support ⊆ s) :
    wasserstein1 μ ν ≤ D * ∑ x ∈ s, |μ.weights x - ν.weights x| := by
  classical
  have total_on (η : FiniteProbability X) (hη : η.weights.support ⊆ s) :
      ∑ x ∈ s, η.weights x = 1 := by
    rw [← η.total]
    exact (Finsupp.sum_of_support_subset η.weights hη (fun (_ : X) (t : ℝ) => t)
      (fun _ _ => rfl)).symm
  have hμs := total_on μ hμ
  have hνs := total_on ν hν
  let m (x : X) := min (μ.weights x) (ν.weights x)
  let a (x : X) := μ.weights x - m x
  let b (x : X) := ν.weights x - m x
  let T := 1 - ∑ x ∈ s, m x
  have hm (x : X) : 0 ≤ m x := le_min (μ.nonneg x) (ν.nonneg x)
  have ha (x : X) : 0 ≤ a x := sub_nonneg.mpr (min_le_left _ _)
  have hb (x : X) : 0 ≤ b x := sub_nonneg.mpr (min_le_right _ _)
  have hma (x : X) : m x + a x = μ.weights x := by dsimp [a]; ring
  have hmb (x : X) : m x + b x = ν.weights x := by dsimp [b]; ring
  have haT : ∑ x ∈ s, a x = T := by simp [a, T, Finset.sum_sub_distrib, hμs]
  have hbT : ∑ x ∈ s, b x = T := by simp [b, T, Finset.sum_sub_distrib, hνs]
  have hT : 0 ≤ T := haT ▸ Finset.sum_nonneg (fun x _ => ha x)
  have hD0 : 0 ≤ D := by
    obtain ⟨x, hx⟩ := μ.support_nonempty
    simpa only [dist_self] using hD x (hμ hx) x (hμ hx)
  have off (x : X) (hx : x ∉ s) : μ.weights x = 0 ∧ ν.weights x = 0 :=
    ⟨Finsupp.notMem_support_iff.mp (fun h => hx (hμ h)),
      Finsupp.notMem_support_iff.mp (fun h => hx (hν h))⟩
  by_cases hzero : T = 0
  · have heq : μ = ν := by
      apply FiniteProbability.ext
      ext x
      by_cases hx : x ∈ s
      · have hax := Finset.single_le_sum (fun y _ => ha y) hx
        have hbx := Finset.single_le_sum (fun y _ => hb y) hx
        rw [haT, hzero] at hax
        rw [hbT, hzero] at hbx
        linarith [hma x, hmb x, ha x, hb x]
      · rw [(off x hx).1, (off x hx).2]
    simp [heq, wasserstein1_self]
  let w (x y : X) := (if x = y then m x else 0) + a x * b y / T
  have hw (x y : X) : 0 ≤ w x y := by
    dsimp [w]
    exact add_nonneg (by split_ifs; exact hm x; exact le_rfl)
      (div_nonneg (mul_nonneg (ha x) (hb y)) hT)
  have hs (x y : X) (h : w x y ≠ 0) : x ∈ s ∧ y ∈ s := by
    constructor
    · by_contra hx
      obtain ⟨hxμ, hxν⟩ := off x hx
      apply h
      simp [w, a, m, hxμ, hxν]
    · by_contra hy
      obtain ⟨hyμ, hyν⟩ := off y hy
      apply h
      by_cases hxy : x = y
      · subst x
        simp [w, b, m, hyμ, hyν]
      · simp [w, hxy, b, m, hyμ, hyν]
  have hr (x : X) : ∑ y ∈ s, w x y = μ.weights x := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_div,
      ← Finset.mul_sum, hbT]
    rw [mul_div_cancel_right₀ _ hzero]
    by_cases hx : x ∈ s
    · simpa [hx] using hma x
    · obtain ⟨hxμ, hxν⟩ := off x hx
      simp [hx, a, m, hxμ, hxν]
  have hc (y : X) : ∑ x ∈ s, w x y = ν.weights y := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_div,
      ← Finset.sum_mul, haT]
    rw [mul_div_cancel_left₀ _ hzero]
    by_cases hy : y ∈ s
    · simpa [hy] using hmb y
    · obtain ⟨hyμ, hyν⟩ := off y hy
      simp [hy, b, m, hyμ, hyν]
  let π := Coupling.ofFinsets s s hμ hν w hw hs hr hc
  have hcost : π.cost ≤ D * T := by
    change (Finsupp.onFinset (s ×ˢ s) (fun p => w p.1 p.2)
      (fun p hp => Finset.mem_product.mpr (hs p.1 p.2 hp))).sum
      (fun p t => t * dist p.1 p.2) ≤ _
    rw [Finsupp.sum_onFinset _ _ _ _ (by simp), Finset.sum_product]
    calc
      ∑ x ∈ s, ∑ y ∈ s, w x y * dist x y ≤
          ∑ x ∈ s, ∑ y ∈ s, (a x * b y / T) * D := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        have hdiag : w x y * dist x y = (a x * b y / T) * dist x y := by
          by_cases hxy : x = y <;> simp [w, hxy]
        rw [hdiag]
        exact mul_le_mul_of_nonneg_left (hD x hx y hy)
          (div_nonneg (mul_nonneg (ha x) (hb y)) hT)
      _ = D * T := by
        simp_rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hbT]
        simp only [mul_div_cancel_right₀ _ hzero, ← Finset.sum_mul, haT, mul_comm]
  have hTab : T ≤ ∑ x ∈ s, |μ.weights x - ν.weights x| := by
    rw [← haT]
    apply Finset.sum_le_sum
    intro x _
    dsimp [a, m]
    rcases le_total (μ.weights x) (ν.weights x) with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h]
      exact le_abs_self _
  exact (wasserstein1_le_cost π).trans
    (hcost.trans (mul_le_mul_of_nonneg_left hTab hD0))

end TopComb.FiniteProbability
