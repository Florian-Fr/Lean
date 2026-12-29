module

public import TopComb.WheelPartitions.Quarters
public import TopComb.FixedPointTheorems.Schauder

/-!
# Regularized balancing of four sectors

Write `t i` for the triangle mass in sector i. Adding a positive multiple
of the i-th intercept to the equation for the two adjacent triangles
gives a continuous fixed point problem on a box. The solution is unique
even if the triangle masses have plateaus.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.WheelPartitions.Cobweb

/-- Four intercepts or four masses in cyclic order. -/
abbrev Four := Idx → ℝ

/-- Each sector mass increases weakly in either intercept. -/
def SectorMonotone (T : Four → Four) : Prop :=
  ∀ (i : Idx) (r s : Four), r i ≤ s i → r (i+1) ≤ s (i+1) → T r i ≤ T s i

/-- If an intercept vanishes, both incident triangles have zero mass. -/
def ZeroEnd (T : Four → Four) : Prop :=
  ∀ (r : Four) (i : Idx), r i = 0 → T r i = 0 ∧ T r (i-1) = 0

/-- Balancing with a linear penalty. -/
def Balanced (c ε : ℝ) (r t : Four) : Prop :=
  ∀ i, t i + t (i-1) + ε*r i = c/2

/-- Opposite parity classes have equal totals. -/
def Alternating (t : Four) : ℝ := t 0 + t 2 - t 1 - t 3

/-- Rotation by one step. -/
def shift (t : Four) : Four := fun i => t (i+1)

/-- Box for the regularized fixed point. -/
def domain (c ε : ℝ) : Set Four := Icc 0 (fun _ => c/2/ε)

variable {T : Four → Four} {c ε : ℝ} {r s : Four}

theorem solve_regularized (hc : 0 < c) (he : 0 < ε)
    (hn : ∀ r i, 0 ≤ T r i) (hz : ZeroEnd T) (ht : Continuous T) :
    ∃ r ∈ domain c ε, Balanced c ε r (T r) := by
  let f : Four → Four := fun r i => max 0 ((c/2 - T r i - T r (i-1))/ε)
  have hne : (domain c ε).Nonempty := ⟨0, le_rfl, fun i => show 0 ≤ c/2/ε by positivity⟩
  have hm : MapsTo f (domain c ε) (domain c ε) := by
    intro r _
    refine ⟨fun i => le_max_left _ _, fun i => max_le (show 0 ≤ c/2/ε by positivity) ?_⟩
    exact div_le_div_of_nonneg_right (by linarith [hn r i, hn r (i-1)]) he.le
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨r, hr, h⟩ := exists_fixedPoint_of_isCompact_of_convex isCompact_Icc
    (convex_Icc _ _) hne hf.continuousOn hm
  refine ⟨r, hr, fun i => ?_⟩
  have eq : max 0 ((c/2 - T r i - T r (i-1))/ε) = r i := congrFun h i
  have hp : 0 < r i := by
    by_contra! hh
    have h0 := hh.antisymm (hr.1 i)
    have h1 := (le_max_right _ _).trans_eq eq
    rw [h0, (hz r i h0).1, (hz r i h0).2, sub_zero, sub_zero] at h1
    exact (not_lt_of_ge h1) (by positivity)
  have h2 := (div_eq_iff he.ne').mp ((max_eq_right
    (show 0 ≤ (c/2 - T r i - T r (i-1))/ε from
      le_of_not_gt fun hlt => hp.ne ((max_eq_left hlt.le).symm.trans eq))).symm.trans eq)
  linarith

/-- Sign of the difference in the two intercepts. -/
def direction (a b : ℝ) : ℝ := if b < a then 1 else if a < b then -1 else 0

theorem direction_nonneg (a b : ℝ) : 0 ≤ direction a b * (a-b) := by
  unfold direction; split_ifs <;> linarith

theorem direction_pos {a b : ℝ} (hne : a ≠ b) : 0 < direction a b * (a-b) := by
  unfold direction; split_ifs <;> grind

theorem discrepancy (hm : SectorMonotone T) (i : Idx) (r s : Four) :
    0 ≤ (direction (r i) (s i) + direction (r (i+1)) (s (i+1))) * (T r i - T s i) := by
  have h := hm i r s
  have h' := hm i s r
  unfold direction
  split_ifs <;> grind

theorem regularized_unique (he : 0 < ε) (hm : SectorMonotone T)
    (hr : Balanced c ε r (T r)) (hs : Balanced c ε s (T s)) : r = s := by
  let d (i : Idx) := direction (r i) (s i)
  let g (i : Idx) := T r i - T s i
  have hsum : (∑ i, (d i + d (i+1))*g i) + ε * (∑ i, d i*(r i-s i)) = 0 := by
    have heq : (∑ i, d (i+1) * g i) = ∑ i, d i * g (i-1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Idx)) (fun i => d i * g (i-1))]
      exact Finset.sum_congr rfl fun i _ => by
        change _ = d (i+1) * g (i+1-1)
        rw [add_sub_cancel_right]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [heq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by
      unfold g
      linear_combination d i * hr i - d i * hs i
  have hleft : 0 ≤ ∑ i, (d i + d (i+1))*g i :=
    Finset.sum_nonneg fun i _ => discrepancy hm i r s
  funext i
  by_contra hi
  have hright : 0 < ∑ i, d i*(r i-s i) :=
    Finset.sum_pos' (fun _ _ => direction_nonneg _ _)
      ⟨i, Finset.mem_univ _, direction_pos hi⟩
  exact (add_pos_of_nonneg_of_pos hleft (mul_pos he hright)).ne' hsum

end TopComb.WheelPartitions.Cobweb
