import RandomThresholds.LocalGlobalMinimumDivision
import Mathlib.Algebra.Order.Floor.Semiring

/-! An explicit quadratic scale for the actual local-to-global
inequality. The constants are deliberately generous; the order of
growth, used in the random-complex support bound, is quadratic. -/

namespace RandomThresholds.LocalGlobal
noncomputable section

def localGlobalScale (c : ℝ) : ℕ := ⌈6*(4320*(c+2))^2⌉₊ + 72900

theorem localGlobalScale_ge (c : ℝ) : 72900≤localGlobalScale c := by
  unfold localGlobalScale
  omega

theorem localGlobalScale_delta (c : ℝ) (hc : 0<c) :
    (c+2)*(2160/Real.sqrt ((localGlobalScale c:ℝ)/6)) ≤ 1/2 := by
  have h₀ := Nat.le_ceil (6*(4320*(c+2))^2)
  have h₁ : 6*(4320*(c+2))^2 ≤ (localGlobalScale c:ℝ) := by
    unfold localGlobalScale
    push_cast
    linarith
  have hsq : (4320*(c+2))^2 ≤ (localGlobalScale c:ℝ)/6 := by linarith
  have hpos : 0<4320*(c+2) := by linarith
  have hs : 4320*(c+2)≤Real.sqrt ((localGlobalScale c:ℝ)/6) :=
    (Real.le_sqrt hpos.le (by positivity)).2 hsq
  have hspos : 0<Real.sqrt ((localGlobalScale c:ℝ)/6) := hpos.trans_le hs
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hspos).2 (by linarith)

theorem localGlobalScale_le (c : ℝ) (hc : 0<c) :
    (localGlobalScale c:ℝ) ≤ 112000000*(c+2)^2 := by
  have h := Nat.ceil_lt_add_one (show 0≤6*(4320*(c+2))^2 by positivity)
  unfold localGlobalScale
  push_cast
  nlinarith [sq_nonneg c]

/-- Actual local-to-global theorem with explicit quadratic cutoff,
in a form suitable for comparison with the polynomial support budget. -/
theorem minimum_drawn_disk_local_to_global_explicit {ι : Type*} {K : AbstractSimplicialComplex ι}
    (c : ℝ) (hc : 0<c)
    (hlocal : ∀ D : MinimumWeakDiagram K,
      (D.area:ℝ)≤448000000*(c+2)^2 → (D.area:ℝ)≤c*D.perimeter) :
    ∀ D : MinimumWeakDiagram K, (D.area:ℝ)≤2*(c+2)*D.perimeter := by
  apply minimum_drawn_disk_local_to_global (localGlobalScale c) c (localGlobalScale_ge c) hc
    (localGlobalScale_delta c hc)
  intro D hD
  exact hlocal D (hD.trans (by nlinarith [localGlobalScale_le c hc]))

end
end RandomThresholds.LocalGlobal
