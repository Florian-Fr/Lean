module

public import TransversalEquipartitions.DiagonalDefs

/-!
# Gluing two homotopies on a circle

For a circle coordinate `(a,b)`, run both homotopies at time `a²`, choosing between
them according to the sign of `ab`. The resulting map is even in the circle variable.
-/

@[expose] public section

noncomputable section

open TopComb

namespace TransversalEquipartitions

theorem circle_sq_sum (y : Examples.Sphere 1) :
    y.val 0 ^ 2 + y.val 1 ^ 2 = 1 := by
  have h : ‖y.val‖ = 1 := by simp
  have h₂ : ‖y.val‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h₂
  exact h₂

/-- Close a path `P` of equivariant maps by a nonvanishing path `H` with the same endpoints.
The zeros in the upper semicircle occur where both circle coordinates are positive. -/
theorem circle_loop {N : ℕ} {χ : Fin (N + 1) → Finset (Fin 2)}
    (P H : unitInterval × Examples.Sphere N → Fin (N + 1) → ℝ)
    (hp : Continuous P) (hh : Continuous H)
    (ep : ∀ t x j, P (t, -x) j = (if 0 ∈ χ j then -1 else 1) * P (t, x) j)
    (eh : ∀ t x j, H (t, -x) j = (if 0 ∈ χ j then -1 else 1) * H (t, x) j)
    (h0 : ∀ x, H (0, x) = P (0, x)) (h1 : ∀ x, H (1, x) = P (1, x))
    (hn : ∀ t x, H (t, x) ≠ 0) :
    ∃ F : Examples.Sphere N → Examples.Sphere 1 → Fin (N + 1) → ℝ,
      Continuous (Function.uncurry F) ∧
      (∀ x y j, F (-x) y j = (if 0 ∈ χ j then -1 else 1) * F x y j) ∧
      (∀ x y, F x (-y) = F x y) ∧
      (∀ x y, F x y = 0 → 0 < y.val 0 * y.val 1) ∧
      (∀ x (y : Examples.Sphere 1), 0 < y.val 0 * y.val 1 →
        ∃ t : unitInterval, (t : ℝ) = y.val 0 ^ 2 ∧ F x y = P (t, x)) := by
  let time : Examples.Sphere 1 → unitInterval := fun y =>
    ⟨y.val 0 ^ 2, sq_nonneg _, by nlinarith [circle_sq_sum y, sq_nonneg (y.val 1)]⟩
  have ht : Continuous time := by unfold time; fun_prop
  refine ⟨fun x y => if y.val 0 * y.val 1 ≤ 0 then H (time y, x) else P (time y, x),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hh.comp ((ht.comp continuous_snd).prodMk continuous_fst))
      (hp.comp ((ht.comp continuous_snd).prodMk continuous_fst)) (by fun_prop)
      continuous_const ?_
    rintro ⟨x, y⟩ hy
    change H (time y, x) = P (time y, x)
    change y.val 0 * y.val 1 = 0 at hy
    rcases mul_eq_zero.mp hy with ha | hb
    · rw [show time y = 0 by apply Subtype.ext; simp [time, ha], h0]
    · have h := circle_sq_sum y
      rw [show time y = 1 by apply Subtype.ext; simpa [time, hb] using h, h1]
  · intro x y j
    by_cases h : y.val 0 * y.val 1 ≤ 0
    · simpa only [h, ite_true] using eh (time y) x j
    · simpa only [h, ite_false] using ep (time y) x j
  · intro x y
    have h : time (-y) = time y := by apply Subtype.ext; simp [time]
    simp [h]
  · intro x y hz
    by_contra! hy
    exact hn _ _ (by simpa [hy] using hz)
  · intro x y hy
    exact ⟨time y, rfl, ite_eq_right hy.not_ge⟩

end TransversalEquipartitions
