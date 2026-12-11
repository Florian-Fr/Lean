module

public import TopComb.ColoredTverberg.SpecialSign
public import TopComb.ColoredTverberg.Count
public import TopComb.ColoredTverberg.CycleDefs

@[expose] public section

/-!
# Evaluation of the BMZ reference obstruction

The signed coefficient equals `bmzKappa` on every special cell and vanishes on every other
cell. Counting the special cells gives the factorial evaluation used in the prime obstruction.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

theorem bmzSign_mul_phi_tupAct (π : Equiv.Perm (Fin r))
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hμ : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ) :
    bmzSign r d (tupAct π μ) *
      phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d) (tupAct π μ) =
      bmzSign r d μ * phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d) μ := by
  rw [bmzSign_tupAct π hμ.nonempty hμ.2.1,
    isEquivariant_phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d) π μ]
  calc
    _ = (twist d π μ * twist d π μ) *
      (bmzSign r d μ * phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d) μ) := by ring
    _ = _ := by rw [twist_mul_self, one_mul]

/-- Every special cell has the same signed obstruction coefficient. -/
theorem bmzSign_mul_phi_of_special (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZSpecial r d μ) :
    bmzSign r d μ * phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d) μ =
      bmzKappa r d := by
  cases r with
  | zero => omega
  | succ m =>
    obtain ⟨j, hj, _⟩ := h.2
    let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
    have hlast : tupAct π μ (Fin.last m) = {Fin.last (m * (d + 1))} := by
      simpa [π, tupAct] using hj
    rw [← bmzSign_mul_phi_tupAct π h.1,
      bmzSign_of_special_last hr (h.tupAct π) hlast]
    simp only [Nat.add_sub_cancel,
      phi_bmzMap_of_special_last hr (h.tupAct π) hlast, mul_one]

/-- The reference obstruction evaluates to a unit times `r! ((r-1)!)^d`. -/
theorem bmzEval_phi (hr : 2 ≤ r) (_hd : 1 ≤ d) :
    bmzEval r d (phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d)) =
      bmzKappa r d * (r.factorial : ℤ) * ((r - 1).factorial : ℤ) ^ d := by
  classical
  have hsub : univ.filter (IsBMZSpecial r d) ⊆ bmzTopCells r d := by
    intro μ hμ
    exact mem_bmzTopCells.mpr ((mem_filter.mp hμ).2.isCell hr)
  have hzero : ∀ μ ∈ bmzTopCells r d, μ ∉ univ.filter (IsBMZSpecial r d) →
      bmzSign r d μ *
        phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d) μ = 0 := by
    intro μ _ hμ
    have hnot : ¬IsBMZSpecial r d μ := by simpa using hμ
    rw [phi_bmzMap_eq_zero_of_not_special hr hnot, mul_zero]
  unfold bmzEval
  rw [← sum_subset hsub hzero]
  rw [sum_congr rfl (fun μ hμ => bmzSign_mul_phi_of_special hr (mem_filter.mp hμ).2)]
  rw [sum_const, nsmul_eq_mul, card_bmzSpecial hr]
  push_cast
  ring

end TopComb
