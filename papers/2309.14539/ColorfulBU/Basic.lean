module

public import TopComb.BorsukUlamSurjective

@[expose] public section

/-!
# Borsuk–Ulam preliminaries

The zero and diagonal forms of the Borsuk–Ulam theorem, and the surjectivity of odd sphere
self-maps, as used in Section 2 of arXiv:2309.14539.
-/

noncomputable section

open TopComb TopComb.Examples

namespace ColorfulBU

/-- Theorem 2.1(a) of arXiv:2309.14539: an odd map to `ℝᵈ` has a zero. -/
theorem theorem_2_1_a {d : ℕ} (f : C(Sphere d, Fin d → ℝ))
    (hf : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 :=
  BorsukUlam.exists_zero_of_odd le_rfl f.continuous hf

/-- Theorem 2.1(c) of arXiv:2309.14539: an odd map to `ℝᵈ⁺¹` meets the diagonal. -/
theorem theorem_2_1_c {d : ℕ} (f : C(Sphere d, Fin (d + 1) → ℝ))
    (hf : ∀ x, f (-x) = -f x) : ∃ x, ∀ i j, f x i = f x j := by
  let g : C(Sphere d, Fin d → ℝ) :=
    ⟨fun x i => f x i.castSucc - f x (Fin.last d),
      continuous_pi fun i => ((continuous_apply i.castSucc).comp f.continuous).sub
        ((continuous_apply (Fin.last d)).comp f.continuous)⟩
  have hg : ∀ x, g (-x) = -g x := by
    intro x
    ext i
    simp [g, hf, sub_eq_add_neg, add_comm]
  obtain ⟨x, hx⟩ := theorem_2_1_a g hg
  have hlast : ∀ i, f x i = f x (Fin.last d) := by
    intro i
    refine Fin.lastCases rfl (fun j => ?_) i
    have h := congrFun hx j
    exact sub_eq_zero.mp h
  exact ⟨x, fun i j => (hlast i).trans (hlast j).symm⟩

/-- Corollary 2.2 of arXiv:2309.14539: every odd sphere self-map is surjective. -/
theorem corollary_2_2 {d : ℕ} (f : C(Sphere d, Sphere d))
    (hf : ∀ x, f (-x) = -f x) : Function.Surjective f :=
  BorsukUlam.surjective_of_odd f.continuous hf

end ColorfulBU
