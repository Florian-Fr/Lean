module

public import TopComb.Loops.Basic

/-!
# Inscribed quadrilaterals

Ordered inscribed quadrilaterals and their distinctness criteria for Theorems 2.4, 2.6, and 3.2 of
arXiv:1806.02484, together with the converse British flag identity of Lemma 2.5.
-/

@[expose] public section

noncomputable section
open Set TopComb.Loops

namespace SplittingLoops

/-- Four ordered parameters inscribe the indicated quadrilateral in a loop. -/
def Inscribes {E : Type*} (γ : ℝ → E) (P : E → E → E → E → Prop)
    (t : Fin 4 → ℝ) : Prop :=
  Monotone t ∧ (∀ i, t i ∈ Icc 0 1) ∧ P (γ (t 0)) (γ (t 1)) (γ (t 2)) (γ (t 3))

/--
Distinctness criterion used in Theorem 2.4 of arXiv:1806.02484. The parallelogram equation and
an auxiliary balance give four distinct ordered vertices.
-/
theorem inscribes_parallelogram_of_balanced {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    {γ : ℝ → E} (hγ : IsSimpleLoop γ) {t : Fin 4 → ℝ}
    (hm : Monotone t) (ht : ∀ i, t i ∈ Icc 0 1)
    (hpar : γ (t 0) + γ (t 2) = γ (t 1) + γ (t 3))
    (g : ℝ → ℝ) (hc : g 1 - g 0 ≠ 0)
    (hbal : g (t 1) + g (t 3) - g (t 0) - g (t 2) = (g 1 - g 0) / 2) :
    Inscribes γ IsParallelogram t := by
  refine ⟨hm, ht, hpar, ?_⟩
  have he : ![γ (t 0), γ (t 1), γ (t 2), γ (t 3)] = γ ∘ t := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact injective_of_balanced hγ.closed hγ.injOn hm ht hpar g hc hbal

/--
Rectangle criterion used in Theorems 2.6 and 3.2 of arXiv:1806.02484. The squared-norm identity
gives a right angle, and the auxiliary balance gives distinctness.
-/
theorem inscribes_rectangle_of_balanced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} (hγ : IsSimpleLoop γ) {t : Fin 4 → ℝ}
    (hm : Monotone t) (ht : ∀ i, t i ∈ Icc 0 1)
    (hpar : γ (t 0) + γ (t 2) = γ (t 1) + γ (t 3))
    (hsq : ‖γ (t 0)‖ ^ 2 + ‖γ (t 2)‖ ^ 2 = ‖γ (t 1)‖ ^ 2 + ‖γ (t 3)‖ ^ 2)
    (g : ℝ → ℝ) (hc : g 1 - g 0 ≠ 0)
    (hbal : g (t 1) + g (t 3) - g (t 0) - g (t 2) = (g 1 - g 0) / 2) :
    Inscribes γ IsRectangle t := by
  refine ⟨hm, ht, (inscribes_parallelogram_of_balanced hγ hm ht hpar g hc hbal).2.2, ?_⟩
  apply converse_british_flag (P := 0) hpar
  simpa only [zero_sub, norm_neg] using hsq

/--
Lemma 2.5 of arXiv:1806.02484: the converse British flag identity for a parallelogram, in a real
inner product space.
-/
theorem lemma_2_5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D P : E} (h : A + C = B + D)
    (hP : ‖P - A‖ ^ 2 + ‖P - C‖ ^ 2 = ‖P - B‖ ^ 2 + ‖P - D‖ ^ 2) :
    inner ℝ (B - A) (D - A) = 0 := converse_british_flag h hP

end SplittingLoops
