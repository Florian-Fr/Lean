module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Simple loops and quadrilateral geometry

Simple loops, parallelograms, rectangles, and distinctness criteria used in Theorems 2.4, 2.6, and
3.2 of arXiv:1806.02484. The module also contains the converse British flag identity, ramp
functions, and a density criterion for images of parameter intervals.
-/

@[expose] public section

noncomputable section
open Set

namespace TopComb.Loops

/-- A continuous loop which is injective apart from its identified endpoints. -/
structure IsSimpleLoop {E : Type*} [TopologicalSpace E] (γ : ℝ → E) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  closed : γ 0 = γ 1
  injOn : Set.InjOn γ (Ico 0 1)

/-- Four distinct vertices with a common diagonal midpoint. As in Hadwiger's
convention, collinear parallelograms are allowed. -/
def IsParallelogram {E : Type*} [AddCommGroup E] (A B C D : E) : Prop :=
  A + C = B + D ∧ Function.Injective ![A, B, C, D]

/-- A parallelogram with perpendicular adjacent sides. Distinctness is included. -/
def IsRectangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D : E) : Prop :=
  IsParallelogram A B C D ∧ inner ℝ (B - A) (D - A) = 0

/--
Parameter coincidence criterion used in Theorems 2.4, 2.6, and 3.2 of arXiv:1806.02484. Equal
values at ordered parameters of a simple loop occur at equal parameters or at the two endpoints.
-/
theorem eq_or_endpoints_of_image_eq {E : Type*} {γ : ℝ → E}
    (h01 : γ 0 = γ 1) (hinj : Set.InjOn γ (Ico 0 1))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s ≤ t)
    (heq : γ s = γ t) : s = t ∨ (s = 0 ∧ t = 1) := by
  by_cases ht1 : t = 1
  · subst t
    by_cases hs1 : s = 1
    · exact Or.inl hs1
    · exact Or.inr ⟨hinj ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
        (by norm_num) (heq.trans h01.symm), rfl⟩
  · exact Or.inl (hinj ⟨hs.1, lt_of_le_of_lt hst (lt_of_le_of_ne ht.2 ht1)⟩
      ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ heq)

/--
Distinctness criterion for Theorems 2.4, 2.6, and 3.2 of arXiv:1806.02484. A balanced auxiliary
function with distinct endpoint values excludes coincidences among the vertices of an ordered
parallelogram.
-/
theorem injective_of_balanced {E : Type*} [AddCommGroup E] {γ : ℝ → E}
    (h01 : γ 0 = γ 1) (hinj : Set.InjOn γ (Ico 0 1))
    {t : Fin 4 → ℝ} (hmono : Monotone t) (ht : ∀ i, t i ∈ Icc 0 1)
    (hpar : γ (t 0) + γ (t 2) = γ (t 1) + γ (t 3))
    (g : ℝ → ℝ) (hc : g 1 - g 0 ≠ 0)
    (hbal : g (t 1) + g (t 3) - g (t 0) - g (t 2) = (g 1 - g 0) / 2) :
    Function.Injective (γ ∘ t) := by
  have hdiff (i j : Fin 4) (hij : i ≤ j) (heq : γ (t i) = γ (t j)) :
      g (t j) - g (t i) = 0 ∨ g (t j) - g (t i) = g 1 - g 0 := by
    rcases eq_or_endpoints_of_image_eq h01 hinj (ht i) (ht j) (hmono hij) heq with h | ⟨h, h'⟩
    · exact Or.inl (by rw [h]; ring)
    · exact Or.inr (by rw [h, h'])
  have hne01 : γ (t 0) ≠ γ (t 1) := by
    intro h
    have h' : γ (t 2) = γ (t 3) := by
      apply add_left_cancel (a := γ (t 1))
      simpa only [h] using hpar
    rcases hdiff 0 1 (by decide) h with h₁ | h₁ <;>
      rcases hdiff 2 3 (by decide) h' with h₂ | h₂ <;> apply hc <;> linarith
  have hne12 : γ (t 1) ≠ γ (t 2) := by
    intro h
    have h' : γ (t 0) = γ (t 3) := by
      exact add_right_cancel (show γ (t 0) + γ (t 1) = γ (t 3) + γ (t 1) by
        simpa only [← h, add_comm] using hpar)
    rcases hdiff 1 2 (by decide) h with h₁ | h₁ <;>
      rcases hdiff 0 3 (by decide) h' with h₂ | h₂ <;> apply hc <;> linarith
  have hne23 : γ (t 2) ≠ γ (t 3) := by
    intro h
    apply hne01
    exact add_right_cancel (show γ (t 0) + γ (t 3) = γ (t 1) + γ (t 3) by
      simpa only [h] using hpar)
  have hne03 : γ (t 0) ≠ γ (t 3) := by
    intro h
    apply hne12
    apply add_left_cancel (a := γ (t 3))
    simpa only [h, add_comm] using hpar.symm
  have hne02 : γ (t 0) ≠ γ (t 2) := by
    intro h
    rcases eq_or_endpoints_of_image_eq h01 hinj (ht 0) (ht 2)
        (hmono (by decide)) h with he | ⟨_, he⟩
    · have he' : t 0 = t 1 := le_antisymm (hmono (by decide))
        (by simpa only [he] using hmono (show (1 : Fin 4) ≤ 2 by decide))
      exact hne01 (congrArg γ he')
    · have he' : t 2 = t 3 := le_antisymm (hmono (by decide)) (by rw [he]; exact (ht 3).2)
      exact hne23 (congrArg γ he')
  have hne13 : γ (t 1) ≠ γ (t 3) := by
    intro h
    rcases eq_or_endpoints_of_image_eq h01 hinj (ht 1) (ht 3)
        (hmono (by decide)) h with he | ⟨he, _⟩
    · have he' : t 1 = t 2 := le_antisymm (hmono (by decide))
        (by simpa only [he] using hmono (show (2 : Fin 4) ≤ 3 by decide))
      exact hne12 (congrArg γ he')
    · have he' : t 0 = t 1 := le_antisymm (hmono (by decide)) (by rw [he]; exact (ht 0).1)
      exact hne01 (congrArg γ he')
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/--
Lemma 2.5 of arXiv:1806.02484 in a real inner product space: the converse British flag identity
forces adjacent sides of a parallelogram to be perpendicular.
-/
theorem converse_british_flag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D P : E} (h : A + C = B + D)
    (hP : ‖P - A‖ ^ 2 + ‖P - C‖ ^ 2 = ‖P - B‖ ^ 2 + ‖P - D‖ ^ 2) :
    inner ℝ (B - A) (D - A) = 0 := by
  have hC : C = B + D - A := by
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm C A).trans h
  rw [hC] at hP
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right] at hP ⊢
  simp only [real_inner_comm] at hP ⊢
  linarith

/--
Non-collinearity of the rectangles in Theorems 2.6 and 3.2 of arXiv:1806.02484 follows from
distinctness and perpendicular adjacent sides.
-/
theorem IsRectangle.not_collinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D : E} (h : IsRectangle A B C D) : ¬ Collinear ℝ ({A, B, D} : Set E) := by
  have hBA : B ≠ A := by simpa using h.1.2.ne (by decide : (1 : Fin 4) ≠ 0)
  have hDA : D ≠ A := by simpa using h.1.2.ne (by decide : (3 : Fin 4) ≠ 0)
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show A ∈ ({A, B, D} : Set E) by simp)).mp hcol
  obtain ⟨a, ha⟩ := hv B (by simp)
  obtain ⟨b, hb⟩ := hv D (by simp)
  simp only [vadd_eq_add] at ha hb
  have ha0 : a ≠ 0 := by intro h0; apply hBA; simpa [h0] using ha
  have hb0 : b ≠ 0 := by intro h0; apply hDA; simpa [h0] using hb
  have hv0 : v ≠ 0 := by intro h0; apply hBA; simpa [h0] using ha
  have hi := h.2
  rw [ha, hb] at hi
  simp only [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_right] at hi
  have : inner ℝ v v = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hb0)).resolve_left ha0
  exact hv0 ((inner_self_eq_zero).mp this)

/-- A continuous ramp that changes only inside `(x,y)`. -/
def ramp (x y s : ℝ) : ℝ := max 0 (min 1 ((s - x) / (y - x)))

theorem continuous_ramp (x y : ℝ) : Continuous (ramp x y) := by
  unfold ramp
  fun_prop

theorem ramp_mem_Icc (x y s : ℝ) : ramp x y s ∈ Icc 0 1 := by
  unfold ramp
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem ramp_eq_zero_of_le {x y s : ℝ} (hxy : x < y) (hs : s ≤ x) : ramp x y s = 0 := by
  have h : (s - x) / (y - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_right _ _) h)

theorem ramp_eq_one_of_le {x y s : ℝ} (hxy : x < y) (hs : y ≤ s) : ramp x y s = 1 := by
  have h : 1 ≤ (s - x) / (y - x) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  simp [ramp, min_eq_left h]

theorem ramp_zero {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : ramp x y 0 = 0 :=
  ramp_eq_zero_of_le hxy hx

theorem ramp_one {x y : ℝ} (hxy : x < y) (hy : y ≤ 1) : ramp x y 1 = 1 :=
  ramp_eq_one_of_le hxy hy

/--
Localization criterion for Theorems 2.4 and 2.6 of arXiv:1806.02484. The half-integer balance
forces a parameter into the ramp’s transition interval.
-/
theorem exists_mem_Ioo_of_ramp_balance {x y : ℝ} (hxy : x < y) (t : Fin 4 → ℝ)
    (hbal : ramp x y (t 1) + ramp x y (t 3) - ramp x y (t 0) - ramp x y (t 2) = 1 / 2) :
    ∃ i, t i ∈ Ioo x y := by
  by_contra h
  push Not at h
  have hi (i : Fin 4) : ramp x y (t i) = 0 ∨ ramp x y (t i) = 1 := by
    by_cases hix : t i ≤ x
    · exact Or.inl (ramp_eq_zero_of_le hxy hix)
    · exact Or.inr (ramp_eq_one_of_le hxy
        (le_of_not_gt (fun hh ↦ h i ⟨lt_of_not_ge hix, hh⟩)))
  rcases hi 0 with h0 | h0 <;> rcases hi 1 with h1 | h1 <;>
    rcases hi 2 with h2 | h2 <;> rcases hi 3 with h3 | h3 <;> norm_num [h0, h1, h2, h3] at hbal

/--
Density criterion for Theorems 2.4 and 2.6 of arXiv:1806.02484. Hitting every open parameter
interval makes the image points dense along the loop.
-/
theorem image_subset_closure_of_intervals {E : Type*} [TopologicalSpace E] {γ : ℝ → E}
    (hc : ContinuousOn γ (Icc 0 1)) (S : Set E)
    (hS : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ s ∈ Ioo x y, γ s ∈ S) :
    γ '' Icc 0 1 ⊆ closure S := by
  let Z : Set ℝ := {s | s ∈ Icc 0 1 ∧ γ s ∈ S}
  have hZ : Icc 0 1 ⊆ closure Z := by
    intro a ha
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hxy : max 0 (a - ε / 2) < min 1 (a + ε / 2) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      constructor <;> constructor <;> linarith [ha.1, ha.2]
    obtain ⟨s, hs, hsS⟩ := hS (max 0 (a - ε / 2)) (min 1 (a + ε / 2))
      (le_max_left _ _) hxy (min_le_left _ _)
    refine ⟨s, ⟨⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩, hsS⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hl := (le_max_right 0 (a - ε / 2)).trans_lt hs.1
    have hr := hs.2.trans_le (min_le_right 1 (a + ε / 2))
    constructor <;> linarith
  have hcl : closure Z ⊆ Icc 0 1 := closure_minimal (fun _ h ↦ h.1) isClosed_Icc
  rintro _ ⟨a, ha, rfl⟩
  apply closure_mono (s := γ '' Z) (fun _ h ↦ ?_) ((hc.mono hcl).image_closure ⟨a, hZ ha, rfl⟩)
  rcases h with ⟨s, hs, rfl⟩
  exact hs.2

end TopComb.Loops
