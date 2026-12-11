module

public import TopologicalFLM.StackCompiler
public import TopologicalFLM.TapeHeight
public import TopologicalFLM.TapeRing

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Sheets
variable {A B : Type} [Wire A] [Wire B]
/-- The time bound refers to a finite program on binary stacks. Its
code, number of stacks and exponent are independent of the input. -/
def BitQuasi (c : ℕ) (f : A → B) :=
  ∃ (p : Stack.Cmd 1 1) (k : ℕ),∀ x : A,∃ t : ℕ,Stack.Runs p [enc x] [enc (f x)] t ∧
    (2 ≤ size x → (t:ℝ) ≤ rate c k (size x))

theorem eight (c k L : ℕ) (hL : 2 ≤ L) : 8*rate c k L ≤ rate c (k+1) L := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hlog : (1/2:ℝ) ≤ Real.log (L:ℝ) := by
    have := Real.log_le_log (by norm_num) hl;linarith [Real.log_two_gt_d9]
  have h : (3:ℝ) ≤ (32*c+40)*Real.log (L:ℝ)^3 := calc
    _ ≤ 40*(1/2:ℝ)^3 := by norm_num
    _ ≤ _ := by gcongr;exact le_add_of_nonneg_left (by positivity)
  have he : (8:ℝ) ≤ Real.exp ((32*c+40)*Real.log (L:ℝ)^3) := calc
    _ = (2:ℝ)^3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by gcongr;linarith [Real.add_one_le_exp 1]
    _ = Real.exp 3 := by rw [←Real.exp_nat_mul];norm_num
    _ ≤ _ := Real.exp_le_exp.mpr h
  unfold rate
  push_cast
  rw [show (32*(c:ℝ)+40)*(↑k+1)*Real.log (L:ℝ)^3 = (32*c+40)*Real.log (L:ℝ)^3 +
    (32*c+40)*k*Real.log (L:ℝ)^3 by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)

theorem Quasi.bits {c : ℕ} {g : A → B} (h : Quasi c g) : BitQuasi c g := by
  obtain ⟨p,k,h,hk⟩ := h
  refine ⟨Stack.compile p 0,k+1,fun x => ⟨8*cost p x,?_,?_⟩⟩
  · rw [←h x];exact Stack.compile_runs p (enc x)
  intro hl
  push_cast
  exact (mul_le_mul_of_nonneg_left (hk x hl) (by norm_num)).trans (eight c k _ hl)

theorem explicit_skeleton_bits (c : ℕ) (g : Packet A → B) (hg : Poly g) :
    BitQuasi c (fun x => g (expansion c x)) := (expansion_quasi c g hg).bits

theorem height_bits (h : ClassicalHeight) : BitQuasi 8 (facetHeight h) ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K),
    2 ≤ Fintype.card V → ∀ (e : V → Label),Function.Injective e → ∀ a,Describes t e a →
    ∀ fs,Presents K fs → Maximum (PowerNonzero t (h.w t)) (facetHeight h (a,labeled e fs)) :=
  ⟨(facet_height h).1.bits,(facet_height h).2⟩

variable {F : Type} [Field F] [Fintype F] [Wire F]
theorem ring_bits (t : ClassicalRing F) (r : ℕ) (hr : 1 ≤ r) :
    BitQuasi (coeff r) (facetRing t.toLinearKit r) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ u,UnitInput K u → ∀ (e : V → Label),Function.Injective e →
    ∀ fs,Presents K fs → CorrectRing t.toLinearKit u r (facetRing t.toLinearKit r (ringInput e fs)) :=
  ⟨(facet_ring t r hr).1.bits,(facet_ring t r hr).2⟩
end TopologicalFLM.Algorithms.TapeMachine
