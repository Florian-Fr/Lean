module

public import TopologicalFLM.StackExecution
public import TopologicalFLM.ProductLength

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Sheets
variable {A B : Type} [Wire A] [Wire B]
/-- The instruction count returned by the interpreter satisfies the
displayed bound and the output tape is the encoding of y. -/
def Executes (p : Stack.Cmd 1 1) (c k : ℕ) (x : A) (y : B) :=
  ∃ n : ℕ,(n:ℝ) ≤ rate c k (size x) ∧ ∃ d,∀ m ≥ d,Stack.exec m p [enc x] = some ([enc y],n)

theorem BitQuasi.executes {c : ℕ} {f : A → B} (h : BitQuasi c f) :
    ∃ p k,∀ x : A,2 ≤ size x → Executes p c k x (f x) := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨p,k,fun x hx => ?_⟩
  obtain ⟨t,ht,h⟩ := h x
  obtain ⟨a,ha,hs⟩ := ht.measured
  exact ⟨a,(show (a:ℝ) ≤ t by exact_mod_cast ha).trans (h hx),hs⟩

/-- Theorem 29(1), counting instructions on binary stacks. -/
theorem theorem29_height (h : ClassicalHeight) :
    ∃ p k,∀ {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K),
    2 ≤ Fintype.card V → ∀ (e : V → Label),Function.Injective e → ∀ a,Describes t e a →
    ∀ fs,Presents K fs → ∃ n,Executes p 8 k (a,labeled e fs) n ∧ Maximum (PowerNonzero t (h.w t)) n := by
  obtain ⟨ht,hc⟩ := height_bits h
  obtain ⟨p,k,hk⟩ := ht.executes
  refine ⟨p,k,?_⟩
  intro V _ _ K t hn e he a ha fs hp
  exact ⟨_,hk _ (hn.trans (input_bounds K e fs hp a).1),hc t hn e he a ha fs hp⟩

variable {F : Type} [Field F] [Fintype F] [Wire F]
/-- Theorem 29(2), including the last sentence and the interpretation
of the length as the maximum number of positive-degree factors. -/
theorem theorem29_algebra (t : ClassicalRing F) (r : ℕ) (hr : 1 ≤ r) :
    Faithful (Output F) ∧ ∃ p k,∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ u,UnitInput K u → ∀ (e : V → Label),Function.Injective e →
    ∀ fs,Presents K fs → ∃ z : Output F,Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing t.toLinearKit u r z ∧ Realizes (coho u) r z ∧
      Maximum (LengthAt (coho u) ((coho u).space r 1)) z.2.2 ∧
      (Full (coho u) r → Whole (coho u) z ∧ Maximum (LengthAt (coho u) (fun _ => ⊤)) z.2.2) := by
  obtain ⟨hf,ht,hc⟩ := ring_output_bits t r hr
  obtain ⟨p,k,hp⟩ := ht.executes
  refine ⟨hf,p,k,?_⟩
  intro V _ _ K hn u hu e he fs hs
  obtain ⟨h,j,l⟩ := hc hn u hu e he fs hs
  exact ⟨_,hp _ (hn.trans (input_bounds K e fs hs ([] : EmptyHeader)).1),h,j,j.cup_length,
    fun hg => ⟨l hg,j.full_length hg⟩⟩
end TopologicalFLM.Algorithms.TapeMachine
