module

public import TopologicalFLM.TapeBounds
public import TopologicalFLM.StackCompiler

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine

variable {A B : Type} [Wire A] [Wire B]
def weight (z : List Tape) := (z.map List.length).sum
@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (x z) : weight (x::z) = x.length + weight z := rfl
theorem Stack.Runs.growth {n m t} {p : Stack.Cmd n m} {x y} (h : Stack.Runs p x y t) :
    weight y ≤ weight x + t := by
  induction h <;> (try simp only [weight_cons,weight_nil,List.length_cons,List.length_nil] at *) <;> omega

/-- Polynomial time for a total processor made up entirely of elementary
binary stack instructions. Only its running time on encoded inputs matters. -/
def BitPoly (f : A → B) := ∃ (p : Proc) (b : Bound),∀ x,
  (p.result (enc x)).out = enc (f x) ∧ (p.result (enc x)).time ≤ b (size x)
theorem poly_iff_bits (f : A → B) : Poly f ↔ BitPoly f := by
  constructor
  · rintro ⟨p,t,h,ht⟩
    let q : Proc := ⟨Stack.compile p 0,fun x => ⟨(run p x).out,8*(run p x).time⟩,Stack.compile_runs p⟩
    exact ⟨q,8*t,fun x => ⟨h x,Nat.mul_le_mul_left _ (ht x)⟩⟩
  rintro ⟨p,b,h⟩
  refine ⟨.invoke p,32*(1+Bound.var+b),fun x => (h x).1,fun x => ?_⟩
  have hh := (p.runs (enc x)).growth
  have ht := (h x).2
  simp only [size,weight_cons,weight_nil] at hh ht
  simp [cost,run,tick,size];omega
end TopologicalFLM.Algorithms.TapeMachine
