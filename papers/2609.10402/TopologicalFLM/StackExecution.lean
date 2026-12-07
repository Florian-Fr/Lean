module

public import TopologicalFLM.StackSyntax

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.Stack

abbrev Memory := List Tape
abbrev Result := Option (Memory × ℕ)
def charge (k : ℕ) (s : Result) := s.map fun p => (p.1,k+p.2)
def chain (s : Result) (f : Memory → Result) := s.bind fun q => charge q.2 (f q.1)
/-- Interpreter with a recursion-depth limit. Counts reads, pushes,
loop tests and port operations. A failed arity or empty-stack check,
or exhaustion of the depth limit, returns none. -/
def exec {n m} : ℕ → Cmd n m → Memory → Result
  | 0,_ => fun _ => none
  | _+1,.skip => fun x => some (x,0)
  | _+1,.fresh => fun x => some ([]::x,1)
  | _+1,.free => fun
    | []::x => some (x,1)
    | _ => none
  | _+1,.swap => fun
    | u::v::x => some (v::u::x,1)
    | _ => none
  | _+1,.push b => fun
    | u::x => some ((b::u)::x,1)
    | _ => none
  | d+1,.seq p q => fun x => chain (exec d p x) (exec d q)
  | d+1,.under p => fun
    | u::x => (exec d p x).map fun z => (u::z.1,z.2)
    | _ => none
  | d+1,.framed p => fun
    | u::x => (exec d p [u]).map fun z => (z.1++x,z.2)
    | _ => none
  | d+1,.read p q r => fun
    | []::x => charge 1 (exec d p ([]::x))
    | (false::u)::x => charge 1 (exec d q (u::x))
    | (true::u)::x => charge 1 (exec d r (u::x))
    | _ => none
  | d+1,.drain p => fun
    | []::x => some ([]::x,1)
    | (b::u)::x => charge 1 (chain (exec d p ((b::u)::x)) (exec d (.drain p)))
    | _ => none
  | d+1,.ones p => fun
    | []::x => some ([]::x,1)
    | (false::u)::x => some (u::x,1)
    | (true::u)::x => charge 1 (chain (exec d p (u::x)) (exec d (.ones p)))
    | _ => none

/-- A stable execution at every sufficiently large depth, with an actual
measured count bounded by the displayed time. -/
def Measured {n m} (p : Cmd n m) (x y : Memory) (t : ℕ) :=
  ∃ a ≤ t,∃ d,∀ k ≥ d,exec k p x = some (y,a)
theorem Runs.measured {n m t} {p : Cmd n m} {x y} (h : Runs p x y t) : Measured p x y t := by
  induction h with
  | pad _ hab ih => obtain ⟨a,ha,h⟩ := ih;exact ⟨a,ha.trans hab,h⟩
  | skip | fresh | free | swap | push | stop | endEmpty | endFalse =>
    refine ⟨_,le_rfl,1,?_⟩
    rintro (_|k) hk
    · omega
    rfl
  | under _ ih | framed _ ih =>
    obtain ⟨a,ha,d,hd⟩ := ih
    refine ⟨a,ha,d+1,?_⟩
    rintro (_|k) hk
    · omega
    simp only [exec,hd k (by omega)];rfl
  | empty _ ih | no _ ih | yes _ ih =>
    obtain ⟨a,ha,d,hd⟩ := ih
    refine ⟨1+a,by omega,d+1,?_⟩
    rintro (_|k) hk
    · omega
    simp only [exec,hd k (by omega)];rfl
  | seq _ _ i j =>
    obtain ⟨a,ha,d,hd⟩ := i;obtain ⟨b,hb,e,he⟩ := j
    refine ⟨a+b,by omega,max d e+1,?_⟩
    rintro (_|k) hk
    · omega
    simp [exec,chain,charge,hd k (by omega),he k (by omega)]
  | again _ _ i j =>
    obtain ⟨a,ha,d,hd⟩ := i;obtain ⟨b,hb,e,he⟩ := j
    refine ⟨1+(a+b),by omega,max d e+1,?_⟩
    rintro (_|k) hk
    · omega
    simp [exec,chain,charge,hd k (by omega),he k (by omega)]
  | @more n p u x y z t s h _ _ i j =>
    cases u with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨a,ha,d,hd⟩ := i;obtain ⟨b,hb,e,he⟩ := j
      refine ⟨1+(a+b),by omega,max d e+1,?_⟩
      rintro (_|k) hk
      · omega
      simp [exec,chain,charge,hd k (by omega),he k (by omega)]

theorem Runs.deterministic {n m t s} {p : Cmd n m} {x y z} (h : Runs p x y t) (j : Runs p x z s) : y = z := by
  obtain ⟨a,_,d,hd⟩ := h.measured
  obtain ⟨b,_,e,he⟩ := j.measured
  have hh := (hd _ (le_max_left d e)).symm.trans (he _ (le_max_right d e))
  exact congrArg Prod.fst (Option.some.inj hh)
end TopologicalFLM.Algorithms.TapeMachine.Stack
