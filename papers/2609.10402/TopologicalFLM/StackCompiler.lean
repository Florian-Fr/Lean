module

public import TopologicalFLM.StackVisit

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.Stack

/-- Lower every scan instruction to operations on individual bits.
The program has one input and one output stack. Extra live stacks
are statically determined by the program. -/
def compile : Prog → Block
  | .invoke s => fun _ => .framed s.code
  | .copy => fun _ => .skip
  | .lit v => fun _ => overwrite v
  | .left => fun _ => unzip >+> .under discard
  | .right => fun _ => unzip >+> discard
  | .cat => fun _ => unzip >+> cat
  | .zeros => fun _ => zeros
  | .minus => fun _ => unzip >+> .swap >+> .drain cancel >+> .free
  | .half => fun _ => twos
  | .tail => fun _ => pop
  | .firstBit => fun _ => first
  | .pair p q => fun n => dup >+> compile p (n+1) >+> .under (compile q n) >+> zip
  | .seq p q => fun n => compile p n >+> compile q n
  | .branch r p q => fun n => dup >+> compile r (n+1) >+> pick (compile p n) (compile q n)
  | .loop p => fun _ => unzip >+> counting (compile p) >+> .free
  | .each p => walking (compile p)

theorem simulation (p : Prog) : Sim (compile p) p := by
  induction p with
  | invoke s =>
    intro n z x
    exact (s.runs x).framed.pad (by simp only [fuel,run,tick];omega)
  | copy =>
    intro n z x
    exact (Runs.skip).pad (by simp only [fuel,run,tick];omega)
  | lit v =>
    intro n z x
    exact (overwrite_ok z x v).pad (by simp only [fuel,run,tick];omega)
  | left =>
    intro n z x
    have := split_sizes x
    exact ((unzip_ok z x).seq ((discard_ok z (split x).2).under)).pad (by simp only [fuel,run,tick];omega)
  | right =>
    intro n z x
    have := split_sizes x
    exact ((unzip_ok z x).seq (discard_ok _ (split x).1)).pad (by simp only [fuel,run,tick];omega)
  | cat =>
    intro n z x
    have := split_sizes x
    exact ((unzip_ok z x).seq (cat_ok z (split x).1 (split x).2)).pad (by simp only [fuel,run,tick];omega)
  | zeros =>
    intro n z x
    exact (zeros_ok z x).pad (by simp only [fuel,run,tick];omega)
  | minus =>
    intro n z x
    have := split_sizes x
    exact ((unzip_ok z x).seq ((Runs.swap).seq ((cancel_ok z (split x).2 (split x).1).seq (Runs.free)))).pad (by simp only [fuel,run,tick];omega)
  | half =>
    intro n z x
    exact (twos_ok z x).pad (by simp only [fuel,run,tick];omega)
  | tail =>
    intro n z x
    exact (pop_ok z x).pad (by simp only [fuel,run,tick];omega)
  | firstBit =>
    intro n z x
    exact (first_ok z x).pad (by simp only [fuel,run,tick];omega)
  | pair p q ip iq =>
    intro n z x
    exact ((dup_ok z x).seq ((ip (n+1) (x::z) x).seq (((iq n z x).under).seq (zip_ok z (run p x).out (run q x).out)))).pad (by simp only [fuel,run,tick,pack_len];omega)
  | seq p q ip iq =>
    intro n z x
    exact ((ip n z x).seq (iq n z (run p x).out)).pad (by simp only [fuel,run,tick];omega)
  | branch r p q ir ip iq =>
    intro n z x
    have := out_bound r x
    exact ((dup_ok z x).seq ((ir (n+1) (x::z) x).seq (pick_ok ip iq z x (run r x).out))).pad (by simp only [fuel,run,tick];omega)
  | loop p ip =>
    intro n z x
    have := split_sizes x
    exact ((unzip_ok z x).seq ((counting_ok ip z (split x).1 (split x).2).seq (Runs.free))).pad (by simp only [fuel,run,tick];omega)
  | each p ip => exact walking_ok ip

theorem compile_runs (p : Prog) (s : Tape) :
    Runs (compile p 0) [s] [(run p s).out] (8*(run p s).time) :=
  (simulation p 0 [] s).pad (Nat.sub_le ..)
end TopologicalFLM.Algorithms.TapeMachine.Stack
