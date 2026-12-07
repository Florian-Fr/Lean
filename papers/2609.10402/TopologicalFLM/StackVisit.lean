module

public import TopologicalFLM.StackWiring

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.Stack

abbrev Block := ∀ n,Cmd (n+1) (n+1)
def fuel (r : Run) := 8*r.time-4*r.out.length
def Sim (p : Block) (f : Prog) := ∀ n z x,Runs (p n) (x::z) ((run f x).out::z) (fuel (run f x))

variable {n : ℕ} {p : Block} {f : Prog}
def counting (p : Block) : Cmd (n+2) (n+2) := .drain (pop >+> .under (p n))
theorem counting_ok (h : Sim p f) (z : List Tape) (w x : Tape) :
    let y := repeatBits (run f) w x
    Runs (counting (n := n) p) (w::x::z) ([]::y.out::z) (8*y.time) := by
  induction w generalizing x with
  | nil => exact Runs.stop.pad (by simp [repeatBits,tick];omega)
  | cons a w ih =>
    have hu := h n z x
    have hv := ih (run f x).out
    exact (Runs.more (by simp) ((pop_ok (x::z) (a::w)).seq hu.under) hv).pad (by
      simp only [fuel,repeatBits,tick];omega)

def feed (p : Block) : Cmd (n+3) (n+3) :=
  unzip >+> .under .swap >+> .swap >+> dup >+> .under .swap >+> zip >+>
  p (n+3) >+> .swap >+> .under .swap >+> .swap >+> .under (.under slide)
theorem feed_step (h : Sim p f) (z : List Tape) (s e a : Tape) :
    let v := run f (pack e (split s).1)
    Runs (feed (n := n) p) (s::e::a::z) ((split s).2::e::(v.out.reverse++a)::z)
      (32*(1+s.length+e.length)+8*v.time) := by
  have hh := h (n+3) (e::(split s).2::a::z) (pack e (split s).1)
  have hv := out_bound f (pack e (split s).1)
  exact ((unzip_ok _ s).seq ((Runs.swap.under).seq ((Runs.swap).seq ((dup_ok _ e).seq ((Runs.swap.under).seq ((zip_ok _ e _).seq ((hh).seq ((Runs.swap).seq ((Runs.swap.under).seq ((Runs.swap).seq ((slide_ok z _ a).under.under))))))))))).pad (by simp only [fuel];omega)

theorem visit_steps (h : Sim p f) (z : List Tape) (s e a : Tape) :
    let u := visit (run f) e s
    Runs (.drain (feed (n := n) p)) (s::e::a::z) ([]::e::(u.out.reverse++a)::z) (8*u.time) := by
  rw [visit];split_ifs with hs
  · subst s
    exact Runs.stop.pad (by simp [tick];omega)
  have h₁ := feed_step (n := n) h z s e a
  have h₂ := visit_steps h z (split s).2 e ((run f (pack e (split s).1)).out.reverse++a)
  simp only [tick,List.reverse_append,List.append_assoc]
  exact (Runs.more hs h₁ h₂).pad (by simp only [pack_len];omega)
termination_by s.length
decreasing_by exact suffix s hs

def walking (p : Block) : Block := fun _ =>
  unzip >+> .swap >+> .under (.under .fresh) >+> .drain (feed p) >+> .free >+> discard >+> rev
theorem walking_ok (h : Sim p f) : Sim (walking p) (.each f) := by
  intro n z x
  let u := visit (run f) (split x).1 (split x).2
  have hh := visit_steps (n := n) h z (split x).2 (split x).1 []
  dsimp only at hh
  rw [List.append_nil] at hh
  have hv := rev_ok (n := n) z u.out.reverse
  rw [List.reverse_reverse,List.length_reverse] at hv
  have he := split_sizes x
  exact ((unzip_ok z x).seq ((Runs.swap).seq ((Runs.fresh.under.under).seq ((hh).seq ((Runs.free).seq ((discard_ok _ (split x).1).seq (hv))))))).pad (by
    simp only [fuel,run,tick,u];omega)

def pick (yes no : Cmd (n+1) (n+1)) : Cmd (n+2) (n+1) :=
  .read (.free >+> no) (discard >+> yes) (discard >+> yes)
theorem pick_ok {a b : Block} {r s : Prog} (hr : Sim a r) (hs : Sim b s) (z : List Tape) (x u : Tape) :
    let v := if u.isEmpty then run s x else run r x
    Runs (pick (a n) (b n)) (u::x::z) (v.out::z) (2*u.length+3+8*v.time) := by
  match u with
  | [] => exact (Runs.empty (Runs.free.seq (hs n z x))).pad (by simp [fuel];omega)
  | false::v => exact (Runs.no ((discard_ok _ v).seq (hr n z x))).pad (by simp [fuel];omega)
  | true::v => exact (Runs.yes ((discard_ok _ v).seq (hr n z x))).pad (by simp [fuel];omega)
end TopologicalFLM.Algorithms.TapeMachine.Stack
