module

public import TopologicalFLM.BitTape

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.Stack

variable {n : ℕ} (z : List Tape)
def pop : Cmd (n+1) (n+1) := .read .skip .skip .skip
theorem pop_ok (u : Tape) : Runs (pop (n := n)) (u::z) (u.tail::z) 1 := by
  match u with
  | [] => exact .empty .skip
  | false::_ => exact .no .skip
  | true::_ => exact .yes .skip
def discard : Cmd (n+1) n := .drain pop >+> .free
theorem clear_ok (u : Tape) : Runs (.drain (pop (n := n))) (u::z) ([]::z) (2*u.length+1) := by
  induction u with
  | nil => exact .stop
  | cons b u ih => exact (Runs.more (by simp) (pop_ok z (b::u)) ih).pad (by simp;omega)
theorem discard_ok (u : Tape) : Runs (discard (n := n)) (u::z) z (2*u.length+2) :=
  (clear_ok z u).seq .free

def write : Tape → Cmd (n+1) (n+1)
  | [] => .skip
  | b::v => write v >+> .push b
theorem write_ok (v u : Tape) : Runs (write (n := n) v) (u::z) ((v++u)::z) v.length := by
  induction v with
  | nil => exact .skip
  | cons b v ih => exact ih.seq .push

/-- Transfer the first stack one bit at a time to the second,
optionally replacing each bit with a fixed short string. -/
def transfer (f : Bool → Tape) : Cmd (n+2) (n+2) :=
  .read .skip (.under (write (f false))) (.under (write (f true)))
theorem transfer_ok (f : Bool → Tape) (b : Bool) (u v : Tape) :
    Runs (transfer (n := n) f) ((b::u)::v::z) (u::(f b++v)::z) (1+(f b).length) := by
  cases b
  · exact .no (write_ok z _ v).under
  exact .yes (write_ok z _ v).under
def move (f : Bool → Tape) : Cmd (n+2) (n+1) := .drain (transfer f) >+> .free
theorem feed_ok (f : Bool → Tape) (h : ∀ b,(f b).length ≤ 2) (u v : Tape) :
    Runs (.drain (transfer (n := n) f)) (u::v::z) ([]::(u.reverse.flatMap f ++ v)::z) (4*u.length+1) := by
  induction u generalizing v with
  | nil => exact .stop
  | cons b u ih =>
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
    exact (Runs.more (by simp) (transfer_ok z f b u v) (ih _)).pad (by have := h b;simp;omega)
theorem move_ok (f : Bool → Tape) (h : ∀ b,(f b).length ≤ 2) (u v : Tape) :
    Runs (move (n := n) f) (u::v::z) ((u.reverse.flatMap f ++ v)::z) (4*u.length+2) :=
  (feed_ok z f h u v).seq .free
def slide : Cmd (n+2) (n+1) := move (fun b => [b])
theorem slide_ok (u v : Tape) : Runs (slide (n := n)) (u::v::z) ((u.reverse++v)::z) (4*u.length+2) := by
  have h (s : Tape) : s.flatMap (fun b => [b]) = s := by induction s <;> simp_all
  simpa [slide,h] using move_ok (n := n) z (fun b => [b]) (by simp) u v
def rev : Cmd (n+1) (n+1) := .under .fresh >+> slide
theorem rev_ok (u : Tape) : Runs (rev (n := n)) (u::z) (u.reverse::z) (4*u.length+3) := by
  have h := slide_ok (n := n) z u []
  rw [List.append_nil] at h
  exact (Runs.fresh.under.seq h).pad (by omega)

def cat : Cmd (n+2) (n+1) := rev >+> slide
theorem cat_ok (u v : Tape) : Runs (cat (n := n)) (u::v::z) ((u++v)::z) (8*u.length+5) := by
  have h := slide_ok (n := n) z u.reverse v;rw [List.reverse_reverse,List.length_reverse] at h
  exact ((rev_ok _ u).seq h).pad (by omega)
end TopologicalFLM.Algorithms.TapeMachine.Stack
