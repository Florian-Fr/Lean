module

public import TopologicalFLM.BitStacks

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.Stack
variable {n : ℕ}
variable (z : List Tape)

def twopush (b : Bool) : Cmd (n+2) (n+2) := .push b >+> .under (.push b)
def twostep : Cmd (n+3) (n+3) := .read .skip (.under (twopush false)) (.under (twopush true))
theorem twostep_ok (u v w : Tape) (b : Bool) :
    Runs (twostep (n := n)) ((b::u)::v::w::z) (u::(b::v)::(b::w)::z) 3 := by
  cases b
  · exact .no (Runs.push.seq Runs.push.under).under
  exact .yes (Runs.push.seq Runs.push.under).under
theorem double_drain (u v w : Tape) :
    Runs (.drain (twostep (n := n))) (u::v::w::z) ([]::(u.reverse++v)::(u.reverse++w)::z) (4*u.length+1) := by
  induction u generalizing v w with
  | nil => exact .stop
  | cons b u ih =>
    simp only [List.reverse_cons,List.append_assoc]
    exact (Runs.more (by simp) (twostep_ok z u v w b) (ih _ _)).pad (by simp;omega)

def dup : Cmd (n+1) (n+2) := rev >+> .under .fresh >+> .under .fresh >+> .drain twostep >+> .free
theorem dup_ok (u : Tape) : Runs (dup (n := n)) (u::z) (u::u::z) (8*u.length+7) := by
  have h := double_drain (n := n) z u.reverse [] []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  exact ((rev_ok z u).seq ((Runs.fresh.under).seq ((Runs.fresh.under).seq ((h).seq (Runs.free))))).pad (by omega)

theorem packed (u v : Tape) : u.flatMap (fun b => [true,b]) ++ false::v = pack u v := by
  induction u <;> simp_all [pack]

def zip : Cmd (n+2) (n+1) := rev >+> .under (.push false) >+> move (fun b => [true,b])
theorem zip_ok (u v : Tape) : Runs (zip (n := n)) (u::v::z) (pack u v::z) (8*u.length+6) := by
  have h := move_ok (n := n) z (fun b => [true,b]) (by simp) u.reverse (false::v)
  simp only [List.reverse_reverse,List.length_reverse,packed] at h
  exact ((rev_ok _ u).seq ((Runs.push.under).seq (h))).pad (by omega)

def collect : Cmd (n+2) (n+2) := .ones (transfer (fun b => [b]))
theorem collect_ok (u v : Tape) : Runs (collect (n := n)) (u::v::z)
    ((split u).2::((split u).1.reverse++v)::z) (3*u.length+1) := by
  match u with
  | [] => exact .endEmpty
  | false::_ => exact Runs.endFalse.pad (by omega)
  | [true] => exact (Runs.again (.empty .skip) .endEmpty).pad (by simp)
  | true::b::w =>
    have h := (transfer_ok (n := n) z (fun x => [x]) b w v).again (collect_ok w (b::v))
    simp only [split,List.reverse_cons,List.append_assoc]
    exact h.pad (by simp;omega)
theorem split_sizes (u : Tape) : (split u).1.length + (split u).2.length ≤ u.length := by
  match u with
  | [] => simp [split]
  | false::_ => simp [split]
  | [true] => simp [split]
  | true::_::w => have := split_sizes w;simp only [split,List.length_cons];omega

def unzip : Cmd (n+1) (n+2) := .under .fresh >+> collect >+> .swap >+> rev
theorem unzip_ok (u : Tape) : Runs (unzip (n := n)) (u::z) ((split u).1::(split u).2::z) (7*u.length+6) := by
  have h := collect_ok (n := n) z u [];rw [List.append_nil] at h
  have j := rev_ok (n := n+1) ((split u).2::z) (split u).1.reverse
  rw [List.reverse_reverse,List.length_reverse] at j
  have := split_sizes u
  exact ((Runs.fresh.under).seq ((h).seq ((Runs.swap).seq (j)))).pad (by omega)

def cancel : Cmd (n+2) (n+2) := pop >+> .under pop
theorem cancel_ok (u v : Tape) :
    Runs (.drain (cancel (n := n))) (u::v::z) ([]::drop u v::z) (3*u.length+1) := by
  have he (w : Tape) : drop w [] = [] := by cases w <;> rfl
  induction u generalizing v with
  | nil => exact .stop
  | cons b u ih =>
    have h : drop (b::u) v = drop u v.tail := by cases v <;> simp [drop,he]
    rw [h]
    exact (Runs.more (by simp) ((pop_ok _ (b::u)).seq (pop_ok z v).under) (ih _)).pad (by simp;omega)
def halveStep : Cmd (n+2) (n+2) := pop >+> transfer (fun _ => [false])
theorem halving (u v : Tape) : Runs (.drain (halveStep (n := n))) (u::v::z)
    ([]::((half u).reverse++v)::z) (4*u.length+1) := by
  match u with
  | [] => exact .stop
  | [b] => exact (Runs.more (by simp) ((pop_ok _ _).seq (.empty .skip)) .stop).pad (by simp)
  | b::c::w =>
    have h := halving w (false::v)
    simp only [half,List.reverse_cons,List.append_assoc]
    exact (Runs.more (by simp) ((pop_ok _ _).seq (transfer_ok z (fun _ => [false]) c w v)) h).pad (by simp;omega)

def twos : Cmd (n+1) (n+1) := .under .fresh >+> .drain halveStep >+> .free >+> rev
theorem twos_ok (u : Tape) : Runs (twos (n := n)) (u::z) (half u::z) (4*u.length+4*(half u).length+6) := by
  have h := halving (n := n) z u [];rw [List.append_nil] at h
  have j := rev_ok (n := n) z (half u).reverse;rw [List.reverse_reverse,List.length_reverse] at j
  exact ((Runs.fresh.under).seq ((h).seq ((Runs.free).seq (j)))).pad (by omega)

def zeros : Cmd (n+1) (n+1) := rev >+> .under .fresh >+> move (fun _ => [false])
theorem zeros_ok (u : Tape) : Runs (zeros (n := n)) (u::z) ((u.map fun _ => false)::z) (8*u.length+6) := by
  have he (s : Tape) : s.flatMap (fun _ => [false]) = s.map (fun _ => false) := by induction s <;> simp_all
  have h := move_ok (n := n) z (fun _ => [false]) (by simp) u.reverse []
  rw [List.reverse_reverse,List.length_reverse,List.append_nil,he] at h
  exact ((rev_ok z u).seq ((Runs.fresh.under).seq (h))).pad (by omega)

def overwrite (v : Tape) : Cmd (n+1) (n+1) := .drain pop >+> write v
theorem overwrite_ok (u v : Tape) : Runs (overwrite (n := n) v) (u::z) (v::z) (2*u.length+1+v.length) := by
  have h := write_ok (n := n) z v [];rw [List.append_nil] at h
  exact (clear_ok z u).seq h
def first : Cmd (n+1) (n+1) := .read .skip (overwrite []) (overwrite [true])
theorem first_ok (u : Tape) : Runs (first (n := n)) (u::z) ((if u.head? = some true then [true] else [])::z)
    (2*u.length+4) := by
  match u with
  | [] => exact (Runs.empty .skip).pad (by simp)
  | false::v => exact (Runs.no (overwrite_ok z v [])).pad (by simp;omega)
  | true::v => exact (Runs.yes (overwrite_ok z v [true])).pad (by simp;omega)
end TopologicalFLM.Algorithms.TapeMachine.Stack
