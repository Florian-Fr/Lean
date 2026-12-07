module

public import TopologicalFLM.StackSyntax

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine

/-- Finite binary tapes. Inside a pair each bit of the first tape is
preceded by 1. A single 0 ends that tape. The rest is the second tape. -/
def pack : Tape → Tape → Tape
  | [],b => false :: b
  | x::a,b => true :: x :: pack a b

def split : Tape → Tape × Tape
  | false::b => ([],b)
  | true::x::w => let p := split w; (x::p.1,p.2)
  | _ => ([],[])
@[simp] theorem split_pack (a b) : split (pack a b) = (a,b) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [pack,split,ih]
@[simp] theorem pack_len (a b) : (pack a b).length = 2*a.length+1+b.length := by
  induction a with
  | nil => simp [pack];omega
  | cons x a ih => simp [pack,ih];omega

theorem suffix (w : Tape) (h : w ≠ []) : (split w).2.length < w.length := by
  match w with
  | [] => contradiction
  | false::_ => simp [split]
  | [true] => simp [split]
  | true::_::w =>
    by_cases he : w=[]
    · simp [split,he]
    have := suffix w he
    simp only [split,List.length_cons];omega

class Wire (A : Type) where
  enc : A → Tape
export Wire (enc)
def size {A} [Wire A] (x : A) := (enc x).length

/-- A label is a binary word, left unchanged by the label encoder. -/
structure Label where
  bits : Tape
  deriving DecidableEq, Repr
instance : Wire Label := ⟨Label.bits⟩
instance : Wire ℕ := ⟨fun n => List.replicate n false⟩
instance : Wire Bool := ⟨fun x => if x then [true] else []⟩
variable {A B C : Type} [Wire A] [Wire B] [Wire C]
instance : Wire (A × B) := ⟨fun p => pack (enc p.1) (enc p.2)⟩
instance : Wire (List A) := ⟨List.foldr (fun x => pack (enc x)) []⟩
@[simp] theorem enc_pair (x : A) (y : B) : enc (x,y) = pack (enc x) (enc y) := rfl
@[simp] theorem enc_nil : enc ([] : List A) = [] := rfl
@[simp] theorem enc_cons (x : A) (xs : List A) : enc (x::xs) = pack (enc x) (enc xs) := rfl
@[simp] theorem size_nat (n : ℕ) : size n = n := List.length_replicate
@[simp] theorem size_pair (x : A) (y : B) : size (x,y) = 2*size x+1+size y := pack_len _ _
@[simp] theorem size_nil : size ([] : List A) = 0 := rfl
@[simp] theorem size_cons (x : A) (xs : List A) : size (x::xs) = 2*size x+1+size xs := pack_len _ _
@[simp] theorem pack_append (u v w) : pack u (v++w) = pack u v ++ w := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [pack,ih]
@[simp] theorem enc_append (u v : List A) : enc (u++v) = enc u ++ enc v := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih]
@[simp] theorem size_append (u v : List A) : size (u++v) = size u + size v := by simp [size]
theorem length_le (xs : List A) : xs.length ≤ size xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp;omega
theorem mem_le {x : A} {xs : List A} (h : x ∈ xs) : size x ≤ size xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp;omega
    have := ih h;simp;omega
theorem list_bound (s : List A) {m} (h : ∀ x ∈ s,size x ≤ m) : size s ≤ s.length*(2*m+1) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp);have := ih (fun y hy => h y (by simp [hy]))
    rw [size_cons,List.length_cons,Nat.succ_mul xs.length];omega

/-- The only tests on tape data are emptiness and the leading bit.
Loop counts are supplied on a tape (one pass per bit). A procedure
call includes code and a proof of its execution in the bit model. -/
inductive Prog
  | copy | lit (data : Tape) | left | right | cat | zeros | minus | half | tail | firstBit
  | pair (p q : Prog) | seq (p q : Prog) | branch (test yes no : Prog)
  | loop (body : Prog) | each (body : Prog) | invoke (s : Proc)

/-- Drop one bit from the second tape for every bit of the first. -/
def drop : Tape → Tape → Tape
  | _::u,_::v => drop u v
  | [],v => v
  | _,[] => []
def half : Tape → Tape
  | _::_::v => false::half v
  | _ => []

/-- Bit-scan model with full copies. A fixed scan allowance per
instruction pays for parsing, moving tape heads, copying and clearing
scratch tapes. Both input and output bits are charged. -/
def tick (x y : Tape) (prior : ℕ := 0) : Run := ⟨y,16*(1+x.length+y.length)+prior⟩

def repeatBits (f : Tape → Run) : Tape → Tape → Run
  | [],z => tick z z
  | _::n,z =>
    let a := f z
    let b := repeatBits f n a.out
    tick z b.out (a.time+b.time)

def visit (f : Tape → Run) (e s : Tape) : Run :=
  if _h : s = [] then tick e [] else
    let a := (split s).1
    let b := (split s).2
    let u := f (pack e a)
    let v := visit f e b
    tick (pack e s) (u.out ++ v.out) (u.time+v.time)
termination_by s.length
decreasing_by exact suffix s _h

def run : Prog → Tape → Run
  | .invoke p,x => tick x (p.result x).out (p.result x).time
  | .copy,x => tick x x
  | .lit t,x => tick x t
  | .left,x => tick x (split x).1
  | .right,x => tick x (split x).2
  | .cat,x => tick x ((split x).1 ++ (split x).2)
  | .zeros,x => tick x (x.map fun _ => false)
  | .minus,x => tick x (drop (split x).2 (split x).1)
  | .half,x => tick x (half x)
  | .tail,x => tick x x.tail
  | .firstBit,x => tick x (if x.head? = some true then [true] else [])
  | .pair p q,x =>
    let u := run p x; let v := run q x
    tick x (pack u.out v.out) (u.time+v.time)
  | .seq p q,x =>
    let u := run p x; let v := run q u.out
    tick x v.out (u.time+v.time)
  | .branch test yes no,x =>
    let a := run test x
    let b := if a.out.isEmpty then run no x else run yes x
    tick x b.out (a.time+b.time)
  | .loop p,x =>
    let u := repeatBits (run p) (split x).1 (split x).2
    tick x u.out u.time
  | .each p,x =>
    let u := visit (run p) (split x).1 (split x).2
    tick x u.out u.time

theorem out_bound (p : Prog) (x) : (run p x).out.length ≤ (run p x).time := by
  cases p <;> simp only [run,tick] <;> omega
end TopologicalFLM.Algorithms.TapeMachine
