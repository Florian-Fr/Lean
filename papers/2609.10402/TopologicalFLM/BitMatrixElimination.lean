module

public import TopologicalFLM.TapeDedup
public import TopologicalFLM.BinaryElimination

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.BinaryMatrix
open TopComb

open Function TapeMachine.Bound
abbrev Row := List Bool × Bool
abbrev Rows := List Row

/-- Count list entries on the tape by replacing each entry with an empty word. -/
theorem length_poly {A : Type} [Wire A] : Poly (List.length (α := A)) := by
  have h : Poly (fun xs : List A => xs.map (fun _ => (0 : ℕ))) := ident.map (fixed 0)
  apply (measure.comp h).congr
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change size (xs.map (fun _ => (0 : ℕ))) = xs.length at ih
    change size ((0 : ℕ)::xs.map (fun _ => (0 : ℕ))) = xs.length+1
    rw [size_cons, size_nat, ih];omega

def atBit (s : List Bool) (i : ℕ) := (s.drop i).headD false

theorem atBit_poly : Poly (fun x : List Bool × ℕ => atBit x.1 x.2) := by
  have h := iter (B := List Bool × ℕ) tails left right var (by
    rintro ⟨s,n⟩ i _; rw [tail_iter]; exact (drop_size _ _).trans (by simp;omega))
  exact ((front false rfl).comp h).congr (by simp [tail_iter,atBit])

theorem xor_poly : Poly (fun x : Bool × Bool => xor x.1 x.2) :=
  (left.cond (right.cond (fixed false) (fixed true)) right).congr
    (by rintro ⟨a,b⟩;cases a <;> cases b <;> rfl)

def addBits (s t : List Bool) :=
  (List.range s.length).map fun i => xor (atBit s i) (atBit t i)

theorem addBits_poly : Poly (fun x : List Bool × List Bool => addBits x.1 x.2) :=
  (length_poly.comp left).ranges.map
    (xor_poly.comp ((atBit_poly.comp (left.fst.pair right)).pair (atBit_poly.comp (left.snd.pair right))))

def leading (r : Row) := r.1.headD false
def pivot (rows : Rows) : Row :=
  let ps := rows.filter leading
  ((ps.map Prod.fst).headD [], (ps.map Prod.snd).headD false)

def reduce (p r : Row) : Row :=
  if leading r then (addBits r.1.tail p.1.tail, xor r.2 p.2) else (r.1.tail,r.2)

def step (rows : Rows) := rows.map (reduce (pivot rows))
def solve (d : ℕ) (rows : Rows) := (((step^[d]) rows).filter Prod.snd).isEmpty

theorem pivot_poly : Poly pivot := by
  have ps : Poly (fun rows : Rows => rows.filter leading) := ident.filter ((front false rfl).comp right.fst)
  exact (heads.comp (ps.map right.fst)).pair ((front false rfl).comp (ps.map right.snd))

theorem step_poly : Poly step := by
  have p := pivot_poly.comp (left (B := Row))
  have h : Poly (fun x : Rows × Row => x.2.1.tail) := tails.comp right.fst
  apply Poly.map (g := fun x : Rows × Row => reduce (pivot x.1) x.2) ident
  exact ((front false rfl).comp right.fst).cond
    ((addBits_poly.comp (h.pair (tails.comp p.fst))).pair (xor_poly.comp (right.snd.pair p.snd)))
    (h.pair right.snd)

/-- A length potential unaffected by the values of the coefficient bits. -/
def mass : Rows → ℕ
  | [] => 0
  | r::rs => r.1.length + 1 + mass rs

theorem mass_step (rows : Rows) : mass (step rows) ≤ mass rows := by
  unfold step
  generalize pivot rows = p
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,mass]
    have e : (reduce p r).1.length ≤ r.1.length := by
      unfold reduce;split <;> simp [addBits]
    omega

theorem mass_size (rows : Rows) : mass rows ≤ size rows ∧ size rows ≤ 12 * mass rows := by
  have bits (s : List Bool) : size s ≤ 3*s.length :=
    (list_bound s (m := 1) (fun x _ => bool_size x)).trans (by omega)
  induction rows with
  | nil => simp [mass]
  | cons r rs ih =>
    obtain ⟨s,b⟩ := r
    have := length_le s
    have := bits s
    have := bool_size b
    simp only [mass,size_cons,size_pair]
    omega

theorem solve_poly : Poly (fun x : ℕ × Rows => solve x.1 x.2) := by
  have hinv (n : ℕ) (rows : Rows) : mass ((step^[n]) rows) ≤ mass rows := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply'];exact (mass_step _).trans ih
  have h := iter (B := ℕ × Rows) step_poly right left (12*var) (by
    rintro ⟨d,rs⟩ i _
    have := (mass_size ((step^[i]) rs)).2
    have := hinv i rs
    have := (mass_size rs).1
    simp;omega)
  exact ((h.filter right.snd).chooseList (fixed true) (fixed false)).congr
    (by rintro ⟨d,rs⟩;unfold solve;generalize ((step^[d]) rs).filter Prod.snd = ls;cases ls <;> simp)

end TopologicalFLM.Algorithms.TapeMachine.BinaryMatrix
