module

public import TopologicalFLM.FaithfulOutput

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Function TapeMachine.Bound
def head (x : Label) := decide (x.bits.head? = some true)
def rest (x : Label) := Label.mk x.bits.tail
theorem head_poly : Poly head := scan .firstBit (by
  intro x;simp only [run,head]
  change tick _ (if _ then [true] else []) = tick _ (if decide _ then [true] else [])
  simp; rfl) 1 (by intro x;change size (head x) ≤ 1;cases head x <;> decide)
theorem rest_poly : Poly rest := scan .tail (fun _ => rfl) var (by
  rintro ⟨v⟩;change v.tail.length ≤ v.length;simp)
theorem bool_size (b : Bool) : size b ≤ 1 := by cases b <;> decide
def bitStep (x : Label × Label × Bool) :=
  (rest x.1,rest x.2.1,if head x.1 = head x.2.1 then x.2.2 else false)
theorem bit_step : Poly bitStep := by
  have h : Poly (fun x : Label × Label × Bool => size (head x.1)) := measure.comp (head_poly.comp left)
  have j : Poly (fun x : Label × Label × Bool => size (head x.2.1)) := measure.comp (head_poly.comp right.fst)
  have h' : Poly (fun x : Label × Label × Bool => if head x.1 = head x.2.1 then x.2.2 else false) :=
    (h.chooseEQ j right.snd (fixed false)).congr (by
      intro x;cases head x.1 <;> cases head x.2.1 <;> rfl)
  exact (rest_poly.comp left).pair ((rest_poly.comp right.fst).pair h')
theorem bit_size (n : ℕ) (x : Label × Label × Bool) :
    size ((bitStep^[n]) x) ≤ size x := by
  have r (z : Label) : size (rest z) ≤ size z := by change z.bits.tail.length ≤ z.bits.length;simp
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    refine le_trans ?_ ih
    generalize (bitStep^[n]) x = y
    obtain ⟨v,w,b⟩ := y
    have := r v;have := r w
    simp only [bitStep,size_pair];split_ifs <;> have : size false = 0 := rfl <;> omega
theorem bit_compare (a b : Tape) (e : a.length=b.length) (t : Bool) :
    ((bitStep^[a.length]) (⟨a⟩,⟨b⟩,t)).2.2 = if a=b then t else false := by
  induction a generalizing b t with
  | nil => have : b=[] := List.length_eq_zero_iff.mp e.symm;subst b;rfl
  | cons v a ih =>
    cases b with
    | nil => simp at e
    | cons w b =>
      rw [List.length_cons,iterate_succ_apply,bitStep]
      simp only [rest,List.tail_cons,ih b (by simpa using e)]
      cases v <;> cases w <;> simp [head]
theorem equality : Poly (fun x : Label × Label => decide (x.1=x.2)) := by
  have h : Poly (fun x : Label × Label => (x.1,x.2,true)) := left.pair (right.pair (fixed true))
  obtain ⟨p,hp⟩ := bounded h
  have j := iter bit_step h (measure.comp left) p (fun x i _ => (bit_size i _).trans (hp x))
  apply ((measure.comp left).chooseEQ (measure.comp right) j.snd.snd (fixed false)).congr
  rintro ⟨⟨a⟩,⟨b⟩⟩
  change (if a.length=b.length then ((bitStep^[a.length]) _).2.2 else false) = _
  by_cases e : a.length=b.length
  · rw [ite_eq_left e,bit_compare a b e];by_cases g : a=b <;> simp [g]
  have g : a ≠ b := fun k => e (congrArg _ k)
  simp [g,e]

variable {A B E : Type} [Wire A] [Wire B] [Wire E]
theorem Poly.raw {g : A → B} (h : Poly g) : Poly (fun x => Label.mk (enc (g x))) := h.wire (fun _ => rfl)
theorem Poly.equal [DecidableEq B] {g j : A → B} (h : Poly g) (k : Poly j) (e : Faithful B) :
    Poly (fun x => decide (g x=j x)) := (equality.comp (h.raw.pair k.raw)).congr (by
      intro x;simp [show (enc (g x) = enc (j x)) ↔ g x=j x from e.eq_iff])
theorem Poly.filter {g : E → List A} {f : E × A → Bool} (h : Poly g) (k : Poly f) :
    Poly (fun x => (g x).filter fun a => f (x,a)) :=
  (h.flat (k.cond right.single (fixed []))).congr (by
    intro e;generalize g e = s;induction s with
    | nil => simp
    | cons x xs ih => cases h' : f (e,x) <;> simp [h',ih])
theorem Poly.contains [DecidableEq A] (j : Faithful A) {s : E → List A} {v : E → A} (h : Poly s) (k : Poly v) :
    Poly (fun e => decide (v e ∈ s e)) := by
  have hp := (h.filter ((k.comp left).equal right j)).nonempty
  apply hp.congr
  intro x
  have hg (t : List A) : (t.filter (fun a => decide (v x=a))) ≠ [] ↔ v x ∈ t := by
    induction t with
    | nil => simp
    | cons y s ih => by_cases e : v x=y <;> simp [e,ih]
  simp only [hg]
end TopologicalFLM.Algorithms.TapeMachine
