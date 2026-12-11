module

public import TopologicalFLM.FaceWordCost

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
open Function TapeMachine.Bound
variable {A B E : Type} [Wire A] [Wire B] [Wire E]

/-- Any fixed lookup table on a faithfully encoded finite set costs polynomial time. -/
theorem finite_lookup [Finite A] (h : Faithful A) (f : A → B) (b : B) : Poly f := by
  classical
  let _ := Fintype.ofFinite A
  have t (s : Finset A) : Poly (fun a => if a ∈ s then f a else b) := by
    induction s using Finset.induction_on with
    | empty => simpa using fixed (A := A) b
    | @insert a s _ ih =>
      apply ((ident.equal (fixed a) h).cond (fixed (f a)) ih).congr
      intro x;by_cases e : x=a <;> simp [e]
  simpa using t Finset.univ

theorem size_cap [Finite A] : ∃ m, ∀ a : A, size a ≤ m := by
  classical
  let _ := Fintype.ofFinite A
  exact ⟨Finset.univ.sup size,fun a => Finset.le_sup (f := size) (Finset.mem_univ a)⟩

/-- Total list access allows an arbitrary default encoding. -/
theorem head_poly (a : A) : Poly (fun xs : List A => xs.headD a) := by
  let word : List A → Label := fun s => ⟨match s with | [] => [] | x::_ => enc x⟩
  have rd : Poly word := scan .left (by intro s;cases s <;> simp [word,run,split,enc]) var (by
    intro s;cases s with
    | nil => exact Nat.zero_le _
    | cons x xs => change size x ≤ size (x::xs);simp;omega)
  apply (ident.chooseList (fixed (Label.mk (enc a))) rd).wire
  intro s;cases s <;> rfl

def entry (a : A) (s : List A) (i : ℕ) := (s.drop i).headD a

theorem entry_poly (a : A) : Poly (fun x : List A × ℕ => entry a x.1 x.2) := by
  have h := iter (B := List A × ℕ) tails left right var (by
    rintro ⟨s,n⟩ i _;rw [tail_iter];exact (drop_size _ _).trans (by simp;omega))
  exact ((head_poly a).comp h).congr (by simp [entry,tail_iter])

omit [Wire A] in
theorem entry_ofFn (a : A) {d : ℕ} (v : Fin d → A) (i : Fin d) :
    entry a (List.ofFn v) i = v i := by
  simp [entry,List.headD_eq_head?_getD,List.head?_drop,i.isLt]

def enum (d : ℕ) (f : ℕ → A) := (List.range d).map f
omit [Wire A] in
@[simp] theorem length_enum (d) (f : ℕ → A) : (enum d f).length = d := by simp [enum]
omit [Wire A] in
theorem entry_enum (a : A) (d) (f : ℕ → A) (i : Fin d) : entry a (enum d f) i = f i := by
  unfold entry
  rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simp)]
  simp [enum]
theorem poly_enum {d : E → ℕ} {f : E → ℕ → A} (hd : Poly d) (hf : Poly (fun x : E × ℕ => f x.1 x.2)) :
    Poly (fun x => enum (d x) (f x)) := hd.ranges.map hf

/-- Run a left fold using a suffix tape and an accumulator. -/
def tickFold (a : A) (f : B → A → B) (x : List A × B) :=
  (x.1.tail,if x.1=[] then x.2 else f x.2 (x.1.headD a))

omit [Wire A] [Wire B] in
private theorem tick_fold_iter (a : A) (f : B → A → B) (s : List A) (b : B) (n : ℕ) :
    ((tickFold a f)^[n]) (s,b) = (s.drop n,(s.take n).foldl f b) := by
  induction n generalizing s b with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply];cases s <;> simp [tickFold,ih]

theorem fold_poly (a : A) {f : B → A → B} (hf : Poly (fun x : B × A => f x.1 x.2))
    {s : E → List A} {b : E → B} (hs : Poly s) (hb : Poly b) (u : Bound)
    (hu : ∀ e i, i ≤ (s e).length → size (((s e).take i).foldl f (b e)) ≤ u (size e)) :
    Poly (fun e => (s e).foldl f (b e)) := by
  have step : Poly (tickFold a f) := (tails.comp left).pair
    (left.chooseList right (hf.comp (right.pair ((head_poly a).comp left))))
  obtain ⟨p,hp⟩ := bounded hs
  have h := iter step (hs.pair hb) (BinaryMatrix.length_poly.comp hs) (2*p+1+u) (by
    intro e i hi;rw [tick_fold_iter,size_pair];have := (drop_size (s e) i).trans (hp e)
    have := hu e i hi;simp;omega)
  exact h.snd.congr (by intro e;simp [tick_fold_iter])

variable {F : Type} [Field F] [Fintype F] [Wire F]

theorem sum_poly (faith : Faithful F) : Poly (List.sum (α := F)) := by
  obtain ⟨m,hm⟩ := size_cap (A := F)
  have add := finite_lookup (faith.pair faith) (fun x : F × F => x.1+x.2) 0
  have h := fold_poly (0 : F) (f := (·+·)) add ident (fixed 0) (.const m) (fun _ _ _ => hm _)
  have e (l : List F) (x : F) : l.foldl (·+·) x = x+l.sum := by
    induction l generalizing x with
    | nil => simp
    | cons y l ih => simp [ih,add_assoc]
  exact h.congr (fun l => by simp [e])

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
