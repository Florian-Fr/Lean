module

public import TopologicalFLM.TapeEquality

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Function TapeMachine.Bound
variable {A : Type} [Wire A] [DecidableEq A] (e : Faithful A) (a : A) (ha : enc a = [])
omit [DecidableEq A] in
include ha in
theorem front : Poly (fun s : List A => s.headD a) := by
  apply scan .left _ var
  · intro s;cases s <;> simp [size,ha];omega
  intro s;cases s <;> simp [run,split,ha]

def sweep : List A × List A → List A × List A
  | ([],v) => ([],v)
  | (x::xs,v) => (xs,if x ∈ xs then v else v++[x])
include e ha in
theorem sweep_poly : Poly (sweep (A := A)) := by
  have h : Poly (fun s : List A × List A => s.1.headD a) := (front a ha).comp left
  have j : Poly (fun s : List A × List A => s.1.tail) := tails.comp left
  have t := (Poly.contains e j h).cond right (right.join h.single)
  exact (left.chooseList ident (j.pair t)).congr (by rintro ⟨_|⟨x,xs⟩,v⟩ <;> simp [sweep])
theorem sweep_bound (x : List A × List A) (n) : size ((sweep^[n]) x) ≤ size x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply];apply le_trans (ih _)
    obtain ⟨_|⟨x,xs⟩,ys⟩ := x
    · rfl
    simp only [sweep];split_ifs <;> simp;omega
omit [Wire A] in
theorem swept (s v : List A) (n : ℕ) (hn : s.length ≤ n) : (sweep^[n]) (s,v) = ([],v++s.dedup) := by
  induction n generalizing s v with
  | zero => simp [List.length_eq_zero_iff.mp (by omega : s.length=0)]
  | succ n ih =>
    rw [iterate_succ_apply]
    cases s with
    | nil => exact ih [] v (by simp)
    | cons x xs =>
      simp only [sweep]
      rw [ih _ _ (by simpa using hn)]
      by_cases h : x ∈ xs <;> simp [h]
include e ha in
theorem dedup_poly : Poly (List.dedup (α := A)) := by
  have h : Poly (fun x : List A => (x,([] : List A))) := ident.pair (fixed [])
  obtain ⟨p,hp⟩ := bounded h
  have j := iter (sweep_poly e a ha) h measure p (fun x i _ => (sweep_bound _ i).trans (hp x))
  exact j.snd.congr (by intro x;rw [swept x [] _ (length_le x)];rfl)

def sortedFace (vs s : List A) := vs.filter (fun x => decide (x ∈ s))
def normalize (s : Facets A) :=
  let vs := s.flatten.dedup
  ((s.map (sortedFace vs)).filter (fun x => decide (x ≠ []))).dedup
theorem normalize_poly : Poly (normalize (A := Label)) := by
  have vert : Poly (fun s : Raw => s.flatten.dedup) :=
    (dedup_poly label_faithful ⟨[]⟩ rfl).comp ((ident.flat right).congr (by simp))
  have h : Poly (fun x : Raw × List Label => sortedFace x.1.flatten.dedup x.2) :=
    (vert.comp left).filter (Poly.contains label_faithful left.snd right)
  exact (dedup_poly label_faithful.list [] rfl).comp ((ident.map h).filter right.nonempty)
end TopologicalFLM.Algorithms.TapeMachine
