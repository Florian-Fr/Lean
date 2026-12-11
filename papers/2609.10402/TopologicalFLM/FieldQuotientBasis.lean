module

public import TopologicalFLM.FieldCoordinateCost
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
variable {F : Type} [Field F] [DecidableEq F]

def push (d : ℕ) (b a : Columns F) (v : List F) :=
  if member d (b++a) v then a else pad d v :: a
def select (d : ℕ) (b s : Columns F) := s.foldl (push d b) []
def qcol (d : ℕ) (b a : Columns F) (j : Fin a.length) := (space d b).mkQ (column d a j)
def qspan (d : ℕ) (b a : Columns F) := (space d a).map (space d b).mkQ

omit [DecidableEq F] in
theorem qspan_range (d : ℕ) (b a : Columns F) :
    qspan d b a = Submodule.span F (Set.range (qcol d b a)) := by
  rw [qspan,space_range d a,Submodule.map_span,← Set.range_comp]
  rfl

omit [DecidableEq F] in
theorem space_append (d : ℕ) (s t : Columns F) : space d (s++t) = space d s ⊔ space d t := by
  unfold space spanList
  rw [← Submodule.span_union]
  congr 1;ext x;simp

omit [DecidableEq F] in
theorem space_cons (d : ℕ) (v : List F) (s : Columns F) :
    space d (v::s) = Submodule.span F {read d v} ⊔ space d s := by
  unfold space spanList
  rw [← Submodule.span_union]
  congr 1;ext x;simp

omit [DecidableEq F] in
theorem space_nil (d : ℕ) : space d ([] : Columns F) = ⊥ := by simp [space,spanList]

omit [DecidableEq F] in
theorem quotient_member (d : ℕ) (b a : Columns F) (x : Vec F d) :
    (space d b).mkQ x ∈ qspan d b a ↔ x ∈ space d (b++a) := by
  change x ∈ Submodule.comap (space d b).mkQ (Submodule.map (space d b).mkQ (space d a)) ↔ _
  rw [Submodule.comap_map_mkQ,space_append]

omit [DecidableEq F] in
theorem qspan_cons (d : ℕ) (b a : Columns F) (v : List F) :
    qspan d b (v::a) = Submodule.span F {(space d b).mkQ (read d v)} ⊔ qspan d b a := by
  simp [qspan,space_cons,Submodule.map_sup,Submodule.map_span]

theorem push_span (d : ℕ) (b a : Columns F) (v : List F) : qspan d b (push d b a v) = qspan d b (v::a) := by
  unfold push
  split_ifs with h
  · have hv := (quotient_member d b a _).mpr ((member_iff ..).mp h)
    rw [qspan_cons,sup_eq_right.mpr (Submodule.span_le.mpr (by simpa using hv))]
  rw [qspan_cons,qspan_cons,read_pad]

theorem push_free (d : ℕ) (b a : Columns F) (v : List F) (h : LinearIndependent F (qcol d b a)) :
    LinearIndependent F (qcol d b (push d b a v)) := by
  by_cases hm : member d (b++a) v = true
  · rw [show push d b a v = a from ite_eq_left hm];exact h
  rw [show push d b a v = pad d v :: a from ite_eq_right hm]
  have e : qcol d b (pad d v :: a) =
      (Fin.cons ((space d b).mkQ (read d v)) (qcol d b a) : Fin (a.length+1) → _) := by
    funext j;refine Fin.cases ?_ (fun i => ?_) j
    · simp [qcol,column,read_pad]
    rfl
  rw [e,linearIndependent_finCons,← qspan_range]
  exact ⟨h,fun hx => hm ((member_iff ..).mpr ((quotient_member ..).mp hx))⟩

theorem select_spec (d : ℕ) (b s : Columns F) :
    qspan d b (select d b s) = qspan d b s ∧ LinearIndependent F (qcol d b (select d b s)) := by
  have H (l a : Columns F) (ha : LinearIndependent F (qcol d b a)) :
      qspan d b (l.foldl (push d b) a) = qspan d b l ⊔ qspan d b a ∧
      LinearIndependent F (qcol d b (l.foldl (push d b) a)) := by
    induction l generalizing a with
    | nil => simpa [qspan,space_nil] using ha
    | cons v vs ih =>
      obtain ⟨hs,hf⟩ := ih (push d b a v) (push_free d b a v ha)
      refine ⟨hs.trans ?_,hf⟩
      rw [push_span,qspan_cons,qspan_cons]
      ac_rfl
  have hi : LinearIndependent F (qcol d b ([] : Columns F))  := by
    let : IsEmpty (Fin ([] : Columns F).length) := (inferInstance : IsEmpty (Fin 0))
    exact linearIndependent_empty_type
  simpa [select,show qspan d b ([] : Columns F)=⊥ by simp [qspan,space_nil]] using H s [] hi

theorem select_shape_from (d : ℕ) (b s a : Columns F) (ha : Rect d a) :
    Rect d (s.foldl (push d b) a) ∧ (s.foldl (push d b) a).length ≤ s.length + a.length := by
  induction s generalizing a with
  | nil => exact ⟨ha,by simp⟩
  | cons v vs ih =>
    have shape : Rect d (push d b a v) := by
      unfold push;split_ifs
      · exact ha
      simpa [Rect,pad] using ha
    have len : (push d b a v).length ≤ a.length+1 := by unfold push;split_ifs <;> simp
    obtain ⟨hr,hl⟩ := ih _ shape
    exact ⟨hr,hl.trans (by simp;omega)⟩

theorem select_shape (d : ℕ) (b s : Columns F) : Rect d (select d b s) :=
  (select_shape_from d b s [] (by simp [Rect])).1

theorem select_rank (d : ℕ) (b s : Columns F) : (select d b s).length ≤ d := by
  have h := (select_spec d b s).2.fintype_card_le_finrank
  have k := Submodule.finrank_quotient_le (space d b)
  simpa using h.trans k

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
