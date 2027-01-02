import HananiTutteGenusThree.DeletionSchedule

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

/-- A consecutive directed segment of one permutation cycle. -/
def CycleSegment (p : Perm D) (x y : D) : List D→Prop
  | [] => p x=y
  | z::L => p x=z ∧ CycleSegment p z y L

theorem isolate_segment_away {p : Perm D} {a x y : D} {L : List D}
    (hx:x≠a) (hy:y≠a) (h:CycleSegment p x y L)
    (hL:∀ z∈L,z≠a) : CycleSegment (isolate p a) x y L := by
  induction L generalizing x with
  | nil =>
    change p x=y at h
    change isolate p a x=y
    rw [isolate_of_ne hx,h,if_neg hy]
  | cons z L ih =>
    obtain ⟨hp,hseg⟩ := h
    have hz := hL z List.mem_cons_self
    exact ⟨by rw [isolate_of_ne hx,hp,if_neg hz],ih hz hseg (fun u hu => hL u (List.mem_cons_of_mem _ hu))⟩

/-- Removing a point from a rotation preserves the directed order of all other
points: any distinct consecutive segment is shortened precisely by deleting it. -/
theorem isolate_segment {p : Perm D} {a x y : D} {L : List D}
    (hx:x≠a) (hy:y≠a) (h:CycleSegment p x y L) (hn:L.Nodup) :
    CycleSegment (isolate p a) x y (L.filter (·≠a)) := by
  induction L generalizing x with
  | nil =>
    change p x=y at h
    change isolate p a x=y
    rw [isolate_of_ne hx,h,if_neg hy]
  | cons z L ih =>
    obtain ⟨hp,hseg⟩ := h
    obtain ⟨hnot,hn'⟩ := List.nodup_cons.1 hn
    by_cases hz:z=a
    · rw [hz] at hp hseg hnot ⊢
      have hfilter : (List.filter (·≠a) (a::L))=L := by
        simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,ite_false]
        exact List.filter_eq_self.2 (fun z hz => by simp [show z≠a from fun he => hnot (he ▸ hz)])
      rw [hfilter]
      cases L with
      | nil =>
        change p a=y at hseg
        change isolate p a x=y
        rw [isolate_of_ne hx,hp,if_pos rfl,hseg]
      | cons w L =>
        obtain ⟨ha,hs⟩ := hseg
        have hw:w≠a := fun he => hnot (by simp [he])
        exact ⟨by rw [isolate_of_ne hx,hp,if_pos rfl,ha],
          isolate_segment_away hw hy hs (fun u hu he => hnot (List.mem_cons_of_mem _ (he ▸ hu)))⟩
    · have hnew := ih hz hseg hn'
      simp only [List.filter_cons,decide_eq_true hz,ite_true]
      exact ⟨by rw [isolate_of_ne hx,hp,if_neg hz],hnew⟩

theorem isolatePair_segment {p : Perm D} {e : D×D} {x y : D} {L : List D}
    (hx:Away x e) (hy:Away y e) (h:CycleSegment p x y L) (hn:L.Nodup) :
    CycleSegment (isolatePair p e.1 e.2) x y ((L.filter (·≠e.1)).filter (·≠e.2)) :=
  isolate_segment hx.2 hy.2 (isolate_segment hx.1 hy.1 h hn) (hn.filter _)

instance (d : D) (e : D×D) : Decidable (Away d e) := by unfold Away; infer_instance

/-- Retain only the darts protected from a list of deletions, in their original
cyclic order. -/
theorem deleteMany_segment (P : RotationState D) (L : List (D×D)) {x y : D}
    (hx:Protected L x) (hy:Protected L y) (S : List D)
    (h:CycleSegment P.σ x y S) (hn:S.Nodup) :
    CycleSegment (deleteMany P L).σ x y (S.filter (fun d => L.all (fun e=> decide (Away d e)))) := by
  induction L generalizing P S with
  | nil => simpa [deleteMany] using h
  | cons e L ih =>
    have hx1 := hx e List.mem_cons_self
    have hy1 := hy e List.mem_cons_self
    have hx2 : Protected L x := fun f hf => hx f (List.mem_cons_of_mem _ hf)
    have hy2 : Protected L y := fun f hf => hy f (List.mem_cons_of_mem _ hf)
    have hseg := isolatePair_segment hx1 hy1 h hn
    let S' := (S.filter (·≠e.1)).filter (·≠e.2)
    have hnew := ih (P.delete e.1 e.2) hx2 hy2 S' hseg ((hn.filter _).filter _)
    have he : S'.filter (fun d => L.all (fun e => decide (Away d e))) =
        S.filter (fun d => (e::L).all (fun e=> decide (Away d e))) := by
      unfold S'
      rw [List.filter_filter,List.filter_filter]
      congr 1
      funext d
      simp [Away,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]
    simpa only [deleteMany,he] using hnew

theorem deleted_segment_next (P : RotationState D) (L : List (D×D)) {x y : D}
    (hx:Protected L x) (hy:Protected L y) (S : List D)
    (h:CycleSegment P.σ x y S) (hn:S.Nodup) (hdel:∀ d∈S,¬Protected L d) :
    (deleteMany P L).σ x=y := by
  have hs := deleteMany_segment P L hx hy S h hn
  have he : S.filter (fun d => L.all (fun e=>decide (Away d e)))=[] := by
    apply List.filter_eq_nil_iff.2
    intro d hd
    by_contra hh
    have hq : L.all (fun e=> decide (Away d e))=true := by simpa using hh
    exact hdel d hd (fun e he => of_decide_eq_true (List.all_eq_true.mp hq e he))
  rw [he] at hs
  exact hs

#print axioms deleted_segment_next
end HananiTutteGenusThree.RotationMinor
