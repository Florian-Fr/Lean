import HananiTutteGenusThree.RotationRestrict
import HananiTutteGenusThree.RotationSequence

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

def Away (x : D) (e : D×D) : Prop := x≠e.1 ∧ x≠e.2
def DisjointPairs (e f : D×D) : Prop := Away f.1 e ∧ Away f.2 e

def Protected (L : List (D×D)) (x : D) : Prop := ∀ e∈L, Away x e

structure DeletionSchedule (P : RotationState D) (L : List (D×D)) : Prop where
  disjoint : L.Pairwise DisjointPairs
  enough : L.length≤P.e
  reversals : ∀ e∈L, e.1≠e.2 ∧ P.α e.1=e.2 ∧ P.α e.2=e.1
  nonloops : ∀ e∈L, ¬P.σ.SameCycle e.1 e.2
  retained : ∀ e∈L, ∃ x y, Protected L x ∧ Protected L y ∧
       P.σ.SameCycle e.1 x ∧ P.σ.SameCycle e.2 y

def deleteMany : RotationState D → List (D×D) → RotationState D
  | P,[] => P
  | P,e::L => deleteMany (P.delete e.1 e.2) L

theorem delete_rev_away (P : RotationState D) (e : D×D) {x : D} (h:Away x e) :
    (P.delete e.1 e.2).α x=P.α x := by
  change P.α (swap e.1 e.2 x)=P.α x
  rw [swap_apply_of_ne_of_ne h.1 h.2]

theorem delete_sameCycle_away (P : RotationState D) (e : D×D) {x y : D}
    (hx:Away x e) (hy:Away y e) :
    (P.delete e.1 e.2).σ.SameCycle x y ↔ P.σ.SameCycle x y :=
  isolatePair_sameCycle_iff _ _ _ _ _ hx.1 hx.2 hy.1 hy.2

theorem DeletionSchedule.first_step {P : RotationState D} {e : D×D} {L : List (D×D)}
    (H:DeletionSchedule P (e::L)) : MinorStep P (P.delete e.1 e.2) := by
  obtain ⟨hne,ha,hb⟩ := H.reversals e List.mem_cons_self
  have hn := H.nonloops e List.mem_cons_self
  obtain ⟨x,y,hx,hy,hcx,hcy⟩ := H.retained e List.mem_cons_self
  exact .delete P e.1 e.2 (by have h:=H.enough; simp only [List.length_cons] at h; omega)
    hne hn ha hb (not_fixed_of_sameCycle_ne _ _ _ hcx (hx e List.mem_cons_self).1.symm)
    (not_fixed_of_sameCycle_ne _ _ _ hcy (hy e List.mem_cons_self).2.symm)

theorem DeletionSchedule.tail {P : RotationState D} {e : D×D} {L : List (D×D)}
    (H:DeletionSchedule P (e::L)) : DeletionSchedule (P.delete e.1 e.2) L := by
  obtain ⟨haway,hdisj⟩ := List.pairwise_cons.1 H.disjoint
  refine ⟨hdisj,?_,?_,?_,?_⟩
  · have he := H.enough
    simp only [List.length_cons] at he
    change L.length≤P.e-1
    omega
  · intro f hf
    obtain ⟨hne,ha,hb⟩ := H.reversals f (List.mem_cons_of_mem _ hf)
    obtain ⟨h1,h2⟩ := haway f hf
    exact ⟨hne,(delete_rev_away P e h1).trans ha,(delete_rev_away P e h2).trans hb⟩
  · intro f hf
    obtain ⟨h1,h2⟩ := haway f hf
    exact fun hh => H.nonloops f (List.mem_cons_of_mem _ hf) ((delete_sameCycle_away P e h1 h2).1 hh)
  · intro f hf
    obtain ⟨h1,h2⟩ := haway f hf
    obtain ⟨x,y,hx,hy,hcx,hcy⟩ := H.retained f (List.mem_cons_of_mem _ hf)
    exact ⟨x,y,fun g hg => hx g (List.mem_cons_of_mem _ hg),fun g hg => hy g (List.mem_cons_of_mem _ hg),
      (delete_sameCycle_away P e h1 (hx e List.mem_cons_self)).2 hcx,
      (delete_sameCycle_away P e h2 (hy e List.mem_cons_self)).2 hcy⟩

/-- Deleting an arbitrary list of nonloop edges while a protected dart remains
at every incident vertex is a rigorously certified rotation-minor sequence. -/
theorem deletion_schedule_minor (P : RotationState D) (L : List (D×D))
    (H:DeletionSchedule P L) : Relation.ReflTransGen MinorStep P (deleteMany P L) := by
  induction L generalizing P with
  | nil => exact .refl
  | cons e L ih =>
    exact (Relation.ReflTransGen.single H.first_step).trans (ih _ H.tail)

theorem deletion_schedule_cost (P : RotationState D) (L : List (D×D))
    (H:DeletionSchedule P L) : (deleteMany P L).cost≤P.cost :=
  minor_sequence_cost (deletion_schedule_minor P L H)

theorem deleteMany_sameCycle (P : RotationState D) (L : List (D×D))
    {x y : D} (hx:Protected L x) (hy:Protected L y) :
    (deleteMany P L).σ.SameCycle x y ↔ P.σ.SameCycle x y := by
  induction L generalizing P with
  | nil => rfl
  | cons e L ih =>
    change (deleteMany (P.delete e.1 e.2) L).σ.SameCycle x y ↔ _
    rw [ih _ (fun g hg => hx g (List.mem_cons_of_mem _ hg)) (fun g hg => hy g (List.mem_cons_of_mem _ hg))]
    exact delete_sameCycle_away P e (hx e List.mem_cons_self) (hy e List.mem_cons_self)

theorem deleteMany_rev (P : RotationState D) (L : List (D×D)) {x : D}
    (hx:Protected L x) : (deleteMany P L).α x=P.α x := by
  induction L generalizing P with
  | nil => rfl
  | cons e L ih =>
    change (deleteMany (P.delete e.1 e.2) L).α x=P.α x
    rw [ih _ (fun f hf => hx f (List.mem_cons_of_mem _ hf))]
    exact delete_rev_away P e (hx e List.mem_cons_self)

#print axioms deletion_schedule_cost
#print axioms deleteMany_sameCycle
end HananiTutteGenusThree.RotationMinor
