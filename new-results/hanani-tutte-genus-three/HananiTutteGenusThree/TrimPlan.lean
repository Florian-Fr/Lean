import HananiTutteGenusThree.DeletionLeaves
import HananiTutteGenusThree.CycleSegment

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

theorem deleteMany_append (P : RotationState D) (L M : List (D×D)) :
    deleteMany P (L++M)=deleteMany (deleteMany P L) M := by
  induction L generalizing P with
  | nil => rfl
  | cons e L ih => exact ih _

/-- Certify a leaf deletion using entirely the original rotation and the list
of previously removed edges. The child dart is the sole surviving dart at
its vertex; the parent is incident to another surviving dart. -/
structure LeafStepWitness (P : RotationState D) (L : List (D×D)) (e : D×D) : Prop where
  disjoint : L.Pairwise DisjointPairs
  distinct : ∀ f∈L,f.1≠f.2
  count : 0<(deleteMany P L).e
  activeA : Protected L e.1
  activeB : Protected L e.2
  different : e.1≠e.2
  reversalA : P.α e.1=e.2
  reversalB : P.α e.2=e.1
  nonloop : ¬P.σ.SameCycle e.1 e.2
  child : ∀ x, Protected L x → P.σ.SameCycle e.1 x → x=e.1
  parent : ∃ x, Protected L x ∧ x≠e.2 ∧ P.σ.SameCycle e.2 x

theorem leaf_step_from_original (P : RotationState D) (L : List (D×D)) (e : D×D)
    (H:LeafStepWitness P L e) :
    MinorStep (deleteMany P L) ((deleteMany P L).delete e.1 e.2) := by
  let Q := deleteMany P L
  have ha : Q.α e.1=e.2 := (deleteMany_rev P L H.activeA).trans H.reversalA
  have hb : Q.α e.2=e.1 := (deleteMany_rev P L H.activeB).trans H.reversalB
  have hloop : ¬Q.σ.SameCycle e.1 e.2 :=
    fun he=>H.nonloop ((deleteMany_sameCycle P L H.activeA H.activeB).1 he)
  have hleaf : Q.σ e.1=e.1 := deleteMany_leaf_of_unique P L H.disjoint H.distinct e.1 H.activeA H.child
  obtain ⟨x,hx,hne,hcycle⟩ := H.parent
  have hnon : Q.σ e.2≠e.2 := not_fixed_of_sameCycle_ne _ _ _
    ((deleteMany_sameCycle P L H.activeB hx).2 hcycle) hne.symm
  exact .leaf Q e.1 e.2 H.count H.different hloop ha hb hleaf hnon

def TrimPlan (P : RotationState D) (L : List (D×D)) : List (D×D)→Prop
  | [] => True
  | e::M => LeafStepWitness P L e ∧ TrimPlan P (L++[e]) M

/-- Entire rooted-forest trimming is certified by its original cycle labels
and an order in which every removed child is a leaf. No graph enumeration
or recomputation of actual vertex cycles is needed. -/
theorem trim_plan_minor (P : RotationState D) (L M : List (D×D))
    (h:TrimPlan P L M) :
    Relation.ReflTransGen MinorStep (deleteMany P L) (deleteMany P (L++M)) := by
  induction M generalizing L with
  | nil => simp only [List.append_nil]; exact .refl
  | cons e M ih =>
    obtain ⟨he,hm⟩ := h
    have h1 := leaf_step_from_original P L e he
    have h2 := ih (L++[e]) hm
    rw [deleteMany_append] at h2
    change Relation.ReflTransGen MinorStep ((deleteMany P L).delete e.1 e.2)
      (deleteMany P ((L++[e])++M)) at h2
    rw [List.append_assoc] at h2
    exact (Relation.ReflTransGen.single h1).trans h2

theorem trim_plan_cost (P : RotationState D) (L M : List (D×D))
    (h:TrimPlan P L M) :
    (deleteMany P (L++M)).cost≤(deleteMany P L).cost :=
  minor_sequence_cost (trim_plan_minor P L M h)

#print axioms trim_plan_cost
end HananiTutteGenusThree.RotationMinor
