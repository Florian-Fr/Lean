module

public import TopComb.TowerTraversal.Selection

/-!
# Inherited components from labels computed by traversal

A predecessor edge with a stored relation label denotes its transported
column at the current grade. Hence the component identifiers suffice for
the span test even when the same edge arrives via several covers.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

open TopComb.TowerWork

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
variable (A : Presentation X)

variable [Finite P] (s : P)

theorem incoming_image :
    column A.R.rel A.R.p s '' {e | e ∈ incomingList A s} =
      ((incl A.R.α).app s).hom '' inherited (treeRows A) s := by
  ext x
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨t,h,ht⟩ := (mem_old _ _ _ _).mp he
    let y : (ker A.R.α).obj t :=
      ⟨column A.R.rel A.R.p t e,A.R.first.zero t (ForestResolution.unit _ _ _)⟩
    refine ⟨_,⟨t,h,y,⟨e,ht,rfl⟩,rfl⟩,?_⟩
    exact move_column _ _ h.le (A.F.tree_present ht)
  · rintro ⟨_,⟨t,h,y,⟨e,he,hey⟩,rfl⟩,rfl⟩
    refine ⟨e,(mem_old A s (fun t _ => A.F.tree t) _).mpr ⟨t,h,he⟩,?_⟩
    change column A.R.rel A.R.p s e = structureMap A.R.G h.le y.val
    rw [← hey,move_column A.R.rel A.R.p h.le (A.F.tree_present he)]

/-- Exact connectivity test on the inherited component labels. -/
theorem same_label (i j : Node A s) :
    (inheritedSearch A s).label i = (inheritedSearch A s).label j ↔
      sameComponent A s i j := by
  have h := (traverse_spec A s (incomingList A s)).component i j
  rw [incoming_image] at h
  refine h.trans ⟨span_joined _ ?_,joined_span _⟩
  rintro _ ⟨x,hx,rfl⟩
  exact inherited_edge A s x hx

section Scan

variable {U I J : Type*}

theorem pass_congr (a b : U → I) (f g : U → J)
    (hab : ∀ x, a x = b x ↔ f x = g x) (haa : ∀ x y, a x = a y ↔ f x = f y)
    (l : List U) : (pass a b l).1 = (pass f g l).1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : a x = b x ∨ a x ∈ (pass a b l).2 ↔
        f x = g x ∨ f x ∈ (pass f g l).2 := by
      rw [marks,marks,ih,Set.mem_image,Set.mem_image]
      exact or_congr (hab _) (exists_congr fun y => and_congr_right fun _ => haa y x)
    rw [pass,pass]
    split
    · rename_i he
      rw [ite_eq_left (h.mp he),ih]
    · rename_i he
      rw [ite_eq_right (mt h.mpr he),ih]

end Scan

/-- The traversal labels replace the quotient map in the presentation scan. -/
theorem scan_with_labels :
    ∃ a b : (ker A.R.α).obj s → Node A s,
      (pass ((inheritedSearch A s).label ∘ a) ((inheritedSearch A s).label ∘ b)
        (A.order s).dedup).1 = TowerBases.born A.R s := by
  obtain ⟨a,b,h⟩ := marked_scan A s
  have heq (x y) := (same_label A s x y).trans (label_eq A s x y).symm
  exact ⟨a,b,(pass_congr _ _ (label A s ∘ a) (label A s ∘ b)
    (fun x => heq (a x) (b x)) (fun x y => heq (a x) (a y)) _).trans h⟩

end TopComb.TowerTraversal
