module

public import TopComb.TowerTraversal.Spanning

/-!
# Edge lists for a grade in the tower

The incoming list concatenates all the predecessor forests with
their labels intact. The same edge may arrive from several grades.
New relations have their own list. The concatenation specifies the
active graph of Dey–Russold, arXiv:2505.08755, §4.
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

/-- Enumerate the records of a finite family, keeping multiplicities. -/
def records {I E : Type u} [Finite I] (f : I → E) : List E :=
  let _ := Fintype.ofFinite I
  Finset.univ.toList.map f

theorem mem_records {I E : Type u} [Finite I] (f : I → E) (e : E) :
    e ∈ records f ↔ ∃ i, f i = e := by
  let _ := Fintype.ofFinite I
  simp [records]

theorem length_records {I E : Type u} [Finite I] (f : I → E) :
    (records f).length = Nat.card I := by
  let _ := Fintype.ofFinite I
  simp [records,Nat.card_eq_fintype_card]

/-- Edge records supplied by a recursive call. -/
abbrev Earlier (s : P) (H : ∀ t : P, t < s → Set A.R.rel.Labels) :=
  Σ t : {t // t ⋖ s}, H t.val t.property.lt

variable [Finite P] (s : P) (H : ∀ t : P, t < s → Set A.R.rel.Labels)

/-- The predecessor forests, in a fixed order including duplicates. -/
def old : List A.R.rel.Labels :=
  have := A.R.rel.finite
  records fun e : Earlier A s H => e.2.val

theorem mem_old (e : A.R.rel.Labels) :
    e ∈ old A s H ↔ ∃ t : P, ∃ h : t ⋖ s, e ∈ H t h.lt := by
  have := A.R.rel.finite
  rw [old,mem_records]
  constructor
  · rintro ⟨⟨⟨t,h⟩,⟨d,hd⟩⟩,rfl⟩
    exact ⟨t,h,hd⟩
  rintro ⟨t,h,he⟩
  exact ⟨⟨⟨t,h⟩,e,he⟩,rfl⟩

theorem length_old : (old A s H).length = Nat.card (Earlier A s H) := by
  have := A.R.rel.finite
  exact length_records _

/-- New relation labels at the current grade. -/
def fresh : List A.R.rel.Labels :=
  have := A.R.rel.finite
  records fun e : {e // A.R.rel.birth e = s} => e.val

omit [Finite P] in
theorem mem_fresh (e : A.R.rel.Labels) :
    e ∈ fresh A s ↔ A.R.rel.birth e = s := by
  have := A.R.rel.finite
  rw [fresh,mem_records]
  exact ⟨by rintro ⟨⟨e,h⟩,rfl⟩; exact h,fun h => ⟨⟨e,h⟩,rfl⟩⟩

omit [Finite P] in
theorem length_fresh : (fresh A s).length = TowerSize.born A.R.rel s := by
  have := A.R.rel.finite
  exact length_records _

/-- All active records for the second traversal. -/
def full := old A s H ++ fresh A s

theorem mem_full :
    {e | e ∈ full A s H} = active A.R.rel s H := by
  ext e
  simp only [Set.mem_ofPred_eq,full,List.mem_append,mem_old,mem_fresh,ForestResolution.active]
  exact or_comm

end TopComb.TowerTraversal
