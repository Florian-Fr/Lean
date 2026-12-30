module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.Order.WellFounded

/-!
# Initial scaffolds of posets

A subposet can have fewer relations than the induced order on its set of objects.
This module defines initial scaffolds and constructs one for every well-founded poset,
as in Definition 3.2 and Theorem 3.5(i) of arXiv:2601.00209.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.InitialScaffold

universe u

variable {Q : Type u} [PartialOrder Q]

/-- A subposet in the sense of Section 2.1 of arXiv:2601.00209. The relation is recorded
on the ambient poset and has both endpoints in the object set. -/
structure Subposet (Q : Type u) [PartialOrder Q] where
  /-- The elements of the subposet. -/
  obj : Set Q
  /-- The relations retained in the subposet, including identities. -/
  hom : Q → Q → Prop
  source : ∀ {p q}, hom p q → p ∈ obj
  target : ∀ {p q}, hom p q → q ∈ obj
  le : ∀ {p q}, hom p q → p ≤ q
  refl : ∀ {p}, p ∈ obj → hom p p
  trans : ∀ {p q r}, hom p q → hom q r → hom p r

namespace Subposet

variable (P : Subposet Q)

/-- The elements of a subposet with its own partial order. -/
@[ext] structure Obj where
  /-- The underlying element of the ambient poset. -/
  val : Q
  mem : val ∈ P.obj

instance : PartialOrder P.Obj where
  le p q := P.hom p.val q.val
  le_refl p := P.refl p.mem
  le_trans _ _ _ := P.trans
  le_antisymm _ _ h k := Obj.ext (le_antisymm (P.le h) (P.le k))

/-- The inclusion of a subposet as a functor. -/
def inclusion : P.Obj ⥤ Q :=
  (show Monotone (Obj.val (P := P)) from fun _ _ h => P.le h).functor

end Subposet

/-- Components of the open downset of `q`, with its induced order. -/
abbrev Components (q : Q) := ConnectedComponents (Set.Iio q)

/-- The component of a point below `q`. -/
abbrev component {q : Q} (x : Set.Iio q) : Components q := ConnectedComponents.mk x

theorem component_eq_of_le {q : Q} {x y : Set.Iio q} (h : x ≤ y) :
    component x = component y :=
  Quotient.sound' (Zigzag.of_hom (homOfLE h))

/-- Definition 3.2 of arXiv:2601.00209. The objects are the points with disconnected
open downset. Each component below such a point supplies exactly one strict relation. -/
structure IsScaffold (P : Subposet Q) : Prop where
  objects : ∀ q, q ∈ P.obj ↔ ¬ IsConnected (Set.Iio q)
  relations : ∀ q, q ∈ P.obj → ∀ A : Components q,
    ∃! x : Set.Iio q, component x = A ∧ P.hom x.val q

theorem disconnected_of_isMin {q : Q} (hq : IsMin q) : ¬ IsConnected (Set.Iio q) := by
  intro hc
  obtain ⟨x⟩ := hc.is_nonempty
  exact isMin_iff_forall_not_lt.mp hq x.val x.property

/-- A strict relation of an initial scaffold starts at a minimum of the ambient order,
as in Definition 3.2 of arXiv:2601.00209. -/
theorem IsScaffold.isMin_source {P : Subposet Q} (h : IsScaffold P)
    {p q : Q} (hpq : P.hom p q) (hlt : p < q) : IsMin p := by
  by_contra hn
  obtain ⟨b, hb⟩ := not_isMin_iff.mp hn
  obtain ⟨x, _, hx⟩ := (h.relations p (P.source hpq) (component ⟨b, hb⟩)).exists
  let y : Set.Iio q := ⟨x.val, lt_trans x.property hlt⟩
  let z : Set.Iio q := ⟨p, hlt⟩
  have hyz : y ≤ z := le_of_lt x.property
  have heq := (h.relations q (P.target hpq) (component z)).unique
    (show component y = component z ∧ P.hom y.val q from
      ⟨component_eq_of_le hyz, P.trans hx hpq⟩) ⟨rfl, hpq⟩
  exact (ne_of_lt x.property) (congrArg Subtype.val heq)

section WellFounded

variable [WellFoundedLT Q]

theorem exists_min_le (q : Q) : ∃ x : Q, IsMin x ∧ x ≤ q := by
  obtain ⟨x, hx, hm⟩ := WellFoundedLT.exists_minimal (α := Q) inferInstance (Set.Iic q)
    ⟨q, le_rfl⟩
  exact ⟨x, fun _ h => hm (le_trans h hx) h, hx⟩

theorem exists_min_in_component {q : Q} (A : Components q) :
    ∃ x : Set.Iio q, IsMin x.val ∧ component x = A := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep A
  obtain ⟨x, hx, hxa⟩ := exists_min_le a.val
  exact ⟨⟨x, lt_of_le_of_lt hxa a.property⟩, hx, component_eq_of_le (y := a) hxa⟩

/-- Theorem 3.5(i) of arXiv:2601.00209. Every well-founded poset has an initial scaffold. -/
theorem exists_scaffold (Q : Type u) [PartialOrder Q] [WellFoundedLT Q] :
    ∃ P : Subposet Q, IsScaffold P := by
  choose m hm ha using fun (q : Q) (A : Components q) => exists_min_in_component A
  let P : Subposet Q := {
    obj := {q | ¬ IsConnected (Set.Iio q)}
    hom := fun p q => ¬ IsConnected (Set.Iio q) ∧ (p = q ∨ ∃ A, (m q A).val = p)
    source := by
      rintro p q ⟨hq, rfl | ⟨A, rfl⟩⟩
      · exact hq
      · exact disconnected_of_isMin (hm q A)
    target := fun h => h.1
    le := by
      rintro p q ⟨_, rfl | ⟨A, rfl⟩⟩
      · exact le_rfl
      · exact le_of_lt (m q A).property
    refl := fun h => ⟨h, Or.inl rfl⟩
    trans := by
      rintro p q r hpq ⟨hr, rfl | ⟨A, rfl⟩⟩
      · exact hpq
      · refine ⟨hr, Or.inr ⟨A, ?_⟩⟩
        rcases hpq.2 with rfl | ⟨B, rfl⟩
        · rfl
        · exact (hm r A).eq_of_le (le_of_lt (m _ B).property) |>.symm
  }
  refine ⟨P, fun _ => Iff.rfl, ?_⟩
  intro q hq A
  refine ⟨m q A, ⟨ha q A, hq, Or.inr ⟨A, rfl⟩⟩, ?_⟩
  rintro x ⟨hx, _, heq | ⟨B, hB⟩⟩
  · exact ((ne_of_lt x.property) heq).elim
  · have e : m q B = x := Subtype.ext hB
    have hBA : B = A := (ha q B).symm.trans ((congrArg component e).trans hx)
    exact hBA ▸ e.symm

end WellFounded

end TopComb.InitialScaffold
