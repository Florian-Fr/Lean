module

public import TopComb.TowerBases.Active

/-!
# Representatives chosen by Collapse and Generator

The active lists can be chosen by induction on the Hasse diagram. For
an inherited simplex retain one incoming representative. For a simplex
absent from all predecessors take its unique generator at birth.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

variable {D : Coordinate X} {A : Generators X} (R : Representative D A)

namespace Representative

/-- The vector selecting the representative generator. -/
def rowAt (s : P) (j : D.index s) := A.graded.columns.basis s (R.rep s j)

theorem section_basis (s : P) (i : D.index s) :
    R.sectionMap s (D.basis s i) = R.rowAt s i := Basis.constr_basis _ k _ _

theorem fresh_birth [Finite P] (hc : Cover A.α) (s : P) (i : D.index s) :
    Fresh D s i ↔ A.graded.birth (R.rep s i).val = s := by
  rw [fresh_iff, birth_iff (i := R.rep s i) hc, R.image]

theorem rep_injective (s : P) : Function.Injective (R.rep s) := by
  intro i j h
  apply (D.basis s).injective
  rw [← R.image, ← R.image, h]

/-- The row labels born at the current grade are exactly its simplex generators. -/
def generators [Finite P] (hc : Cover A.α) (ha : Simplicial D A) (s : P) :
    {i // Fresh D s i} ≃ {j // A.graded.birth j = s} :=
  Equiv.ofBijective
    (fun i => ⟨(R.rep s i.val).val,(R.fresh_birth hc s i.val).mp i.property⟩) (by
      constructor
      · intro i j he
        have hh := congrArg Subtype.val he
        exact Subtype.ext (R.rep_injective s (Subtype.ext hh))
      · rintro ⟨i,hi⟩
        let a : Available A s := ⟨i,hi.le⟩
        rcases ha s a with h | ⟨j,h⟩
        · have hn := (birth_iff (i := a) hc).mp hi
          exact (hn (h.symm ▸ (rad X s).zero_mem)).elim
        · have he : a = R.rep s j := distinct_at_birth hc hi (h.trans (R.image s j).symm)
          refine ⟨⟨j,(R.fresh_birth hc s j).mpr (he ▸ hi)⟩,Subtype.ext ?_⟩
          have hh := congrArg Subtype.val he.symm
          exact hh)

/-- Every inherited representative is among the live rows received by Collapse. -/
def Coherent : Prop :=
  ∀ s j, Fresh D s j ∨ ∃ (t : P) (h : t ⋖ s) (i : D.index t),
    structureMap X h.le (D.basis t i) = D.basis s j ∧
      R.rowAt s j = structureMap A.G h.le (R.rowAt t i)

end Representative

/-- The output of the active-list update at one grade. -/
abbrev ListAt (D : Coordinate X) (A : Generators X) (s : P) :=
  ∀ j : D.index s, {a : Available A s //
    (A.α.app s).hom (A.graded.columns.basis s a) = D.basis s j}

/-- All copies of a simplex arriving over the edges of the Hasse diagram. -/
abbrev Copies (D : Coordinate X) (s : P) (j : D.index s) :=
  Σ t : {t // t ⋖ s}, {i : D.index t.val //
    structureMap X t.property.le (D.basis t.val i) = D.basis s j}

/-- Retain one copy of each simplex. -/
def update (s : P) (L : ∀ t, t < s → ListAt D A t) : ListAt D A s := fun j =>
  if h : Nonempty (Copies D s j) then
    let u := h.some
    let a := L u.1.val u.1.property.lt u.2.val
    ⟨⟨a.val.val,a.val.property.trans u.1.property.le⟩,by
      rw [← A.graded.columns.map_basis_of_mem u.1.property.le a.val.val a.val.property,
        app_structureMap]
      exact (congrArg (structureMap X u.1.property.le) a.property).trans u.2.property⟩
  else ⟨R.rep s j,R.image s j⟩

/-- The graded active lists selected along the strict order. -/
def lists [Finite P] : ∀ s, ListAt D A s :=
  WellFounded.fix (wellFounded_lt (α := P)) (update R)

/-- Representatives used to identify duplicates in Generator. -/
def active [Finite P] : Representative D A :=
  ⟨fun s j => (lists R s j).val,fun s j => (lists R s j).property⟩

theorem active_coherent [Finite P] : (active R).Coherent := by
  intro s j
  by_cases h : Nonempty (Copies D s j)
  · let u := h.some
    refine .inr ⟨u.1.val,u.1.property,u.2.val,u.2.property,?_⟩
    unfold Representative.rowAt active
    change A.graded.columns.basis s (lists R s j).val =
      structureMap A.G u.1.property.le (A.graded.columns.basis _ (lists R u.1.val u.2.val).val)
    rw [show lists R s = update R s (fun t _ => lists R t) from
      WellFounded.fix_eq _ _ _, update, dite_eq_left h]
    exact (A.graded.columns.map_basis_of_mem u.1.property.le _ (lists R _ u.2.val).val.property
      (le_trans (lists R _ u.2.val).val.property u.1.property.le)).symm
  · exact .inl fun t ht i hi => h ⟨⟨⟨t,ht⟩,i,hi⟩⟩

end TopComb.TowerBases
