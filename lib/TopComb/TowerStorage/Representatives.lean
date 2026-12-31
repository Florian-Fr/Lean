module

public import TopComb.TowerStorage.Cell

/-!
# The active representative table

A tagged slot contains the generator of a simplex. Reading an
incoming record therefore retrieves the generator chosen for the
same target simplex. A preexisting hint table requires no initialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerEvents
open scoped Classical

universe u v w

namespace TopComb.TowerStorage

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

namespace Cells

open TauCeti AbstractSimplicialComplex

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Finite P] (T : Tower V) (lab : ∀ x, V x ↪ α) (s : P) (d : ℕ)

theorem resident_count :
    Nat.card (RealizationCell (T.K s) d) ≤ ((encode T lab).stratum d).card := by
  let _ := Fintype.ofFinite (V s)
  let F : RealizationCell (T.K s) d → {σ : Finset (V s) //
    σ ∈ T.K s ∧ σ.card = d+1} := fun i => ⟨_,i.val.property,i.property⟩
  refine (Nat.card_le_card_of_injective F ?_).trans ?_
  · intro i j h
    have hh : (F i).val = (F j).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hh)
  exact degree_bound T lab s d

omit [Finite P] in
theorem finite_residents : Finite (RealizationCell (T.K s) d) := by
  let _ := Fintype.ofFinite (V s)
  apply Finite.of_injective (fun i : RealizationCell (T.K s) d => i.val.val)
  exact fun _ _ h => Subtype.ext (Subtype.ext h)

/-- The resident cells at one grade in any fixed order. -/
def residents : List (RealizationCell (T.K s) d) :=
  have := finite_residents T s d
  let _ := Fintype.ofFinite (RealizationCell (T.K s) d)
  Finset.univ.toList

theorem resident_size : (residents T s d).length ≤ (encode T lab).size := by
  have hh := resident_count T lab s d
  have := finite_residents T s d
  let _ := Fintype.ofFinite (RealizationCell (T.K s) d)
  rw [residents,Finset.length_toList,Finset.card_univ,← Nat.card_eq_fintype_card]
  exact hh.trans ((Finset.card_filter_le _ _).trans (Nat.le_add_right _ _))

variable {T d} [CharP k 2] {A : Generators (T.chains k d)}
    (R : Representative (simplices k T d) A)
    (h : Vector ℕ (space T lab))

/-- Materialize the selected representatives in dense slots. -/
def active : Store (space T lab) (Available A s) :=
  Store.load (addr T lab s d) h ((residents T s d).map fun i => (i,R.rep s i))

theorem active_size :
    (active lab s R h).data.size ≤ (encode T lab).size := by
  rw [active,Store.load_size,List.length_map]
  exact resident_size T lab s d

theorem active_read (i : RealizationCell (T.K s) d) :
    (active lab s R h).get (addr T lab s d i) = some (R.rep s i) := by
  apply Store.load_formula
  simp [residents]

omit [CharP k 2] in
/-- Lookups for arbitrary incoming lists, allowing repeated simplex IDs. -/
theorem first_copy (L : List (RealizationCell (T.K s) d × Available A s))
    (i : RealizationCell (T.K s) d) :
    (Store.load (addr T lab s d) h L).get (addr T lab s d i) = L.lookup i :=
  Store.load_get _ _ _ _

/-- Representative lookup exposed at the level of a sparse generator column. -/
def fetch (i : RealizationCell (T.K s) d) : Available A s :=
  ((active lab s R h).get (addr T lab s d i)).get (by rw [active_read]; rfl)

theorem fetch_eq (i : RealizationCell (T.K s) d) :
    fetch lab s R h i = R.rep s i := by
  simp [fetch,active_read]

/-- Incurring one key computation and at most five probes per cell, or
four writes at insertion. -/
def keyCost (b : ℕ) := b^2 + 4*b + 5

theorem fetch_cost (i : RealizationCell (T.K s) d)
    (L : List (Fin ((encode T lab).size + 1))) (hl : L.Nodup)
    (he : L.toFinset = digits T lab s d i) :
    (Key.encodeList L).2 + (active lab s R h).probes (addr T lab s d i) ≤
      keyCost (width (encode T lab)) :=
  Nat.add_le_add (input T lab s d i L hl he).2 (Store.probes_le _ _)

end Cells

end TopComb.TowerStorage
