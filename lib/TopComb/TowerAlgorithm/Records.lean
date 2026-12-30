module

public import TopComb.TowerTraversal.Tower
public import TopComb.TowerScatter.Integrated

/-!
# The full stream of incoming simplices

Input records are traversed once each. Distinct records can have
identical columns. Only zero columns are removed before the scan.
Any enumeration of the incoming records is allowed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

/-- A list of all incoming records at each grade in reverse processing order. -/
structure Order (A : Presentation X) where
  /-- The indices comprise a Hasse edge and a predecessor simplex. -/
  records : ∀ s, List (Entries A s)
  once : ∀ s, (records s).Nodup
  complete : ∀ s, ∀ e, e ∈ records s

variable [Finite P] (A : Presentation X)

theorem finite_records (s : P) : Finite (Entries A s) := by
  have := indices A
  unfold Entries
  infer_instance

/-- A finite enumeration can always be used. -/
def enumerate : Order A :=
  have := finite_records A
  let _ := fun s => Fintype.ofFinite (Entries A s)
  ⟨fun _ => Finset.univ.toList,fun _ => Finset.nodup_toList _,fun _ _ => by simp⟩

namespace Order

variable {A} (O : Order A)

theorem length (s : P) : (O.records s).length = Nat.card (Entries A s) := by
  have := finite_records A s
  let _ := Fintype.ofFinite (Entries A s)
  have he : (O.records s).toFinset = Finset.univ := by
    ext e
    simp [O.complete s e]
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← he,List.toFinset_card_of_nodup (O.once s)]

omit [Finite P] in
/-- The candidate stream keeps repeated nonzero columns. -/
def columns (s : P) : List ((ker A.R.α).obj s) :=
  ((O.records s).map (fun e => A.reps.incoming e.1.property e.2)).filter (fun x => x ≠ 0)

omit [Finite P] in
theorem candidates (s : P) : {x | x ∈ O.columns s} = A.reps.candidates s := by
  ext x
  simp only [Set.mem_ofPred_eq,columns,List.mem_filter,List.mem_map,decide_eq_true_eq,
    Representative.candidates]
  constructor
  · rintro ⟨⟨⟨⟨t,h⟩,i⟩,_,rfl⟩,hx⟩
    exact ⟨hx,t,h,i,rfl⟩
  rintro ⟨hx,t,h,i,rfl⟩
  exact ⟨⟨⟨⟨t,h⟩,i⟩,O.complete _ _,rfl⟩,hx⟩

theorem count (s : P) : (O.columns s).length ≤ Nat.card (Entries A s) := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map,O.length]

end Order

end TopComb.TowerAlgorithm
