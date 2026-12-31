module

public import TopComb.TowerOrder.Prepare
public import TopComb.TowerAlgorithm.Algorithm

/-!
# Incoming records from the transposed adjacency lists

Visit the parents in their input order and read the stored list of
active simplex indices at each parent. Repetitions of a column from
different parents are preserved.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

variable (D : Hasse P)

/-- Incoming adjacency and counter tables built by scanning reversed arcs. -/
def incoming := build (D.arcs.map Prod.swap)

theorem adjacent (x y : P) : x ∈ (incoming D).out y ↔ x ⋖ y := by
  rw [incoming,mem_out,← D.covers]
  simp

/-- Parents in order of appearance among the arc records. -/
def parents (y : P) :=
  ((incoming D).out y).attachWith (fun x => x ⋖ y) (fun x => (adjacent D x y).mp)

theorem parents_unique (y : P) : (parents D y).Nodup :=
  List.nodup_attachWith.mpr (out_unique (D.unique.map Prod.swap_injective) y)

theorem parents_all (y : P) (x : {x // x ⋖ y}) : x ∈ parents D y := by
  rw [parents,List.mem_attachWith]
  exact (adjacent D _ _).mpr x.property

variable (A : Presentation X)

/-- Active simplex indices in storage order at a grade. -/
def active (s : P) : List (A.basis.index s) :=
  have := indices A s
  let _ := Fintype.ofFinite (A.basis.index s)
  Finset.univ.toList

theorem active_once (s : P) : (active A s).Nodup := Finset.nodup_toList _

theorem active_all (s : P) (i : A.basis.index s) : i ∈ active A s := by
  have := indices A s
  simp [active]

/-- One stream per grade. -/
def streams : Order A where
  records s := (parents D s).flatMap fun t => (active A t.val).map (Sigma.mk t)
  once s := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun t _ => (active_once A t.val).map (fun x y h => ?_),?_⟩
    · exact eq_of_heq (Sigma.mk.inj h).2
    apply (parents_unique D s).pairwise_of_forall_ne
    intro a _ b _ hn
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,he⟩ := List.mem_map.mp hy
    exact hn (Sigma.mk.inj he).1.symm
  complete s e := by
    obtain ⟨t,i⟩ := e
    exact List.mem_flatMap.mpr ⟨t,parents_all D s t,List.mem_map.mpr ⟨i,active_all A _ i,rfl⟩⟩

end TopComb.TowerRuntime
