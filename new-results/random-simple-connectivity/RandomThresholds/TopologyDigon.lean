import RandomThresholds.Topology
import Mathlib.Data.Finset.Insert
/-!
# Faithful digon-folded triangular quotients

A class map contracts internal edges. Crossing edge identities are identified
only by a finite equivalence chain of actual two-class triangle digons.
Distinct three-class triangular cells are retained. The construction below
does not identify arbitrary parallel crossing edges.
-/
set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

universe u v w x

variable {V : Type u} {E : Type v} {F : Type w} {C : Type x}
variable (X : TriComplex V E F) (cls : V → C) [LinearOrder C]

abbrev CrossEdge := {e : E // cls (X.endpoint e false) ≠ cls (X.endpoint e true)}

def crossLow (e : X.CrossEdge cls) : C :=
  min (cls (X.endpoint e.1 false)) (cls (X.endpoint e.1 true))

def crossHigh (e : X.CrossEdge cls) : C :=
  max (cls (X.endpoint e.1 false)) (cls (X.endpoint e.1 true))

theorem cross_low_lt_high (e : X.CrossEdge cls) :
    X.crossLow cls e < X.crossHigh cls e := by
  rcases lt_or_gt_of_ne e.2 with h | h
  · simpa [crossLow, crossHigh, min_eq_left h.le, max_eq_right h.le] using h
  · simpa [crossLow, crossHigh, min_eq_right h.le, max_eq_left h.le] using h

/-- Genuine digon adjacency: two different crossing sides of an actual
triangular face with an internal third side. Their endpoint class pair must
agree. -/
def digonAdj (e e' : X.CrossEdge cls) : Prop :=
  X.crossLow cls e = X.crossLow cls e' ∧
  X.crossHigh cls e = X.crossHigh cls e' ∧
  ∃ (f : F) (i j k : Fin 3), i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    (X.boundary f i).1 = e.1 ∧ (X.boundary f j).1 = e'.1 ∧
    cls (X.start (X.boundary f k)) = cls (X.finish (X.boundary f k))

def digonSetoid : Setoid (X.CrossEdge cls) where
  r := Relation.EqvGen (X.digonAdj cls)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

theorem digonEquiv_low {a b : X.CrossEdge cls} (h : (X.digonSetoid cls).r a b) :
    X.crossLow cls a = X.crossLow cls b := by
  induction h with
  | rel _ _ h => exact h.1
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem digonEquiv_high {a b : X.CrossEdge cls} (h : (X.digonSetoid cls).r a b) :
    X.crossHigh cls a = X.crossHigh cls b := by
  induction h with
  | rel _ _ h => exact h.2.1
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Quotient by the genuine digon equivalence, not by parallelism. -/
def FoldedEdge := Quotient (X.digonSetoid cls)

def foldEdge (e : X.CrossEdge cls) : X.FoldedEdge cls := Quotient.mk _ e

def foldedLow : X.FoldedEdge cls → C :=
  Quotient.lift (X.crossLow cls) (fun _ _ h => X.digonEquiv_low cls h)

def foldedHigh : X.FoldedEdge cls → C :=
  Quotient.lift (X.crossHigh cls) (fun _ _ h => X.digonEquiv_high cls h)

theorem folded_low_lt_high (e : X.FoldedEdge cls) :
    X.foldedLow cls e < X.foldedHigh cls e := by
  induction e using Quotient.inductionOn with
  | _ e => exact X.cross_low_lt_high cls e

def foldedEndpoint (e : X.FoldedEdge cls) (b : Bool) : C :=
  if b then X.foldedHigh cls e else X.foldedLow cls e

theorem foldedEndpoint_ne (e : X.FoldedEdge cls) :
    X.foldedEndpoint cls e false ≠ X.foldedEndpoint cls e true := by
  exact ne_of_lt (X.folded_low_lt_high cls e)

/-- A crossing dart supplies a crossing edge, irrespective of direction. -/
def crossOfDart (d : Dart E)
    (hd : cls (X.start d) ≠ cls (X.finish d)) : X.CrossEdge cls := by
  refine ⟨d.1, ?_⟩
  rcases d with ⟨e, b⟩
  cases b
  · exact hd
  · exact hd.symm

def foldDart (d : Dart E) (hd : cls (X.start d) ≠ cls (X.finish d)) :
    Dart (X.FoldedEdge cls) :=
  (X.foldEdge cls (X.crossOfDart cls d hd),
   if cls (X.start d) < cls (X.finish d) then false else true)

theorem foldDart_start (d : Dart E) (hd : cls (X.start d) ≠ cls (X.finish d)) :
    X.foldedEndpoint cls (X.foldDart cls d hd).1 (X.foldDart cls d hd).2 =
      cls (X.start d) := by
  rcases d with ⟨e, b⟩
  cases b <;>
    simp only [foldDart, start, finish, Dart.rev, Bool.not_false, Bool.not_true] at hd ⊢
  · rcases lt_or_gt_of_ne hd with h | h
    · simp [foldedEndpoint, h, foldedLow, foldEdge, crossOfDart, crossLow, min_eq_left h.le]
    · have hn : ¬ cls (X.endpoint e false) < cls (X.endpoint e true) := not_lt_of_ge h.le
      simp [foldedEndpoint, hn, foldedHigh, foldEdge, crossOfDart, crossHigh, max_eq_left h.le]
  · rcases lt_or_gt_of_ne hd with h | h
    · simp [foldedEndpoint, h, foldedLow, foldEdge, crossOfDart, crossLow, min_eq_right h.le]
    · have hn : ¬ cls (X.endpoint e true) < cls (X.endpoint e false) := not_lt_of_ge h.le
      simp [foldedEndpoint, hn, foldedHigh, foldEdge, crossOfDart, crossHigh, max_eq_right h.le]

theorem foldDart_rev (d : Dart E) (hd : cls (X.start d) ≠ cls (X.finish d))
    (hr : cls (X.start d.rev) ≠ cls (X.finish d.rev)) :
    X.foldDart cls d.rev hr = (X.foldDart cls d hd).rev := by
  apply Prod.ext
  · change X.foldEdge cls (X.crossOfDart cls d.rev hr) =
      X.foldEdge cls (X.crossOfDart cls d hd)
    congr 1
  · change (if cls (X.start d.rev) < cls (X.finish d.rev) then false else true) =
      !(if cls (X.start d) < cls (X.finish d) then false else true)
    rw [X.start_rev, X.finish_rev]
    rcases lt_or_gt_of_ne hd with h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h, not_lt_of_ge h.le]

theorem foldDart_finish (d : Dart E) (hd : cls (X.start d) ≠ cls (X.finish d)) :
    X.foldedEndpoint cls (X.foldDart cls d hd).1 (!(X.foldDart cls d hd).2) =
      cls (X.finish d) := by
  have hr : cls (X.start d.rev) ≠ cls (X.finish d.rev) := by
    rw [X.start_rev, X.finish_rev]
    exact hd.symm
  have hs := X.foldDart_start cls d.rev hr
  rw [X.foldDart_rev cls d hd hr, X.start_rev] at hs
  exact hs

theorem finish_boundary_cycle (f : F) (i : Fin 3) :
    X.finish (X.boundary f i) = X.start (X.boundary f (i + 1)) := X.cyclic f i

/-- The faces of the quotient are exactly the original three-class faces.
Two different such triangular cells remain separate. -/
abbrev Trigon :=
  {f : F // Function.Injective (fun i => cls (X.start (X.boundary f i)))}

theorem trigon_cross (f : X.Trigon cls) (i : Fin 3) :
    cls (X.start (X.boundary f.1 i)) ≠ cls (X.finish (X.boundary f.1 i)) := by
  rw [X.finish_boundary_cycle]
  intro h
  have hi := f.2 h
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  exact hne hi

def trigonBoundary (f : X.Trigon cls) (i : Fin 3) :
    Dart (X.FoldedEdge cls) :=
  X.foldDart cls (X.boundary f.1 i) (X.trigon_cross cls f i)

theorem trigon_start (f : X.Trigon cls) (i : Fin 3) :
    X.foldedEndpoint cls (X.trigonBoundary cls f i).1
      (X.trigonBoundary cls f i).2 = cls (X.start (X.boundary f.1 i)) :=
  X.foldDart_start cls _ _

theorem trigon_finish (f : X.Trigon cls) (i : Fin 3) :
    X.foldedEndpoint cls (X.trigonBoundary cls f i).1
      (!(X.trigonBoundary cls f i).2) = cls (X.finish (X.boundary f.1 i)) :=
  X.foldDart_finish cls _ _

open Classical in
def foldedPair (e : X.FoldedEdge cls) : Finset C :=
  {X.foldedEndpoint cls e false, X.foldedEndpoint cls e true}

open Classical in
theorem foldedPair_dart (d : Dart (X.FoldedEdge cls)) :
    X.foldedPair cls d.1 =
      {X.foldedEndpoint cls d.1 d.2, X.foldedEndpoint cls d.1 (!d.2)} := by
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · exact Finset.pair_comm _ _

open Classical in
theorem trigon_pair (f : X.Trigon cls) (i : Fin 3) :
    X.foldedPair cls (X.trigonBoundary cls f i).1 =
      {cls (X.start (X.boundary f.1 i)), cls (X.start (X.boundary f.1 (i+1)))} := by
  rw [X.foldedPair_dart cls (X.trigonBoundary cls f i), X.trigon_start, X.trigon_finish,
    X.finish_boundary_cycle]

theorem trigon_edge_inj (f : X.Trigon cls) :
    Function.Injective (fun i => (X.trigonBoundary cls f i).1) := by
  classical
  intro i j h
  have hp := congrArg (X.foldedPair cls) h
  rw [X.trigon_pair, X.trigon_pair] at hp
  have h1 : cls (X.start (X.boundary f.1 i)) ∈
      ({cls (X.start (X.boundary f.1 j)), cls (X.start (X.boundary f.1 (j+1)))} : Finset C) := by
    rw [← hp]
    simp
  have h2 : cls (X.start (X.boundary f.1 (i+1))) ∈
      ({cls (X.start (X.boundary f.1 j)), cls (X.start (X.boundary f.1 (j+1)))} : Finset C) := by
    rw [← hp]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hi : i = j ∨ i = j+1 := h1.imp (fun h => f.2 h) (fun h => f.2 h)
  have hi' : i+1 = j ∨ i+1 = j+1 := h2.imp (fun h => f.2 h) (fun h => f.2 h)
  fin_cases i <;> fin_cases j <;> simp_all

/-- The actual regular multigraph quotient induced by the class partition. -/
def digonQuotient : TriComplex C (X.FoldedEdge cls) (X.Trigon cls) where
  endpoint := X.foldedEndpoint cls
  endpoint_ne := X.foldedEndpoint_ne cls
  boundary := X.trigonBoundary cls
  cyclic f i := by rw [X.trigon_finish, X.trigon_start, X.finish_boundary_cycle]
  edge_inj := X.trigon_edge_inj cls
  corner_inj f i j h := f.2 (by simpa only [X.trigon_start] using h)

end TriComplex
end RandomThresholds
