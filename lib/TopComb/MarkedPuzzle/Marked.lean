module

public import TopComb.MarkedPuzzle.Flexible

/-!
# Marked placements and admissible slides

Marked labels are held in column zero and in strictly increasing
row order. Unmarked slides avoid the occupied marked sites.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable {l : Fin m ↪ Fin n} {f g : Fin n ↪ Site w h}

/-- Height counted down from the top row. -/
def row (l : Fin m ↪ Fin n) (f : Fin n ↪ Site w h) (i : Fin m) := (f (l i)).2.val

/-- Each marked tile has horizontal coordinate zero. Their order is prescribed. -/
def Ready (l : Fin m ↪ Fin n) (f : Fin n ↪ Site w h) :=
  (∀ i, (f (l i)).1.val = 0) ∧ StrictMono (row l f)

/-- Both markings have exactly the same positions. -/
def Match (l : Fin m ↪ Fin n) (f g : Fin n ↪ Site w h) := ∀ i, g (l i) = f (l i)

theorem Match.ready (hm : Match l f g) (hf : Ready l f) : Ready l g := by
  refine ⟨fun i => by rw [hm]; exact hf.1 i,?_⟩
  rw [show row l g = row l f by funext i; rw [row,row,hm]]
  exact hf.2

/-- Moves with marked endpoints. -/
inductive Route (l : Fin m ↪ Fin n) : (Fin n ↪ Site w h) → (Fin n ↪ Site w h) → Prop where
  | refl {f : Fin n ↪ Site w h} (hf : Ready l f) : Route l f f
  | step {f : Fin n ↪ Site w h} {a b} (he : Adj a b) (hv : Free f a ∨ Free f b)
      (hf : Ready l f) (hg : Ready l (flipAt a b f)) : Route l f (flipAt a b f)
  | symm {f g : Fin n ↪ Site w h} (p : Route l f g) : Route l g f
  | trans {f g k : Fin n ↪ Site w h} (p : Route l f g) (q : Route l g k) : Route l f k

variable {S : Set (Site w h)}

theorem transport_marks (r : Slide (Within Adj S) f g) (hf : Ready l f)
    (ho : ∀ i, f (l i) ∉ S) : Route l f g := by
  induction r with
  | refl => exact .refl hf
  | @step f a b he hv =>
    have h : Match l f (flipAt a b f) := fun i => fixes (.step he hv) _ (ho i)
    exact .step he.1 hv hf (h.ready hf)
  | @symm f g hr ih =>
    have h : Match l g f := fun i => fixes hr.symm _ (ho i)
    exact (ih (h.ready hf) (fun i => by rw [h]; exact ho i)).symm
  | @trans f g k hr _ ih ih' =>
    have h : Match l f g := fun i => fixes hr _ (ho i)
    exact (ih hf ho).trans (ih' (h.ready hf) (fun i => by rw [h]; exact ho i))

/-- All sites outside the marked tiles. -/
def openSites (l : Fin m ↪ Fin n) (f : Fin n ↪ Site w h) :=
  {z | ∀ i, f (l i) ≠ z}

theorem marked_core (hf : Ready l f) : Core (openSites l f) := by
  intro z hz i he
  rw [← he,hf.1] at hz
  contradiction

theorem clear (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hf : Ready l f)
    (z : Site w h) (hz : z ∈ openSites l f) :
    ∃ g, Route l f g ∧ Match l f g ∧ Free g z := by
  have hc : Covered (openSites l f) f := fun _ h i => h (l i)
  have ho (i : Fin m) : f (l i) ∉ openSites l f := fun hu => hu i rfl
  obtain ⟨g,hg,hv⟩ :=
    (marked_core hf).linked hw |>.empty (by simpa [Site] using hn) hc hz
  exact ⟨g,transport_marks hg hf ho,fun i => fixes hg _ (ho i),hv⟩

end TopComb.MarkedPuzzle
