module

public import TopComb.StripWidth.Disks
public import TopComb.Vacancy.Continuous

/-!
# Stable width for configurations of unit squares

The first equivalence of (2) in arXiv:2504.12201, including the disk
convention for the infinite strip. Width and height parameters count
intervals between translated center positions, so height two means h = 1.
All forward maps are inclusions.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Set ContinuousMap

namespace TopComb.StripWidth

variable {n w h v : ℕ}

/-- Ordered unit squares on the infinite strip of height h+1. -/
abbrev Strip (n h : ℕ) := Subtype (InStrip (n := n) univ h)

/-- Unordered unit squares on the infinite strip of height h+1. -/
abbrev UStrip (n h : ℕ) := Quotient (orbit (InStrip (n := n) univ h))

/-- Ordered unit disks on the infinite strip of height h+1. -/
abbrev DiskStrip (n h : ℕ) := Subtype (Disks (n := n) h)

/-- Unordered unit disks on the infinite strip of height h+1. -/
abbrev UDiskStrip (n h : ℕ) := Quotient (orbit (Disks (n := n) h))

/-- Ordered stabilization with a fixed finite height. -/
def orderedWide (h : ℕ) (hw : n ≤ w+1) (hv : w ≤ v) :
    Board n w h ≃ₕ Board n v h :=
  (widen h hw (convex_Icc 0 (v:ℝ)) (Icc_subset_Icc_right (by exact_mod_cast hv))).labeled

/-- Unordered stabilization with a fixed finite height. -/
def wide (h : ℕ) (hw : n ≤ w+1) (hv : w ≤ v) :
    UC n w h ≃ₕ UC n v h :=
  (widen h hw (convex_Icc 0 (v:ℝ)) (Icc_subset_Icc_right (by exact_mod_cast hv))).unlabeled

/-- Ordered stabilization to the infinite square strip. -/
def orderedStrip (h : ℕ) (hw : n ≤ w+1) : Board n w h ≃ₕ Strip n h :=
  (widen h hw convex_univ (subset_univ _)).labeled

/-- Unordered stabilization to the infinite square strip. -/
def strip (h : ℕ) (hw : n ≤ w+1) : UC n w h ≃ₕ UStrip n h :=
  (widen h hw convex_univ (subset_univ _)).unlabeled

/-- The first equivalence of (2), keeping labels. -/
def orderedDisks (h : ℕ) (hw : n ≤ w+1) : Board n w h ≃ₕ DiskStrip n h :=
  (orderedStrip h hw).trans (changeShape n h).labeled

/-- The first equivalence of (2), forgetting labels. -/
def disks (h : ℕ) (hw : n ≤ w+1) : UC n w h ≃ₕ UDiskStrip n h :=
  (strip h hw).trans (changeShape n h).unlabeled

theorem orderedDisks_val (hw : n ≤ w+1) (p : Board n w h) :
    (orderedDisks h hw p).val = p.val := rfl

theorem disks_val (hw : n ≤ w+1) (p : Board n w h) :
    disks h hw (Quotient.mk _ p) = Quotient.mk _ (orderedDisks h hw p) := rfl

/-- Unordered braid groups stabilize under every further finite enlargement. -/
def braidWide (hw : n ≤ w+1) (hv : w ≤ v) (x : UC n w h) :
    FundamentalGroup (UC n w h) x ≃* FundamentalGroup (UC n v h) (wide h hw hv x) :=
  Vacancy.induced (wide h hw hv) x

/-- Ordered braid groups stabilize under every further finite enlargement. -/
def pureWide (hw : n ≤ w+1) (hv : w ≤ v) (x : Board n w h) :
    FundamentalGroup (Board n w h) x ≃*
      FundamentalGroup (Board n v h) (orderedWide h hw hv x) :=
  Vacancy.induced (orderedWide h hw hv) x

/-- Pure braid groups on the rectangle and on the strip of unit disks. -/
def pureDisks (hw : n ≤ w+1) (x : Board n w h) :
    FundamentalGroup (Board n w h) x ≃*
      FundamentalGroup (DiskStrip n h) (orderedDisks h hw x) :=
  Vacancy.induced (orderedDisks h hw) x

/-- Braid groups on the rectangle and on the strip of unit disks. -/
def braidDisks (hw : n ≤ w+1) (x : UC n w h) :
    FundamentalGroup (UC n w h) x ≃* FundamentalGroup (UDiskStrip n h) (disks h hw x) :=
  Vacancy.induced (disks h hw) x

/-- The reduction to infinite width in the proof of Theorem 1.5. -/
def twoRows (hw : n ≤ w+1) (x : UC n w 1) :
    FundamentalGroup (UC n w 1) x ≃* FundamentalGroup (UDiskStrip n 1) (disks 1 hw x) :=
  braidDisks hw x

end TopComb.StripWidth
