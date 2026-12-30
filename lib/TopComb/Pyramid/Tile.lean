module

public import TopComb.Pyramid.Pattern
public import TopComb.BandDiamonds.Interface

/-!
# Reflection for the homology of height bands

Each elementary tile uses two adjacent regular cuts. The support
formula gives bases for the union in every degree, compatible with
both inclusion maps into the union.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {f : X → ℝ} {s : ℕ → ℝ} {i j a b l r n : ℕ}

/-- The prescribed labels on one interlevel set. -/
abbrev Labels (β : I → Bar) (p i j : ℕ) := fun z => (β z).atBand p i j

/-- Simultaneous bases for all degrees of singular homology on one band. -/
abbrev Slice (k : Type u) [Field k] (β : I → Bar) (f : X → ℝ) (s : ℕ → ℝ) (i j : ℕ) :=
  ∀ p, Frame k (H k p f (s i) (s j)) (Labels β p i j)

/-- Compatibility with a band inclusion in all degrees. -/
def Fits (hs : Monotone s) (E : Slice k β f s i j) (F : Slice k β f s a b)
    (ha : a ≤ i) (hb : j ≤ b) :=
  ∀ p, Carries (E p) (F p) (inc k p f (hs ha) (hs hb))

theorem Fits.comp {hs : Monotone s} {E : Slice k β f s i j} {F : Slice k β f s a b}
    {G : Slice k β f s l r} {ha : a ≤ i} {hb : j ≤ b} {hl : l ≤ a} {hr : b ≤ r}
    (h : Fits hs E F ha hb) (g : Fits hs F G hl hr) :
    Fits hs E G (hl.trans ha) (hb.trans hr) := by
  intro p
  rw [← inc_comp k p f (hs hl) (hs hr) (hs ha) (hs hb)]
  exact (h p).comp (g p) (fun z => (β z).convex ha hb hl hr)

theorem fits_id (hs : Monotone s) (E : Slice k β f s i j) :
    Fits hs E E le_rfl le_rfl := by
  intro p z _
  rw [inc_id]
  rfl

/-- Extend the three known corners of a tile to the top corner. -/
theorem tile {hs : Monotone s} (hij : i < j)
    {E : Slice k β f s (i+1) j} {L : Slice k β f s i j}
    {R : Slice k β f s (i+1) (j+1)}
    (hl : Fits hs E L (Nat.le_succ i) le_rfl)
    (hr : Fits hs E R le_rfl (Nat.le_succ j))
    (h : Diamond k f (hs (Nat.le_succ i)) (hs (Nat.le_succ j))) :
    ∃ F : Slice k β f s i (j+1), Fits hs L F le_rfl (Nat.le_succ j) ∧
      Fits hs R F (Nat.le_succ i) le_rfl := by
  have step (p : ℕ) : ∃ F : Frame k (H k p f (s i) (s (j+1))) (Labels β p i (j+1)),
      Carries (L p) F (inc k p f (le_refl _) (hs (Nat.le_succ j))) ∧
      Carries (R p) F (inc k p f (hs (Nat.le_succ i)) (le_refl _)) := by
    cases p with
    | zero =>
      apply base (hl 0) (hr 0) (h.middle 0) (fun z => (β z).shared hij) h.last
      intro z
      simpa [Labels,Remain] using ((β z).rule (p := 0) hij)
    | succ p =>
      obtain ⟨δ,hu,hd⟩ := h.next p
      apply reflect (hl (p+1)) (hr (p+1)) (h.middle (p+1)) (fun z => (β z).shared hij)
        (hl p) (hr p) δ hu hd
      · intro z hz
        obtain ⟨hp,ha,hb⟩ := ((β z).isolated hij).mp hz
        exact (β z).fresh hp ha hb
      intro z
      simp only [Isolated,Labels,Remain,(β z).isolated hij]
      simpa only [Nat.succ.injEq] using ((β z).rule (p := p+1) hij)
  choose F hL hR using step
  exact ⟨F,hL,hR⟩

end TopComb.Pyramid
