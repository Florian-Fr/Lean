module

public import TopComb.Pyramid.Extension

/-!
# The relative chain and the mixed arrows

Starting at the last relative stage determines compatible choices
back to the full space. An ordinary-to-relative arrow factors through
the full space, including for endpoint cuts.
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
open TopComb.BandPairs

variable {hs : Monotone s} (G : Grid k β f hs n) {p : ℕ}

theorem Bar.cross (x : Bar) (hj : j ≤ n) (hu : x.atBand p 0 j)
    (hv : x.relative n i p) : x.atBand p 0 n := by
  cases p with
  | zero => exact hv.1
  | succ p =>
    rcases hv with h|h
    · exact h.1
    have := h.1
    unfold atBand at hu this
    grind

namespace Grid

/-- Starting point and successive stages in the lift construction. -/
def stageAt : ∀ i, (h : i ≤ n) → {F : Relative k β f hs n i // G.Adapted h F}
  | 0,hn =>
    let H := G.build hn (fun _ _ _ => True) (fun _ _ h => (h.2 h.1).elim)
    ⟨H.choose,H.choose_spec.1⟩
  | i+1,hn =>
    let H := G.extend (stageAt i (by omega)).property (Nat.le_succ i) hn
    ⟨H.choose,H.choose_spec.1⟩

/-- Relative bases in every degree. -/
def chain : G.Chain where
  stage i hi := (G.stageAt i hi).val
  adapted i hi := (G.stageAt i hi).property
  step i hi := by
    rw [stageAt]
    exact (G.extend (G.stageAt i (by omega)).property (Nat.le_succ i) hi).choose_spec.2

variable {G} (C : G.Chain)

theorem Chain.relative_fits (h : i ≤ j) (hj : j ≤ n) :
    Follows (C.stage i (h.trans hj)) (C.stage j hj) h := by
  induction j,h using Nat.le_induction with
  | base =>
    intro p z _
    rw [grow_id]
    rfl
  | succ j h ih =>
    intro p
    rw [← grow_comp k p f (hs (Nat.zero_le i)) (hs h) (s n) (hs (Nat.le_succ j))]
    exact (C.step j hj p).comp (ih (by omega) p)
      (fun z => (β z).rel_convex h (Nat.le_succ j))

/-- The mixed arrow sends an ordinary class to the corresponding
relative class, possibly zero. -/
theorem Chain.mixed (hi : i ≤ n) (hj : j ≤ n) (p : ℕ) :
    Carries (G.atLevel 0 i (Nat.zero_le _) hi p) (C.stage j hj p)
      ((fromFull k p f (hs (Nat.zero_le j)) (s n)).comp (inc k p f (le_refl (s 0)) (hs hi))) :=
  (G.maps (Nat.zero_le i) le_rfl hi le_rfl p).comp ((C.adapted j hj).proj p)
    (fun z => (β z).cross hi)

end Grid

end TopComb.Pyramid
