module

public import TopComb.MarkedPuzzle.Paths
public import TopComb.PuzzleStability.Round
public import TopComb.PuzzleStability.Forget

/-!
# Realizing slides of marked squares

The marked inequalities are preserved by affine segments between
placements. Every discrete route therefore gives a path of marked boards.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable {l : Fin m ↪ Fin n} {f g : Fin n ↪ Site w h}

open unitInterval

theorem segment_right (t : I) {p q : Layout n} (hp : Rightmost l p) (hq : Rightmost l q) :
    Rightmost l (segment t p q) := by
  constructor
  · intro i j
    exact add_le_add (mul_le_mul_of_nonneg_left (hp.1 i j) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (hq.1 i j) t.property.1)
  exact fun i j hij => blend_strict t (hp.2 i j hij) (hq.2 i j hij)

theorem mark_straight (p q : MarkedBoard l w h)
    (ha : ∀ i j, i ≠ j →
      Agrees (p.val.val i) (p.val.val j) (q.val.val i) (q.val.val j)) :
    Joined p q := by
  refine ⟨⟨⟨fun t => ⟨⟨_,segment_fits t p.val q.val ha⟩,
    segment_right t p.property q.property⟩,?_⟩,?_,?_⟩⟩
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold segment blend
    fun_prop
  · exact Subtype.ext (Subtype.ext (by funext i; simp [segment,blend]))
  exact Subtype.ext (Subtype.ext (by funext i; simp [segment,blend]))

/-- Place a marked grid configuration at the centers of its sites. -/
def markedPlace (l : Fin m ↪ Fin n) (f : Fin n ↪ Site w h) (hf : Ready l f) :
    MarkedBoard l w h := by
  refine ⟨place f,fun i j => ?_,fun i j hij => ?_⟩
  · change center (f j).1 ≤ center (f (l i)).1
    have hh : center (f (l i)).1 = -(1/2 : ℝ) := by simp [center,hf.1 i]
    rw [hh]
    exact (center_inside _).2
  exact sub_pos.mp (zero_lt_one.trans_le
    (center_step.mpr (show (f (l i)).2 < (f (l j)).2 from hf.2 hij)))

theorem Route.realize (r : Route l f g) : ∃ (hf : Ready l f) (hg : Ready l g),
    Joined (markedPlace l f hf) (markedPlace l g hg) := by
  induction r with
  | refl hf => exact ⟨hf,hf,.refl _⟩
  | symm _ ih =>
    obtain ⟨hf,hg,hh⟩ := ih
    exact ⟨hg,hf,hh.symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨hf,_,hh⟩ := ih
    obtain ⟨_,hg,hk⟩ := ih'
    exact ⟨hf,hg,hh.trans hk⟩
  | @step f a b he hv hf hg =>
    refine ⟨hf,hg,mark_straight _ _ ?_⟩
    intro i j hij
    apply agrees_swap he (f.injective.ne hij)
    exact hv.imp (fun h => ⟨h i,h j⟩) (fun h => ⟨h i,h j⟩)

end TopComb.MarkedPuzzle
