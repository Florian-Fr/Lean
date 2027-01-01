module

public import TopComb.MarkedPuzzle.Realize

/-!
# Rounding a marked board

Push the marked tiles to the right face before rounding. The
vertical separation between successive marked tiles is at least one.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable {l : Fin m ↪ Fin n}

theorem push_path (p : MarkedBoard l w h) : Joined p (push l 1 p) := by
  obtain ⟨hc,he,_⟩ := deform l
  exact ⟨⟨⟨fun t => push l t p,hc.comp (continuous_id.prodMk continuous_const)⟩,he p,rfl⟩⟩

theorem tangent_ready {p : MarkedBoard l w h} (hp : Tangent l p) :
    Ready l (tiles p.val) := by
  constructor
  · intro i
    change ⌊-(p.val.val (l i)).1 - 1/2⌋₊ = 0
    rw [hp i]
    norm_num
  intro i j hij
  have hs := gap_iff.mp (p.val.property.2 (l i) (l j) (l.injective.ne hij.ne))
  have hy : 1 ≤ (p.val.val (l i)).2 - (p.val.val (l j)).2 := by
    rcases hs with hs|hs|hs|hs <;> linarith [hp i,hp j,p.property.2 i j hij]
  exact center_step.mp (snap_step (p.val.property.1 (l i)).2 (p.val.property.1 (l j)).2 hy)

theorem rounded_path (p : MarkedBoard l w h) :
    ∃ (f : Fin n ↪ Site w h) (hf : Ready l f), Joined p (markedPlace l f hf) := by
  let q := push l 1 p
  have hr := tangent_ready ((deform l).2.2.1 p)
  exact ⟨tiles q.val,hr,(push_path p).trans (mark_straight _ _ (aligned q.val))⟩

/-- Proposition 2.14 for any ordered list of at most `h` distinct marks. -/
theorem marked_connected (l : Fin m ↪ Fin n) (hn : n+2 ≤ w*h)
    (hw : 3 ≤ w) (hh : 2 ≤ h) (hm : m ≤ h) :
    PathConnectedSpace (MarkedBoard l w h) where
  nonempty := by
    obtain ⟨f,hf⟩ := exists_packed (w := w) l (by omega) (by omega) hm
    exact ⟨markedPlace l f hf.1⟩
  joined p q := by
    obtain ⟨f,hf,hp⟩ := rounded_path p
    obtain ⟨g,hg,hq⟩ := rounded_path q
    obtain ⟨_,_,hr⟩ := (route hn hw hh hm hf hg).realize
    exact (hp.trans hr).trans hq.symm

/-- With no markings, the board can have width two. -/
theorem empty_connected (l : Fin 0 ↪ Fin n) (hn : n+2 ≤ w*h)
    (hw : 2 ≤ w) (hh : 2 ≤ h) : PathConnectedSpace (MarkedBoard l w h) := by
  let f : Squares n w h → MarkedBoard l w h := fun p =>
    ⟨p,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hf : Continuous f := continuous_id.subtype_mk _
  have hp := connected hn hw hh
  exact ⟨hp.nonempty.map f,fun p q => (hp.joined p.val q.val).map hf⟩

end TopComb.MarkedPuzzle
