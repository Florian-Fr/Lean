module

public import TopComb.MarkedPuzzle.Raise

/-!
# Packing and comparing two marked placements

Move one tile at a time toward the top corner. The sum of the
height indices decreases. A packed placement leaves a flexible
region for all unmarked tiles.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable {l : Fin m ↪ Fin n} {f g : Fin n ↪ Site w h}

theorem Match.rows (h : Match l f g) : row l g = row l f := by
  funext i
  rw [row,row,h]

theorem improve (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hf : Ready l f) (hp : ¬Packed l f) :
    ∃ g, Route l f g ∧ Ready l g ∧ (∑ j, row l g j) < ∑ j, row l f j := by
  obtain ⟨i,hi,hprev⟩ := gap_exists hf hp
  have hh : row l f i < h := (f (l i)).2.isLt
  let z : Site w h := (⟨0,by omega⟩,⟨row l f i - 1,by omega⟩)
  have he : z.2.val+1 = row l f i := by change row l f i - 1 + 1 = _; omega
  have hz : z ∈ openSites l f := by
    intro j hj
    have e : row l f j = z.2.val := by rw [row,hj]
    by_cases hu : j < i
    · rw [hprev _ hu] at e
      omega
    have ht := hf.2.monotone (le_of_not_gt hu)
    omega
  obtain ⟨g,hg,hm,hv⟩ := clear hn hw hf z hz
  obtain ⟨k,hk,hr,hl⟩ := raise (hm.ready hf) i (by rw [hm.rows]; exact hi)
    (by rw [hm.rows]; exact hprev) z rfl (by rw [hm.rows]; exact he) hv
  rw [hm.rows] at hl
  exact ⟨k,hg.trans hk,hr,hl⟩

theorem packed {f : Fin n ↪ Site w h} (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hf : Ready l f) :
    ∃ g, Route l f g ∧ Packed l g := by
  by_cases hp : Packed l f
  · exact ⟨f,.refl hf,hp⟩
  obtain ⟨g,hg,hr,hl⟩ := improve hn hw hf hp
  obtain ⟨k,hk,hk'⟩ := packed hn hw hr
  exact ⟨k,hg.trans hk,hk'⟩
termination_by ∑ j, row l f j

theorem Packed.outside (hp : Packed l f) (i : Fin m) : f (l i) ∉ region w h m := by
  have hr := hp.2 i
  unfold row at hr
  intro e
  rcases e with e|e
  · rw [hp.1.1] at e; contradiction
  rw [hr] at e
  exact i.isLt.not_ge e

theorem Packed.occupies (hp : Packed l f) (z : Site w h) (hz : z ∉ region w h m) :
    ∃ i, f (l i) = z := by
  have h := not_or.mp hz
  let i : Fin m := ⟨z.2.val,lt_of_not_ge h.2⟩
  refine ⟨i,Prod.ext (Fin.ext ?_) (Fin.ext (hp.2 i))⟩
  rw [hp.1.1]
  omega

theorem Packed.matches (hp : Packed l f) (hq : Packed l g) : Match l f g := by
  intro i
  exact Prod.ext (Fin.ext ((hq.1.1 i).trans (hp.1.1 i).symm))
    (Fin.ext ((hq.2 i).trans (hp.2 i).symm))

end TopComb.MarkedPuzzle
