module

public import TopComb.MarkedPuzzle.Pack

/-!
# The discrete marked puzzle

Every pair of marked placements is connected by constrained
slides. Construct one such placement by filling the initial
rightmost sites with the prescribed labels.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable {l : Fin m ↪ Fin n} {f g : Fin n ↪ Site w h}

theorem packed_path (hn : n+2 ≤ w*h) (hw : 3 ≤ w) (hh : 2 ≤ h) (hm : m ≤ h)
    (hp : Packed l f) (hq : Packed l g) : Route l f g := by
  have hc : Covered (region w h m) f := by
    intro z hz
    by_contra he
    obtain ⟨i,hi⟩ := hp.occupies z he
    exact hz _ hi
  have hd : Fixed (region w h m) f g := by
    intro j hj
    obtain ⟨i,hi⟩ := hp.occupies (f j) hj
    rw [← f.injective hi]
    exact hp.matches hq i
  exact transport_marks (flexible hw hh hn hm _ _ hc hd) hp.1 hp.outside

theorem route (hn : n+2 ≤ w*h) (hw : 3 ≤ w) (hh : 2 ≤ h) (hm : m ≤ h)
    (hf : Ready l f) (hg : Ready l g) : Route l f g := by
  obtain ⟨r,hr,hp⟩ := packed hn (by omega) hf
  obtain ⟨t,ht,hq⟩ := packed hn (by omega) hg
  exact (hr.trans (packed_path hn hw hh hm hp hq)).trans ht.symm

theorem prescribed {α : Type} [DecidableEq α] [Fintype α] (l : Fin m ↪ Fin n)
    (hn : n ≤ Fintype.card α) (t : Fin m ↪ α) :
    ∃ f : Fin n ↪ α, ∀ i, f (l i) = t i := by
  have hw (s : Finset (Fin m)) : ∃ f : Fin n ↪ α, ∀ i ∈ s, f (l i) = t i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin n) ≤ Fintype.card α by simpa)
      exact ⟨f,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf⟩ := ih
      refine ⟨flipAt (f (l i)) (t i) f,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hk
      · exact swap_apply_left _ _
      have hji : j ≠ i := by rintro rfl; exact hi hk
      rw [flip_eq,swap_apply_of_ne_of_ne (f.injective.ne (l.injective.ne hji))
        (by rw [hf _ hk]; exact t.injective.ne hji),hf _ hk]
  obtain ⟨f,hf⟩ := hw univ
  exact ⟨f,fun i => hf i (mem_univ _)⟩

theorem exists_packed (l : Fin m ↪ Fin n) (hn : n ≤ w*h) (hw : 0 < w) (hm : m ≤ h) :
    ∃ f : Fin n ↪ Site w h, Packed l f := by
  let t : Fin m ↪ Site w h := ⟨fun i => (⟨0,hw⟩,⟨i.val,i.isLt.trans_le hm⟩),
    fun _ _ he => Fin.ext (congrArg (fun x : Site w h => x.2.val) he)⟩
  obtain ⟨f,hf⟩ := prescribed l (by simpa [Site] using hn) t
  have he (i) : row l f i = i.val := by rw [row,hf]; rfl
  refine ⟨f,⟨fun i => ?_,fun i j h => ?_⟩,he⟩
  · rw [hf]; rfl
  rw [he,he]
  exact h

end TopComb.MarkedPuzzle
