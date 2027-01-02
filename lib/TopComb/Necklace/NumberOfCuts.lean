module

public import TopComb.Necklace.CutSets

/-!
# The number of cuts of a distribution of the beads of a necklace

Let the beads `0, …, n - 1` of an open necklace be distributed among piles by a map
`p : Fin n → α`. The number of cuts `numCuts p` is the number of pairs of consecutive beads in
different piles. This is the smallest number of cuts with which the distribution can be realized.

* `numCuts_le_of_forall`: a distribution that is constant on the segments given by a set `C` of
  places has at most `#C` cuts.
* `numCuts_le_of_monotone`: if the pile of a bead `i` depends only on `h i` for a monotone map
  `h : Fin n → ℕ` bounded by `N`, then there are at most `N` cuts.
* `le_numCuts_of_ordConnected`: if every one of `k` piles contains a bead of each of `q` disjoint
  segments that cover the necklace, then there are at least `q (k - 1)` cuts.
-/

@[expose] public section

open Finset

namespace TopComb.Necklace

variable {n : ℕ} {α β : Type*}

open scoped Classical in
/-- **The number of cuts** of a distribution of the beads `0, …, n - 1` of a necklace: the number
of beads `i` such that the bead `i + 1` exists and lies in a different pile. -/
noncomputable def numCuts (p : Fin n → α) : ℕ :=
  #{i : Fin n | ∃ h : (i : ℕ) + 1 < n, p i ≠ p ⟨i + 1, h⟩}

/-- The number of cuts depends only on which consecutive beads are separated. -/
theorem numCuts_le_numCuts {p : Fin n → α} {p' : Fin n → β}
    (h : ∀ (i : ℕ) (hi : i + 1 < n), p' ⟨i, i.lt_succ_self.trans hi⟩ = p' ⟨i + 1, hi⟩ →
      p ⟨i, i.lt_succ_self.trans hi⟩ = p ⟨i + 1, hi⟩) : numCuts p ≤ numCuts p' := by
  classical
  refine card_le_card fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := (mem_filter.1 hi).2
  exact mem_filter.2 ⟨mem_univ _, hi1, fun h' => hi2 (h i hi1 h')⟩

/-- The number of cuts as the number of pairs of consecutive beads in different piles. -/
theorem numCuts_eq_card [DecidableEq α] (p : Fin (n + 1) → α) :
    numCuts p = #{i : Fin n | p i.castSucc ≠ p i.succ} := by
  classical
  refine Eq.trans (congrArg card ?_) (card_map Fin.castSuccEmb)
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨⟨i, by omega⟩, hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.succ_lt_succ j.2, hj⟩

/-- Renaming the piles does not increase the number of cuts. -/
theorem numCuts_comp_le (g : α → β) (p : Fin n → α) : numCuts (g ∘ p) ≤ numCuts p :=
  numCuts_le_numCuts fun _ _ h => congrArg g h

/-- An injective renaming of the piles preserves the number of cuts. -/
theorem numCuts_comp {g : α → β} (hg : Function.Injective g) (p : Fin n → α) :
    numCuts (g ∘ p) = numCuts p :=
  (numCuts_comp_le g p).antisymm (numCuts_le_numCuts fun _ _ h => hg h)

/-- A distribution that changes only at the places of a set `C` has at most `#C` cuts. -/
theorem numCuts_le_of_forall {p : Fin n → α} (C : Finset ℕ)
    (h : ∀ (i : ℕ) (hi : i + 1 < n), i + 1 ∉ C →
      p ⟨i, i.lt_succ_self.trans hi⟩ = p ⟨i + 1, hi⟩) : numCuts p ≤ #C := by
  classical
  refine card_le_card_of_injOn (fun i : Fin n => (i : ℕ) + 1) (fun i hi => ?_)
    fun i _ j _ hij => Fin.ext (Nat.succ_injective hij)
  obtain ⟨hi1, hi2⟩ := (mem_filter.1 (mem_coe.1 hi)).2
  by_contra hC
  exact hi2 (h i hi1 hC)

/-- If the pile of a bead `i` depends only on `h i` for a monotone map `h` with values at most `N`,
then there are at most `N` cuts. -/
theorem numCuts_le_of_monotone {p : Fin n → α} {h : Fin n → ℕ} (hh : Monotone h) {N : ℕ}
    (hN : ∀ i, h i ≤ N) (hp : ∀ i j, h i = h j → p i = p j) : numCuts p ≤ N := by
  classical
  have key : ∀ i ∈ ({i : Fin n | ∃ h : (i : ℕ) + 1 < n, p i ≠ p ⟨i + 1, h⟩} : Finset (Fin n)),
      ∃ hi : (i : ℕ) + 1 < n, h i < h ⟨i + 1, hi⟩ := fun i hi => by
    obtain ⟨hi1, hi2⟩ := (mem_filter.1 hi).2
    refine ⟨hi1, lt_of_le_of_ne (hh ?_) fun h' => hi2 (hp _ _ h')⟩
    exact Fin.le_def.2 (Nat.le_succ _)
  rw [← card_range N]
  refine card_le_card_of_injOn h (fun i hi => ?_) fun i hi j hj hij => ?_
  · obtain ⟨_, hlt⟩ := key i (mem_coe.1 hi)
    exact mem_coe.2 (mem_range.2 (hlt.trans_le (hN _)))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨hi1, h1⟩ := key i (mem_coe.1 hi)
      exact (h1.trans_le (hh (Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 hlt))))).ne hij
    · obtain ⟨hi1, h1⟩ := key j (mem_coe.1 hj)
      exact (h1.trans_le (hh (Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 hlt))))).ne hij.symm

/-- If each of `k` piles contains a bead of each of `q` disjoint segments that cover the necklace,
then there are at least `q (k - 1)` cuts. The segments are the fibres of `b`. -/
theorem le_numCuts_of_ordConnected {q k : ℕ} (b : Fin n → Fin q)
    (hb : ∀ i, {m | b m = i}.OrdConnected) (p : Fin n → Fin k)
    (h : ∀ j i, ∃ m, p m = j ∧ b m = i) : q * (k - 1) ≤ numCuts p := by
  classical
  let D : Finset (Fin n) := {i : Fin n | ∃ h : (i : ℕ) + 1 < n, p i ≠ p ⟨i + 1, h⟩}
  let C : Finset ℕ := D.image fun i : Fin n => (i : ℕ) + 1
  refine (le_card_cutSet_of_ordConnected b hb C p (fun m hm hmC => ?_) h).trans
    (card_image_le.trans (by simp only [D, numCuts]; convert le_rfl))
  by_contra hne
  exact hmC (mem_image.2 ⟨⟨m, m.lt_succ_self.trans hm⟩, mem_filter.2 ⟨mem_univ _, hm, hne⟩, rfl⟩)

end TopComb.Necklace
