import HananiTutteGenusThree.LowerForest

/-!
# The rotation restricted to the comb subdivision

We describe the state `trimmed R b` in which exactly the subdivision darts are retained: other
darts are isolated, the reversal is unchanged on subdivision darts, interior vertices of branch
paths become two-cycles, and the subdivision darts at a comb vertex keep their original cyclic
order. In particular the branch paths fit the chain-suppression hypotheses.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Ribbon

set_option linter.unusedSectionVars false

variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F) (b : Block)

/-- The rotation state restricted to the subdivision. -/
noncomputable def trimmed : RotationState Dart := deleteMany (gridState R) (fullList b)

theorem trimmed_minor : Relation.ReflTransGen MinorStep (gridState R) (trimmed R b) :=
  trimmed_state R b

theorem trimmed_good : (trimmed R b).Good :=
  (gridState_good R).chain (trimmed_minor R b)

theorem full_ne : ∀ e ∈ fullList b, e.1 ≠ e.2 := fun e he => (fullList_pairs b e he).1

theorem full_rev :
    ∀ e ∈ fullList b, (gridState R).α e.1 = e.2 ∧ (gridState R).α e.2 = e.1 := by
  intro e he
  obtain ⟨_, h2⟩ := fullList_pairs b e he
  refine ⟨?_, ?_⟩
  · rw [gridState_rev, h2]
  · rw [gridState_rev, h2, rev_rev]

theorem trimmed_off_sigma {x : Dart} (hx : ¬IsTarget b x) : (trimmed R b).σ x = x :=
  deleted_fixed _ _ (fullList_disjoint b) (full_ne b) x (by rwa [protected_full])

theorem trimmed_off_alpha {x : Dart} (hx : ¬IsTarget b x) : (trimmed R b).α x = x :=
  deleteMany_rev_deleted _ _ (fullList_disjoint b) (full_rev R b) x (by rwa [protected_full])

theorem trimmed_alpha {x : Dart} (hx : IsTarget b x) : (trimmed R b).α x = rev x := by
  rw [trimmed, deleteMany_rev _ _ ((protected_full b x).2 hx), gridState_rev]

theorem trimmed_sameCycle {x y : Dart} (hx : IsTarget b x) (hy : IsTarget b y) :
    (trimmed R b).σ.SameCycle x y ↔ tail x = tail y := by
  rw [trimmed, deleteMany_sameCycle _ _ ((protected_full b x).2 hx) ((protected_full b y).2 hy)]
  exact grid_sameCycle_vertex R x y

/-- If the original successor of a subdivision dart is a subdivision dart, it is kept. -/
theorem trimmed_apply {x : Dart} (hx : IsTarget b x) (hy : IsTarget b (R.ribbon.next x)) :
    (trimmed R b).σ x = R.ribbon.next x :=
  deleteMany_apply_protected _ _ ((protected_full b x).2 hx) ((protected_full b _).2 hy)

/-- If only non-subdivision darts lie between two subdivision darts, they become consecutive. -/
theorem trimmed_segment {x y : Dart} (hx : IsTarget b x) (hy : IsTarget b y) (S : List Dart)
    (hS : CycleSegment R.ribbon.next x y S) (hn : S.Nodup) (hd : ∀ z ∈ S, ¬IsTarget b z) :
    (trimmed R b).σ x = y :=
  deleted_segment_next (gridState R) _ ((protected_full b x).2 hx) ((protected_full b y).2 hy) S
    hS hn (fun z hz => by rw [protected_full]; exact hd z hz)

/-- A vertex with exactly two subdivision darts becomes a two-cycle. -/
theorem trimmed_pair {x y : Dart} (hxy : x ≠ y) (hx : IsTarget b x) (hy : IsTarget b y)
    (ht : tail x = tail y) (honly : ∀ z, IsTarget b z → tail z = tail x → z = x ∨ z = y) :
    (trimmed R b).σ x = y ∧ (trimmed R b).σ y = x :=
  deleteMany_pair _ _ (fullList_disjoint b) (full_ne b) hxy ((protected_full b x).2 hx)
    ((protected_full b y).2 hy) ((grid_sameCycle_vertex R x y).2 ht)
    (fun z hz hc => honly z ((protected_full b z).1 hz)
      ((grid_sameCycle_vertex R x z).1 hc).symm)

/-- The branch paths fit the chain-suppression hypotheses in the trimmed state. -/
theorem trimmed_fits : (combChains b).Fits (trimmed R b) := by
  have hD := combChains_distinct b
  have hint : ∀ k j, 0 < j → j < (combChains b).len k →
      (trimmed R b).σ ((combChains b).bw k (j - 1)) = (combChains b).fw k j ∧
      (trimmed R b).σ ((combChains b).fw k j) = (combChains b).bw k (j - 1) := by
    intro k j hj0 hj
    have hj1 : j - 1 < (combChains b).len k := by omega
    have hx : IsTarget b ((combChains b).bw k (j - 1)) := ⟨k, j - 1, hj1, .inr rfl⟩
    have hy : IsTarget b ((combChains b).fw k j) := ⟨k, j, hj, .inl rfl⟩
    have htx : tail ((combChains b).bw k (j - 1)) = bpt b k j := by
      rw [(bw_ends b hj1).1]
      congr 1
      omega
    have hty : tail ((combChains b).fw k j) = bpt b k j := (fw_ends b hj).1
    exact trimmed_pair R b (hD.fw_ne_bw k j k (j - 1) hj hj1).symm hx hy (htx.trans hty.symm)
      (fun z hz hzt => target_at_interior b hz hj0 hj (hzt.trans htx))
  refine ⟨len_pos b, hD, ?_, ?_, fun k j h1 h2 => (hint k j h1 h2).1,
    fun k j h1 h2 => (hint k j h1 h2).2, ?_, trimmed_good R b⟩
  · intro k i hi
    rw [trimmed_alpha R b ⟨k, i, hi, .inl rfl⟩]
    rfl
  · intro k i hi
    rw [trimmed_alpha R b ⟨k, i, hi, .inr rfl⟩, bw_eq_rev, rev_rev]
  · intro k
    have hq := psi_start b k
    obtain ⟨q', hq', hcv⟩ := cv_two (startDart k)
    intro h
    have hx : IsTarget b (psi b (startDart k)) := isTarget_psi b _
    have hy : IsTarget b (psi b q') := isTarget_psi b _
    have hne : psi b (startDart k) ≠ psi b q' := fun e => hq' (psi_injective b e).symm
    have hs : (trimmed R b).σ.SameCycle (psi b (startDart k)) (psi b q') :=
      (trimmed_sameCycle R b hx hy).2 (by rw [tail_psi, tail_psi, hcv])
    rw [← hq] at h
    exact hne (hs.eq_of_left h)

end HananiTutteGenusThree.Grid
