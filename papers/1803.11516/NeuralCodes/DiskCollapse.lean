module

public import NeuralCodes.Disk

/-!
# Opening a triangular disk along a boundary edge

A boundary edge visited once in the walk permits a collapse to all the other boundary edges.
We match the three triangles over the chosen edge, then work around the cone in cyclic order.
The triangles of the annulus follow, then the edges incident with private vertices.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {V : Type*}

/-- A relative matching with increasing ranks describes a sequence of free pairs. -/
private theorem rank_collapse {I : Type*} [Fintype I] {K L : PreAbstractSimplicialComplex V}
    (lo hi : I → Finset V) (rank : I → ℕ)
    (hpair : ∀ i, lo i ⊂ hi i)
    (hsep : ∀ i, lo i ∉ L)
    (hcover : ∀ σ, σ ∈ K ↔ σ ∈ L ∨ ∃ i, σ = lo i ∨ σ = hi i)
    (hord : ∀ i j, lo i ⊆ hi j → rank i ≤ rank j → i = j) :
    CollapsesTo K L := by
  classical
  suffices ∀ s : Finset I, ∀ M : PreAbstractSimplicialComplex V,
      (∀ σ, σ ∈ M ↔ σ ∈ L ∨ ∃ i ∈ s, σ = lo i ∨ σ = hi i) → CollapsesTo M L by
    apply this univ K
    simp only [mem_univ, true_and, hcover, implies_true]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro M hm
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have he : M = L := SetLike.ext fun σ => by simp [hm]
      rw [he]
    obtain ⟨i, hi', hf⟩ := s.exists_min_image rank hs
    have hn : ∀ σ ∈ L, ¬ lo i ⊆ σ := by
      intro σ h hsub
      have hml := (hm (lo i)).mpr (.inr ⟨i, hi', .inl rfl⟩)
      exact hsep i ((L.isRelLowerSet_faces h).2 hsub (M.isRelLowerSet_faces hml).1)
    have hp : M.IsFreePair (lo i) (hi i) := by
      refine ⟨(hm _).mpr (.inr ⟨i, hi', .inl rfl⟩), (hm _).mpr (.inr ⟨i, hi', .inr rfl⟩),
        hpair i, ?_⟩
      intro σ h hsub
      obtain ⟨j, hj, he⟩ := ((hm σ).mp h).resolve_left (fun h => hn _ h hsub)
      have hσ : σ ⊆ hi j := he.elim (fun he => he ▸ (hpair j).subset) (fun he => he.le)
      rw [hord i j (hsub.trans hσ) (hf _ hj)]
      exact he
    refine CollapsesTo.head (ElementaryCollapsesTo.of_isFreePair hp rfl)
      (ih _ (erase_ssubset hi') _ ?_)
    intro σ
    rw [mem_deletion, hm]
    constructor
    · rintro ⟨h, hsub⟩
      refine h.imp_right ?_
      rintro ⟨j, hj, he⟩
      refine ⟨j, mem_erase.mpr ⟨?_, hj⟩, he⟩
      rintro rfl
      exact hsub (he.elim (fun e => e.ge) (fun e => e ▸ (hpair j).subset))
    · rintro (hl | ⟨j, hj, he⟩)
      · exact ⟨.inl hl, hn _ hl⟩
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      have hσ : σ ⊆ hi j := he.elim (fun he => he ▸ (hpair j).subset) (fun he => he.le)
      exact ⟨.inr ⟨j, hj, he⟩, fun h => hne (hord i j (h.trans hσ) (hf j hj)).symm⟩

private abbrev Row (n : ℕ) := Option (Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n)

variable {n : ℕ} [NeZero n] [DecidableEq V] (w z : Fin n → V) (o : V) (k : Fin n)

private def lower : Row n → Finset V
  | some (.inl i) => if i = k then dEdge w i else {z i, w (i + 1)}
  | some (.inr (.inl i)) =>
    if i = k then {z i, w (i + 1)} else {z i, z (i + 1)}
  | some (.inr (.inr (.inl i))) =>
    if i = k then {z i, z (i + 1)} else {z i, o}
  | some (.inr (.inr (.inr i))) => {z i}
  | none => {o}

private def upper : Row n → Finset V
  | some (.inl i) => dA w z i
  | some (.inr (.inl i)) => dB w z i
  | some (.inr (.inr (.inl i))) => dC z o i
  | some (.inr (.inr (.inr i))) => {z i, w i}
  | none => {z k, o}

private def peelRank : Row n → ℕ
  | some (.inl i) => if i = k then 0 else n + 3
  | some (.inr (.inl i)) => if i = k then 1 else n + 2
  | some (.inr (.inr (.inl i))) => 2 + (i - k).val
  | some (.inr (.inr (.inr _))) => n + 5
  | none => n + 4

variable {w z o k}

private theorem proper (h : DiskData w z o) (k : Fin n) :
    ∀ r, lower w z o k r ⊂ upper w z o k r := by
  rintro (_ | (i | i | i | i))
  · simp [lower, upper, ssubset_def, Ne.symm (h.oz k)]
  · by_cases hi : i = k <;>
      simp [lower, upper, dA, dEdge, hi, ssubset_def, insert_subset_iff,
        h.sep, Ne.symm (h.sep k k), Ne.symm (h.sep i i), h.adj]
  · by_cases hi : i = k <;>
      simp [lower, upper, dB, hi, ssubset_def, insert_subset_iff, h.sep,
        Ne.symm (h.zinc k), Ne.symm (h.sep i (i + 1)), Ne.symm (h.sep (i + 1) (i + 1))]
  · by_cases hi : i = k <;>
      simp [lower, upper, dC, hi, ssubset_def, insert_subset_iff, h.oz,
        Ne.symm (h.zinc i), Ne.symm (h.oz (i + 1))]
  · refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _), ?_⟩
    simp only [lower, upper, insert_subset_iff, singleton_subset_iff, mem_singleton]
    exact fun hn => h.sep i i hn.2.symm

private theorem upper_mem (k : Fin n) : ∀ r, upper w z o k r ∈ disk w z o := by
  rintro (_ | (i | i | i | i))
  · apply mem_disk.mpr
    exact ⟨k, .inr (mem_simplex.mpr
      ⟨insert_nonempty _ _, by simp [upper, dC, insert_subset_iff]⟩)⟩
  · exact dA_mem_disk _
  · exact dB_mem_disk _
  · exact dC_mem_disk _
  · apply mem_disk.mpr
    exact ⟨i, .inl (.inl (mem_simplex.mpr
      ⟨insert_nonempty _ _, by simp [upper, dA, insert_subset_iff]⟩))⟩

private theorem lower_nonempty (k : Fin n) : ∀ r, (lower w z o k r).Nonempty := by
  rintro (_ | (i | i | i | i)) <;> simp only [lower] <;> try split
  all_goals simp [dEdge]

private theorem triangles {x y z : V} {σ : Finset V} (h : σ ∈ simplex {x, y, z}) :
    σ = {x} ∨ σ = {y} ∨ σ = {z} ∨ σ = {x, y} ∨ σ = {x, z} ∨ σ = {y, z} ∨
      σ = {x, y, z} := by
  obtain ⟨⟨v, hv⟩, hs⟩ := mem_simplex.mp h
  simp only [Finset.subset_iff, mem_insert, mem_singleton] at hs
  by_cases hx : x ∈ σ <;> by_cases hy : y ∈ σ <;> by_cases hz : z ∈ σ
  · right; right; right; right; right; right; ext; simp; grind
  · right; right; right; left; ext; simp; grind
  · right; right; right; right; left; ext; simp; grind
  · left; ext; simp; grind
  · right; right; right; right; right; left; ext; simp; grind
  · right; left; ext; simp; grind
  · right; right; left; ext; simp; grind
  · grind

private theorem cover_disk (h : DiskData w z o) (k : Fin n) :
    ∀ σ, σ ∈ disk w z o ↔
      σ ∈ (⨆ i, ⨆ _ : i ≠ k, simplex (dEdge w i)) ∨
        ∃ r, σ = lower w z o k r ∨ σ = upper w z o k r := by
  let P := fun σ => σ ∈ (⨆ i, ⨆ _ : i ≠ k, simplex (dEdge w i)) ∨
    ∃ r, σ = lower w z o k r ∨ σ = upper w z o k r
  have hv (i : Fin n) : P {w i} := by
    left
    by_cases hi : i = k
    · have hne : i - 1 ≠ k := by
        intro he
        have hh := sub_add_cancel i 1
        rw [he, ← hi] at hh
        exact h.inc i hh.symm
      simp only [mem_iSup']
      exact ⟨i - 1, hne, singleton_mem_simplex.mpr (by simp [dEdge])⟩
    simp only [mem_iSup']
    exact ⟨i, hi, singleton_mem_simplex.mpr (by simp [dEdge])⟩
  have he (i : Fin n) : P (dEdge w i) := by
    by_cases hi : i = k
    · exact .inr ⟨some (.inl i), .inl (by simp [lower, hi])⟩
    left
    simp only [mem_iSup']
    exact ⟨i, hi, mem_simplex.mpr ⟨insert_nonempty _ _, Subset.rfl⟩⟩
  have hz (i : Fin n) : P {z i} := .inr ⟨some (.inr (.inr (.inr i))), .inl rfl⟩
  have hzw (i : Fin n) : P {z i, w i} := .inr ⟨some (.inr (.inr (.inr i))), .inr rfl⟩
  have hd (i : Fin n) : P {z i, w (i + 1)} := by
    by_cases hi : i = k
    · exact .inr ⟨some (.inr (.inl i)), .inl (by simp [lower, hi])⟩
    exact .inr ⟨some (.inl i), .inl (by simp [lower, hi])⟩
  have hr (i : Fin n) : P {z i, z (i + 1)} := by
    by_cases hi : i = k
    · exact .inr ⟨some (.inr (.inr (.inl i))), .inl (by simp [lower, hi])⟩
    exact .inr ⟨some (.inr (.inl i)), .inl (by simp [lower, hi])⟩
  have hs (i : Fin n) : P {z i, o} := by
    by_cases hi : i = k
    · exact .inr ⟨none, .inr (by simp [upper, hi])⟩
    exact .inr ⟨some (.inr (.inr (.inl i))), .inl (by simp [lower, hi])⟩
  intro σ
  constructor
  · intro hm
    obtain ⟨i, (ha | hb) | hc⟩ := mem_disk.mp hm
    · rcases triangles ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv _
      · exact hv _
      · exact hz _
      · exact he _
      · rw [Finset.pair_comm]; exact hzw _
      · rw [Finset.pair_comm]; exact hd _
      · exact .inr ⟨some (.inl i), .inr rfl⟩
    · rcases triangles hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz _
      · exact hv _
      · exact hz _
      · exact hd _
      · exact hr _
      · rw [Finset.pair_comm]; exact hzw _
      · exact .inr ⟨some (.inr (.inl i)), .inr rfl⟩
    · rcases triangles hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz _
      · exact hz _
      · exact .inr ⟨none, .inl rfl⟩
      · exact hr _
      · exact hs _
      · exact hs _
      · exact .inr ⟨some (.inr (.inr (.inl i))), .inr rfl⟩
  · rintro (hm | ⟨r, rfl | rfl⟩)
    · exact (iSup₂_le (fun i (_ : i ≠ k) =>
        simplex_le_iff.mpr (fun _ => dEdge_mem_disk (w := w) (z := z) (o := o) i))) hm
    · exact ((disk w z o).isRelLowerSet_faces (upper_mem k r)).2 (proper h k r).subset
        (lower_nonempty k r)
    exact upper_mem _ _

private theorem unique_edge (h : DiskData w z o)
    (hk : ∀ i, dEdge w i = dEdge w k → i = k) (j : Fin n)
    (hs : dEdge w k ⊆ dEdge w j) : j = k := by
  exact hk j (Finset.eq_of_subset_of_card_le hs
    (by simp [dEdge, h.adj])).symm

private theorem unprotected (h : DiskData w z o)
    (hk : ∀ i, dEdge w i = dEdge w k → i = k) :
    ∀ r, lower w z o k r ∉ (⨆ i, ⨆ _ : i ≠ k, simplex (dEdge w i)) := by
  intro r hm
  simp only [mem_iSup', mem_simplex] at hm
  obtain ⟨j, hj, _, hs⟩ := hm
  rcases r with (_ | (i | i | i | i))
  · simp [lower, dEdge, h.ow] at hs
  · by_cases hi : i = k
    · subst i
      simp only [lower, ite_true] at hs
      exact hj (unique_edge h hk j hs)
    · simp [lower, dEdge, hi, insert_subset_iff, h.sep] at hs
  · by_cases hi : i = k <;> simp [lower, dEdge, hi, insert_subset_iff, h.sep] at hs
  · by_cases hi : i = k <;> simp [lower, dEdge, hi, insert_subset_iff, h.sep] at hs
  · simp [lower, dEdge, h.sep] at hs

private theorem cyclic_step (hn : 3 ≤ n) (i : Fin n) (hne : i + 1 ≠ k) :
    (i - k).val < (i + 1 - k).val := by
  rw [add_sub_right_comm i 1 k]
  have hz : (i - k + 1).val ≠ 0 := by
    rw [← Fin.val_zero (n := n), Ne, Fin.val_inj, ← add_sub_right_comm]
    exact sub_ne_zero.mpr hne
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at hz ⊢
  rcases lt_or_eq_of_le (show (i - k).val + 1 ≤ n by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · simp [h] at hz

set_option maxHeartbeats 800000 in
private theorem peel_order (h : DiskData w z o)
    (hk : ∀ i, dEdge w i = dEdge w k → i = k) :
    ∀ r s, lower w z o k r ⊆ upper w z o k s → peelRank k r ≤ peelRank k s → r = s := by
  have hwz : ∀ i j, w i ≠ z j := fun i j => (h.sep j i).symm
  have hwo : ∀ i, w i ≠ o := fun i => (h.ow i).symm
  have hzo : ∀ i, z i ≠ o := fun i => (h.oz i).symm
  have hand : ∀ j, (w k = w j ∨ w k = w (j + 1)) →
      (w (k + 1) = w j ∨ w (k + 1) = w (j + 1)) → j = k := by
    intro j h₁ h₂
    apply unique_edge h hk
    simp [dEdge, insert_subset_iff, h₁, h₂]
  have hcyc := fun (j : Fin n) (hj : j + 1 ≠ k) => cyclic_step h.size j hj
  have hi2 := h.inc₂
  have hi1 := h.inc
  have ha := h.adj
  rintro (_ | (i | i | i | i)) (_ | (j | j | j | j)) hs hr
  all_goals
    simp only [lower, upper, peelRank] at hs hr
    try split_ifs at hs hr
  all_goals
    simp [dA, dB, dC, dEdge, insert_subset_iff, h.ow, h.oz, h.sep, hwz, hwo, hzo,
      h.inj.eq_iff] at hs
  all_goals grind

/-- Removing the triangle on a uniquely traversed edge opens the whole disk. -/
theorem DiskData.collapse (h : DiskData w z o) (k : Fin n)
    (hk : ∀ i, dEdge w i = dEdge w k → i = k) :
    CollapsesTo (disk w z o) (⨆ i, ⨆ _ : i ≠ k, simplex (dEdge w i)) :=
  rank_collapse (lower w z o k) (upper w z o k) (peelRank k) (proper h k)
    (unprotected h hk) (cover_disk h k) (peel_order h hk)

/-- Every face on the original vertices except the designated edge survives. -/
theorem DiskData.fixed (h : DiskData w z o) (k : Fin n) {σ : Finset V}
    (hs : σ ∈ disk w z o) (hz : ∀ i, z i ∉ σ) (ho : o ∉ σ) (hne : σ ≠ dEdge w k) :
    σ ∈ ⨆ i, ⨆ _ : i ≠ k, simplex (dEdge w i) := by
  rcases (cover_disk h k σ).mp hs with hσ | ⟨r, he⟩
  · exact hσ
  rcases he with rfl | rfl
  · rcases r with (_ | (i | i | i | i))
    · exact (ho (mem_singleton_self _)).elim
    · by_cases hi : i = k
      · simp [lower, hi] at hne
      · exact (hz i (by simp [lower, hi])).elim
    · exact (hz i (by by_cases hi : i = k <;> simp [lower, hi])).elim
    · exact (hz i (by by_cases hi : i = k <;> simp [lower, hi])).elim
    · exact (hz i (mem_singleton_self _)).elim
  · rcases r with (_ | (i | i | i | i))
    · exact (ho (by simp [upper])).elim
    · exact (hz i (by simp [upper, dA])).elim
    · exact (hz i (by simp [upper, dB])).elim
    · exact (hz i (by simp [upper, dC])).elim
    · exact (hz i (by simp [upper])).elim

end NeuralCodes.SAT
