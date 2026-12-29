module

public import TauCeti.Combinatorics.Young.Kostka

/-!
# Padded partitions and removal of the first row

For a partition `l` of `n` and `k ≥ n`, the *padded partition* `l[k]` has the parts of `l` and one
more part `k - n`. If `k - n` is at least the largest part of `l`, then the Young diagram of `l[k]`
is the diagram of `l` below a row of length `k - n`.

A semistandard tableau of a shape `μ` with first row of length `p` consists of its first row and of
a tableau of the shape `γ` that remains when the first row is removed. If the smallest letter
occurs at least as often as the length of the second row, then the two pieces do not interact, and
the tableaux with a given content correspond to the tableaux of shape `γ` whose content is at most
the given content without its smallest letter.

## Main definitions

* `TopComb.GraphAsymptotics.padPartition`: the partition `l[k]`.

## Main results

* `TopComb.GraphAsymptotics.rowLen_padPartition_zero`,
  `TopComb.GraphAsymptotics.rowLen_padPartition_succ`: the rows of the diagram of `l[k]`.
* `TopComb.GraphAsymptotics.exists_eq_padPartition`: every partition of `k` is the padded partition
  of the partition without its largest part.
* `TopComb.GraphAsymptotics.diagramKostkaNumber_eq_card`: the count of the tableaux of a shape with
  a long first row.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 1.
-/

@[expose] public section

open TauCeti Finset

namespace TopComb.GraphAsymptotics

variable {m n k : ℕ}

/-! ### Padded partitions -/

/-- The padded partition `l[k]` of `k`: the parts of the partition `l` of `n` and one more part
`k - n`, which is omitted if it is zero. For `k ≥ n + l₁` its parts in decreasing order are
`(k - n, l₁, l₂, …)`. -/
def padPartition (l : n.Partition) (k : ℕ) (h : n ≤ k) : k.Partition :=
  Nat.Partition.ofSums k ((k - n) ::ₘ l.parts) (by simp [l.parts_sum, h])

theorem filter_ne_zero_parts (l : n.Partition) : l.parts.filter (· ≠ 0) = l.parts :=
  Multiset.filter_eq_self.2 fun _ ha => (l.parts_pos ha).ne'

theorem padPartition_parts (l : n.Partition) (h : n < k) :
    (padPartition l k h.le).parts = (k - n) ::ₘ l.parts := by
  change ((k - n) ::ₘ l.parts).filter (· ≠ 0) = _
  rw [Multiset.filter_cons_of_pos _ (by omega), filter_ne_zero_parts]

theorem padPartition_parts_self (l : n.Partition) : (padPartition l n le_rfl).parts = l.parts := by
  change ((n - n) ::ₘ l.parts).filter (· ≠ 0) = _
  rw [Multiset.filter_cons_of_neg _ (by simp), filter_ne_zero_parts]

theorem rowLen_padPartition (l : n.Partition) (h : n ≤ k) (hl : ∀ a ∈ l.parts, n + a ≤ k) (i : ℕ) :
    (YoungDiagram.ofPartition (padPartition l k h)).rowLen i =
      ((k - n) :: l.parts.sort (· ≥ ·)).getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  rcases h.eq_or_lt with rfl | h'
  · have h0 : l.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => by
      have := hl a ha
      have := l.parts_pos ha
      omega
    rw [padPartition_parts_self, h0]
    cases i <;> simp
  · rw [padPartition_parts l h', Multiset.sort_cons _ _ _ fun b hb => by have := hl b hb; omega]

/-- The first row of the diagram of `l[k]` has length `k - n`. -/
theorem rowLen_padPartition_zero (l : n.Partition) (h : n ≤ k) (hl : ∀ a ∈ l.parts, n + a ≤ k) :
    (YoungDiagram.ofPartition (padPartition l k h)).rowLen 0 = k - n := by
  simp [rowLen_padPartition l h hl]

/-- The other rows of the diagram of `l[k]` are the rows of the diagram of `l`. -/
theorem rowLen_padPartition_succ (l : n.Partition) (h : n ≤ k) (hl : ∀ a ∈ l.parts, n + a ≤ k)
    (i : ℕ) : (YoungDiagram.ofPartition (padPartition l k h)).rowLen (i + 1) =
      (YoungDiagram.ofPartition l).rowLen i := by
  rw [rowLen_padPartition l h hl, List.getD_cons_succ, YoungDiagram.rowLen_ofPartition]

theorem add_le_of_mem_parts (l : n.Partition) (h : 2 * n ≤ k) : ∀ a ∈ l.parts, n + a ≤ k :=
  fun a ha => by have := Nat.Partition.le_of_mem_parts ha; omega

/-- Two diagrams with the same row lengths are equal. -/
theorem youngDiagram_ext_rowLen {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) :
    μ = ν := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, h]

/-- The partition `l` is determined by its padded partition. -/
theorem padPartition_injective (h : n ≤ k) :
    Function.Injective fun l : n.Partition => padPartition l k h := by
  intro l l' hl
  have h1 := congrArg Nat.Partition.parts hl
  dsimp only at h1
  rcases h.eq_or_lt with rfl | h'
  · rw [padPartition_parts_self, padPartition_parts_self] at h1
    exact Nat.Partition.ext h1
  · rw [padPartition_parts l h', padPartition_parts l' h'] at h1
    exact Nat.Partition.ext ((Multiset.cons_inj_right _).1 h1)

/-- Every partition of `k` is the padded partition of the partition without its largest part. -/
theorem exists_eq_padPartition (μ : k.Partition) : ∃ (m : ℕ) (h : m ≤ k) (l : m.Partition),
    (∀ a ∈ l.parts, m + a ≤ k) ∧ padPartition l k h = μ := by
  have hsum : (μ.parts.sort (· ≥ ·)).sum = k := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  have hsort := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hparts := Multiset.sort_eq μ.parts (· ≥ ·)
  generalize μ.parts.sort (· ≥ ·) = L at hsum hsort hparts
  rcases L with _ | ⟨a, t⟩
  · have hk : k = 0 := by simpa using hsum.symm
    subst hk
    exact ⟨0, le_rfl, μ, by simp, Subsingleton.elim _ _⟩
  · rw [List.sum_cons] at hsum
    have hpos : ∀ {b}, b ∈ a :: t → 0 < b := fun hb => μ.parts_pos (hparts ▸ hb)
    have hle := (List.pairwise_cons.1 hsort).1
    have ha := hpos List.mem_cons_self
    refine ⟨t.sum, by omega, ⟨t, fun hb => hpos (List.mem_cons_of_mem _ hb), by simp⟩,
      fun b hb => by have := hle b hb; omega, Nat.Partition.ext ?_⟩
    rw [padPartition_parts _ (by omega), ← hparts, ← Multiset.cons_coe]
    congr 1
    omega

/-! ### Removal of the first row -/

section FirstRow

variable {μ γ : YoungDiagram}

theorem mem_succ_iff (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i) {i j : ℕ} :
    (i + 1, j) ∈ μ ↔ (i, j) ∈ γ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, h]

/-- The cells of a diagram are those of the first row and those of the diagram without it. -/
theorem card_filter_cells (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i) (P : ℕ × ℕ → Prop)
    [DecidablePred P] : (μ.cells.filter P).card =
      ((range (μ.rowLen 0)).filter fun j => P (0, j)).card +
        (γ.cells.filter fun c => P (c.1 + 1, c.2)).card := by
  classical
  have hu : μ.cells.filter P =
      ((range (μ.rowLen 0)).filter fun j => P (0, j)).image (fun j => (0, j)) ∪
        (γ.cells.filter fun c => P (c.1 + 1, c.2)).image fun c => (c.1 + 1, c.2) := by
    ext ⟨i, j⟩
    rcases i with _ | i
    · simp [YoungDiagram.mem_iff_lt_rowLen]
    · simp [mem_succ_iff h]
  rw [hu, card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hc
    simpa using hc
  · intro j j' hj
    simpa using hj
  · rw [disjoint_left]
    simp only [mem_image, not_exists, not_and]
    rintro _ ⟨j, -, rfl⟩ c - hc
    simpa using congrArg Prod.fst hc

theorem card_eq_rowLen_zero_add (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i) :
    μ.card = μ.rowLen 0 + γ.card := by
  have := card_filter_cells h fun _ => True
  simpa using this

/-- The first row of a tableau as a list. -/
def firstRow (T : _root_.SemistandardYoungTableau μ) : List ℕ :=
  (List.range (μ.rowLen 0)).map (T 0)

theorem pairwise_firstRow (T : _root_.SemistandardYoungTableau μ) :
    (firstRow T).Pairwise (· ≤ ·) := by
  rw [firstRow, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun {a b} _ hb hab => ?_
  exact T.row_weak hab (YoungDiagram.mem_iff_lt_rowLen.2 (List.mem_range.1 hb))

theorem count_firstRow (T : _root_.SemistandardYoungTableau μ) (v : ℕ) :
    (firstRow T).count v = ((range (μ.rowLen 0)).filter fun j => T 0 j = v).card := by
  rw [firstRow, ← Multiset.coe_count, ← Multiset.map_coe, Multiset.count_map, Finset.card_def]
  simp only [eq_comm (a := v)]
  rfl

theorem content_eq_count_add (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i)
    (T : _root_.SemistandardYoungTableau μ) (v : ℕ) :
    SemistandardYoungTableau.content T v =
      (firstRow T).count v + (γ.cells.filter fun c => T (c.1 + 1) c.2 = v).card := by
  rw [SemistandardYoungTableau.content_apply, count_firstRow]
  exact card_filter_cells h fun c => T c.1 c.2 = v

theorem one_le_entry_succ (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i)
    (T : _root_.SemistandardYoungTableau μ) {i j : ℕ} (hc : (i, j) ∈ γ) : 1 ≤ T (i + 1) j :=
  (Nat.le_add_left 1 i).trans (SemistandardYoungTableau.le_entry T ((mem_succ_iff h).2 hc))

/-- The tableau that remains when the first row is removed and all letters are lowered by one. -/
def removeFirstRow (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i)
    (T : _root_.SemistandardYoungTableau μ) : _root_.SemistandardYoungTableau γ where
  entry i j := T (i + 1) j - 1
  row_weak' hj hc := Nat.sub_le_sub_right (T.row_weak hj ((mem_succ_iff h).2 hc)) 1
  col_strict' {i₁ i₂ j} hi hc := by
    have h1 := T.col_strict (Nat.succ_lt_succ hi) ((mem_succ_iff h).2 hc)
    have h2 := one_le_entry_succ h T (γ.up_left_mem hi.le le_rfl hc)
    simp only [Nat.succ_eq_add_one] at h1
    omega
  zeros' hc := by rw [T.zeros fun hc' => hc ((mem_succ_iff h).1 hc')]

theorem removeFirstRow_apply (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i)
    (T : _root_.SemistandardYoungTableau μ) (i j : ℕ) :
    removeFirstRow h T i j = T (i + 1) j - 1 := rfl

theorem content_succ (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i)
    (T : _root_.SemistandardYoungTableau μ) (v : ℕ) :
    SemistandardYoungTableau.content T (v + 1) = (firstRow T).count (v + 1) +
      SemistandardYoungTableau.content (removeFirstRow h T) v := by
  rw [content_eq_count_add h, SemistandardYoungTableau.content_apply]
  congr 2
  refine filter_congr fun c hc => ?_
  have := one_le_entry_succ h T (YoungDiagram.mem_cells _ |>.1 hc : (c.1, c.2) ∈ γ)
  rw [removeFirstRow_apply]
  omega

theorem content_zero (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i)
    (T : _root_.SemistandardYoungTableau μ) :
    SemistandardYoungTableau.content T 0 = (firstRow T).count 0 := by
  rw [content_eq_count_add h, Nat.add_eq_left, card_eq_zero, filter_eq_empty_iff]
  intro c hc
  have := one_le_entry_succ h T (YoungDiagram.mem_cells _ |>.1 hc : (c.1, c.2) ∈ γ)
  omega

/-- A tableau is determined by its content and by the tableau without the first row. -/
theorem eq_of_removeFirstRow_eq (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i)
    {T T' : _root_.SemistandardYoungTableau μ}
    (hc : SemistandardYoungTableau.content T = SemistandardYoungTableau.content T')
    (hr : removeFirstRow h T = removeFirstRow h T') : T = T' := by
  have hrow : firstRow T = firstRow T' := by
    refine List.Perm.eq_of_pairwise' (pairwise_firstRow T) (pairwise_firstRow T') ?_
    refine List.perm_iff_count.2 fun v => ?_
    have hv := DFunLike.congr_fun hc v
    rcases v with _ | v
    · rwa [content_zero h, content_zero h] at hv
    · rw [content_succ h, content_succ h, hr] at hv
      omega
  ext i j
  by_cases hij : (i, j) ∈ μ
  · rcases i with _ | i
    · exact List.map_inj_left.1 hrow j (List.mem_range.2 (YoungDiagram.mem_iff_lt_rowLen.1 hij))
    · have h1 := one_le_entry_succ h T ((mem_succ_iff h).1 hij)
      have h2 := one_le_entry_succ h T' ((mem_succ_iff h).1 hij)
      have h3 := congrArg (fun S : _root_.SemistandardYoungTableau γ => S i j) hr
      simp only [removeFirstRow_apply] at h3
      omega
  · rw [T.zeros hij, T'.zeros hij]

/-- The tableau with first row the list `L` above the tableau `S` with all letters raised by one. -/
def addFirstRow (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i) (S : _root_.SemistandardYoungTableau γ)
    (L : List ℕ) (hlen : L.length = μ.rowLen 0) (hsort : L.Pairwise (· ≤ ·))
    (hzero : ∀ j < γ.rowLen 0, L.getD j 0 = 0) : _root_.SemistandardYoungTableau μ where
  entry i j := match i with
    | 0 => L.getD j 0
    | i + 1 => if (i, j) ∈ γ then S i j + 1 else 0
  row_weak' {i j₁ j₂} hj hc := by
    rcases i with _ | i
    · have h2 : j₂ < L.length := by rwa [hlen, ← YoungDiagram.mem_iff_lt_rowLen]
      simp only
      rw [List.getD_eq_getElem _ _ (hj.trans h2), List.getD_eq_getElem _ _ h2]
      exact List.pairwise_iff_getElem.1 hsort _ _ _ _ hj
    · have hc' := (mem_succ_iff h).1 hc
      simp only [hc', γ.up_left_mem le_rfl hj.le hc', ite_true]
      exact Nat.succ_le_succ (S.row_weak hj hc')
  col_strict' {i₁ i₂ j} hi hc := by
    rcases i₂ with _ | i₂
    · omega
    have hc' := (mem_succ_iff h).1 hc
    rcases i₁ with _ | i₁
    · simp only [hc', ite_true]
      rw [hzero j (YoungDiagram.mem_iff_lt_rowLen.1 (γ.up_left_mem (Nat.zero_le _) le_rfl hc'))]
      omega
    · have hi' : i₁ < i₂ := by omega
      simp only [hc', γ.up_left_mem hi'.le le_rfl hc', ite_true]
      exact Nat.succ_lt_succ (S.col_strict hi' hc')
  zeros' {i j} hc := by
    rcases i with _ | i
    · exact List.getD_eq_default _ _ (by
        rw [hlen]; exact not_lt.1 fun hj => hc (YoungDiagram.mem_iff_lt_rowLen.2 hj))
    · exact ite_eq_right fun hc' => hc ((mem_succ_iff h).2 hc')

section AddFirstRow

variable (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i) (S : _root_.SemistandardYoungTableau γ)
  (L : List ℕ) (hlen : L.length = μ.rowLen 0) (hsort : L.Pairwise (· ≤ ·))
  (hzero : ∀ j < γ.rowLen 0, L.getD j 0 = 0)

theorem firstRow_addFirstRow : firstRow (addFirstRow h S L hlen hsort hzero) = L := by
  refine List.ext_getElem (by simp [firstRow, hlen]) fun j h1 h2 => ?_
  simp only [firstRow, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

theorem removeFirstRow_addFirstRow :
    removeFirstRow h (addFirstRow h S L hlen hsort hzero) = S := by
  ext i j
  rw [removeFirstRow_apply]
  change (if (i, j) ∈ γ then S i j + 1 else 0) - 1 = S i j
  split_ifs with hc
  · rfl
  · rw [S.zeros hc]

end AddFirstRow

/-- **Kostka numbers of a shape with a long first row.** Let `γ` be the diagram `μ` without its
first row, and let `w` be a content for `μ` in which the smallest letter occurs at least as often
as the length of the second row of `μ`. Then the tableaux of shape `μ` and content `w` correspond
to the tableaux of shape `γ` whose content is at most `(w 1, w 2, …)`: below the first row the
tableau is arbitrary, and the remaining letters fill the first row in increasing order. -/
theorem diagramKostkaNumber_eq_card (h : ∀ i, μ.rowLen (i + 1) = γ.rowLen i) {w : ℕ → ℕ} {N : ℕ}
    (hw : ∀ i, N ≤ i → w (i + 1) = 0) (hsum : ∑ i ∈ range (N + 1), w i = μ.card)
    (hz : γ.rowLen 0 ≤ w 0) :
    diagramKostkaNumber μ w = Nat.card {S : _root_.SemistandardYoungTableau γ //
      ∀ i, SemistandardYoungTableau.content S i ≤ w (i + 1)} := by
  rw [diagramKostkaNumber_def]
  refine Nat.card_congr (Equiv.ofBijective
    (fun T => ⟨removeFirstRow h T.1, fun i => ?_⟩) ⟨?_, ?_⟩)
  · rw [← congrFun T.2 (i + 1), content_succ h]
    exact Nat.le_add_left _ _
  · rintro ⟨T, hT⟩ ⟨T', hT'⟩ hTT'
    exact Subtype.ext (eq_of_removeFirstRow_eq h (DFunLike.coe_injective (hT.trans hT'.symm))
      (congrArg Subtype.val hTT'))
  rintro ⟨S, hS⟩
  -- the letters of the first row other than the smallest one
  let M : Multiset ℕ := ∑ i ∈ range N,
    Multiset.replicate (w (i + 1) - SemistandardYoungTableau.content S i) (i + 1)
  let L : List ℕ := List.replicate (w 0) 0 ++ M.sort (· ≤ ·)
  have hcountM (v : ℕ) : M.count (v + 1) =
      w (v + 1) - SemistandardYoungTableau.content S v := by
    simp only [M, Multiset.count_sum', Multiset.count_replicate, Nat.add_right_cancel_iff]
    rw [sum_ite_eq']
    split_ifs with hv
    · rfl
    · rw [hw v (by simpa using hv), Nat.zero_sub]
  have hcountM0 : M.count 0 = 0 := by
    simp [M, Multiset.count_sum', Multiset.count_replicate]
  have hsumS : ∑ i ∈ range N, SemistandardYoungTableau.content S i = γ.card := by
    refine SemistandardYoungTableau.sum_content_eq_card fun c hc => ?_
    by_contra hN
    have h0 : SemistandardYoungTableau.content S (S c.1 c.2) = 0 :=
      Nat.le_zero.1 ((hS _).trans_eq (hw _ (not_lt.1 hN)))
    rw [SemistandardYoungTableau.content_apply, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 hc rfl
  have hcardM : M.card + γ.card = ∑ i ∈ range N, w (i + 1) := by
    rw [← hsumS, Multiset.card_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Multiset.card_replicate, Nat.sub_add_cancel (hS i)]
  have hlen : L.length = μ.rowLen 0 := by
    have h1 := card_eq_rowLen_zero_add h
    rw [← hsum, sum_range_succ'] at h1
    simp only [L, List.length_append, List.length_replicate, Multiset.length_sort]
    omega
  have hsort : L.Pairwise (· ≤ ·) := by
    refine List.pairwise_append.2 ⟨by simp [List.pairwise_replicate],
      Multiset.pairwise_sort _ _, ?_⟩
    intro a ha b _
    rw [List.eq_of_mem_replicate ha]
    exact Nat.zero_le b
  have hzero : ∀ j < γ.rowLen 0, L.getD j 0 = 0 := by
    intro j hj
    have hj' : j < (List.replicate (w 0) 0).length := by
      rw [List.length_replicate]
      exact hj.trans_le hz
    rw [List.getD_append _ _ _ _ hj']
    simp
  refine ⟨⟨addFirstRow h S L hlen hsort hzero, funext fun v => ?_⟩,
    Subtype.ext (removeFirstRow_addFirstRow h S L hlen hsort hzero)⟩
  have hL (v : ℕ) : L.count v = (List.replicate (w 0) 0).count v + M.count v := by
    simp only [L, List.count_append]
    rw [← Multiset.coe_count v (M.sort _), Multiset.sort_eq]
  rcases v with _ | v
  · rw [content_zero h, firstRow_addFirstRow, hL, hcountM0]
    simp
  · rw [content_succ h, firstRow_addFirstRow, removeFirstRow_addFirstRow, hL, hcountM,
      List.count_replicate]
    have := hS v
    simp only [beq_iff_eq, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ite_false]
    omega

end FirstRow

end TopComb.GraphAsymptotics
