module

public import TopComb.GraphAsymptotics.PaddedPartition

/-!
# Kostka numbers of padded partitions

For partitions `γ` of `m` and `β` of `n`, the Kostka number of the padded partitions `γ[k]`, `β[k]`
does not depend on `k` for `k ≥ 2m` and `k ≥ 2n`: it is the number `stableKostka γ β` of
semistandard tableaux of shape `γ` whose content is at most `β`. This number is the Kostka number
of `γ` and `β` for `m = n`, and it is zero for `m > n`. The matrix of these numbers for all
partitions of numbers up to `n` is unitriangular; `kostkaInverse` is its inverse, a matrix of
integers.

The triangularity is proved with the weight of a diagram, the sum of `i + 1` over the row indices
`i` of all cells: the letters of a tableau of shape `γ` are at least the row indices, so the weight
of `γ` is at most the weight of `β`, with equality only for `γ = β`.

## Main definitions

* `TopComb.GraphAsymptotics.stableKostka`: the number of tableaux of shape `γ` with content at most
  `β`.
* `TopComb.GraphAsymptotics.SmallPartition`: the partitions of the numbers `m ≤ n`.
* `TopComb.GraphAsymptotics.kostkaInverse`: the inverse matrix.

## Main results

* `TopComb.GraphAsymptotics.kostkaNumber_padPartition`: the Kostka numbers of padded partitions.
* `TopComb.GraphAsymptotics.stableKostka_eq_kostkaNumber`,
  `TopComb.GraphAsymptotics.stableKostka_eq_zero_of_lt`: the values for `m = n` and `m > n`.
* `TopComb.GraphAsymptotics.sum_stableKostka_mul_kostkaInverse`,
  `TopComb.GraphAsymptotics.sum_kostkaNumber_mul_kostkaInverse`: the inverse matrix, and its block
  for the partitions of `n`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 4 and 5.
-/

@[expose] public section

noncomputable section

open TauCeti Finset

namespace TopComb.GraphAsymptotics

variable {m n k : ℕ}

/-! ### Stable Kostka numbers -/

/-- The number of semistandard tableaux of shape `γ` in which the letter `i` occurs at most `β_i`
times. It is the Kostka number of `γ[k]` and `β[k]` for all large `k`. -/
def stableKostka (γ : m.Partition) (β : n.Partition) : ℕ :=
  Nat.card {S : _root_.SemistandardYoungTableau (YoungDiagram.ofPartition γ) //
    ∀ i, SemistandardYoungTableau.content S i ≤ (YoungDiagram.ofPartition β).rowLen i}

theorem rowLen_eq_zero_of_card_le (D : YoungDiagram) {i : ℕ} (h : D.card ≤ i) :
    D.rowLen i = 0 := by
  by_contra h0
  have h1 := YoungDiagram.sum_range_rowLen_eq_card_filter_fst D (i + 1)
  have h2 : (D.cells.filter fun c => c.1 < i + 1).card ≤ D.card := card_filter_le _ _
  have h3 : i + 1 ≤ ∑ j ∈ range (i + 1), D.rowLen j := by
    calc i + 1 = ∑ _j ∈ range (i + 1), 1 := by simp
      _ ≤ _ := sum_le_sum fun j hj => by
        have := D.rowLen_anti j i (by simpa [Nat.lt_succ_iff] using hj)
        omega
  omega

theorem sum_range_rowLen (D : YoungDiagram) {N : ℕ} (h : D.card ≤ N) :
    ∑ i ∈ range N, D.rowLen i = D.card := by
  rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst, filter_true_of_mem]
  intro c hc
  by_contra hN
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_cells _ |>.1 hc : (c.1, c.2) ∈ D)
  rw [rowLen_eq_zero_of_card_le D (h.trans (not_lt.1 hN))] at h1
  exact absurd h1 (Nat.not_lt_zero _)

theorem rowLen_zero_ofPartition_le (l : n.Partition) :
    (YoungDiagram.ofPartition l).rowLen 0 ≤ n := by
  have h := sum_range_rowLen (YoungDiagram.ofPartition l) (Nat.le_succ _)
  rw [sum_range_succ', YoungDiagram.card_ofPartition] at h
  omega

/-- **Stability of the Kostka numbers.** For `k ≥ 2m` and `k ≥ 2n` the Kostka number of the padded
partitions `γ[k]` and `β[k]` is `stableKostka γ β`. -/
theorem kostkaNumber_padPartition (γ : m.Partition) (β : n.Partition) (hm : 2 * m ≤ k)
    (hn : 2 * n ≤ k) : kostkaNumber (padPartition γ k (by omega)) (padPartition β k (by omega)) =
      stableKostka γ β := by
  have hγ := add_le_of_mem_parts γ hm
  have hβ := add_le_of_mem_parts β hn
  rw [kostkaNumber_def, diagramKostkaNumber_eq_card (γ := YoungDiagram.ofPartition γ) (N := k)
    (rowLen_padPartition_succ γ _ hγ)]
  · simp only [rowLen_padPartition_succ β _ hβ, stableKostka]
  · intro i hi
    exact rowLen_eq_zero_of_card_le _ (by rw [YoungDiagram.card_ofPartition]; omega)
  · rw [sum_range_rowLen _ (by rw [YoungDiagram.card_ofPartition]; omega),
      YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  · rw [rowLen_padPartition_zero β _ hβ]
    have := rowLen_zero_ofPartition_le γ
    omega

theorem sum_range_content (D : YoungDiagram) (S : _root_.SemistandardYoungTableau D) {w : ℕ → ℕ}
    {N : ℕ} (hS : ∀ i, SemistandardYoungTableau.content S i ≤ w i) (hw : ∀ i, N ≤ i → w i = 0) :
    ∑ i ∈ range N, SemistandardYoungTableau.content S i = D.card := by
  refine SemistandardYoungTableau.sum_content_eq_card fun c hc => ?_
  by_contra hN
  have h0 := Nat.le_zero.1 ((hS _).trans_eq (hw _ (not_lt.1 hN)))
  rw [SemistandardYoungTableau.content_apply, card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 hc rfl

theorem exists_of_stableKostka_ne_zero {γ : m.Partition} {β : n.Partition}
    (h : stableKostka γ β ≠ 0) :
    ∃ S : _root_.SemistandardYoungTableau (YoungDiagram.ofPartition γ),
      ∀ i, SemistandardYoungTableau.content S i ≤ (YoungDiagram.ofPartition β).rowLen i :=
  let ⟨S⟩ := (Nat.card_ne_zero.1 h).1
  ⟨S.1, S.2⟩

/-- A partition of a larger number has no tableau with content at most `β`. -/
theorem stableKostka_eq_zero_of_lt (γ : m.Partition) (β : n.Partition) (h : n < m) :
    stableKostka γ β = 0 := by
  by_contra h0
  obtain ⟨S, hS⟩ := exists_of_stableKostka_ne_zero h0
  have hw (i : ℕ) (hi : n ≤ i) : (YoungDiagram.ofPartition β).rowLen i = 0 :=
    rowLen_eq_zero_of_card_le _ (by rwa [YoungDiagram.card_ofPartition])
  have h1 := sum_range_content _ S hS hw
  have h2 := sum_range_rowLen (YoungDiagram.ofPartition β) (YoungDiagram.card_ofPartition β).le
  have h3 := sum_le_sum fun i (_ : i ∈ range n) => hS i
  rw [h1, h2, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at h3
  omega

/-- For partitions of the same number a content that is at most `β` is equal to `β`. -/
theorem content_eq_rowLen_of_le {γ β : n.Partition}
    {S : _root_.SemistandardYoungTableau (YoungDiagram.ofPartition γ)}
    (hS : ∀ i, SemistandardYoungTableau.content S i ≤ (YoungDiagram.ofPartition β).rowLen i) :
    ⇑(SemistandardYoungTableau.content S) = (YoungDiagram.ofPartition β).rowLen := by
  have hw (i : ℕ) (hi : n ≤ i) : (YoungDiagram.ofPartition β).rowLen i = 0 :=
    rowLen_eq_zero_of_card_le _ (by rwa [YoungDiagram.card_ofPartition])
  have h1 := sum_range_content _ S hS hw
  have h2 := sum_range_rowLen (YoungDiagram.ofPartition β) (YoungDiagram.card_ofPartition β).le
  rw [YoungDiagram.card_ofPartition] at h1 h2
  have h3 := (sum_eq_sum_iff_of_le fun i (_ : i ∈ range n) => hS i).1 (h1.trans h2.symm)
  funext i
  rcases lt_or_ge i n with hi | hi
  · exact h3 i (mem_range.2 hi)
  · exact Nat.le_antisymm (hS i) (by rw [hw i hi]; exact Nat.zero_le _)

/-- For partitions of the same number, `stableKostka` is the Kostka number. -/
theorem stableKostka_eq_kostkaNumber (γ β : n.Partition) :
    stableKostka γ β = kostkaNumber γ β := by
  rw [kostkaNumber_def, diagramKostkaNumber_def, stableKostka]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun S =>
    ⟨content_eq_rowLen_of_le, fun h i => (congrFun h i).le⟩)

@[simp]
theorem stableKostka_self (β : n.Partition) : stableKostka β β = 1 := by
  rw [stableKostka_eq_kostkaNumber, kostkaNumber_self]

/-! ### Triangularity -/

/-- The partitions of the numbers `m ≤ n`. -/
abbrev SmallPartition (n : ℕ) : Type := Σ m : Fin (n + 1), (m : ℕ).Partition

/-- The sum of `i + 1` over the row indices `i` of the cells of a diagram. -/
def rowWeight (D : YoungDiagram) : ℕ := ∑ c ∈ D.cells, (c.1 + 1)

theorem sum_cells_eq_sum_content {D : YoungDiagram} (S : _root_.SemistandardYoungTableau D)
    {N : ℕ} (hN : ∀ c ∈ D.cells, S c.1 c.2 < N) : ∑ c ∈ D.cells, (S c.1 c.2 + 1) =
      ∑ i ∈ range N, (i + 1) * SemistandardYoungTableau.content S i := by
  rw [← sum_fiberwise_of_maps_to (g := fun c => S c.1 c.2) fun c hc => mem_range.2 (hN c hc)]
  refine sum_congr rfl fun i _ => ?_
  rw [SemistandardYoungTableau.content_apply, sum_congr rfl fun c hc => by
    rw [(mem_filter.1 hc).2], sum_const, smul_eq_mul, mul_comm]

/-- **Triangularity.** If there is a tableau of shape `γ` with content at most `β`, then `γ` has a
smaller weight than `β` unless the diagrams are equal. -/
theorem rowWeight_lt_or_eq {D E : YoungDiagram} (S : _root_.SemistandardYoungTableau D)
    (hS : ∀ i, SemistandardYoungTableau.content S i ≤ E.rowLen i) :
    rowWeight D < rowWeight E ∨ D = E := by
  have hw (i : ℕ) (hi : E.card ≤ i) : E.rowLen i = 0 := rowLen_eq_zero_of_card_le E hi
  have hentry (c) (hc : c ∈ D.cells) : S c.1 c.2 < E.card := by
    by_contra hN
    have h0 := Nat.le_zero.1 ((hS _).trans_eq (hw _ (not_lt.1 hN)))
    rw [SemistandardYoungTableau.content_apply, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 hc rfl
  have hrow (c) (hc : c ∈ D.cells) : c.1 + 1 ≤ S c.1 c.2 + 1 :=
    Nat.succ_le_succ (SemistandardYoungTableau.le_entry S (YoungDiagram.mem_cells _ |>.1 hc))
  have h1 : rowWeight D ≤ ∑ c ∈ D.cells, (S c.1 c.2 + 1) := sum_le_sum hrow
  have hE : rowWeight E = ∑ i ∈ range E.card, (i + 1) * E.rowLen i := by
    have h := sum_cells_eq_sum_content (_root_.SemistandardYoungTableau.highestWeight E)
      (N := E.card) fun c hc => by
        rw [_root_.SemistandardYoungTableau.highestWeight_apply]
        have hc' := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_cells _ |>.1 hc :
          (c.1, c.2) ∈ E)
        split_ifs
        · by_contra hN
          rw [hw _ (not_lt.1 hN)] at hc'
          exact absurd hc' (Nat.not_lt_zero _)
        · exact Nat.pos_of_ne_zero fun h0 => by
            rw [hw _ (h0.trans_le (Nat.zero_le _))] at hc'
            exact absurd hc' (Nat.not_lt_zero _)
    simp only [SemistandardYoungTableau.content_highestWeight] at h
    rw [← h]
    refine sum_congr rfl fun c hc => ?_
    rw [_root_.SemistandardYoungTableau.highestWeight_apply,
      ite_eq_left (YoungDiagram.mem_cells _ |>.1 hc : (c.1, c.2) ∈ E)]
  have hle : ∀ i ∈ range E.card, (i + 1) * SemistandardYoungTableau.content S i ≤
      (i + 1) * E.rowLen i := fun i _ => Nat.mul_le_mul_left _ (hS i)
  have h2 : ∑ c ∈ D.cells, (S c.1 c.2 + 1) ≤ rowWeight E := by
    rw [hE, sum_cells_eq_sum_content S hentry]
    exact sum_le_sum hle
  rcases (h1.trans h2).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  refine Or.inr (youngDiagram_ext_rowLen fun i => ?_)
  -- equality holds for every cell and for every letter
  have h3 := (sum_eq_sum_iff_of_le hrow).1 (h1.antisymm (h2.trans_eq heq.symm))
  have h4 : ∑ i ∈ range E.card, (i + 1) * SemistandardYoungTableau.content S i =
      ∑ i ∈ range E.card, (i + 1) * E.rowLen i := by
    rw [← sum_cells_eq_sum_content S hentry, ← hE]
    exact h2.antisymm (heq.symm.trans_le h1)
  have h5 : SemistandardYoungTableau.content S i = E.rowLen i := by
    rcases lt_or_ge i E.card with hi | hi
    · exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i)
        ((sum_eq_sum_iff_of_le hle).1 h4 i (mem_range.2 hi))
    · exact Nat.le_antisymm (hS i) (by rw [hw i hi]; exact Nat.zero_le _)
  rw [← h5, SemistandardYoungTableau.content_apply, YoungDiagram.rowLen_eq_card, YoungDiagram.row]
  refine congrArg card (filter_congr fun c hc => ?_)
  have := h3 c hc
  omega

theorem rowWeight_lt_of_stableKostka_ne_zero {γ β : SmallPartition n}
    (h : stableKostka γ.2 β.2 ≠ 0) (hne : γ ≠ β) :
    rowWeight (YoungDiagram.ofPartition γ.2) < rowWeight (YoungDiagram.ofPartition β.2) := by
  obtain ⟨S, hS⟩ := exists_of_stableKostka_ne_zero h
  refine (rowWeight_lt_or_eq S hS).resolve_right fun heq => hne ?_
  obtain ⟨⟨a, ha⟩, γ⟩ := γ
  obtain ⟨⟨b, hb⟩, β⟩ := β
  have hab : a = b := by
    have h1 := congrArg YoungDiagram.card heq
    rwa [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at h1
  subst hab
  exact congrArg _ (YoungDiagram.ofPartition_injective heq)

/-- The matrix of the numbers `stableKostka γ β` has an inverse with integer entries. -/
theorem exists_kostkaInverse (l : SmallPartition n) : ∃ w : SmallPartition n → ℤ,
    ∀ γ : SmallPartition n, ∑ β, (stableKostka γ.2 β.2 : ℤ) * w β = if γ = l then 1 else 0 := by
  induction hN : rowWeight (YoungDiagram.ofPartition l.2) using Nat.strong_induction_on
    generalizing l with
  | _ N ih =>
  subst hN
  have hex (δ : SmallPartition n) : ∃ w : SmallPartition n → ℤ, stableKostka δ.2 l.2 ≠ 0 → δ ≠ l →
      ∀ γ : SmallPartition n,
        ∑ β, (stableKostka γ.2 β.2 : ℤ) * w β = if γ = δ then 1 else 0 := by
    by_cases h : stableKostka δ.2 l.2 ≠ 0 ∧ δ ≠ l
    · obtain ⟨w, hw⟩ := ih _ (rowWeight_lt_of_stableKostka_ne_zero h.1 h.2) δ rfl
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using hex
  refine ⟨fun β => (if β = l then 1 else 0) -
    ∑ δ ∈ univ.erase l, (stableKostka δ.2 l.2 : ℤ) * w δ β, fun γ => ?_⟩
  have h1 : ∑ β, (stableKostka γ.2 β.2 : ℤ) *
      ∑ δ ∈ univ.erase l, (stableKostka δ.2 l.2 : ℤ) * w δ β =
        ∑ δ ∈ univ.erase l, if γ = δ then (stableKostka δ.2 l.2 : ℤ) else 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun δ hδ => ?_
    by_cases h0 : stableKostka δ.2 l.2 = 0
    · simp [h0]
    · simp_rw [mul_left_comm _ (stableKostka δ.2 l.2 : ℤ)]
      rw [← mul_sum, hw δ h0 (ne_of_mem_erase hδ) γ]
      split_ifs <;> simp
  simp_rw [mul_sub]
  rw [sum_sub_distrib, h1, sum_ite_eq]
  by_cases hγ : γ = l
  · subst hγ
    simp
  · simp [hγ]

/-- The inverse of the matrix `stableKostka γ β` for the partitions `γ`, `β` of numbers `m ≤ n`. The
entry at `(β, l)` is `kostkaInverse l β`. -/
def kostkaInverse (l β : SmallPartition n) : ℤ := (exists_kostkaInverse l).choose β

/-- `kostkaInverse` is the inverse of the matrix of stable Kostka numbers. -/
theorem sum_stableKostka_mul_kostkaInverse (γ l : SmallPartition n) :
    ∑ β, (stableKostka γ.2 β.2 : ℤ) * kostkaInverse l β = if γ = l then 1 else 0 :=
  (exists_kostkaInverse l).choose_spec γ

/-- A partition of `n` as an element of `SmallPartition n`. -/
def topPartition (l : n.Partition) : SmallPartition n := ⟨Fin.last n, l⟩

theorem topPartition_injective : Function.Injective (topPartition (n := n)) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj h).2

/-- The block of the inverse matrix for the partitions of `n` is the inverse of the matrix of the
Kostka numbers. -/
theorem sum_kostkaNumber_mul_kostkaInverse (γ l : n.Partition) :
    ∑ β : n.Partition, (kostkaNumber γ β : ℤ) * kostkaInverse (topPartition l) (topPartition β) =
      if γ = l then 1 else 0 := by
  have h := sum_stableKostka_mul_kostkaInverse (topPartition γ) (topPartition l)
  rw [Fintype.sum_sigma, Fin.sum_univ_castSucc, sum_eq_zero, zero_add] at h
  · simp only [topPartition_injective.eq_iff] at h
    rw [← h]
    exact sum_congr rfl fun β _ => by rw [← stableKostka_eq_kostkaNumber]; rfl
  · intro i _
    refine sum_eq_zero fun β _ => ?_
    rw [stableKostka_eq_zero_of_lt _ _ (by simp [topPartition]), Nat.cast_zero, zero_mul]

end TopComb.GraphAsymptotics
