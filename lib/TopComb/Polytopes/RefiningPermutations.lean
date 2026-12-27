module

public import TopComb.Polytopes.BracketedPartitions
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Permutations that refine an ordered partition

A permutation `σ` of `{0, …, n - 1}` is the ordered partition `ofPerm σ` with the blocks
`σ 0, σ 1, …, σ (n - 1)`. It refines the ordered partition `r` if `ofPerm σ ≤ r`.

* `TopComb.Polytopes.OrderedPartition.exists_ofPerm_le_of_rel`: every ordered partition is refined
  by a permutation, and every relation is a relation of such a permutation.
* `TopComb.Polytopes.OrderedPartition.before`, `TopComb.Polytopes.OrderedPartition.upTo`: the
  numbers of the elements before a block and up to its end.
* `TopComb.Polytopes.letterSegment σ (i, j)`: the letters `σ i, …, σ (j - 1)`. The unions of
  consecutive letters have this form (`exists_letterSegment_eq`), and for the block of `a` the
  numbers `i` and `j` are `before a` and `upTo a` (`letterSegment_block`).
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset

variable {n : ℕ}

/-! ### Permutations that refine an ordered partition -/

namespace OrderedPartition

open Classical in
/-- The number of the elements before the block of `i`. -/
noncomputable def before (r : OrderedPartition n) (i : Fin n) : ℕ :=
  (univ.filter fun j => ¬r.1 i j).card

open Classical in
/-- The number of the elements up to the end of the block of `i`. -/
noncomputable def upTo (r : OrderedPartition n) (i : Fin n) : ℕ :=
  (univ.filter fun j => r.1 j i).card

theorem before_le_iff {r : OrderedPartition n} {i j : Fin n} :
    r.before i ≤ r.before j ↔ r.1 i j := by
  classical
  constructor
  · intro h
    by_contra hij
    refine h.not_gt (card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨j, ?_, ?_⟩))
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact fun hik => hk (r.trans (r.of_not hij) hik)
    · simpa using hij
    · simpa using r.refl j
  · intro h
    refine card_le_card fun k hk => ?_
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact fun hjk => hk (r.trans h hjk)

theorem upTo_le_iff {r : OrderedPartition n} {i j : Fin n} : r.upTo i ≤ r.upTo j ↔ r.1 i j := by
  classical
  constructor
  · intro h
    by_contra hij
    refine h.not_gt (card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨i, ?_, ?_⟩))
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact r.trans hk (r.of_not hij)
    · simpa using r.refl i
    · simpa using hij
  · intro h
    refine card_le_card fun k hk => ?_
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact r.trans hk h

theorem before_add_card_block (r : OrderedPartition n) (i : Fin n) :
    r.before i + (r.block i).card = r.upTo i := by
  classical
  rw [before, upTo, block, ← card_union_of_disjoint]
  · congr 1
    ext j
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact r.of_not h
      · exact h.2
    · intro h
      by_cases hij : r.1 i j
      · exact .inr ⟨hij, h⟩
      · exact .inl hij
  · refine disjoint_left.2 fun j hj hj' => ?_
    simp only [mem_filter, mem_univ, true_and] at hj hj'
    exact hj hj'.1

theorem upTo_le (r : OrderedPartition n) (i : Fin n) : r.upTo i ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The ordered partition of a permutation: the blocks are `σ 0, σ 1, …`. -/
def ofPerm (σ : Equiv.Perm (Fin n)) : OrderedPartition n :=
  ⟨fun i j => σ.symm i ≤ σ.symm j, fun _ _ => le_total _ _, fun _ _ _ h h' => h.trans h'⟩

theorem ofPerm_rel {σ : Equiv.Perm (Fin n)} {i j : Fin n} :
    (ofPerm σ).1 i j ↔ σ.symm i ≤ σ.symm j := Iff.rfl

theorem ofPerm_le_iff {σ : Equiv.Perm (Fin n)} {r : OrderedPartition n} :
    ofPerm σ ≤ r ↔ ∀ p q, p ≤ q → r.1 (σ p) (σ q) := by
  constructor
  · exact fun h p q hpq => h _ _ (by rw [ofPerm_rel]; simpa using hpq)
  · intro h i j hij
    simpa using h _ _ (ofPerm_rel.1 hij)

theorem block_ofPerm (σ : Equiv.Perm (Fin n)) (i : Fin n) : (ofPerm σ).block i = {i} := by
  ext j
  rw [mem_block, mem_singleton, ofPerm_rel, ofPerm_rel, ← le_antisymm_iff,
    σ.symm.injective.eq_iff]
  exact eq_comm

theorem ofPerm_injective : Function.Injective (ofPerm (n := n)) := by
  intro σ τ h
  have h1 : StrictMono fun p => τ.symm (σ p) := by
    refine Monotone.strictMono_of_injective (fun p q hpq => ?_) (τ.symm.injective.comp σ.injective)
    have : (ofPerm σ).1 (σ p) (σ q) := by rw [ofPerm_rel]; simpa using hpq
    rw [h] at this
    exact this
  have h2 := Subsingleton.elim
    (h1.orderIsoOfSurjective _ (τ.symm.surjective.comp σ.surjective)) (.refl _)
  refine Equiv.ext fun p => ?_
  have h3 := congrArg (fun e : Fin n ≃o Fin n => τ (e p)) h2
  simpa using h3

/-- Every ordered partition is refined by a permutation. -/
theorem exists_ofPerm_le (r : OrderedPartition n) : ∃ σ, ofPerm σ ≤ r :=
  ⟨Tuple.sort r.before, ofPerm_le_iff.2 fun _ _ h =>
    before_le_iff.1 (Tuple.monotone_sort r.before h)⟩

/-- Every relation of an ordered partition is a relation of a permutation that refines it. -/
theorem exists_ofPerm_le_of_rel {r : OrderedPartition n} {i j : Fin n} (hij : r.1 i j) :
    ∃ σ, ofPerm σ ≤ r ∧ (ofPerm σ).1 i j := by
  obtain ⟨σ, hσ⟩ := r.exists_ofPerm_le
  by_cases h : (ofPerm σ).1 i j
  · exact ⟨σ, hσ, h⟩
  have hji := (ofPerm σ).of_not h
  have hsw (k : Fin n) : r.1 (Equiv.swap i j k) k ∧ r.1 k (Equiv.swap i j k) := by
    rcases eq_or_ne k i with rfl | hki
    · rw [Equiv.swap_apply_left]
      exact ⟨hσ _ _ hji, hij⟩
    rcases eq_or_ne k j with rfl | hkj
    · rw [Equiv.swap_apply_right]
      exact ⟨hij, hσ _ _ hji⟩
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact ⟨r.refl k, r.refl k⟩
  refine ⟨σ.trans (Equiv.swap i j), ofPerm_le_iff.2 fun p q hpq => ?_, ?_⟩
  · exact r.trans (hsw _).1 (r.trans (ofPerm_le_iff.1 hσ p q hpq) (hsw _).2)
  · rw [ofPerm_rel]
    simpa using ofPerm_rel.1 hji

end OrderedPartition

open OrderedPartition

/-! ### Segments of a permutation -/

/-- The letters `σ i, …, σ (j - 1)` of the chord `(i, j)`. -/
def letterSegment (σ : Equiv.Perm (Fin n)) (p : ℕ × ℕ) : Finset (Fin n) :=
  univ.filter fun k => p.1 ≤ (σ.symm k : ℕ) ∧ (σ.symm k : ℕ) < p.2

theorem mem_letterSegment {σ : Equiv.Perm (Fin n)} {p : ℕ × ℕ} {k : Fin n} :
    k ∈ letterSegment σ p ↔ p.1 ≤ (σ.symm k : ℕ) ∧ (σ.symm k : ℕ) < p.2 := by
  simp [letterSegment]

theorem apply_mem_letterSegment {σ : Equiv.Perm (Fin n)} {p : ℕ × ℕ} {q : Fin n} :
    σ q ∈ letterSegment σ p ↔ p.1 ≤ (q : ℕ) ∧ (q : ℕ) < p.2 := by
  rw [mem_letterSegment, σ.symm_apply_apply]

theorem letterSegment_injective {σ : Equiv.Perm (Fin n)} {p q : ℕ × ℕ} (hp : p.1 < p.2)
    (hp' : p.2 ≤ n) (hq : q.1 < q.2) (hq' : q.2 ≤ n) (h : letterSegment σ p = letterSegment σ q) :
    p = q := by
  have h1 (k : Fin n) : p.1 ≤ (k : ℕ) ∧ (k : ℕ) < p.2 ↔ q.1 ≤ (k : ℕ) ∧ (k : ℕ) < q.2 := by
    rw [← apply_mem_letterSegment (σ := σ), h, apply_mem_letterSegment]
  have h2 := (h1 ⟨p.1, by omega⟩).1 (by simp only; omega)
  have h3 := (h1 ⟨q.1, by omega⟩).2 (by simp only; omega)
  have h4 := (h1 ⟨p.2 - 1, by omega⟩).1 (by simp only; omega)
  have h5 := (h1 ⟨q.2 - 1, by omega⟩).2 (by simp only; omega)
  simp only at h2 h3 h4 h5
  exact Prod.ext (by omega) (by omega)

theorem letterSegment_root (σ : Equiv.Perm (Fin n)) : letterSegment σ (0, n) = univ := by
  ext k
  simp [mem_letterSegment]

theorem isInterval_letterSegment (σ : Equiv.Perm (Fin n)) (p : ℕ × ℕ) :
    (ofPerm σ).IsInterval (letterSegment σ p) := by
  intro i hi k hk j hij hjk
  rw [mem_letterSegment] at hi hk ⊢
  exact ⟨hi.1.trans (Fin.le_def.1 hij), (Fin.le_def.1 hjk).trans_lt hk.2⟩

/-- Every nonempty union of consecutive letters is the set of the letters of a chord or of a side of
the polygon. -/
theorem exists_letterSegment_eq {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : (ofPerm σ).IsInterval S) (hne : S.Nonempty) :
    ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2 ≤ n ∧ letterSegment σ p = S := by
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image σ.symm hne
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image σ.symm hne
  have hab : (σ.symm a : ℕ) ≤ σ.symm b := Fin.le_def.1 (hmin b hb)
  refine ⟨((σ.symm a : ℕ), (σ.symm b : ℕ) + 1), by simp only; omega, (σ.symm b).2, ?_⟩
  ext k
  rw [mem_letterSegment]
  constructor
  · rintro ⟨h1, h2⟩
    exact h a ha b hb k (Fin.le_def.2 h1) (Fin.le_def.2 (Nat.lt_succ_iff.1 h2))
  · exact fun hk => ⟨Fin.le_def.1 (hmin k hk), Nat.lt_succ_iff.2 (Fin.le_def.1 (hmax k hk))⟩

/-- The block of `σ p` has the letters from `before` to `upTo` if `σ` refines the partition. -/
theorem letterSegment_block {σ : Equiv.Perm (Fin n)} {r : OrderedPartition n} (h : ofPerm σ ≤ r)
    (i : Fin n) : letterSegment σ (r.before i, r.upTo i) = r.block i := by
  classical
  obtain ⟨p, h1, h2, h3⟩ := exists_letterSegment_eq ((r.isInterval_block i).mono h)
    ⟨i, r.self_mem_block i⟩
  have hcard (m : ℕ) (hm : m ≤ n) : (univ.filter fun k => (σ.symm k : ℕ) < m).card = m := by
    have : (univ.filter fun k => (σ.symm k : ℕ) < m) =
        (univ.filter fun q : Fin n => (q : ℕ) < m).map σ.toEmbedding := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_, h, σ.apply_symm_apply k⟩, by rintro ⟨q, hq, rfl⟩; simpa using hq⟩
    rw [this, card_map, Fin.card_filter_val_lt, min_eq_right hm]
  have hmem (q : Fin n) : σ q ∈ r.block i ↔ p.1 ≤ (q : ℕ) ∧ (q : ℕ) < p.2 := by
    rw [← h3, apply_mem_letterSegment]
  -- elements before the first letter of the block, and up to the last one
  have hb : r.before i = p.1 := by
    rw [← hcard p.1 (by omega), before]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and]
    have h4 := mem_block.1 ((hmem ⟨p.1, by omega⟩).2 ⟨le_rfl, h1⟩)
    constructor
    · intro hik
      by_contra hcon
      refine hik (r.trans h4.1 (h _ _ ?_))
      rw [ofPerm_rel, σ.symm_apply_apply]
      exact Fin.le_def.2 (not_lt.1 hcon)
    · intro hk hik
      have h5 : k ∈ r.block i := mem_block.2 ⟨hik, r.trans (h _ _ (by
        rw [ofPerm_rel, σ.symm_apply_apply]
        exact Fin.le_def.2 hk.le)) h4.2⟩
      rw [← h3, mem_letterSegment] at h5
      omega
  have hc : r.upTo i = p.2 := by
    rw [← hcard p.2 h2, upTo]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and]
    have h4 := mem_block.1 ((hmem ⟨p.2 - 1, by omega⟩).2 ⟨by simp only; omega, by simp only; omega⟩)
    constructor
    · intro hik
      by_contra hcon
      have h5 : k ∈ r.block i := mem_block.2 ⟨r.trans h4.1 (h _ _ (by
        rw [ofPerm_rel, σ.symm_apply_apply]
        exact Fin.le_def.2 (by simp only; omega))), hik⟩
      rw [← h3, mem_letterSegment] at h5
      omega
    · intro hk
      refine r.trans (h _ _ ?_) h4.2
      rw [ofPerm_rel, σ.symm_apply_apply]
      exact Fin.le_def.2 (by simp only; omega)
  rw [hb, hc, ← h3]

end TopComb.Polytopes
