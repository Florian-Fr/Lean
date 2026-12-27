module

public import TopComb.Polytopes.RefiningPermutations
public import TopComb.Subdivisions.DiagonalExchange

/-!
# Completely bracketed permutations

A permutation `σ` of `{0, …, n - 1}` and a binary tree `t` with `n - 1` nodes give a completely
bracketed permutation: the product of the letters `σ 0, σ 1, …, σ (n - 1)`, where the brackets are
given by the chords of the triangulation of the `(n + 1)`-gon that belongs to `t`. The chord
`(i, j)` encloses the letters `σ i, …, σ (j - 1)`.

* `TopComb.Polytopes.bracketedPermutation σ t ht`: this element of `BracketedPartition n`.
* `TopComb.Polytopes.bracketedPermutation_le_iff`: it is below `A` if and only if `σ` refines the
  ordered partition of `A`, and the chords of the blocks and brackets of `A` are chords of `t`.
* `TopComb.Polytopes.exists_bracketedPermutation_le`: there is one below every element.
* `TopComb.Polytopes.le_of_forall_bracketedPermutation`: **an element is determined by the
  completely bracketed permutations below it.**
* `TopComb.Polytopes.isMin_iff_exists_bracketedPermutation`: they are the minimal elements.
* `TopComb.Polytopes.ncard_isMin_bracketedPartition`: their number is `n!` times a Catalan number.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Definition 9.13 and Example 9.14.
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset OrderedPartition

variable {n : ℕ}

/-! ### Completely bracketed permutations -/

/-- The **completely bracketed permutation** of a permutation `σ` and a binary tree with `n - 1`
nodes: the blocks are the letters `σ 0, …, σ (n - 1)`, and the brackets are the sets of the letters
of the chords of the tree, except for the root. -/
def bracketedPermutation (σ : Equiv.Perm (Fin n)) (t : BinaryTree Unit) (ht : t.numNodes + 1 = n) :
    BracketedPartition n where
  partition := ofPerm σ
  brackets := ((chords t 0).erase (0, n)).image (letterSegment σ)
  isInterval S hS := by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hS
    exact isInterval_letterSegment σ p
  exists_not S hS := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hS
    have h := (isChordSet_chords t 0).1.le p (mem_of_mem_erase hp)
    refine ⟨σ ⟨p.1 + 1, by omega⟩, apply_mem_letterSegment.2 ⟨by simp only; omega,
      by simp only; omega⟩, σ ⟨p.1, by omega⟩, apply_mem_letterSegment.2 ⟨le_rfl,
      by simp only; omega⟩, ?_⟩
    rw [ofPerm_rel, σ.symm_apply_apply, σ.symm_apply_apply, not_le, Fin.lt_def]
    exact Nat.lt_succ_self _
  ne_univ S hS := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hS
    have h := (isChordSet_chords t 0).1.le p (mem_of_mem_erase hp)
    rw [← letterSegment_root σ]
    exact fun h' => ne_of_mem_erase hp
      (letterSegment_injective (by omega) (by omega) (by simp only; omega) le_rfl h')
  nested S hS T hT := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hS
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hT
    have h1 := (isChordSet_chords t 0).1.noncrossing p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
    have h2 := (isChordSet_chords t 0).1.noncrossing q (mem_of_mem_erase hq) p (mem_of_mem_erase hp)
    unfold Crosses at h1 h2
    have h3 : (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∨ p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by omega
    rcases h3 with h3 | h3 | h3
    · refine .inl fun k hk => ?_
      rw [mem_letterSegment] at hk ⊢
      omega
    · refine .inr (.inl fun k hk => ?_)
      rw [mem_letterSegment] at hk ⊢
      omega
    · refine .inr (.inr (disjoint_left.2 fun k hk hk' => ?_))
      rw [mem_letterSegment] at hk hk'
      omega

namespace BracketedPartition

variable {A B : BracketedPartition n} {S T : Finset (Fin n)}

/-- The **factors** of a bracketed partition: its blocks and the contents of its brackets. -/
def IsFactor (A : BracketedPartition n) (S : Finset (Fin n)) : Prop :=
  S ∈ A.brackets ∨ ∃ i, S = A.partition.block i

theorem IsFactor.isInterval (h : A.IsFactor S) : A.partition.IsInterval S := by
  rcases h with h | ⟨i, rfl⟩
  · exact A.isInterval S h
  · exact A.partition.isInterval_block i

theorem IsFactor.nonempty (h : A.IsFactor S) : S.Nonempty := by
  rcases h with h | ⟨i, rfl⟩
  · obtain ⟨i, hi, -⟩ := A.exists_not S h
    exact ⟨i, hi⟩
  · exact ⟨i, A.partition.self_mem_block i⟩

/-- Two factors are nested or disjoint. -/
theorem IsFactor.nested (hS : A.IsFactor S) (hT : A.IsFactor T) :
    S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
  have key {S : Finset (Fin n)} (hS : A.IsFactor S) (i : Fin n) :
      A.partition.block i ⊆ S ∨ Disjoint S (A.partition.block i) := by
    by_cases hd : Disjoint S (A.partition.block i)
    · exact .inr hd
    · obtain ⟨k, hk, hk'⟩ := not_disjoint_iff.1 hd
      rw [← block_eq_of_mem hk']
      exact .inl (hS.isInterval.block_subset hk)
  rcases hT with hT' | ⟨j, rfl⟩
  · rcases hS with hS' | ⟨i, rfl⟩
    · exact A.nested S hS' T hT'
    · exact (key (.inl hT') i).imp_right fun h => .inr h.symm
  · exact .inr (key hS j)

open Classical in
/-- The chords of the polygon whose letters with respect to `σ` form a factor of `A`. -/
noncomputable def factorChords (σ : Equiv.Perm (Fin n)) (A : BracketedPartition n) :
    Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 + 2 ≤ p.2 ∧ A.IsFactor (letterSegment σ p)

theorem mem_factorChords {σ : Equiv.Perm (Fin n)} {p : ℕ × ℕ} :
    p ∈ factorChords σ A ↔ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n ∧ A.IsFactor (letterSegment σ p) := by
  simp only [factorChords, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h3⟩

theorem isChordSet_factorChords (σ : Equiv.Perm (Fin n)) (A : BracketedPartition n) :
    IsChordSet 0 n (factorChords σ A) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · have := mem_factorChords.1 hp
    omega
  · obtain ⟨h1, h2, h3⟩ := mem_factorChords.1 hp
    obtain ⟨h4, h5, h6⟩ := mem_factorChords.1 hq
    unfold Crosses at hpq
    rcases h3.nested h6 with h | h | h
    · have := h (apply_mem_letterSegment (σ := σ) (q := ⟨p.1, by omega⟩).2
        ⟨le_rfl, by simp only; omega⟩)
      rw [apply_mem_letterSegment] at this
      simp only at this
      omega
    · have := h (apply_mem_letterSegment (σ := σ) (q := ⟨p.2, by omega⟩).2
        ⟨by simp only; omega, by simp only; omega⟩)
      rw [apply_mem_letterSegment] at this
      simp only at this
      omega
    · exact disjoint_left.1 h (apply_mem_letterSegment (σ := σ) (q := ⟨q.1, by omega⟩).2
        ⟨by simp only; omega, by simp only; omega⟩)
        (apply_mem_letterSegment.2 ⟨le_rfl, by simp only; omega⟩)

end BracketedPartition

open BracketedPartition

/-- **The completely bracketed permutations below an element** `A`: the permutation refines the
ordered partition, and the chords of the factors of `A` are chords of the tree. -/
theorem bracketedPermutation_le_iff {σ : Equiv.Perm (Fin n)} {t : BinaryTree Unit}
    {ht : t.numNodes + 1 = n} {A : BracketedPartition n} :
    bracketedPermutation σ t ht ≤ A ↔ ofPerm σ ≤ A.partition ∧ factorChords σ A ⊆ chords t 0 := by
  have hroot (h : 2 ≤ n) : (0, n) ∈ chords t 0 := by
    have := root_mem_chords (t := t) (by omega) 0
    rwa [zero_add, ht] at this
  constructor
  · intro h
    refine ⟨h.1, fun p hp => ?_⟩
    obtain ⟨h1, h2, h3⟩ := mem_factorChords.1 hp
    have hmem (h4 : letterSegment σ p ∈ (bracketedPermutation σ t ht).brackets) :
        p ∈ chords t 0 := by
      obtain ⟨q, hq, hqp⟩ := mem_image.1 h4
      have h5 := (isChordSet_chords t 0).1.le q (mem_of_mem_erase hq)
      rw [← letterSegment_injective (by omega) (by omega) (by omega) h2 hqp]
      exact mem_of_mem_erase hq
    rcases h3 with h3 | ⟨i, h3⟩
    · exact hmem (h.2.1 h3)
    · rcases h.2.2 i with h4 | h4 | h4
      · rw [← h3] at h4
        have h5 : letterSegment σ p = {i} := h4.trans (block_ofPerm σ i)
        have h6 := (h5 ▸ apply_mem_letterSegment (σ := σ) (p := p) (q := ⟨p.1, by omega⟩)).2
          ⟨le_rfl, by simp only; omega⟩
        have h7 := (h5 ▸ apply_mem_letterSegment (σ := σ) (p := p) (q := ⟨p.1 + 1, by omega⟩)).2
          ⟨by simp only; omega, by simp only; omega⟩
        rw [mem_singleton] at h6 h7
        have := congrArg Fin.val (σ.injective (h6.trans h7.symm))
        simp only at this
        omega
      · exact hmem (h3 ▸ h4)
      · rw [← h3, ← letterSegment_root σ] at h4
        rw [letterSegment_injective (by omega) h2 (by simp only; omega) le_rfl h4]
        exact hroot (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun S hS => ?_, fun i => ?_⟩
    · obtain ⟨p, h3, h4, h5⟩ := exists_letterSegment_eq ((A.isInterval S hS).mono h1)
        (IsFactor.nonempty (.inl hS))
      obtain ⟨a, ha, b, hb, hab⟩ := A.exists_not S hS
      rw [← h5, mem_letterSegment] at ha hb
      have h6 : (σ.symm a : ℕ) ≠ σ.symm b := fun h => hab (by
        rw [σ.symm.injective (Fin.ext h)]
        exact A.partition.refl b)
      refine mem_image.2 ⟨p, mem_erase.2 ⟨?_, h2 (mem_factorChords.2 ⟨by omega, h4,
        h5 ▸ .inl hS⟩)⟩, h5⟩
      rintro rfl
      exact A.ne_univ S hS (h5.symm.trans (letterSegment_root σ))
    · obtain ⟨p, h3, h4, h5⟩ := exists_letterSegment_eq ((A.partition.isInterval_block i).mono h1)
        ⟨i, A.partition.self_mem_block i⟩
      have hi := A.partition.self_mem_block i
      rw [← h5, mem_letterSegment] at hi
      by_cases h6 : p.2 = p.1 + 1
      · refine .inl (h5.symm.trans (Eq.trans ?_ (block_ofPerm σ i).symm))
        ext k
        rw [mem_letterSegment, mem_singleton]
        constructor
        · exact fun hk => σ.symm.injective (Fin.ext (by omega))
        · rintro rfl
          exact hi
      · by_cases h7 : p = (0, n)
        · exact .inr (.inr (by rw [← h5, h7, letterSegment_root]))
        · exact .inr (.inl (mem_image.2 ⟨p, mem_erase.2 ⟨h7, h2 (mem_factorChords.2
            ⟨by omega, h4, .inr ⟨i, h5⟩⟩)⟩, h5⟩))

/-- Every permutation that refines the ordered partition of `A` has a bracketing below `A`. -/
theorem exists_bracketedPermutation_le_of_ofPerm_le (hn : 0 < n) {A : BracketedPartition n}
    {σ : Equiv.Perm (Fin n)} (hσ : ofPerm σ ≤ A.partition) :
    ∃ t ht, bracketedPermutation σ t ht ≤ A := by
  obtain ⟨t, ht, h⟩ := (isChordSet_factorChords σ A).exists_subset_chords hn
  exact ⟨t, by omega, bracketedPermutation_le_iff.2 ⟨hσ, h⟩⟩

/-- **There is a completely bracketed permutation below every element.** -/
theorem exists_bracketedPermutation_le (hn : 0 < n) (A : BracketedPartition n) :
    ∃ σ t ht, bracketedPermutation σ t ht ≤ A := by
  obtain ⟨σ, hσ⟩ := A.partition.exists_ofPerm_le
  exact ⟨σ, exists_bracketedPermutation_le_of_ofPerm_le hn hσ⟩

/-- **An element is determined by the completely bracketed permutations below it.** -/
theorem le_of_forall_bracketedPermutation (hn : 0 < n) {A B : BracketedPartition n}
    (h : ∀ σ t ht, bracketedPermutation σ t ht ≤ A → bracketedPermutation σ t ht ≤ B) : A ≤ B := by
  have h1 : A.partition ≤ B.partition := by
    intro i j hij
    obtain ⟨σ, hσ, hσij⟩ := exists_ofPerm_le_of_rel hij
    obtain ⟨t, ht, hA⟩ := exists_bracketedPermutation_le_of_ofPerm_le hn hσ
    exact (h σ t ht hA).1 i j hσij
  obtain ⟨σ, hσ⟩ := A.partition.exists_ofPerm_le
  -- the factors of `B` with at least two letters are factors of `A`
  have h2 (p : ℕ × ℕ) (hp : p.1 + 2 ≤ p.2) (hpn : p.2 ≤ n) (hp0 : p ≠ (0, n))
      (hB : B.IsFactor (letterSegment σ p)) : A.IsFactor (letterSegment σ p) := by
    by_contra hcon
    obtain ⟨t, ht, h3, h4⟩ := exists_tree_not_mem_chords (isChordSet_factorChords σ A) hn
      (fun h => hcon (mem_factorChords.1 h).2.2) hp0
    exact h4 ((bracketedPermutation_le_iff.1 (h σ t (by omega)
      (bracketedPermutation_le_iff.2 ⟨hσ, h3⟩))).2 (mem_factorChords.2 ⟨hp, hpn, hB⟩))
  refine ⟨h1, fun S hS => ?_, fun i => ?_⟩
  · obtain ⟨p, h3, h4, h5⟩ := exists_letterSegment_eq (((B.isInterval S hS).mono h1).mono hσ)
      (IsFactor.nonempty (.inl hS))
    obtain ⟨a, ha, b, hb, hab⟩ := B.exists_not S hS
    have ha' := ha
    have hb' := hb
    rw [← h5, mem_letterSegment] at ha' hb'
    have h6 : (σ.symm a : ℕ) ≠ σ.symm b := fun h => hab (by
      rw [σ.symm.injective (Fin.ext h)]
      exact B.partition.refl b)
    have h7 := h2 p (by omega) h4 (fun h => B.ne_univ S hS (by rw [← h5, h, letterSegment_root]))
      (h5 ▸ .inl hS)
    rw [h5] at h7
    refine h7.resolve_right ?_
    rintro ⟨i, rfl⟩
    exact hab (h1 _ _ (rel_of_mem_block ha hb))
  · obtain ⟨p, h3, h4, h5⟩ := exists_letterSegment_eq
      (((B.partition.isInterval_block i).mono h1).mono hσ) ⟨i, B.partition.self_mem_block i⟩
    by_cases h6 : p = (0, n)
    · exact .inr (.inr (by rw [← h5, h6, letterSegment_root]))
    by_cases h7 : p.2 = p.1 + 1
    · refine .inl (Subset.antisymm (fun j hj => ?_) (block_subset_block h1 i))
      have hi := B.partition.self_mem_block i
      rw [← h5, mem_letterSegment] at hi hj
      rw [σ.symm.injective (Fin.ext (by omega) : σ.symm j = σ.symm i)]
      exact A.partition.self_mem_block i
    · rcases h2 p (by omega) h4 h6 (.inr ⟨i, h5⟩) with h8 | ⟨j, h8⟩
      · exact .inr (.inl (h5 ▸ h8))
      · rw [h5] at h8
        exact .inl (h8.trans (block_eq_of_mem (h8 ▸ B.partition.self_mem_block i)).symm)

/-! ### Minimal elements -/

/-- The number of the brackets of a completely bracketed permutation. -/
theorem card_brackets_bracketedPermutation (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (t : BinaryTree Unit) (ht : t.numNodes + 1 = n) :
    (bracketedPermutation σ t ht).brackets.card = n - 2 := by
  have hroot : (0, n) ∈ chords t 0 := by
    have := root_mem_chords (t := t) (by omega) 0
    rwa [zero_add, ht] at this
  change (((chords t 0).erase (0, n)).image (letterSegment σ)).card = n - 2
  rw [card_image_of_injOn, card_erase_of_mem hroot, (isChordSet_chords t 0).2]
  · omega
  · intro p hp q hq hpq
    have h1 := (isChordSet_chords t 0).1.le p (mem_of_mem_erase hp)
    have h2 := (isChordSet_chords t 0).1.le q (mem_of_mem_erase hq)
    exact letterSegment_injective (by omega) (by omega) (by omega) (by omega) hpq

/-- Two completely bracketed permutations are not comparable. -/
theorem bracketedPermutation_le_bracketedPermutation_iff {σ τ : Equiv.Perm (Fin n)}
    {s t : BinaryTree Unit} {hs : s.numNodes + 1 = n} {ht : t.numNodes + 1 = n} :
    bracketedPermutation σ s hs ≤ bracketedPermutation τ t ht ↔ σ = τ ∧ s = t := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact le_rfl⟩
  have h1 : σ = τ := ofPerm_injective (eq_of_block_eq h.1 fun i => by
    rw [block_ofPerm, block_ofPerm])
  subst h1
  refine ⟨rfl, (eq_of_chords_subset (a := 0) (by omega) fun p hp => ?_).symm⟩
  have h2 := (isChordSet_chords t 0).1.le p hp
  by_cases h0 : p = (0, n)
  · have := root_mem_chords (t := s) (by rw [h0] at h2; simp only at h2; omega) 0
    rwa [zero_add, hs, ← h0] at this
  · refine (bracketedPermutation_le_iff.1 h).2 (mem_factorChords.2 ⟨h2.2.1, by omega, .inl ?_⟩)
    exact mem_image_of_mem _ (mem_erase.2 ⟨h0, hp⟩)

/-- **The minimal elements are the completely bracketed permutations.** -/
theorem isMin_iff_exists_bracketedPermutation (hn : 0 < n) {A : BracketedPartition n} :
    IsMin A ↔ ∃ σ t ht, bracketedPermutation σ t ht = A := by
  constructor
  · intro h
    obtain ⟨σ, t, ht, hle⟩ := exists_bracketedPermutation_le hn A
    exact ⟨σ, t, ht, le_antisymm hle (h hle)⟩
  · rintro ⟨σ, t, ht, rfl⟩ B hB
    obtain ⟨τ, s, hs, hle⟩ := exists_bracketedPermutation_le hn B
    obtain ⟨rfl, rfl⟩ := bracketedPermutation_le_bracketedPermutation_iff.1 (hle.trans hB)
    exact hle

/-- **The number of the completely bracketed permutations** of `n` letters is `n!` times the Catalan
number `C_(n - 1)`. -/
theorem ncard_isMin_bracketedPartition (hn : 0 < n) :
    {A : BracketedPartition n | IsMin A}.ncard = n.factorial * catalan (n - 1) := by
  classical
  have h1 : {A : BracketedPartition n | IsMin A} =
      Set.range fun x : Equiv.Perm (Fin n) × BinaryTree.treesOfNumNodesEq (n - 1) =>
        bracketedPermutation x.1 x.2.1 (by
          have := BinaryTree.mem_treesOfNumNodesEq.1 x.2.2
          omega) := by
    ext A
    rw [Set.mem_ofPred_eq, isMin_iff_exists_bracketedPermutation hn]
    constructor
    · rintro ⟨σ, t, ht, rfl⟩
      exact ⟨(σ, ⟨t, BinaryTree.mem_treesOfNumNodesEq.2 (by omega)⟩), rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, _, _, rfl⟩
  rw [h1, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  intro x y h
  obtain ⟨h2, h3⟩ := bracketedPermutation_le_bracketedPermutation_iff.1 h.le
  exact Prod.ext h2 (Subtype.ext h3)

end TopComb.Polytopes
