module

public import TopComb.Polytopes.PermutoAssociahedronFaces
public import TopComb.Polytopes.AffineIsomorphism

/-!
# The edges of the permuto-associahedron

The vertices of the permuto-associahedron are the points of the completely bracketed permutations
`(σ, t)`. There are two types of edges.

* `TopComb.Polytopes.isEdge_segment_permutedTreeVector_iff`: **the points of `(σ, s)` and `(τ, t)`
  are joined by an edge if and only if either the permutations are equal and the triangulations of
  the polygon differ in one diagonal, or the triangulations are equal and the permutations differ by
  the exchange of two neighboring letters that have their own pair of brackets.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Definition 9.13.
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset Convex OrderedPartition BracketedPartition

variable {n : ℕ}

/-- A chord of a triangulation that is not the longest side of a triangle at the boundary encloses
another chord. -/
theorem exists_inner_chord {t : BinaryTree Unit} {a : ℕ} {p : ℕ × ℕ} (hp : p ∈ chords t a)
    (h : p.1 + 3 ≤ p.2) : ∃ q ∈ chords t a, q ≠ p ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
  induction t generalizing a with
  | nil => simp [chords] at hp
  | node _ l r ihl ihr =>
    rw [chords, mem_insert, mem_union] at hp
    rcases hp with rfl | hp | hp
    · simp only at h
      by_cases hl : l.numNodes = 0
      · refine ⟨_, mem_insert_of_mem (mem_union_right _ (root_mem_chords (t := r) (by omega) _)),
          fun h => ?_, by simp only; omega, by simp only; omega⟩
        have := congrArg Prod.fst h
        simp only at this
        omega
      · refine ⟨_, mem_insert_of_mem (mem_union_left _ (root_mem_chords (t := l) hl _)),
          fun h => ?_, by simp only; omega, by simp only; omega⟩
        have := congrArg Prod.snd h
        simp only at this
        omega
    · obtain ⟨q, hq, h1⟩ := ihl hp
      exact ⟨q, mem_insert_of_mem (mem_union_left _ hq), h1⟩
    · obtain ⟨q, hq, h1⟩ := ihr hp
      exact ⟨q, mem_insert_of_mem (mem_union_right _ hq), h1⟩

/-! ### Two permutations that refine the same ordered partition -/

/-- The letters at the same place of two permutations that refine an ordered partition lie in the
same block. -/
theorem OrderedPartition.apply_mem_block {r : OrderedPartition n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : ofPerm σ ≤ r) (hτ : ofPerm τ ≤ r) (q : Fin n) : τ q ∈ r.block (σ q) := by
  have h (ρ : Equiv.Perm (Fin n)) (hρ : ofPerm ρ ≤ r) :
      r.before ∘ ρ = r.before ∘ Tuple.sort r.before :=
    Tuple.comp_sort_eq_comp_iff_monotone.2 fun p q hpq =>
      before_le_iff.2 (ofPerm_le_iff.1 hρ p q hpq)
  have h1 : r.before (σ q) = r.before (τ q) := congrFun ((h σ hσ).trans (h τ hτ).symm) q
  exact mem_block.2 ⟨before_le_iff.1 h1.le, before_le_iff.1 h1.ge⟩

/-- The chords of the factors are the same for two permutations that refine the ordered partition.
-/
theorem letterSegment_eq_of_ofPerm_le {A : BracketedPartition n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : ofPerm σ ≤ A.partition) (hτ : ofPerm τ ≤ A.partition) {p : ℕ × ℕ}
    (h : A.IsFactor (letterSegment σ p)) : letterSegment τ p = letterSegment σ p := by
  ext k
  obtain ⟨q, rfl⟩ := τ.surjective k
  rw [apply_mem_letterSegment, ← apply_mem_letterSegment (σ := σ)]
  constructor
  · exact fun h1 => h.isInterval.block_subset h1 (apply_mem_block hσ hτ q)
  · exact fun h1 => h.isInterval.block_subset h1 (apply_mem_block hτ hσ q)

theorem factorChords_eq_of_ofPerm_le {A : BracketedPartition n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : ofPerm σ ≤ A.partition) (hτ : ofPerm τ ≤ A.partition) :
    factorChords σ A = factorChords τ A := by
  ext p
  rw [mem_factorChords, mem_factorChords]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rwa [letterSegment_eq_of_ofPerm_le hσ hτ h]
  · rwa [letterSegment_eq_of_ofPerm_le hτ hσ h]

/-! ### Edges and faces of dimension one -/

/-- The segment between two vertices is an edge if both are vertices of a face of dimension one. -/
theorem isEdge_segment_iff_exists (hn : 2 ≤ n) {σ τ : Equiv.Perm (Fin n)} {s t : BinaryTree Unit}
    (hs : s.numNodes + 1 = n) (ht : t.numNodes + 1 = n) :
    IsEdge (permutoAssociahedron n) (segment ℝ (permutedTreeVector σ s) (permutedTreeVector τ t)) ↔
      ¬(σ = τ ∧ s = t) ∧ ∃ A : BracketedPartition n, affineDim (permutoFace A) = 1 ∧
        bracketedPermutation σ s hs ≤ A ∧ bracketedPermutation τ t ht ≤ A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      rw [segment_same, affineDim_singleton] at h3
      omega
    · obtain ⟨A, hA⟩ := exists_permutoFace_eq hn h1 h2
      refine ⟨A, hA ▸ h3, (permutedTreeVector_mem_permutoFace_iff hn hs).1 ?_,
        (permutedTreeVector_mem_permutoFace_iff hn ht).1 ?_⟩ <;> rw [hA]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  · rintro ⟨hne, A, h1, h2, h3⟩
    have hF := isFace_permutoFace hn A
    have hP := isPolytope_permutoAssociahedron n
    obtain ⟨x, y, hxy, h4⟩ := exists_eq_segment_of_affineDim_eq_one (hP.of_isFace hF) h1
    have hmem {ρ : Equiv.Perm (Fin n)} {u : BinaryTree Unit} (hu : u.numNodes + 1 = n)
        (h : bracketedPermutation ρ u hu ≤ A) : permutedTreeVector ρ u = x ∨
          permutedTreeVector ρ u = y := by
      have h5 : permutedTreeVector ρ u ∈ (permutoFace A).extremePoints ℝ := by
        rw [hF.extremePoints_eq]
        exact ⟨(bijOn_permutedTreeVector hn).mapsTo (x := (ρ, u)) hu,
          (permutedTreeVector_mem_permutoFace_iff hn hu).2 h⟩
      rw [h4, ← convexHull_pair] at h5
      exact extremePoints_convexHull_subset h5
    have hvw : permutedTreeVector σ s ≠ permutedTreeVector τ t := fun h => hne (by
      have : ((σ, s) : Equiv.Perm (Fin n) × BinaryTree Unit) = (τ, t) :=
        (bijOn_permutedTreeVector hn).injOn hs ht h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)
    have h5 : segment ℝ (permutedTreeVector σ s) (permutedTreeVector τ t) = permutoFace A := by
      rcases hmem hs h2 with h6 | h6 <;> rcases hmem ht h3 with h7 | h7
      · exact (hvw (h6.trans h7.symm)).elim
      · rw [h6, h7, h4]
      · rw [h6, h7, h4, segment_symm]
      · exact (hvw (h6.trans h7.symm)).elim
    rw [h5]
    exact ⟨hF, permutoFace_nonempty hn A, h1⟩

/-- The two types of pairs of completely bracketed permutations below an element with `n - 3` pairs
of brackets. -/
private theorem edge_types_of_le (hn : 3 ≤ n) {σ τ : Equiv.Perm (Fin n)} {s t : BinaryTree Unit}
    {hs : s.numNodes + 1 = n} {ht : t.numNodes + 1 = n} (hne : ¬(σ = τ ∧ s = t))
    {A : BracketedPartition n} (hA : A.partition.IsProper) (hcard : A.brackets.card + 3 = n)
    (h1 : bracketedPermutation σ s hs ≤ A) (h2 : bracketedPermutation τ t ht ≤ A) :
    (σ = τ ∧ ∃ D ∈ chords s 0, D ∉ chords t 0 ∧ ∀ p ∈ chords s 0, p ≠ D → p ∈ chords t 0) ∨
      (s = t ∧ ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ ((i : ℕ), (i : ℕ) + 2) ∈ chords s 0 ∧
        τ = σ * Equiv.swap i j) := by
  classical
  obtain ⟨hσ, hNs⟩ := bracketedPermutation_le_iff.1 h1
  obtain ⟨hτ, hNt⟩ := bracketedPermutation_le_iff.1 h2
  rw [← factorChords_eq_of_ofPerm_le hσ hτ] at hNt
  set N := factorChords σ A with hN
  have hroot (u : BinaryTree Unit) (hu : u.numNodes + 1 = n) : (0, n) ∈ chords u 0 := by
    have := root_mem_chords (t := u) (by omega) 0
    rwa [zero_add, hu] at this
  have hrN : (0, n) ∉ N := by
    intro h
    have h3 := (mem_factorChords.1 h).2.2
    rw [letterSegment_root] at h3
    rcases h3 with h3 | ⟨i, h3⟩
    · exact A.ne_univ _ h3 rfl
    · exact block_ne_univ hA i h3.symm
  -- the chords of the brackets
  have hbr : ∀ S ∈ A.brackets, ∃ p ∈ N, letterSegment σ p = S := by
    intro S hS
    obtain ⟨p, h3, h4, h5⟩ := exists_letterSegment_eq ((A.isInterval S hS).mono hσ)
      (IsFactor.nonempty (.inl hS))
    obtain ⟨a, ha, b, hb, hab⟩ := A.exists_not S hS
    rw [← h5, mem_letterSegment] at ha hb
    have h6 : (σ.symm a : ℕ) ≠ σ.symm b := fun h => hab (by
      rw [σ.symm.injective (Fin.ext h)]
      exact A.partition.refl b)
    exact ⟨p, mem_factorChords.2 ⟨by omega, h4, h5 ▸ .inl hS⟩, h5⟩
  choose! f hfN hf using hbr
  have hfinj : Set.InjOn f A.brackets := fun S hS T hT h => by rw [← hf S hS, h, hf T hT]
  have hB : (A.brackets.image f).card = A.brackets.card := card_image_of_injOn hfinj
  have hBN : A.brackets.image f ⊆ N := by
    intro p hp
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hp
    exact hfN S hS
  have hsub (u : BinaryTree Unit) (hu : u.numNodes + 1 = n) (h : N ⊆ chords u 0) :
      insert (0, n) N ⊆ chords u 0 := insert_subset (hroot u hu) h
  have hcs : (chords s 0).card = n - 1 := by rw [(isChordSet_chords s 0).2]; omega
  have hct : (chords t 0).card = n - 1 := by rw [(isChordSet_chords t 0).2]; omega
  have hge := card_le_card hBN
  by_cases hστ : σ = τ
  · refine .inl ⟨hστ, ?_⟩
    have hst : s ≠ t := fun h => hne ⟨hστ, h⟩
    obtain ⟨D, hD, hDt⟩ := not_subset.1 fun h => hst (eq_of_chords_subset (by omega) h)
    refine ⟨D, hD, hDt, fun p hp hpD => ?_⟩
    have h3 : insert (0, n) N ⊆ (chords s 0).erase D := fun q hq =>
      mem_erase.2 ⟨fun h => hDt (h ▸ hsub t ht hNt hq), hsub s hs hNs hq⟩
    have h4 := eq_of_subset_of_card_le h3 (by
      rw [card_erase_of_mem hD, card_insert_of_notMem hrN]
      omega)
    exact hsub t ht hNt (h4 ▸ mem_erase.2 ⟨hpD, hp⟩)
  · right
    -- a block with two letters, and its chord
    obtain ⟨q, hq⟩ : ∃ q, σ q ≠ τ q := by
      by_contra! h
      exact hστ (Equiv.ext h)
    set b := A.partition.before (σ q) with hb
    set u := A.partition.upTo (σ q) with hu
    have hbu : b + 2 ≤ u := by
      have h3 := A.partition.before_add_card_block (σ q)
      have h4 : 1 < (A.partition.block (σ q)).card :=
        one_lt_card.2 ⟨σ q, self_mem_block _ _, τ q, apply_mem_block hσ hτ q, hq⟩
      omega
    have hun : u ≤ n := A.partition.upTo_le _
    have hseg : letterSegment σ (b, u) = A.partition.block (σ q) := letterSegment_block hσ (σ q)
    have hDN : (b, u) ∈ N := mem_factorChords.2 ⟨hbu, hun, .inr ⟨σ q, hseg⟩⟩
    have hDB : (b, u) ∉ A.brackets.image f := by
      intro h
      obtain ⟨S, hS, h3⟩ := mem_image.1 h
      have h4 := hf S hS
      rw [h3, hseg] at h4
      exact not_subset_block hS (σ q) h4.ge
    have hcard2 : (insert (0, n) N).card = (chords s 0).card := by
      refine le_antisymm (card_le_card (hsub s hs hNs)) ?_
      have h3 := card_le_card (insert_subset hDN hBN)
      rw [card_insert_of_notMem hDB] at h3
      rw [card_insert_of_notMem hrN]
      omega
    have hS := eq_of_subset_of_card_le (hsub s hs hNs) hcard2.ge
    have hT := eq_of_subset_of_card_le (hsub t ht hNt) (by omega)
    have hst : s = t := chords_injective 0 (hS.symm.trans hT)
    have hNB : insert (b, u) (A.brackets.image f) = N := by
      refine eq_of_subset_of_card_le (insert_subset hDN hBN) ?_
      rw [card_insert_of_notMem hrN] at hcard2
      rw [card_insert_of_notMem hDB]
      omega
    -- the other blocks have one letter
    have hother (k : Fin n) (hk : k ∉ A.partition.block (σ q))
        (hk' : 2 ≤ (A.partition.block k).card) :
        False := by
      have h3 := A.partition.before_add_card_block k
      have h4 : letterSegment σ (A.partition.before k, A.partition.upTo k) = A.partition.block k :=
        letterSegment_block hσ k
      have h5 : (A.partition.before k, A.partition.upTo k) ∈ N :=
        mem_factorChords.2 ⟨by simp only; omega, A.partition.upTo_le k, .inr ⟨k, h4⟩⟩
      rw [← hNB, mem_insert] at h5
      rcases h5 with h5 | h5
      · rw [h5, hseg] at h4
        exact hk (h4 ▸ A.partition.self_mem_block k)
      · obtain ⟨S, hS, h6⟩ := mem_image.1 h5
        have h7 := hf S hS
        rw [h6, h4] at h7
        exact not_subset_block hS k h7.ge
    -- the block has exactly two letters
    have hub : u = b + 2 := by
      by_contra hcon
      obtain ⟨p, hp, hpne, hp1, hp2⟩ := exists_inner_chord (hNs hDN) (by simp only; omega)
      simp only at hp1 hp2
      have hp3 := (isChordSet_chords s 0).1.le p hp
      have hsubset : letterSegment σ p ⊆ A.partition.block (σ q) := by
        rw [← hseg]
        intro k hk
        rw [mem_letterSegment] at hk ⊢
        simp only
        omega
      rw [← hS, mem_insert, ← hNB, mem_insert] at hp
      rcases hp with hp | hp | hp
      · have : p = (b, u) := by
          rw [hp] at hp1 hp2 ⊢
          simp only at hp1 hp2
          exact Prod.ext (by simp only; omega) (by simp only; omega)
        exact hpne this
      · exact hpne hp
      · obtain ⟨S, hS', h6⟩ := mem_image.1 hp
        have h7 := hf S hS'
        rw [h6] at h7
        exact not_subset_block hS' (σ q) (h7 ▸ hsubset)
    let i : Fin n := ⟨b, by omega⟩
    let j : Fin n := ⟨b + 1, by omega⟩
    have hij : i ≠ j := fun h => by
      have := congrArg Fin.val h
      simp only [i, j] at this
      omega
    have hout (c : Fin n) (hci : c ≠ i) (hcj : c ≠ j) : τ c = σ c := by
      have h3 : σ c ∉ A.partition.block (σ q) := by
        rw [← hseg, apply_mem_letterSegment]
        have h4 : (c : ℕ) ≠ b := fun h => hci (Fin.ext h)
        have h5 : (c : ℕ) ≠ b + 1 := fun h => hcj (Fin.ext h)
        simp only
        omega
      by_contra h4
      exact hother _ h3 (one_lt_card.2 ⟨τ c, apply_mem_block hσ hτ c, σ c, self_mem_block _ _, h4⟩)
    have hin (c : Fin n) (hc : c = i ∨ c = j) : τ c = σ i ∨ τ c = σ j := by
      obtain ⟨d, hd⟩ := σ.surjective (τ c)
      by_contra! h3
      have h4 : d ≠ i := fun h => h3.1 (by rw [← hd, h])
      have h5 : d ≠ j := fun h => h3.2 (by rw [← hd, h])
      have h6 := τ.injective ((hout d h4 h5).trans hd)
      rcases hc with hc | hc
      · exact h4 (h6.trans hc)
      · exact h5 (h6.trans hc)
    have hneq : ¬(τ i = σ i ∧ τ j = σ j) := by
      rintro ⟨h3, h4⟩
      refine hστ (Equiv.ext fun c => ?_)
      by_cases hci : c = i
      · rw [hci, h3]
      by_cases hcj : c = j
      · rw [hcj, h4]
      exact (hout c hci hcj).symm
    have hswap : τ i = σ j ∧ τ j = σ i := by
      have h3 : τ i ≠ τ j := fun h => hij (τ.injective h)
      rcases hin i (.inl rfl) with h4 | h4 <;> rcases hin j (.inr rfl) with h5 | h5
      · exact (h3 (h4.trans h5.symm)).elim
      · exact (hneq ⟨h4, h5⟩).elim
      · exact ⟨h4, h5⟩
      · exact (h3 (h4.trans h5.symm)).elim
    refine ⟨hst, i, j, rfl, ?_, Equiv.ext fun c => ?_⟩
    · have := hNs hDN
      rwa [hub] at this
    · rw [Equiv.Perm.mul_apply]
      by_cases hci : c = i
      · rw [hci, Equiv.swap_apply_left, hswap.1]
      by_cases hcj : c = j
      · rw [hcj, Equiv.swap_apply_right, hswap.2]
      rw [Equiv.swap_apply_of_ne_of_ne hci hcj, hout c hci hcj]

/-- The exchange of a diagonal gives an edge. -/
private theorem exists_of_exchange (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) {s t : BinaryTree Unit}
    (hs : s.numNodes + 1 = n) (ht : t.numNodes + 1 = n) {D : ℕ × ℕ} (hD : D ∈ chords s 0)
    (hDt : D ∉ chords t 0) (h : ∀ p ∈ chords s 0, p ≠ D → p ∈ chords t 0) :
    ∃ A : BracketedPartition n, affineDim (permutoFace A) = 1 ∧
      bracketedPermutation σ s hs ≤ A ∧ bracketedPermutation σ t ht ≤ A := by
  have hD0 : D ≠ (0, n) := by
    rintro rfl
    have := root_mem_chords (t := t) (by omega) 0
    rw [zero_add, ht] at this
    exact hDt this
  have hle := (isChordSet_chords s 0).1.le D hD
  have hSmem : letterSegment σ D ∈ (bracketedPermutation σ s hs).brackets :=
    mem_image_of_mem _ (mem_erase.2 ⟨hD0, hD⟩)
  have hproper : (bracketedPermutation σ s hs).partition.IsProper := isProper_of_mem_brackets hSmem
  refine ⟨(bracketedPermutation σ s hs).eraseBracket (letterSegment σ D), ?_,
    le_eraseBracket _ _, le_rfl, fun S hS => ?_, fun i => .inl rfl⟩
  · have h1 := affineDim_permutoFace hn
      (A := (bracketedPermutation σ s hs).eraseBracket (letterSegment σ D))
      hproper
    have h2 : ((bracketedPermutation σ s hs).eraseBracket (letterSegment σ D)).brackets.card =
        n - 2 - 1 := by
      rw [← card_brackets_bracketedPermutation hn σ s hs]
      exact card_erase_of_mem hSmem
    have h3 := card_pos.2 ⟨_, hSmem⟩
    rw [card_brackets_bracketedPermutation hn] at h3
    omega
  · obtain ⟨h1, h2⟩ := mem_erase.1 hS
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
    obtain ⟨hp0, hp⟩ := mem_erase.1 hp
    exact mem_image_of_mem _ (mem_erase.2 ⟨hp0, h p hp fun h => h1 (h ▸ rfl)⟩)

/-- The exchange of two neighboring letters with their own pair of brackets gives an edge. -/
private theorem exists_of_swap (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) {s : BinaryTree Unit}
    (hs : s.numNodes + 1 = n) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (hD : ((i : ℕ), (i : ℕ) + 2) ∈ chords s 0) :
    ∃ A : BracketedPartition n, affineDim (permutoFace A) = 1 ∧
      bracketedPermutation σ s hs ≤ A ∧ bracketedPermutation (σ * Equiv.swap i j) s hs ≤ A := by
  set D : ℕ × ℕ := ((i : ℕ), (i : ℕ) + 2) with hDdef
  set τ := σ * Equiv.swap i j with hτ
  have hD0 : D ≠ (0, n) := fun h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [hDdef] at h1 h2
    omega
  set B := bracketedPermutation σ s hs with hB
  have hSmem : letterSegment σ D ∈ B.brackets := mem_image_of_mem _ (mem_erase.2 ⟨hD0, hD⟩)
  have hSpair : letterSegment σ D = {σ i, σ j} := by
    ext k
    obtain ⟨q, rfl⟩ := σ.surjective k
    rw [apply_mem_letterSegment, mem_insert, mem_singleton, σ.injective.eq_iff, σ.injective.eq_iff,
      Fin.ext_iff, Fin.ext_iff]
    simp only [hDdef]
    omega
  have hno : ∀ T ∈ B.brackets, ¬T ⊂ letterSegment σ D := by
    intro T hT hTS
    obtain ⟨a, ha, b, hb, hab⟩ := B.exists_not T hT
    have h1 : 1 < T.card := one_lt_card.2 ⟨a, ha, b, hb, fun h => hab (h ▸ B.partition.refl a)⟩
    have h2 := card_lt_card hTS
    have h3 := card_le_two (a := σ i) (b := σ j)
    rw [hSpair] at h2
    omega
  -- the inverse of the permutation
  have hsymm (k : Fin n) : τ.symm k = Equiv.swap i j (σ.symm k) := by
    rw [Equiv.symm_apply_eq, hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_self, σ.apply_symm_apply]
  have hswap (c : Fin n) : (c = i ∧ Equiv.swap i j c = j) ∨ (c = j ∧ Equiv.swap i j c = i) ∨
      (c ≠ i ∧ c ≠ j ∧ Equiv.swap i j c = c) := by
    by_cases hci : c = i
    · exact .inl ⟨hci, by rw [hci, Equiv.swap_apply_left]⟩
    by_cases hcj : c = j
    · exact .inr (.inl ⟨hcj, by rw [hcj, Equiv.swap_apply_right]⟩)
    exact .inr (.inr ⟨hci, hcj, Equiv.swap_apply_of_ne_of_ne hci hcj⟩)
  -- the brackets stay the same
  have hseg (p : ℕ × ℕ) (hp : p ∈ chords s 0) : letterSegment τ p = letterSegment σ p := by
    ext k
    rw [mem_letterSegment, mem_letterSegment, hsymm]
    have h1 := (isChordSet_chords s 0).1.noncrossing p hp D hD
    have h2 := (isChordSet_chords s 0).1.noncrossing D hD p hp
    have h3 := (isChordSet_chords s 0).1.le p hp
    unfold Crosses at h1 h2
    simp only [hDdef] at h1 h2
    rcases hswap (σ.symm k) with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨-, -, h5⟩
    · rw [h5, h4]
      omega
    · rw [h5, h4]
      omega
    · rw [h5]
  have hle := (removesBracket_mergeBracket hSmem hno).le
  refine ⟨B.mergeBracket _ hSmem hno, ?_, hle, fun a b hab => ?_, fun T hT => ?_, fun k => ?_⟩
  · have hp : (B.mergeBracket _ hSmem hno).partition.IsProper := by
      by_contra hcon
      rw [IsProper] at hcon
      push Not at hcon
      have h1 : (B.partition.merge _ (B.isInterval _ hSmem)).block (σ i) = univ :=
        eq_univ_iff_forall.2 fun k => mem_block.2 ⟨hcon _ _, hcon _ _⟩
      rw [block_merge_of_mem _ (by rw [hSpair]; exact mem_insert_self _ _)] at h1
      exact B.ne_univ _ hSmem h1
    have h1 := affineDim_permutoFace (by omega) hp
    have h2 : (B.mergeBracket _ hSmem hno).brackets.card = n - 2 - 1 := by
      rw [← card_brackets_bracketedPermutation (by omega) σ s hs]
      exact card_erase_of_mem hSmem
    omega
  · -- the order of the letters
    change (ofPerm σ).1 a b ∨ (a ∈ letterSegment σ D ∧ b ∈ letterSegment σ D)
    rw [mem_letterSegment, mem_letterSegment, ofPerm_rel, Fin.le_def]
    have h1 : (τ.symm a : ℕ) ≤ τ.symm b := Fin.le_def.1 (ofPerm_rel.1 hab)
    rw [hsymm, hsymm] at h1
    simp only [hDdef]
    rcases hswap (σ.symm a) with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h3, h4, h5⟩ <;>
      rcases hswap (σ.symm b) with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h6, h7, h8⟩ <;>
        rw [h5, h8] at h1 <;> simp only [Fin.ext_iff] at * <;> omega
  · obtain ⟨-, h2⟩ := mem_erase.1 hT
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
    exact mem_image.2 ⟨p, hp, hseg p (mem_of_mem_erase hp)⟩
  · change (B.partition.merge _ (B.isInterval _ hSmem)).block k = (ofPerm τ).block k ∨
      (B.partition.merge _ (B.isInterval _ hSmem)).block k ∈
        (bracketedPermutation τ s hs).brackets ∨ _
    by_cases hk : k ∈ letterSegment σ D
    · rw [block_merge_of_mem _ hk]
      exact .inr (.inl (mem_image.2 ⟨D, mem_erase.2 ⟨hD0, hD⟩, hseg D hD⟩))
    · rw [block_merge_of_notMem _ hk]
      exact .inl ((block_ofPerm σ k).trans (block_ofPerm τ k).symm)

/-- **The edges of the permuto-associahedron**, for `n ≥ 3`. The points of `(σ, s)` and `(τ, t)` are
joined by an edge if and only if

* the permutations are equal, and all diagonals of the triangulation `s` except for one belong to
  `t`; or
* the triangulations are equal, and the permutations differ by the exchange of the letters at two
  neighboring places `i` and `i + 1` that are enclosed by a pair of brackets, which is the chord
  `(i, i + 2)` of the polygon. -/
theorem isEdge_segment_permutedTreeVector_iff (hn : 3 ≤ n) {σ τ : Equiv.Perm (Fin n)}
    {s t : BinaryTree Unit} (hs : s.numNodes + 1 = n) (ht : t.numNodes + 1 = n) :
    IsEdge (permutoAssociahedron n) (segment ℝ (permutedTreeVector σ s) (permutedTreeVector τ t)) ↔
      (σ = τ ∧ ∃ D ∈ chords s 0, D ∉ chords t 0 ∧ ∀ p ∈ chords s 0, p ≠ D → p ∈ chords t 0) ∨
      (s = t ∧ ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ ((i : ℕ), (i : ℕ) + 2) ∈ chords s 0 ∧
        τ = σ * Equiv.swap i j) := by
  rw [isEdge_segment_iff_exists (by omega) hs ht]
  constructor
  · rintro ⟨hne, A, h1, h2, h3⟩
    have hA : A.partition.IsProper := by
      by_contra h
      rw [eq_top_iff_partition.2 h, permutoFace_top,
        affineDim_permutoAssociahedron (by omega)] at h1
      omega
    have h4 := affineDim_permutoFace (by omega) hA
    exact edge_types_of_le hn hne hA (by omega) h2 h3
  · rintro (⟨rfl, D, hD, hDt, h⟩ | ⟨rfl, i, j, hij, hD, rfl⟩)
    · exact ⟨fun h1 => hDt (h1.2 ▸ hD), exists_of_exchange (by omega) σ hs ht hD hDt h⟩
    · refine ⟨fun h1 => ?_, exists_of_swap hn σ hs hij hD⟩
      have h2 := Equiv.swap_eq_one_iff.1 (mul_eq_left.1 h1.1.symm)
      rw [h2] at hij
      omega

end TopComb.Polytopes
