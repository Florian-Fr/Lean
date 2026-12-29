module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Int.Interval

/-!
# Labels of signed sequences

This is the parity argument in Section 3 of J. Matoušek, *A combinatorial proof of Kneser's
conjecture*, Combinatorica 24 (2004), 163–170. It is purely combinatorial.

A *signed sequence* is a list `s = (s₁, …, sₘ)` of numbers from `{±1, …, ±n}` with distinct absolute
values. Let `ℓ` assign to every set of such numbers without two opposite ones a label from
`{±1, …, ±n}`. The *label sequence* of `s` is `(λ₀, …, λₘ)`, where `λᵢ` is the label of
`{s₁, …, sᵢ}`. The conditions on `ℓ` are that the empty set has the label `1` and that opposite
nonempty sets have opposite labels (`TopComb.SignedSequence.IsLabelling`). They hold for the labels
in the paper, which come from a coloring of a Kneser graph.

A signed sequence is *permissible* if all its terms occur in its label sequence. If no label
sequence contains two opposite labels, then the permissible sequences are the vertices of a graph
(`TopComb.SignedSequence.graph`) in which the empty sequence has exactly one neighbor
(`exists_unique_neighbor`) and every other sequence has exactly two (`exists_two_neighbors`). Such a
finite graph does not exist, because the number of vertices of odd degree is even. So there is a
signed sequence whose label sequence contains two opposite labels
(`TopComb.SignedSequence.exists_opposite_labels`).

The neighbors of a permissible sequence `s = (s₁, …, sₘ)` are given by two moves. There are `m + 1`
labels, and `m` of them suffice for the terms of `s`. An index `i` is *removable* if the terms of
`s` occur among the labels `λⱼ` with `j ≠ i`. There are two cases (`removable_cases`): two labels
`λᵢ` and `λⱼ` coincide, and exactly `i` and `j` are removable; or there is one extra label `λᵢ` that
is not a term of `s`, and exactly `i` is removable.

* At a removable index `i` the neighbor `move i s` arises by a change of all signs if `i = 0`, by
  the transposition of the terms with the numbers `i` and `i + 1` if `0 < i < m`, and by leaving out
  the last term if `i = m`.
* If there is an extra label `x`, the sequence `(s₁, …, sₘ, x)` is a neighbor.

For the labels in the paper only the empty set has the label `1`, so the index `0` is removable only
in the second case. The argument does not need this.
-/

@[expose] public section

open Finset

namespace TopComb.SignedSequence

variable {n : ℕ} {ℓ : Finset ℤ → ℤ} {s t u v : List ℤ} {i j : ℕ} {a b x : ℤ}

/-! ### Signed sequences and their labels -/

/-- A signed set: a subset of `{±1, …, ±n}` without two opposite numbers. It stands for the ordered
pair `(A, B)` of disjoint subsets of `{1, …, n}` with `A = {j | j ∈ S}` and `B = {j | -j ∈ S}`. -/
def IsSignedSet (n : ℕ) (S : Finset ℤ) : Prop := ∀ x ∈ S, x ≠ 0 ∧ |x| ≤ n ∧ -x ∉ S

/-- A signed sequence: a list of numbers from `{±1, …, ±n}` with distinct absolute values, that is,
without repetition and without two opposite numbers. -/
def IsSigned (n : ℕ) (s : List ℤ) : Prop := s.Nodup ∧ IsSignedSet n s.toFinset

/-- The label `λᵢ` of the set `{s₁, …, sᵢ}` of the first `i` terms. -/
def label (ℓ : Finset ℤ → ℤ) (s : List ℤ) (i : ℕ) : ℤ := ℓ (s.take i).toFinset

/-- The properties of the labels of signed sets: they lie in `{±1, …, ±n}`, the empty set has the
label `1`, and opposite nonempty sets have opposite labels. -/
structure IsLabelling (n : ℕ) (ℓ : Finset ℤ → ℤ) : Prop where
  empty : ℓ ∅ = 1
  range : ∀ S, IsSignedSet n S → ℓ S ≠ 0 ∧ |ℓ S| ≤ n
  neg : ∀ S, IsSignedSet n S → S.Nonempty → ℓ (S.image Neg.neg) = -ℓ S

/-- A permissible sequence: a signed sequence whose terms all occur in its label sequence. -/
def IsPermissible (n : ℕ) (ℓ : Finset ℤ → ℤ) (s : List ℤ) : Prop :=
  IsSigned n s ∧ ∀ x ∈ s, ∃ i ≤ s.length, label ℓ s i = x

/-- The index `i` is removable: all terms occur among the labels with other indices. -/
def IsRemovable (ℓ : Finset ℤ → ℤ) (s : List ℤ) (i : ℕ) : Prop :=
  i ≤ s.length ∧ ∀ x ∈ s, ∃ j ≤ s.length, j ≠ i ∧ label ℓ s j = x

/-- No label sequence of a signed sequence contains two opposite labels. -/
def NoOpposite (n : ℕ) (ℓ : Finset ℤ → ℤ) : Prop :=
  ∀ s, IsSigned n s → ∀ i ≤ s.length, ∀ j ≤ s.length, label ℓ s i ≠ -label ℓ s j

theorem IsSignedSet.mono {S T : Finset ℤ} (hT : IsSignedSet n T) (h : S ⊆ T) : IsSignedSet n S :=
  fun x hx ↦ ⟨(hT x (h hx)).1, (hT x (h hx)).2.1, fun h' ↦ (hT x (h hx)).2.2 (h h')⟩

theorem IsSigned.neg_notMem (hs : IsSigned n s) (hx : x ∈ s) : -x ∉ s := fun h ↦
  (hs.2 x (List.mem_toFinset.2 hx)).2.2 (List.mem_toFinset.2 h)

theorem isSignedSet_take (hs : IsSigned n s) (i : ℕ) : IsSignedSet n (s.take i).toFinset :=
  hs.2.mono fun _ hx ↦ List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hx))

theorem IsRemovable.isPermissible (hs : IsSigned n s) (h : IsRemovable ℓ s i) :
    IsPermissible n ℓ s :=
  ⟨hs, fun x hx ↦ let ⟨j, hj, _, hjx⟩ := h.2 x hx; ⟨j, hj, hjx⟩⟩

theorem label_zero (hℓ : IsLabelling n ℓ) (s : List ℤ) : label ℓ s 0 = 1 := by
  simp [label, hℓ.empty]

theorem label_append_of_le (h : i ≤ u.length) : label ℓ (u ++ v) i = label ℓ u i := by
  rw [label, label, List.take_append_of_le_length h]

/-! ### Change of sign -/

/-- The sequence `(-s₁, …, -sₘ)`. -/
def negate (s : List ℤ) : List ℤ := s.map Neg.neg

@[simp] theorem negate_negate (s : List ℤ) : negate (negate s) = s := by
  simp [negate]

@[simp] theorem length_negate (s : List ℤ) : (negate s).length = s.length := List.length_map _

@[simp] theorem mem_negate : x ∈ negate s ↔ -x ∈ s := by
  simp [negate, neg_eq_iff_eq_neg]

theorem isSigned_negate (hs : IsSigned n s) : IsSigned n (negate s) := by
  refine ⟨hs.1.map neg_injective, fun x hx ↦ ?_⟩
  have h := hs.2 (-x) (by simpa using hx)
  simpa using h

theorem label_negate (hℓ : IsLabelling n ℓ) (hs : IsSigned n s) (hi : i ≠ 0) (hi' : i ≤ s.length) :
    label ℓ (negate s) i = -label ℓ s i := by
  rw [label, label, ← hℓ.neg _ (isSignedSet_take hs i)]
  · congr 1
    ext x
    simp [negate, ← List.map_take, neg_eq_iff_eq_neg]
  · rw [List.toFinset_nonempty_iff, Ne, List.take_eq_nil_iff]
    rintro (h | rfl)
    · exact hi h
    · exact hi (Nat.le_zero.1 hi')

/-- If the index `0` is removable, it is also removable after the change of all signs. -/
theorem isRemovable_negate (hℓ : IsLabelling n ℓ) (hs : IsSigned n s) (h : IsRemovable ℓ s 0) :
    IsRemovable ℓ (negate s) 0 := by
  refine ⟨Nat.zero_le _, fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hj0, hjx⟩ := h.2 (-x) (mem_negate.1 hx)
  exact ⟨j, by simpa using hj, hj0, by rw [label_negate hℓ hs hj0 hj, hjx, neg_neg]⟩

/-! ### Transposition of two consecutive terms -/

/-- The sequence with the terms `sᵢ` and `sᵢ₊₁` exchanged, for `0 < i < m`. -/
def swapAt : ℕ → List ℤ → List ℤ
  | 1, a :: b :: v => b :: a :: v
  | i + 2, a :: v => a :: swapAt (i + 1) v
  | _, s => s

theorem swapAt_append (u v : List ℤ) (a b : ℤ) :
    swapAt (u.length + 1) (u ++ a :: b :: v) = u ++ b :: a :: v := by
  induction u with
  | nil => rfl
  | cons c u ih => exact congrArg (List.cons c) ih

theorem exists_eq_append (h0 : 0 < i) (hi : i < s.length) :
    ∃ u a b v, s = u ++ a :: b :: v ∧ i = u.length + 1 := by
  refine ⟨s.take (i - 1), s[i - 1], s[i], s.drop (i + 1), ?_, ?_⟩
  · have h1 := List.drop_eq_getElem_cons (l := s) (i := i - 1) (by omega)
    have h2 := List.drop_eq_getElem_cons (l := s) (i := i) hi
    have h3 : i - 1 + 1 = i := by omega
    rw [← h2]
    simp only [h3] at h1
    rw [← h1, List.take_append_drop]
  · rw [List.length_take]
    omega

theorem label_append_swap (hi : i ≠ u.length + 1) :
    label ℓ (u ++ b :: a :: v) i = label ℓ (u ++ a :: b :: v) i := by
  rcases Nat.lt_or_ge u.length i with h | h
  · obtain ⟨l, rfl⟩ : ∃ l, i = u.length + (l + 2) := ⟨i - u.length - 2, by omega⟩
    simp only [label, List.take_length_add_append, List.take_succ_cons]
    congr 1
    ext x
    simp only [List.toFinset_append, List.toFinset_cons, mem_union, mem_insert]
    tauto
  · rw [label_append_of_le h, label_append_of_le h]

theorem isSigned_append_swap (hs : IsSigned n (u ++ a :: b :: v)) :
    IsSigned n (u ++ b :: a :: v) := by
  have hp : (u ++ b :: a :: v).Perm (u ++ a :: b :: v) := (List.Perm.swap a b v).append_left u
  exact ⟨hp.nodup_iff.2 hs.1, by rw [List.toFinset_eq_of_perm _ _ hp]; exact hs.2⟩

/-- A removable index `i` with `0 < i < m` is also removable after the transposition at `i`, because
only the label `λᵢ` changes. -/
theorem isRemovable_append_swap (h : IsRemovable ℓ (u ++ a :: b :: v) (u.length + 1)) :
    IsRemovable ℓ (u ++ b :: a :: v) (u.length + 1) := by
  refine ⟨by simp, fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hj0, hjx⟩ := h.2 x (by
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto)
  exact ⟨j, by simpa using hj, hj0, by rw [label_append_swap hj0, hjx]⟩

/-! ### Leaving out and adding a last term -/

/-- If the last index is removable, then without the last term the sequence remains permissible, and
the last term is an extra label. -/
theorem isPermissible_of_isRemovable_append (hs : IsSigned n (s ++ [x]))
    (h : IsRemovable ℓ (s ++ [x]) (s.length + 1)) :
    IsPermissible n ℓ s ∧ x ∉ s ∧ ∃ i ≤ s.length, label ℓ s i = x := by
  have key (y : ℤ) (hy : y ∈ s ++ [x]) : ∃ i ≤ s.length, label ℓ s i = y := by
    obtain ⟨j, hj, hj0, hjy⟩ := h.2 y hy
    rw [List.length_append, List.length_singleton] at hj
    have hj' : j ≤ s.length := by omega
    exact ⟨j, hj', by rw [← label_append_of_le hj', hjy]⟩
  refine ⟨⟨⟨hs.1.of_append_left, hs.2.mono fun y hy ↦ ?_⟩, fun y hy ↦ key y (by simp [hy])⟩,
    fun hx ↦ ?_, key x (by simp)⟩
  · simp only [List.mem_toFinset, List.mem_append] at hy ⊢
    exact .inl hy
  · exact List.disjoint_of_nodup_append hs.1 hx (List.mem_singleton_self x)

/-- An extra label of a permissible sequence can be added as a last term, if there are no opposite
labels. -/
theorem isRemovable_append (hℓ : IsLabelling n ℓ) (hno : NoOpposite n ℓ) (hs : IsPermissible n ℓ s)
    (hx : x ∉ s) (hi : i ≤ s.length) (hix : label ℓ s i = x) :
    IsSigned n (s ++ [x]) ∧ IsRemovable ℓ (s ++ [x]) (s.length + 1) := by
  have hx' : -x ∉ s := fun h ↦ by
    obtain ⟨j, hj, hjx⟩ := hs.2 _ h
    exact hno s hs.1 i hi j hj (by rw [hix, hjx, neg_neg])
  refine ⟨⟨?_, fun y hy ↦ ?_⟩, by simp, fun y hy ↦ ?_⟩
  · exact hs.1.1.append (List.nodup_singleton x) (by simpa using hx)
  · have hr : label ℓ s i ≠ 0 ∧ |label ℓ s i| ≤ n := hℓ.range _ (isSignedSet_take hs.1 i)
    rw [hix] at hr
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hy ⊢
    rcases hy with hy | rfl
    · have := hs.1.2 y (List.mem_toFinset.2 hy)
      refine ⟨this.1, this.2.1, ?_⟩
      rintro (h | h)
      · exact hs.1.neg_notMem hy h
      · exact hx' (by rwa [← h, neg_neg])
    · refine ⟨hr.1, hr.2, ?_⟩
      rintro (h | h)
      · exact hx' h
      · exact hr.1 (by omega)
  · obtain ⟨j, hj, hjy⟩ : ∃ j ≤ s.length, label ℓ s j = y := by
      rcases List.mem_append.1 hy with hy | hy
      · exact hs.2 y hy
      · exact ⟨i, hi, by rw [hix, List.mem_singleton.1 hy]⟩
    exact ⟨j, by simp; omega, by omega, by rw [label_append_of_le hj, hjy]⟩

/-! ### The moves -/

/-- The neighbor of `s = (s₁, …, sₘ)` that belongs to a removable index `i`: the change of all signs
for `i = 0`, the transposition of `sᵢ` and `sᵢ₊₁` for `0 < i < m`, and `(s₁, …, sₘ₋₁)` for
`i = m`. -/
def move (i : ℕ) (s : List ℤ) : List ℤ :=
  if i = 0 then negate s else if i < s.length then swapAt i s else s.dropLast

theorem move_zero (s : List ℤ) : move 0 s = negate s := rfl

theorem move_append (u v : List ℤ) (a b : ℤ) :
    move (u.length + 1) (u ++ a :: b :: v) = u ++ b :: a :: v := by
  rw [move, ite_eq_right (Nat.succ_ne_zero _), ite_eq_left (by simp), swapAt_append]

theorem move_append_singleton (s : List ℤ) (x : ℤ) : move (s.length + 1) (s ++ [x]) = s := by
  rw [move, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by simp), List.dropLast_concat]

/-- The moves at a removable index `i < m` are involutions. -/
theorem move_of_lt (hℓ : IsLabelling n ℓ) (hs : IsSigned n s) (h : IsRemovable ℓ s i)
    (hi : i < s.length) : IsSigned n (move i s) ∧ IsRemovable ℓ (move i s) i ∧
      move i (move i s) = s ∧ (move i s).length = s.length := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact ⟨isSigned_negate hs, isRemovable_negate hℓ hs h, negate_negate s, length_negate s⟩
  · obtain ⟨u, a, b, v, rfl, rfl⟩ := exists_eq_append h0 hi
    rw [move_append, move_append]
    exact ⟨isSigned_append_swap hs, isRemovable_append_swap h, rfl, by simp⟩

/-- A move at a removable index leads to a permissible sequence. -/
theorem isPermissible_move (hℓ : IsLabelling n ℓ) (hs : IsSigned n s) (h0 : s ≠ [])
    (h : IsRemovable ℓ s i) : IsPermissible n ℓ (move i s) := by
  rcases h.1.lt_or_eq with hi | rfl
  · exact (move_of_lt hℓ hs h hi).2.1.isPermissible (move_of_lt hℓ hs h hi).1
  · obtain ⟨t, x, rfl⟩ := (List.eq_nil_or_concat' s).resolve_left h0
    rw [List.length_append, List.length_singleton] at h ⊢
    rw [move_append_singleton]
    exact (isPermissible_of_isRemovable_append hs h).1

/-- A move changes a nonempty signed sequence. -/
theorem move_ne_self (hs : IsSigned n s) (h0 : s ≠ []) (hi : i ≤ s.length) : move i s ≠ s := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s h0
    refine fun h ↦ hs.neg_notMem hx (mem_negate.1 ?_)
    rwa [← move_zero, h]
  rcases hi.lt_or_eq with hi | rfl
  · obtain ⟨u, a, b, v, rfl, rfl⟩ := exists_eq_append hi0 hi
    rw [move_append]
    intro h
    have hab : b = a := (List.cons.inj (List.append_cancel_left h)).1
    have := (List.nodup_append.1 hs.1).2.1
    simp [hab] at this
  · obtain ⟨t, x, rfl⟩ := (List.eq_nil_or_concat' s).resolve_left h0
    rw [List.length_append, List.length_singleton, move_append_singleton]
    exact fun h ↦ by simpa using congrArg List.length h

/-- Moves at different indices lead to different sequences. -/
theorem move_ne_move (hs : IsSigned n s) (h0 : s ≠ []) (hij : i < j) (hj : j ≤ s.length) :
    move i s ≠ move j s := by
  intro h
  rcases hj.lt_or_eq with hj' | rfl
  · obtain ⟨u, a, b, v, rfl, rfl⟩ := exists_eq_append (by omega) hj'
    rw [move_append] at h
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have : -a ∈ u ++ b :: a :: v := h ▸ mem_negate.2 (by simp)
      refine hs.neg_notMem (x := a) (by simp) ?_
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto
    · obtain ⟨u', a', b', v', he, rfl⟩ := exists_eq_append hi0 (hij.trans hj')
      rw [he, move_append] at h
      have h1 := congrArg (·[u'.length]?) h
      have h2 := congrArg (·[u'.length]?) he
      have hu : u'.length < u.length := by omega
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hu] at h1 h2
      have hab : a' = b' := Option.some.inj (h2.symm.trans h1.symm)
      rw [he] at hs
      have := (List.nodup_append.1 hs.1).2.1
      simp [hab] at this
  · obtain ⟨t, x, rfl⟩ := (List.eq_nil_or_concat' s).resolve_left h0
    rw [List.length_append, List.length_singleton] at h hij
    rw [move_append_singleton] at h
    have h1 := congrArg List.length h
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [move_zero] at h1
    · obtain ⟨u, a, b, v, he, rfl⟩ := exists_eq_append (s := t ++ [x]) hi0 (by simpa using hij)
      rw [he, move_append] at h1
      have h2 := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
      omega

/-! ### The removable indices -/

/-- The two cases in the proof. In case (i) two labels coincide, their two indices are the removable
ones, and all labels are terms. In case (ii) there is one extra label, whose index is the only
removable one. -/
theorem removable_cases (hs : IsPermissible n ℓ s) :
    (∃ i j, i < j ∧ j ≤ s.length ∧ label ℓ s i = label ℓ s j ∧
      (∀ l, IsRemovable ℓ s l ↔ l = i ∨ l = j) ∧ ∀ l ≤ s.length, label ℓ s l ∈ s) ∨
    ∃ i ≤ s.length, label ℓ s i ∉ s ∧ (∀ l, IsRemovable ℓ s l ↔ l = i) ∧
      ∀ l ≤ s.length, l ≠ i → label ℓ s l ∈ s := by
  have hcard : #s.toFinset = s.length := List.toFinset_card_of_nodup hs.1.1
  -- the terms are labels with indices outside a set `K`, so `K` has at most one element
  have hK (K : Finset ℕ) (hK : K ⊆ range (s.length + 1))
      (h : ∀ x ∈ s, ∃ j ≤ s.length, j ∉ K ∧ label ℓ s j = x) : #K ≤ 1 := by
    have h1 : s.toFinset ⊆ (range (s.length + 1) \ K).image (label ℓ s) := fun x hx ↦ by
      obtain ⟨j, hj, hjK, hjx⟩ := h x (List.mem_toFinset.1 hx)
      exact mem_image.2 ⟨j, mem_sdiff.2 ⟨mem_range.2 (by omega), hjK⟩, hjx⟩
    have h2 := (card_le_card h1).trans card_image_le
    have h3 := card_sdiff_add_card_eq_card hK
    rw [card_range] at h3
    omega
  have hK2 (k l : ℕ) (hk : k ≤ s.length) (hl : l ≤ s.length) (hkl : k ≠ l)
      (h : ∀ x ∈ s, ∃ j ≤ s.length, j ≠ k ∧ j ≠ l ∧ label ℓ s j = x) : False := by
    have := hK {k, l} (by
      intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · exact mem_range.2 (by omega)
      · exact mem_range.2 (by have := mem_singleton.1 hj; omega)) fun x hx ↦ by
        obtain ⟨j, hj, h1, h2, h3⟩ := h x hx
        exact ⟨j, hj, by simp [h1, h2], h3⟩
    rw [card_pair hkl] at this
    omega
  by_cases hall : ∀ l ≤ s.length, label ℓ s l ∈ s
  · obtain ⟨i, j, hij, hj, he⟩ : ∃ i j, i < j ∧ j ≤ s.length ∧ label ℓ s i = label ℓ s j := by
      obtain ⟨i, hi, j, hj, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := range (s.length + 1)) (t := s.toFinset) (f := label ℓ s) (by simp [hcard])
        (fun l hl ↦ List.mem_toFinset.2 (hall l (by simpa [Nat.lt_succ_iff] using hl)))
      rw [mem_range, Nat.lt_succ_iff] at hi hj
      rcases hne.lt_or_gt with h | h
      · exact ⟨i, j, h, hj, he⟩
      · exact ⟨j, i, h, hi, he.symm⟩
    refine .inl ⟨i, j, hij, hj, he, fun l ↦ ⟨fun hl ↦ ?_, ?_⟩, hall⟩
    · by_contra! hne
      refine hK2 l i hl.1 (hij.le.trans hj) hne.1 fun x hx ↦ ?_
      obtain ⟨k, hk, hkl, hkx⟩ := hl.2 x hx
      rcases eq_or_ne k i with rfl | hki
      · exact ⟨j, hj, hne.2.symm, hij.ne', he.symm.trans hkx⟩
      · exact ⟨k, hk, hkl, hki, hkx⟩
    · rintro (rfl | rfl)
      · refine ⟨hij.le.trans hj, fun x hx ↦ ?_⟩
        obtain ⟨k, hk, hkx⟩ := hs.2 x hx
        rcases eq_or_ne k l with rfl | hkl
        · exact ⟨j, hj, hij.ne', he.symm.trans hkx⟩
        · exact ⟨k, hk, hkl, hkx⟩
      · refine ⟨hj, fun x hx ↦ ?_⟩
        obtain ⟨k, hk, hkx⟩ := hs.2 x hx
        rcases eq_or_ne k l with rfl | hkl
        · exact ⟨i, hij.le.trans hj, hij.ne, he.trans hkx⟩
        · exact ⟨k, hk, hkl, hkx⟩
  · push Not at hall
    obtain ⟨i, hi, his⟩ := hall
    refine .inr ⟨i, hi, his, fun l ↦ ⟨fun hl ↦ ?_, ?_⟩, fun l hl hli ↦ ?_⟩
    · by_contra hne
      refine hK2 l i hl.1 hi hne fun x hx ↦ ?_
      obtain ⟨k, hk, hkl, hkx⟩ := hl.2 x hx
      exact ⟨k, hk, hkl, fun h ↦ his (h ▸ hkx ▸ hx), hkx⟩
    · rintro rfl
      refine ⟨hi, fun x hx ↦ ?_⟩
      obtain ⟨k, hk, hkx⟩ := hs.2 x hx
      exact ⟨k, hk, fun h ↦ his (h ▸ hkx ▸ hx), hkx⟩
    · by_contra hls
      refine hK2 l i hl hi hli fun x hx ↦ ?_
      obtain ⟨k, hk, hkx⟩ := hs.2 x hx
      exact ⟨k, hk, fun h ↦ hls (h ▸ hkx ▸ hx), fun h ↦ his (h ▸ hkx ▸ hx), hkx⟩

/-! ### The graph of the permissible sequences -/

variable (ℓ) in
/-- The sequence `t` arises from the nonempty sequence `s` by the move at a removable index. -/
def IsMove (s t : List ℤ) : Prop := s ≠ [] ∧ ∃ i, IsRemovable ℓ s i ∧ t = move i s

/-- The sequences from which `s` arises by a move: they arise from `s` by a move as well, or by
adding an extra label as a last term. -/
theorem isMove_symm (hℓ : IsLabelling n ℓ) (ht : IsPermissible n ℓ t) (h : IsMove ℓ t s) :
    IsMove ℓ s t ∨ ∃ i ≤ s.length, label ℓ s i ∉ s ∧ t = s ++ [label ℓ s i] := by
  obtain ⟨h0, i, hi, rfl⟩ := h
  rcases hi.1.lt_or_eq with hlt | rfl
  · obtain ⟨-, h1, h2, h3⟩ := move_of_lt hℓ ht.1 hi hlt
    refine .inl ⟨fun h ↦ h0 (List.length_eq_zero_iff.1 ?_), i, h1, h2.symm⟩
    rw [← h3, h, List.length_nil]
  · obtain ⟨s, x, rfl⟩ := (List.eq_nil_or_concat' t).resolve_left h0
    rw [List.length_append, List.length_singleton] at hi ⊢
    rw [move_append_singleton]
    obtain ⟨-, hx, j, hj, rfl⟩ := isPermissible_of_isRemovable_append ht.1 hi
    exact .inr ⟨j, hj, hx, rfl⟩

variable (n ℓ) in
/-- The graph of the permissible sequences: two of them are neighbors if one arises from the other
by a move at a removable index. -/
def graph : SimpleGraph {s // IsPermissible n ℓ s} where
  Adj s t := IsMove ℓ s.1 t.1 ∨ IsMove ℓ t.1 s.1
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun s h ↦ by
    obtain ⟨h0, i, hi, h⟩ := h.elim id id
    exact move_ne_self s.2.1 h0 hi.1 h.symm⟩

/-- The neighbors of a permissible sequence. -/
theorem graph_adj_iff (hℓ : IsLabelling n ℓ) (hno : NoOpposite n ℓ)
    (s t : {s // IsPermissible n ℓ s}) : (graph n ℓ).Adj s t ↔
      IsMove ℓ s.1 t.1 ∨ ∃ i ≤ s.1.length, label ℓ s.1 i ∉ s.1 ∧ t.1 = s.1 ++ [label ℓ s.1 i] := by
  refine ⟨fun h ↦ h.elim .inl (isMove_symm hℓ t.2), ?_⟩
  rintro (h | ⟨i, hi, hx, h⟩)
  · exact .inl h
  · obtain ⟨-, h1⟩ := isRemovable_append hℓ hno s.2 hx hi rfl
    exact .inr ⟨by simp [h], _, h ▸ h1, by rw [h, move_append_singleton]⟩

/-- The empty sequence is permissible. -/
theorem isPermissible_nil : IsPermissible n ℓ [] :=
  ⟨⟨List.nodup_nil, by simp [IsSignedSet]⟩, by simp⟩

/-- The empty sequence has exactly one neighbor, the sequence `(1)`. -/
theorem exists_unique_neighbor (hℓ : IsLabelling n ℓ) (hno : NoOpposite n ℓ) :
    ∃ t : {s // IsPermissible n ℓ s}, t.1 = [1] ∧
      ∀ u, (graph n ℓ).Adj ⟨[], isPermissible_nil⟩ u ↔ u = t := by
  obtain ⟨h1, h2⟩ := isRemovable_append hℓ hno isPermissible_nil (List.not_mem_nil (a := 1))
    (Nat.zero_le _) (label_zero hℓ _)
  refine ⟨⟨[1], h2.isPermissible h1⟩, rfl, fun u ↦ ?_⟩
  rw [graph_adj_iff hℓ hno, Subtype.ext_iff]
  constructor
  · rintro (h | ⟨i, hi, -, h⟩)
    · exact (h.1 rfl).elim
    · rw [Nat.le_zero.1 hi, label_zero hℓ] at h
      exact h
  · intro h
    exact .inr ⟨0, le_rfl, by simp, by rw [label_zero hℓ]; exact h⟩

/-- A nonempty permissible sequence has exactly two neighbors. If two labels coincide, these are the
moves at their two indices; if there is an extra label, these are the move at its index and the
sequence with the extra label as an additional last term. -/
theorem exists_two_neighbors (hℓ : IsLabelling n ℓ) (hno : NoOpposite n ℓ)
    (s : {s // IsPermissible n ℓ s}) (h0 : s.1 ≠ []) :
    ∃ t t', t ≠ t' ∧ ∀ u, (graph n ℓ).Adj s u ↔ u = t ∨ u = t' := by
  rcases removable_cases s.2 with ⟨i, j, hij, hj, -, hr, hall⟩ | ⟨i, hi, hx, hr, hall⟩
  · refine ⟨⟨_, isPermissible_move hℓ s.2.1 h0 ((hr i).2 (.inl rfl))⟩,
      ⟨_, isPermissible_move hℓ s.2.1 h0 ((hr j).2 (.inr rfl))⟩,
      fun h ↦ move_ne_move s.2.1 h0 hij hj (congrArg Subtype.val h), fun u ↦ ?_⟩
    rw [graph_adj_iff hℓ hno, Subtype.ext_iff, Subtype.ext_iff]
    constructor
    · rintro (⟨-, l, hl, h⟩ | ⟨l, hl, hx, -⟩)
      · rcases (hr l).1 hl with rfl | rfl
        · exact .inl h
        · exact .inr h
      · exact (hx (hall l hl)).elim
    · rintro (h | h)
      · exact .inl ⟨h0, i, (hr i).2 (.inl rfl), h⟩
      · exact .inl ⟨h0, j, (hr j).2 (.inr rfl), h⟩
  · obtain ⟨h1, h2⟩ := isRemovable_append hℓ hno s.2 hx hi rfl
    have hi' := (hr i).2 rfl
    refine ⟨⟨_, isPermissible_move hℓ s.2.1 h0 hi'⟩, ⟨_, h2.isPermissible h1⟩,
      fun h ↦ ?_, fun u ↦ ?_⟩
    · have h3 : (move i s.1).length = s.1.length + 1 := by
        rw [show move i s.1 = _ from congrArg Subtype.val h, List.length_append,
          List.length_singleton]
      rcases hi.lt_or_eq with hlt | rfl
      · have := (move_of_lt hℓ s.2.1 hi' hlt).2.2.2
        omega
      · have h4 : (move s.1.length s.1).length = s.1.length - 1 := by
          obtain ⟨t, x, ht⟩ := (List.eq_nil_or_concat' s.1).resolve_left h0
          rw [ht, List.length_append, List.length_singleton, move_append_singleton,
            Nat.add_sub_cancel]
        omega
    · rw [graph_adj_iff hℓ hno, Subtype.ext_iff, Subtype.ext_iff]
      constructor
      · rintro (⟨-, l, hl, h⟩ | ⟨l, hl, hx', h⟩)
        · rw [(hr l).1 hl] at h
          exact .inl h
        · have hli : l = i := by
            by_contra hne
            exact hx' (hall l hl hne)
          rw [hli] at h
          exact .inr h
      · rintro (h | h)
        · exact .inl ⟨h0, i, hi', h⟩
        · exact .inr ⟨i, hi, hx, h⟩

/-- There are only finitely many permissible sequences. -/
theorem finite_permissible (n : ℕ) (ℓ : Finset ℤ → ℤ) : Finite {s // IsPermissible n ℓ s} := by
  classical
  let g (s : {s // IsPermissible n ℓ s}) (x : {x // x ∈ s.1}) : {x // x ∈ Finset.Icc (-n : ℤ) n} :=
    ⟨x.1, Finset.mem_Icc.2 (abs_le.1 (s.2.1.2 x.1 (List.mem_toFinset.2 x.2)).2.1)⟩
  have hg (s) : Function.Injective (g s) := fun x y h ↦ by
    have h' : (g s x).1 = (g s y).1 := by rw [h]
    exact Subtype.ext h'
  let f (s : {s // IsPermissible n ℓ s}) :
      {l : List {x // x ∈ Finset.Icc (-n : ℤ) n} // l.Nodup} :=
    ⟨s.1.attach.map (g s), (List.nodup_attach.2 s.2.1.1).map (hg s)⟩
  refine Finite.of_injective f fun s t h ↦ Subtype.ext ?_
  have h1 := congrArg (fun l ↦ l.1.map Subtype.val) h
  simpa [f, g, Function.comp_def] using h1

/-- **The parity argument** in Section 3 of J. Matoušek, *A combinatorial proof of Kneser's
conjecture* (2004): there is a signed sequence whose label sequence contains two opposite labels.
Otherwise the graph of the permissible sequences has exactly one vertex of odd degree. -/
theorem exists_opposite_labels (hℓ : IsLabelling n ℓ) :
    ∃ s, IsSigned n s ∧ ∃ i ≤ s.length, ∃ j ≤ s.length, i < j ∧ label ℓ s i = -label ℓ s j := by
  classical
  by_contra! hno'
  have hno : NoOpposite n ℓ := fun s hs i hi j hj h ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hno' s hs i hi j hj hij h
    · have : label ℓ s i ≠ 0 := (hℓ.range _ (isSignedSet_take hs i)).1
      omega
    · exact hno' s hs j hj i hi hij (by rw [h, neg_neg])
  have := finite_permissible n ℓ
  have := Fintype.ofFinite {s // IsPermissible n ℓ s}
  obtain ⟨t, -, ht⟩ := exists_unique_neighbor hℓ hno
  have h1 : (graph n ℓ).degree ⟨[], isPermissible_nil⟩ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one]
    exact ⟨t, by ext u; simp [ht]⟩
  obtain ⟨s, hs, hodd⟩ := (graph n ℓ).exists_ne_odd_degree_of_exists_odd_degree _
    (h1 ▸ odd_one)
  obtain ⟨t, t', hne, ht⟩ := exists_two_neighbors hℓ hno s fun h ↦ hs (Subtype.ext h)
  have h2 : (graph n ℓ).degree s = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_two]
    exact ⟨t, t', hne, by ext u; simp [ht]⟩
  rw [h2] at hodd
  exact absurd hodd (by decide)

end TopComb.SignedSequence
