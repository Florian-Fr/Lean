module

public import TopComb.Combinatorics.FocalFamilies
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Preimage
import TopComb.Combinatorics.DisjointMembers

/-!
# One-sided focal families

A family of `r` different vectors `x₀, …, x_{r-1}` is *`b`-focal* with focus `x₀`, for a letter `b`
of the alphabet, if in each coordinate in which `x₀` has the entry `b`, at least `r - 2` of the
vectors `x₁, …, x_{r-1}` have the entry `b` as well. A family is focal if and only if it is
`b`-focal for all letters `b`, with the same focus.

* `TopComb.IsOneSidedFocal`, `TopComb.isFocal_iff_forall_isOneSidedFocal`: the definition and the
  relation to focal families;
* `TopComb.maxOneSidedFocalFree`, `TopComb.maxUniformOneSidedFocalFree`: the largest size of a
  family of binary vectors of length `n` (with `k` entries `1`) without `b`-focal families of size
  `r`;
* `TopComb.maxOneSidedFocalFree_zero_eq_one`, `TopComb.maxUniformOneSidedFocalFree_zero_eq_one`: the
  symmetry between the letters `0` and `1`;
* `TopComb.card_mul_choose_le_of_uniform`: the count for families of sets with `k` elements;
* `TopComb.maxUniformOneSidedFocalFree_one_le`: the bound `(r - 1) C(n, t) / C(k, t)` with
  `t = ⌈(r - 2) k / (r - 1)⌉` for vectors with `k` entries `1`;
* `TopComb.maxOneSidedFocalFree_le_sum`: the sum of these bounds over all `k ≤ n`.

An *own subset* of a member `A` of a family is a subset of `A` that is not contained in any other
member. If `A` is not the focus of a `1`-focal family, then of any `r - 1` disjoint subsets of `A`
with `⌊k / (r - 1)⌋` elements at least one has a complement in `A` that is an own subset. Hence at
least the fraction `1 / (r - 1)` of all subsets of `A` with `t` elements are own subsets, and these
are different for different members.

## References

* N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992.
-/

@[expose] public section

open Finset Function

namespace TopComb

/-! ### Definitions -/

section Definitions

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A finite family `𝓗` of `r` vectors is *`b`-focal* with focus `x₀ ∈ 𝓗` if in every coordinate in
which `x₀` has the entry `b` at least `r - 2` of the other `r - 1` vectors have the entry `b`.
Definition 5.1 of arXiv:2010.05992. -/
def IsOneSidedFocal (b : α) (x₀ : ι → α) (𝓗 : Finset (ι → α)) : Prop :=
  x₀ ∈ 𝓗 ∧ ∀ i, x₀ i = b → #𝓗 - 2 ≤ #{y ∈ 𝓗.erase x₀ | y i = b}

/-- A family of vectors that contains no `b`-focal family of size `r`. -/
def OneSidedFocalFree (b : α) (r : ℕ) (𝓕 : Finset (ι → α)) : Prop :=
  ∀ 𝓗 ⊆ 𝓕, #𝓗 = r → ∀ x₀, ¬ IsOneSidedFocal b x₀ 𝓗

open scoped Classical in
/-- The largest number of members of a family of binary vectors of length `n` that contains no
`b`-focal family of size `r`. -/
noncomputable def maxOneSidedFocalFree (b : Fin 2) (r n : ℕ) : ℕ :=
  ({𝓕 | OneSidedFocalFree b r 𝓕} : Finset (Finset (Fin n → Fin 2))).sup card

open scoped Classical in
/-- The largest number of members of a family of binary vectors of length `n` with exactly `k`
entries `1` that contains no `b`-focal family of size `r`. -/
noncomputable def maxUniformOneSidedFocalFree (b : Fin 2) (r n k : ℕ) : ℕ :=
  ({𝓕 | OneSidedFocalFree b r 𝓕 ∧ ∀ x ∈ 𝓕, #{i | x i = 1} = k} :
    Finset (Finset (Fin n → Fin 2))).sup card

/-- A family is focal if and only if it is `b`-focal for every letter `b`, with the same focus. -/
theorem isFocal_iff_forall_isOneSidedFocal [Nonempty α] {x₀ : ι → α} {𝓗 : Finset (ι → α)} :
    IsFocal x₀ 𝓗 ↔ ∀ b, IsOneSidedFocal b x₀ 𝓗 :=
  ⟨fun h _ => ⟨h.1, fun i hi => hi ▸ h.2 i⟩,
    fun h => ⟨(h (Classical.arbitrary α)).1, fun i => (h (x₀ i)).2 i rfl⟩⟩

theorem OneSidedFocalFree.mono {b : α} {r : ℕ} {𝓕 𝓖 : Finset (ι → α)}
    (h : OneSidedFocalFree b r 𝓕) (h' : 𝓖 ⊆ 𝓕) : OneSidedFocalFree b r 𝓖 :=
  fun 𝓗 hH => h 𝓗 (hH.trans h')

/-- A permutation of the alphabet moves families without `b`-focal families to families without
`f b`-focal families. -/
theorem OneSidedFocalFree.map {b : α} {r : ℕ} {𝓕 : Finset (ι → α)}
    (h : OneSidedFocalFree b r 𝓕) (f : Equiv.Perm α) :
    OneSidedFocalFree (f b) r (𝓕.map ((Equiv.refl ι).arrowCongr f).toEmbedding) := by
  intro 𝓗 hH hc x₀ hx
  obtain ⟨𝓖, hG, rfl⟩ := subset_map_iff.1 hH
  rw [card_map] at hc
  obtain ⟨z, hz, rfl⟩ := mem_map.1 hx.1
  refine h 𝓖 hG hc z ⟨hz, fun i hi => ?_⟩
  have h1 := hx.2 i (congrArg f hi)
  rw [← map_erase, filter_map, card_map, card_map] at h1
  refine h1.trans (card_le_card fun y hy => ?_)
  obtain ⟨hy, hy'⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨hy, f.injective hy'⟩

end Definitions

/-! ### The extremal functions -/

section Extremal

variable {b : Fin 2} {r n k m : ℕ}

theorem OneSidedFocalFree.card_le_max {𝓕 : Finset (Fin n → Fin 2)} (h : OneSidedFocalFree b r 𝓕) :
    #𝓕 ≤ maxOneSidedFocalFree b r n := by
  classical exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

theorem maxOneSidedFocalFree_le
    (h : ∀ 𝓕 : Finset (Fin n → Fin 2), OneSidedFocalFree b r 𝓕 → #𝓕 ≤ m) :
    maxOneSidedFocalFree b r n ≤ m := by
  classical exact Finset.sup_le fun 𝓕 h𝓕 => h 𝓕 (mem_filter.1 h𝓕).2

theorem OneSidedFocalFree.card_le_maxUniform {𝓕 : Finset (Fin n → Fin 2)}
    (h : OneSidedFocalFree b r 𝓕) (hk : ∀ x ∈ 𝓕, #{i | x i = 1} = k) :
    #𝓕 ≤ maxUniformOneSidedFocalFree b r n k := by
  classical exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h, hk⟩)

theorem maxUniformOneSidedFocalFree_le
    (h : ∀ 𝓕 : Finset (Fin n → Fin 2), OneSidedFocalFree b r 𝓕 → (∀ x ∈ 𝓕, #{i | x i = 1} = k) →
      #𝓕 ≤ m) : maxUniformOneSidedFocalFree b r n k ≤ m := by
  classical exact Finset.sup_le fun 𝓕 h𝓕 => h 𝓕 (mem_filter.1 h𝓕).2.1 (mem_filter.1 h𝓕).2.2

private theorem maxOneSidedFocalFree_le_swap (b : Fin 2) (r n : ℕ) :
    maxOneSidedFocalFree b r n ≤ maxOneSidedFocalFree (Equiv.swap 0 1 b) r n :=
  maxOneSidedFocalFree_le fun 𝓕 h => by simpa using (h.map (Equiv.swap 0 1)).card_le_max

/-- The extremal functions for the letters `0` and `1` agree. -/
theorem maxOneSidedFocalFree_zero_eq_one (r n : ℕ) :
    maxOneSidedFocalFree 0 r n = maxOneSidedFocalFree 1 r n :=
  le_antisymm (by simpa using maxOneSidedFocalFree_le_swap 0 r n)
    (by simpa using maxOneSidedFocalFree_le_swap 1 r n)

private theorem maxUniformOneSidedFocalFree_le_swap (b : Fin 2) (r : ℕ) (hk : k ≤ n) :
    maxUniformOneSidedFocalFree b r n k ≤
      maxUniformOneSidedFocalFree (Equiv.swap 0 1 b) r n (n - k) := by
  refine maxUniformOneSidedFocalFree_le fun 𝓕 h h𝓕 => ?_
  rw [← card_map ((Equiv.refl (Fin n)).arrowCongr (Equiv.swap (0 : Fin 2) 1)).toEmbedding]
  refine (h.map (Equiv.swap 0 1)).card_le_maxUniform fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => y i = 1)
  rw [h𝓕 y hy, card_univ, Fintype.card_fin] at h1
  have h2 : ∀ i, ((Equiv.refl (Fin n)).arrowCongr (Equiv.swap (0 : Fin 2) 1)).toEmbedding y i = 1 ↔
      ¬ y i = 1 := fun i => by
    change Equiv.swap (0 : Fin 2) 1 (y i) = 1 ↔ ¬ y i = 1
    generalize y i = a
    revert a
    decide
  rw [filter_congr fun i _ => h2 i]
  omega

/-- The extremal function for the letter `0` and vectors with `k ≤ n` entries `1` is the one for the
letter `1` and vectors with `n - k` entries `1`. -/
theorem maxUniformOneSidedFocalFree_zero_eq_one (r : ℕ) (hk : k ≤ n) :
    maxUniformOneSidedFocalFree 0 r n k = maxUniformOneSidedFocalFree 1 r n (n - k) :=
  le_antisymm (by simpa using maxUniformOneSidedFocalFree_le_swap 0 r hk) (by
    simpa [Nat.sub_sub_self hk] using maxUniformOneSidedFocalFree_le_swap 1 r (Nat.sub_le n k))

end Extremal

/-! ### Own subsets -/

section OwnSubsets

variable {ι : Type*} [DecidableEq ι]

/-- **Own subsets.** Let `A` be a set with `k` elements in a family `𝓕`, and suppose that there are
no members `B₁, …, B_m` different from `A` such that every element of `A` is missing in at most one
of them. Then at least the fraction `1 / m` of all subsets of `A` with `k - ⌊k / m⌋` elements are
contained in no member of `𝓕` except `A`. -/
theorem choose_le_mul_card_own {𝓕 : Finset (Finset ι)} {A : Finset ι} {m : ℕ}
    (h : ∀ B : Fin m → Finset ι, (∀ j, B j ∈ 𝓕) → (∀ j, B j ≠ A) →
      ∃ i ∈ A, ∃ j j', i ∉ B j ∧ i ∉ B j' ∧ j ≠ j') :
    (#A).choose (#A - #A / m) ≤
      m * #{S ∈ A.powersetCard (#A - #A / m) | ∀ B ∈ 𝓕, S ⊆ B → B = A} := by
  set s := #A / m with hs
  have hsA : s ≤ #A := Nat.div_le_self _ _
  set 𝓞 := {S ∈ A.powersetCard (#A - s) | ∀ B ∈ 𝓕, S ⊆ B → B = A} with h𝓞
  by_contra! hlt
  let P : Finset ι → Prop := fun T => ∃ B ∈ 𝓕, B ≠ A ∧ A \ T ⊆ B
  classical
  have h1 : #{T ∈ A.powersetCard s | ¬ P T} ≤ #𝓞 := by
    refine card_le_card_of_injOn (A \ ·) (fun T hT => ?_) fun T hT T' hT' hTT => ?_
    · obtain ⟨hT, hP⟩ := mem_filter.1 hT
      obtain ⟨hTA, hTc⟩ := mem_powersetCard.1 hT
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, ?_⟩, fun B hB hAB => ?_⟩
      · rw [card_sdiff_of_subset hTA, hTc]
      · by_contra hne
        exact hP ⟨B, hB, hne, hAB⟩
    · have h2 := (mem_powersetCard.1 (mem_filter.1 hT).1).1
      have h3 := (mem_powersetCard.1 (mem_filter.1 hT').1).1
      rw [← Finset.sdiff_sdiff_eq_self h2, ← Finset.sdiff_sdiff_eq_self h3]
      exact congrArg (A \ ·) hTT
  have h2 := card_filter_add_card_filter_not (s := A.powersetCard s) P
  rw [card_powersetCard] at h2
  rw [Nat.choose_symm hsA] at hlt
  have h3 : (m - 1) * (#A).choose s < m * #{T ∈ A.powersetCard s | P T} := by
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain ⟨_, _, j, _⟩ := h (fun j => j.elim0) (fun j => j.elim0) fun j => j.elim0
        exact j.elim0
      · exact hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_left (m + 1) h1]
  obtain ⟨T, hT, hd⟩ := exists_pairwise_disjoint_of_mul_choose_lt (Nat.mul_div_le _ _)
    (filter_subset _ _) h3
  choose B hB hBA hTB using fun j => (mem_filter.1 (hT j)).2
  obtain ⟨i, hi, j, j', hj, hj', hne⟩ := h B hB hBA
  have hd' : Disjoint (T j) (T j') := hd hne
  refine Finset.disjoint_left.1 hd' (?_ : i ∈ T j) ?_
  · exact by_contra fun hiT => hj (hTB j (mem_sdiff.2 ⟨hi, hiT⟩))
  · exact by_contra fun hiT => hj' (hTB j' (mem_sdiff.2 ⟨hi, hiT⟩))

/-- Let `𝓕` be a family of sets with `k` elements such that for all members `A` and `B₁, …, B_m ≠ A`
some element of `A` is missing in two of the sets `B_j`. Then `|𝓕| C(k, t) ≤ m C(n, t)` with
`t = k - ⌊k / m⌋`, where `n` is the size of the ground set. -/
theorem card_mul_choose_le_of_uniform [Fintype ι] {𝓕 : Finset (Finset ι)} {k m : ℕ}
    (hk : ∀ A ∈ 𝓕, #A = k)
    (h : ∀ A ∈ 𝓕, ∀ B : Fin m → Finset ι, (∀ j, B j ∈ 𝓕) → (∀ j, B j ≠ A) →
      ∃ i ∈ A, ∃ j j', i ∉ B j ∧ i ∉ B j' ∧ j ≠ j') :
    #𝓕 * k.choose (k - k / m) ≤ m * (Fintype.card ι).choose (k - k / m) := by
  let 𝓞 : Finset ι → Finset (Finset ι) := fun A =>
    {S ∈ A.powersetCard (k - k / m) | ∀ B ∈ 𝓕, S ⊆ B → B = A}
  have h1 : #(𝓕.biUnion 𝓞) ≤ (Fintype.card ι).choose (k - k / m) := by
    rw [← card_univ, ← card_powersetCard]
    refine card_le_card fun S hS => ?_
    obtain ⟨A, -, hS⟩ := mem_biUnion.1 hS
    exact mem_powersetCard_univ.2 (mem_powersetCard.1 (mem_filter.1 hS).1).2
  have hd : ∀ A ∈ 𝓕, ∀ A' ∈ 𝓕, A ≠ A' → Disjoint (𝓞 A) (𝓞 A') := fun A hA A' _ hne =>
    Finset.disjoint_left.2 fun S hS hS' => hne <|
      (mem_filter.1 hS').2 A hA (mem_powersetCard.1 (mem_filter.1 hS).1).1
  rw [card_biUnion hd] at h1
  refine le_trans ?_ (Nat.mul_le_mul_left m h1)
  rw [← smul_eq_mul, mul_sum]
  refine card_nsmul_le_sum _ _ _ fun A hA => ?_
  have h2 := choose_le_mul_card_own (h A hA)
  rw [hk A hA] at h2
  convert h2

end OwnSubsets

/-! ### The bounds -/

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One-sided focal families of vectors with the same number of ones.** A family of binary vectors
with exactly `k` entries `1` that contains no `1`-focal family of size `r ≥ 2` has at most
`(r - 1) C(n, t) / C(k, t)` members, where `n` is the length and `t = ⌈(r - 2) k / (r - 1)⌉`. -/
theorem OneSidedFocalFree.card_le_div {r k : ℕ} (hr : 2 ≤ r) {𝓕 : Finset (ι → Fin 2)}
    (h : OneSidedFocalFree 1 r 𝓕) (hk : ∀ x ∈ 𝓕, #{i | x i = 1} = k) :
    (#𝓕 : ℝ) ≤ (r - 1) * ((Fintype.card ι).choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ /
      k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊) := by
  rw [ceil_mul_div_eq_sub hr]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℝ) - 1 = m by push_cast; ring, ← mul_div_assoc,
    le_div_iff₀ (by exact_mod_cast Nat.choose_pos (Nat.sub_le _ _))]
  have hk' : ∀ x ∈ 𝓕, #(binaryEquiv ι x) = k := fun x hx => by
    rw [← hk x hx]
    exact congrArg card (by ext i; simp)
  have h1 := card_mul_choose_le_of_uniform (m := m) (k := k)
    (𝓕 := 𝓕.map (binaryEquiv ι).toEmbedding)
    (fun A hA => by obtain ⟨x, hx, rfl⟩ := mem_map.1 hA; exact hk' x hx) fun A hA B hB hBA => ?_
  · rw [card_map] at h1
    exact_mod_cast h1
  obtain ⟨x₀, h0, rfl⟩ := mem_map.1 hA
  choose y hy hyB using fun j => mem_map.1 (hB j)
  obtain rfl : (fun j => (binaryEquiv ι).toEmbedding (y j)) = B := funext hyB
  by_contra! hcon
  simp only [Equiv.coe_toEmbedding, mem_binaryEquiv] at hcon
  have hne : ∀ j, y j ≠ x₀ := fun j hj => hBA j (congrArg _ hj)
  have hinj : Injective y := fun j j' hjj => by_contra fun hj => hne j <| by
    refine (binaryEquiv ι).injective (Eq.symm (eq_of_subset_of_card_le (fun i hi => ?_) ?_))
    · rw [mem_binaryEquiv] at hi ⊢
      by_contra h2
      exact hj (hcon i hi j j' h2 (hjj ▸ h2))
    · rw [hk' _ h0, hk' _ (hy j)]
  have hc : #(univ.image y) = m := by simp [card_image_of_injective _ hinj]
  have hx : x₀ ∉ univ.image y := by simpa using hne
  refine h (insert x₀ (univ.image y)) ?_ (by rw [card_insert_of_notMem hx, hc]) x₀
    ⟨mem_insert_self _ _, fun i hi => ?_⟩
  · simpa [insert_subset_iff, h0, image_subset_iff] using hy
  rw [card_insert_of_notMem hx, erase_insert hx, hc]
  have h2 := card_filter_add_card_filter_not (s := univ.image y) (fun y => y i = 1)
  have h3 : #{y ∈ univ.image y | ¬ y i = 1} ≤ 1 := card_le_one.2 fun a ha b hb => by
    obtain ⟨ha, ha'⟩ := mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := mem_filter.1 hb
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j', -, rfl⟩ := mem_image.1 hb
    rw [hcon i hi j j' ha' hb']
  omega

/-- **The extremal function for one-sided focal families of vectors with `k` ones.** For `r ≥ 2`,
`g(n, k) ≤ (r - 1) C(n, t) / C(k, t)` with `t = ⌈(r - 2) k / (r - 1)⌉`. Theorem 5.2 of
arXiv:2010.05992, there for `r ≥ 3` and `k ≤ n`. -/
theorem maxUniformOneSidedFocalFree_one_le {r : ℕ} (hr : 2 ≤ r) (n k : ℕ) :
    (maxUniformOneSidedFocalFree 1 r n k : ℝ) ≤
      (r - 1) * (n.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ /
        k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊) := by
  classical
  obtain ⟨𝓕, h, h'⟩ := exists_mem_eq_sup
    ({𝓕 | OneSidedFocalFree 1 r 𝓕 ∧ ∀ x ∈ 𝓕, #{i | x i = 1} = k} :
      Finset (Finset (Fin n → Fin 2)))
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun 𝓢 hS hc => by simp_all; omega, by simp⟩⟩ card
  have h1 := (mem_filter.1 h).2
  have h2 := h1.1.card_le_div hr h1.2
  rw [Fintype.card_fin] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [← h', maxUniformOneSidedFocalFree]

/-- **The extremal function for one-sided focal families.** For `r ≥ 2` and `b = 0, 1`,
`g(n) ≤ (r - 1) ∑_{k ≤ n} C(n, t_k) / C(k, t_k)` with `t_k = ⌈(r - 2) k / (r - 1)⌉`. The bound in
summation form of Corollary 5.3 of arXiv:2010.05992, there for `r ≥ 3`. -/
theorem maxOneSidedFocalFree_le_sum {r : ℕ} (hr : 2 ≤ r) (b : Fin 2) (n : ℕ) :
    (maxOneSidedFocalFree b r n : ℝ) ≤
      (r - 1) * ∑ k ∈ range (n + 1), (n.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ : ℝ) /
        k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ := by
  classical
  have hb : maxOneSidedFocalFree b r n = maxOneSidedFocalFree 1 r n := by
    rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl
    · exact maxOneSidedFocalFree_zero_eq_one r n
    · rfl
  have h1 : maxOneSidedFocalFree 1 r n ≤
      ∑ k ∈ range (n + 1), maxUniformOneSidedFocalFree 1 r n k := by
    refine maxOneSidedFocalFree_le fun 𝓕 h => ?_
    rw [card_eq_sum_card_fiberwise (f := fun x : Fin n → Fin 2 => #{i | x i = 1})
      (t := range (n + 1)) fun x _ => ?_]
    · exact sum_le_sum fun k _ => (h.mono (filter_subset _ _)).card_le_maxUniform fun x hx =>
        (mem_filter.1 hx).2
    · have h2 := card_le_univ ({i | x i = 1} : Finset (Fin n))
      rw [Fintype.card_fin] at h2
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le h2))
  rw [hb, mul_sum]
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun k _ => maxUniformOneSidedFocalFree_one_le hr n k

end Bounds

end TopComb
