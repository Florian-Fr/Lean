module

public import TopComb.SimplicialPolytopes.Macaulay
public import TopComb.SimplicialPolytopes.MulticomplexShelling

/-!
# The theorem of Macaulay for multicomplexes of multisets

A multicomplex is a finite set of finite multisets that contains with a multiset all its
submultisets. Here the elements of the multisets are natural numbers.

* `TopComb.SimplicialPolytopes.multisetSegments d h`: the multisets that are for some `k ≤ d` among
  the first `h k` multisets of size `k` in the colexicographic order.
* `TopComb.SimplicialPolytopes.exists_multicomplex_iff`: the numbers `h 0, …, h d` count the
  multisets of each size in a multicomplex if and only if they are an M-sequence, continued by `0`.
* `TopComb.SimplicialPolytopes.mem_multisetSegments_of_le`: for an M-sequence the set
  `multisetSegments d h` is a multicomplex.
* `TopComb.SimplicialPolytopes.exists_shellable_multisetFacet`: if `multisetSegments d h` is a
  multicomplex, the sets `multisetFacet d M` of its elements are the facets of a shellable complex
  with the h-vector `h`.

## References

* F. S. Macaulay, *Some properties of enumeration in the theory of modular systems*, Proc. London
  Math. Soc. 26 (1927), 531–555.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 8.34.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.GTheorem

namespace TopComb.SimplicialPolytopes

/-! ### Multisets with elements in `{0, …, r - 1}` -/

section Embedding

variable {r : ℕ}

/-- The multiset of natural numbers with the multiplicities `m`. -/
noncomputable def finMultiset (m : Fin r →₀ ℕ) : Multiset ℕ :=
  (Finsupp.toMultiset m).map Fin.val

theorem count_finMultiset (m : Fin r →₀ ℕ) (v : Fin r) : (finMultiset m).count (v : ℕ) = m v := by
  rw [finMultiset, Multiset.count_map_eq_count' _ _ Fin.val_injective, Finsupp.count_toMultiset]

theorem count_finMultiset_of_le (m : Fin r →₀ ℕ) {v : ℕ} (hv : r ≤ v) :
    (finMultiset m).count v = 0 := by
  rw [Multiset.count_eq_zero, finMultiset, Multiset.mem_map]
  rintro ⟨w, -, rfl⟩
  exact absurd w.2 (not_lt.2 hv)

theorem card_finMultiset (m : Fin r →₀ ℕ) : Multiset.card (finMultiset m) = m.degree := by
  rw [finMultiset, Multiset.card_map, Finsupp.card_toMultiset]
  rfl

theorem finMultiset_le_iff {m n : Fin r →₀ ℕ} : finMultiset m ≤ finMultiset n ↔ m ≤ n := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h v
    have := h v
    rwa [count_finMultiset, count_finMultiset] at this
  · intro h v
    rcases lt_or_ge v r with hv | hv
    · have := h ⟨v, hv⟩
      rwa [← count_finMultiset, ← count_finMultiset] at this
    · rw [count_finMultiset_of_le m hv, count_finMultiset_of_le n hv]

theorem finMultiset_injective : Function.Injective (finMultiset (r := r)) := fun _ _ h =>
  (finMultiset_le_iff.1 h.le).antisymm (finMultiset_le_iff.1 h.ge)

theorem exists_finMultiset_eq {M : Multiset ℕ} (hM : ∀ x ∈ M, x < r) :
    ∃ m : Fin r →₀ ℕ, finMultiset m = M := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun v => M.count (v : ℕ), Multiset.ext.2 fun v => ?_⟩
  rcases lt_or_ge v r with hv | hv
  · exact (count_finMultiset _ ⟨v, hv⟩).trans rfl
  · rw [count_finMultiset_of_le _ hv, eq_comm, Multiset.count_eq_zero]
    exact fun h => absurd (hM v h) (not_lt.2 hv)

theorem lt_of_mem_finMultiset {m : Fin r →₀ ℕ} : ∀ x ∈ finMultiset m, x < r := by
  intro x hx
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
  exact v.2

theorem multisetColex_finMultiset_lt_iff {m n : Fin r →₀ ℕ} :
    multisetColex (finMultiset m) < multisetColex (finMultiset n) ↔ toColex m < toColex n := by
  rw [multisetColex_lt_iff_count, Finsupp.Colex.lt_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    have hi : i < r := by
      by_contra h
      rw [count_finMultiset_of_le n (not_lt.1 h)] at h2
      exact absurd h2 (Nat.not_lt_zero _)
    refine ⟨⟨i, hi⟩, fun j hj => ?_, ?_⟩
    · have := h1 j hj
      rwa [count_finMultiset, count_finMultiset] at this
    · have h3 := count_finMultiset m ⟨i, hi⟩
      have h4 := count_finMultiset n ⟨i, hi⟩
      change m ⟨i, hi⟩ < n ⟨i, hi⟩
      rw [← h3, ← h4]
      exact h2
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, fun j hj => ?_, ?_⟩
    · rcases lt_or_ge j r with hj' | hj'
      · have := h1 ⟨j, hj'⟩ hj
        exact (count_finMultiset m ⟨j, hj'⟩).trans (this.trans (count_finMultiset n ⟨j, hj'⟩).symm)
      · rw [count_finMultiset_of_le m hj', count_finMultiset_of_le n hj']
    · rw [count_finMultiset, count_finMultiset]
      exact h2

/-- A multiset that is smaller than a multiset with elements below `r`, of the same size, has
elements below `r`. -/
theorem forall_lt_of_multisetColex_lt {M N : Multiset ℕ} (hM : ∀ x ∈ M, x < r)
    (h : multisetColex N < multisetColex M) : ∀ x ∈ N, x < r := by
  intro x hx
  by_contra hxr
  obtain ⟨i, h1, h2⟩ := multisetColex_lt_iff_count.1 h
  have hi : i < r := hM i (Multiset.count_pos.1 (Nat.zero_lt_of_lt h2))
  have h3 := h1 x (hi.trans_le (not_lt.1 hxr))
  have h4 : M.count x = 0 := Multiset.count_eq_zero.2 fun h => hxr (hM x h)
  rw [h4, Multiset.count_eq_zero] at h3
  exact h3 hx

end Embedding

/-! ### Multicomplexes and M-sequences -/

variable {d : ℕ} {h : ℕ → ℕ}

/-- The numbers of the multisets of each size in a multicomplex are an M-sequence. -/
theorem isMSequence_of_multicomplex {S : Finset (Multiset ℕ)} (h0 : 0 ∈ S)
    (hlow : ∀ M ∈ S, ∀ N ≤ M, N ∈ S) :
    IsMSequence fun k => (S.filter fun M => Multiset.card M = k).card := by
  let r := (S.sup fun M => M.toFinset).sup id + 1
  have hr : ∀ M ∈ S, ∀ x ∈ M, x < r := fun M hM x hx => Nat.lt_succ_iff.2
    (le_sup (f := id) (mem_of_subset (le_sup (f := fun M => M.toFinset) hM)
      (Multiset.mem_toFinset.2 hx)))
  refine ⟨r, {m | finMultiset m ∈ S}, fun m n hle hm => hlow _ hm _ (finMultiset_le_iff.2 hle),
    ?_, fun k => ?_⟩
  · have : finMultiset (0 : Fin r →₀ ℕ) = 0 := by simp [finMultiset]
    change finMultiset (0 : Fin r →₀ ℕ) ∈ S
    rwa [this]
  · refine Eq.trans ?_ (Set.ncard_coe_finset _)
    rw [← Set.ncard_image_of_injective _ (finMultiset_injective (r := r))]
    congr 1
    ext M
    simp only [Set.mem_image, coe_filter]
    constructor
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, by rw [card_finMultiset, h2]⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨m, rfl⟩ := exists_finMultiset_eq (hr M h1)
      exact ⟨m, ⟨h1, by rw [← card_finMultiset, h2]⟩, rfl⟩

/-- The multisets of natural numbers that are, for some `k ≤ d`, among the first `h k` multisets of
size `k` in the colexicographic order. -/
def multisetSegments (d : ℕ) (h : ℕ → ℕ) : Finset (Multiset ℕ) :=
  (range (d + 1)).biUnion fun k => multisetSegment k (h k)

theorem mem_multisetSegments {M : Multiset ℕ} : M ∈ multisetSegments d h ↔
    Multiset.card M ≤ d ∧ M ∈ multisetSegment (Multiset.card M) (h (Multiset.card M)) := by
  rw [multisetSegments, mem_biUnion]
  constructor
  · rintro ⟨k, hk, hM⟩
    obtain rfl := card_eq_of_mem_multisetSegment hM
    exact ⟨Nat.lt_succ_iff.1 (mem_range.1 hk), hM⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, mem_range.2 (Nat.lt_succ_iff.2 h1), h2⟩

/-- The number of the multisets of size `k` in `multisetSegments d h`. -/
theorem card_filter_multisetSegments (h0 : h 0 = 1) {k : ℕ} (hk : k ≤ d) :
    ((multisetSegments d h).filter fun M => Multiset.card M = k).card = h k := by
  have h1 : (multisetSegments d h).filter (fun M => Multiset.card M = k) =
      multisetSegment k (h k) := by
    ext M
    rw [mem_filter, mem_multisetSegments]
    constructor
    · rintro ⟨⟨-, h1⟩, rfl⟩
      exact h1
    · intro hM
      obtain rfl := card_eq_of_mem_multisetSegment hM
      exact ⟨⟨hk, hM⟩, rfl⟩
  rw [h1, card_multisetSegment]
  rintro rfl
  exact h0.le

theorem zero_mem_multisetSegments (h0 : h 0 = 1) : 0 ∈ multisetSegments d h := by
  rw [mem_multisetSegments, Multiset.card_zero, h0]
  refine ⟨Nat.zero_le d, mem_multisetSegment.2 ?_⟩
  rw [spread_zero, AlgebraicShifting.colexSegment_zero_left one_ne_zero, mem_singleton]

/-- The set `multisetSegments d h` contains with a multiset all smaller multisets of the same
size. -/
theorem mem_multisetSegments_of_lt {M N : Multiset ℕ} (hM : M ∈ multisetSegments d h)
    (hN : Multiset.card N = Multiset.card M) (hlt : multisetColex N < multisetColex M) :
    N ∈ multisetSegments d h := by
  rw [mem_multisetSegments] at hM ⊢
  rw [hN]
  exact ⟨hM.1, mem_multisetSegment_of_lt hM.2 hN hlt⟩

/-- **The compressed multicomplex** of an M-sequence `h 0, …, h d`: the first `h k` multisets of
size `k` in the colexicographic order, for `k ≤ d`, form a set that contains with a multiset all its
submultisets. -/
theorem mem_multisetSegments_of_le (hh : IsMSequence fun k => if k ≤ d then h k else 0)
    {M N : Multiset ℕ} (hM : M ∈ multisetSegments d h) (hN : N ≤ M) :
    N ∈ multisetSegments d h := by
  classical
  obtain ⟨A, h1, h2, -, h4⟩ := exists_isCompressed hh
  generalize (fun k => if k ≤ d then h k else 0) 1 = r at A h1 h2 h4
  have hfin : ∀ k, {m ∈ A | m.degree = k}.Finite := fun k =>
    (Finsupp.finite_of_degree_le k).subset fun _ hm => hm.2.le
  -- the image of the part of degree `k` is the segment of `h k` multisets
  have key : ∀ k ≤ d, (hfin k).toFinset.image finMultiset = multisetSegment k (h k) := by
    intro k hk
    have hcard : ((hfin k).toFinset.image finMultiset).card = h k := by
      rw [card_image_of_injective _ finMultiset_injective,
        ← Set.ncard_eq_toFinset_card _ (hfin k), h4 k, ite_eq_left hk]
    rw [← hcard]
    refine eq_multisetSegment (fun M hM => ?_) fun M hM N hN hlt => ?_
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hM
      rw [card_finMultiset]
      exact ((hfin k).mem_toFinset.1 hm).2
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hM
      obtain ⟨h5, h6⟩ := (hfin k).mem_toFinset.1 hm
      obtain ⟨n, rfl⟩ := exists_finMultiset_eq
        (forall_lt_of_multisetColex_lt lt_of_mem_finMultiset hlt)
      rw [card_finMultiset] at hN
      exact mem_image_of_mem _ ((hfin k).mem_toFinset.2
        ⟨h2 m h5 n (hN.trans h6.symm) (multisetColex_finMultiset_lt_iff.1 hlt), hN⟩)
  rw [mem_multisetSegments] at hM ⊢
  have hd := (Multiset.card_le_card hN).trans hM.1
  obtain ⟨m, hm, rfl⟩ := mem_image.1 ((key _ hM.1).ge hM.2)
  obtain ⟨n, rfl⟩ := exists_finMultiset_eq fun x hx =>
    lt_of_mem_finMultiset x (Multiset.mem_of_le hN hx)
  refine ⟨hd, (key _ hd).le (mem_image_of_mem _ ((hfin _).mem_toFinset.2 ⟨?_, ?_⟩))⟩
  · exact h1 (finMultiset_le_iff.1 hN) ((hfin _).mem_toFinset.1 hm).1
  · exact (card_finMultiset n).symm

/-- **The theorem of Macaulay** for finite multicomplexes: there is a multicomplex with multisets of
size at most `d` and with `h k` multisets of size `k` for `k ≤ d` if and only if `h 0, …, h d`,
continued by `0`, is an M-sequence. -/
theorem exists_multicomplex_iff : (∃ S : Finset (Multiset ℕ), 0 ∈ S ∧
      (∀ M ∈ S, ∀ N ≤ M, N ∈ S) ∧ (∀ M ∈ S, Multiset.card M ≤ d) ∧
      ∀ k ≤ d, (S.filter fun M => Multiset.card M = k).card = h k) ↔
    IsMSequence fun k => if k ≤ d then h k else 0 := by
  constructor
  · rintro ⟨S, h0, hlow, hd, hk⟩
    have h1 := isMSequence_of_multicomplex h0 hlow
    have h2 : (fun k => (S.filter fun M => Multiset.card M = k).card) =
        fun k => if k ≤ d then h k else 0 := by
      funext k
      split_ifs with h3
      · exact hk k h3
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro M hM rfl
        exact h3 (hd M hM)
    rwa [h2] at h1
  · intro hh
    have h0 : h 0 = 1 := by simpa using hh.zero
    exact ⟨multisetSegments d h, zero_mem_multisetSegments h0,
      fun _ hM _ hN => mem_multisetSegments_of_le hh hM hN,
      fun _ hM => (mem_multisetSegments.1 hM).1, fun _ hk => card_filter_multisetSegments h0 hk⟩

/-- **The shellable complex of an M-sequence** (A. Björner, P. Frankl, R. Stanley, 1987). Suppose
that `h 0 = 1` and that `multisetSegments (D + 1) h` contains with a multiset all its submultisets.
Then the sets `multisetFacet (D + 1) M` of its elements `M`, in the colexicographic order, are a
shelling of a complex of dimension `D` with the h-vector `h 0, …, h (D + 1)`. -/
theorem exists_shellable_multisetFacet {D : ℕ} (h0 : h 0 = 1)
    (hlow : ∀ M ∈ multisetSegments (D + 1) h, ∀ N ≤ M, N ∈ multisetSegments (D + 1) h) :
    ∃ (m : ℕ) (F : Fin m → Multiset ℕ), 0 < m ∧
      (∀ M, M ∈ multisetSegments (D + 1) h ↔ ∃ i, F i = M) ∧
      StrictMono (fun i => toColex (multisetFacet (D + 1) (F i))) ∧
      IsShellingOrder D (fun i => multisetFacet (D + 1) (F i)) ∧
      (∀ i, restrictionSet (fun i => multisetFacet (D + 1) (F i)) i =
        multisetFacet (D + 1) (F i) \ range (D + 1 - Multiset.card (F i))) ∧
      ∀ k ≤ D + 1, (ofFacets fun i => multisetFacet (D + 1) (F i)).hNumber (D + 1) k = h k := by
  have hne : (multisetSegments (D + 1) h).Nonempty := ⟨0, zero_mem_multisetSegments h0⟩
  have hcard : ∀ M ∈ multisetSegments (D + 1) h, Multiset.card M ≤ D + 1 := fun M hM =>
    (mem_multisetSegments.1 hM).1
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_isShellingOrder_multisetFacet hlow
    (fun M hM N hN hlt => mem_multisetSegments_of_lt hM hN hlt) hcard
  refine ⟨_, F, card_pos.2 hne, h1, h2, h3, h4, fun k hk => ?_⟩
  rw [hNumber_ofFacets_multisetFacet hne hcard h1 h3 h4, card_filter_multisetSegments h0 hk]

end TopComb.SimplicialPolytopes
