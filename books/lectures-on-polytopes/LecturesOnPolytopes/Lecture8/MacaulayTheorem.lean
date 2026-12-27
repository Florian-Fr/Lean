module

public import Mathlib.Algebra.MvPolynomial.Division
public import TopComb.FaceNumbers.MSequences
public import TopComb.SimplicialPolytopes.MultisetMulticomplexes

/-!
# Lecture 8: multisets, and the theorem of Macaulay with shellable complexes

G. M. Ziegler, *Lectures on Polytopes*, Section 8.5, pp. 264–268.

The elements of sets and multisets are the natural numbers from `0` on, so that the number `b`
stands for the element `b + 1` of the text. The order `multisetColex M < multisetColex N` is the
reverse lexicographic order on multisets, and `multisetSegment k m` is the set of the first `m`
multisets of size `k`. A multicomplex is a finite set of multisets that contains the empty multiset
and with a multiset all its submultisets.

The bijection (8.33) is `spread`, and the map `Φ_d` is `multisetFacet d`. In the numbering of the
text `Φ_d` takes a multiset `{b_1 ≤ ⋯ ≤ b_k}` of elements from `1` on to the set
`{1, …, d - k} ∪ {b_i + d - k + i | 1 ≤ i ≤ k}`. This is the composition described on p. 266 for
multisets with elements from `0` on.
-/

public section

open Finset PreAbstractSimplicialComplex TopComb.AlgebraicShifting TopComb.GTheorem
open TopComb.SimplicialPolytopes

namespace LecturesOnPolytopes

/-! ### Multisets -/

/-- **The number of multisets** (pp. 264–265). There are `binom (n + k - 1) k` multisets of size `k`
with elements in a set of `n` elements. -/
theorem page_264_card (n k : ℕ) :
    {M : Multiset ℕ | Multiset.card M = k ∧ ∀ x ∈ M, x < n}.ncard = (n + k - 1).choose k := by
  have h : {M : Multiset ℕ | Multiset.card M = k ∧ ∀ x ∈ M, x < n} =
      ((powersetCard k (range (n + k - 1))).image collapse : Finset (Multiset ℕ)) := by
    ext M
    rw [mem_coe, mem_image]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨spread M, mem_powersetCard.2 ⟨spread_subset_range_iff.2 h, card_spread M⟩,
        collapse_spread M⟩
    · rintro ⟨G, hG, rfl⟩
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hG
      have h3 := (card_collapse G).trans h2
      refine ⟨h3, spread_subset_range_iff.1 ?_⟩
      rwa [h3, spread_collapse]
  rw [h, Set.ncard_coe_finset, card_image_of_injective _ collapse_injective, card_powersetCard,
    card_range]

/-- **Multisets, integer vectors, and monomials** (p. 264). A multiset is given by the vector of its
multiplicities, and submultisets correspond to smaller vectors, and to divisors of monomials. So
multicomplexes correspond to finite order ideals of integer vectors and to finite sets of monomials
that are closed under taking factors. -/
theorem page_264_monomials {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R] [IsDomain R]
    (M N : Multiset ι) :
    (M ≤ N ↔ Multiset.toFinsupp M ≤ Multiset.toFinsupp N) ∧
      (M ≤ N ↔ MvPolynomial.monomial (Multiset.toFinsupp M) (1 : R) ∣
        MvPolynomial.monomial (Multiset.toFinsupp N) 1) ∧
      Function.Bijective (Multiset.toFinsupp : Multiset ι → ι →₀ ℕ) := by
  have h : M ≤ N ↔ Multiset.toFinsupp M ≤ Multiset.toFinsupp N :=
    (Finsupp.orderIsoMultiset (ι := ι)).symm.le_iff_le.symm
  refine ⟨h, ?_, Multiset.toFinsupp.bijective⟩
  rw [h, MvPolynomial.monomial_dvd_monomial]
  simp

/-- **The reverse lexicographic order on multisets** (p. 265). Let `a` be the largest element of the
first multiset, and `b` the largest element of the second one. The first multiset is smaller than
the second one if and only if `a < b`, or `a = b` and this holds after deletion of one copy of this
element from both. -/
theorem page_265_order {a b : ℕ} {M N : Multiset ℕ} (ha : ∀ x ∈ M, x ≤ a) (hb : ∀ x ∈ N, x ≤ b) :
    multisetColex (a ::ₘ M) < multisetColex (b ::ₘ N) ↔
      a < b ∨ a = b ∧ multisetColex M < multisetColex N :=
  multisetColex_cons_lt_cons_iff ha hb

/-- **The bijection (8.33)** (pp. 264–265) between the multisets of size `k` with elements in
`{0, …, n - 1}` and the sets of `k` elements in `{0, …, n + k - 2}`. It takes the multiset with the
elements `b_0 ≤ b_1 ≤ ⋯ ≤ b_(k-1)` to the set `{b_0, b_1 + 1, …, b_(k-1) + k - 1}`, and it respects
the reverse lexicographic orders. -/
theorem display_8_33 (n k : ℕ) :
    (∀ b : Fin k → ℕ, Monotone b → spread (univ.val.map b) = univ.image fun i => b i + i) ∧
      Set.BijOn spread {M | Multiset.card M = k ∧ ∀ x ∈ M, x < n}
        {G | G.card = k ∧ G ⊆ range (n + k - 1)} ∧
      ∀ M N : Multiset ℕ, Multiset.card M = k → Multiset.card N = k →
        (multisetColex M < multisetColex N ↔ toColex (spread M) < toColex (spread N)) := by
  refine ⟨fun b hb => spread_map_of_monotone hb, ⟨?_, spread_injective.injOn, ?_⟩,
    fun M N hM hN => multisetColex_lt_iff (hM.trans hN.symm)⟩
  · rintro M ⟨rfl, h⟩
    exact ⟨card_spread M, spread_subset_range_iff.2 h⟩
  · rintro G ⟨rfl, h⟩
    refine ⟨collapse G, ⟨card_collapse G, spread_subset_range_iff.1 ?_⟩, spread_collapse G⟩
    rwa [spread_collapse, card_collapse]

/-- **The enumeration of the multisets** of size `k ≥ 1` (p. 265). The first `m` of them in the
reverse lexicographic order form a set of `m` elements that contains with a multiset all smaller
multisets of size `k`, and the bijection (8.33) takes them to the first `m` sets with `k`
elements. -/
theorem page_265_segment {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (multisetSegment k m).card = m ∧ (∀ M ∈ multisetSegment k m, Multiset.card M = k) ∧
      (∀ M ∈ multisetSegment k m, ∀ N : Multiset ℕ, Multiset.card N = k →
        multisetColex N < multisetColex M → N ∈ multisetSegment k m) ∧
      (multisetSegment k m).image spread = colexSegment k m := by
  refine ⟨card_multisetSegment fun h => by omega, fun M hM => card_eq_of_mem_multisetSegment hM,
    fun M hM N hN hlt => mem_multisetSegment_of_lt hM hN hlt, ?_⟩
  rw [multisetSegment, image_image]
  exact (image_congr fun G _ => spread_collapse G).trans image_id

/-- **The map `Φ_d`** (p. 266). For `k ≤ d` it takes the multiset with the elements
`b_0 ≤ ⋯ ≤ b_(k-1)` to the set
`{0, …, d - k - 1} ∪ {b_i + i + d - k + 1 | 0 ≤ i < k}` of `d` elements, which arises from the
multiset by addition of `1` to all elements, adjunction of `d - k` zeros, and the map (8.33). It is
injective on the multisets of size at most `d`. -/
theorem page_266_facets {d k : ℕ} (hk : k ≤ d) {b : Fin k → ℕ} (hb : Monotone b) :
    multisetFacet d (univ.val.map b) =
        spread ((univ.val.map b).map (· + 1) + Multiset.replicate (d - k) 0) ∧
      multisetFacet d (univ.val.map b) =
        range (d - k) ∪ univ.image (fun i => b i + i + (d - k) + 1) ∧
      (multisetFacet d (univ.val.map b)).card = d ∧
      Set.InjOn (multisetFacet d) {M | Multiset.card M ≤ d} := by
  have hcard : Multiset.card (univ.val.map b) = k := by simp
  refine ⟨by rw [multisetFacet, hcard], ?_, card_multisetFacet (hcard.trans_le hk),
    multisetFacet_injOn d⟩
  rw [multisetFacet_eq, hcard, spread_map_of_monotone hb, image_image]
  rfl

/-! ### The theorem of Macaulay -/

/-- **M-sequences** (p. 268). The sequence `h_0, …, h_d`, continued by `0`, is an M-sequence if and
only if `h_0 = 1` and `h_(k-1) ≥ ∂^k(h_k)` for `1 ≤ k ≤ d`. -/
theorem page_268_mSequence {d : ℕ} {h : ℕ → ℕ} :
    (IsMSequence fun k => if k ≤ d then h k else 0) ↔
      h 0 = 1 ∧ ∀ k, 1 ≤ k → k ≤ d → divisorBound k (h k) ≤ h (k - 1) := by
  rw [isMSequence_iff]
  simp only [Nat.zero_le, ite_true]
  refine and_congr_right fun h0 => ⟨fun hh k hk hkd => ?_, fun hh i hi => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    cases i with
    | zero =>
      rw [zero_add, Nat.sub_self, h0]
      simpa using divisorBound_le_choose (r := 0) (t := h 1 + 1) (x := h 1) (by simp)
    | succ i =>
      have := hh (i + 1) (by omega)
      rw [ite_eq_left hkd, ite_eq_left (by omega)] at this
      exact divisorBound_le_iff.2 this
  · by_cases hid : i + 1 ≤ d
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [ite_eq_left hid, ite_eq_left (by omega)]
      exact divisorBound_le_iff.1 (hh (j + 2) (by omega) hid)
    · rw [ite_eq_right hid]
      exact Nat.zero_le _

/-- **Theorem 8.34** (p. 267), the theorem of Macaulay, with the additions by Stanley and by
Björner, Frankl and Stanley. For a sequence `h = (h_0, …, h_d)` of natural numbers, `d ≥ 1`, the
following conditions are equivalent.

* The sequence is the f-vector of a multicomplex, which consists of multisets of size at most `d`.
* The first `h_k` multisets of size `k` in the reverse lexicographic order, for `0 ≤ k ≤ d`, form a
  multicomplex. As there is only one multiset of size `0`, `h_0 = 1` is part of the condition.
* One has `h_0 = 1` and `h_(k-1) ≥ ∂^k(h_k)` for `1 ≤ k ≤ d`.
* The sequence is the h-vector of a shellable simplicial complex of dimension `d - 1`.
* The sets `Φ_d(M)`, for the first `h_k` multisets `M` of size `k`, `0 ≤ k ≤ d`, are the facets of a
  shellable simplicial complex of dimension `d - 1` with the h-vector `h`. -/
theorem theorem_8_34 {d : ℕ} (hd : 1 ≤ d) (h : ℕ → ℕ) : List.TFAE [
    ∃ S : Finset (Multiset ℕ), 0 ∈ S ∧ (∀ M ∈ S, ∀ N ≤ M, N ∈ S) ∧
      (∀ M ∈ S, Multiset.card M ≤ d) ∧
        ∀ k ≤ d, (S.filter fun M => Multiset.card M = k).card = h k,
    h 0 = 1 ∧ ∀ k ≤ d, ∀ M ∈ multisetSegment k (h k), ∀ N ≤ M,
      N ∈ multisetSegment (Multiset.card N) (h (Multiset.card N)),
    h 0 = 1 ∧ ∀ k, 1 ≤ k → k ≤ d → divisorBound k (h k) ≤ h (k - 1),
    ∃ (ι : Type) (K : PreAbstractSimplicialComplex ι), K ≠ ⊥ ∧ K.IsShellable (d - 1) ∧
      ∀ k ≤ d, K.hNumber d k = h k,
    ∃ K : PreAbstractSimplicialComplex ℕ, K ≠ ⊥ ∧ K.IsShellable (d - 1) ∧
      (∀ σ, Maximal (· ∈ K) σ ↔ ∃ k ≤ d, ∃ M ∈ multisetSegment k (h k), multisetFacet d M = σ) ∧
        ∀ k ≤ d, K.hNumber d k = h k] := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  tfae_have 1 ↔ 3 := exists_multicomplex_iff.trans page_268_mSequence
  tfae_have 3 → 2 := by
    intro h3
    refine ⟨h3.1, fun k hk M hM N hN => ?_⟩
    obtain rfl := card_eq_of_mem_multisetSegment hM
    exact (mem_multisetSegments.1 (mem_multisetSegments_of_le (page_268_mSequence.2 h3)
      (mem_multisetSegments.2 ⟨hk, hM⟩) hN)).2
  tfae_have 2 → 5 := by
    rintro ⟨h0, h2⟩
    obtain ⟨m, F, hm, h3, -, h4, -, h5⟩ := exists_shellable_multisetFacet (D := D) h0
      fun M hM N hN => by
        obtain ⟨h3, h4⟩ := mem_multisetSegments.1 hM
        exact mem_multisetSegments.2 ⟨(Multiset.card_le_card hN).trans h3, h2 _ h3 M h4 N hN⟩
    refine ⟨_, ?_, isShellable_iff.2 ⟨m, _, h4, rfl⟩, fun σ => ?_, h5⟩
    · intro hbot
      have h6 := (TopComb.Shelling.maximal_mem_ofFacets_iff
        (isShellingOrder_iff_finset.1 h4).1).2 ⟨⟨0, hm⟩, rfl⟩
      rw [hbot] at h6
      exact TopComb.notMem_bot h6.prop
    · rw [TopComb.Shelling.maximal_mem_ofFacets_iff (isShellingOrder_iff_finset.1 h4).1]
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨h6, h7⟩ := mem_multisetSegments.1 ((h3 _).2 ⟨i, rfl⟩)
        exact ⟨_, h6, _, h7, rfl⟩
      · rintro ⟨k, hk, M, hM, rfl⟩
        obtain rfl := card_eq_of_mem_multisetSegment hM
        obtain ⟨i, rfl⟩ := (h3 M).1 (mem_multisetSegments.2 ⟨hk, hM⟩)
        exact ⟨i, rfl⟩
  tfae_have 5 → 4 := fun ⟨K, h1, h2, _, h3⟩ => ⟨ℕ, K, h1, h2, h3⟩
  tfae_have 4 → 3 := by
    rintro ⟨ι, K, hne, hK, hh⟩
    obtain ⟨g, hg, hgh⟩ :=
      TopComb.FaceNumbers.exists_isMSequence_hNumber_of_isShellable hK hne
    rw [← page_268_mSequence]
    have h1 : (fun k => if k ≤ D + 1 then h k else 0) = fun k => if k ≤ D + 1 then g k else 0 := by
      funext k
      split_ifs with hk
      · exact_mod_cast (hh k hk).symm.trans (hgh k)
      · rfl
    rw [h1]
    exact hg.truncate (D + 1)
  tfae_finish

/-- **The shelling in the proof of Theorem 8.34** (p. 267). Let `h_0 = 1`, and suppose that the
first `h_k` multisets of size `k`, for `0 ≤ k ≤ d`, form a multicomplex, `d ≥ 1`. Then the reverse
lexicographic order of the sets `Φ_d(M)`, where `M` runs through this multicomplex, is a shelling
order, and the restriction set of the facet `Φ_d(M)` for a multiset `M` of size `k` is `Φ_d(M)`
without the vertices `0, …, d - k - 1`; it has `k` elements. -/
theorem page_267_shelling {d : ℕ} (hd : 1 ≤ d) {h : ℕ → ℕ} (h0 : h 0 = 1)
    (hlow : ∀ k ≤ d, ∀ M ∈ multisetSegment k (h k), ∀ N ≤ M,
      N ∈ multisetSegment (Multiset.card N) (h (Multiset.card N))) :
    ∃ (m : ℕ) (F : Fin m → Multiset ℕ),
      (∀ M, (∃ k ≤ d, M ∈ multisetSegment k (h k)) ↔ ∃ i, F i = M) ∧
      StrictMono (fun i => toColex (multisetFacet d (F i))) ∧
      IsShellingOrder (d - 1) (fun i => multisetFacet d (F i)) ∧
      ∀ i, restrictionSet (fun i => multisetFacet d (F i)) i =
          multisetFacet d (F i) \ range (d - Multiset.card (F i)) ∧
        (restrictionSet (fun i => multisetFacet d (F i)) i).card = Multiset.card (F i) := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨m, F, -, h3, h4, h5, h6, -⟩ := exists_shellable_multisetFacet (D := D) h0
    fun M hM N hN => by
      obtain ⟨h3, h4⟩ := mem_multisetSegments.1 hM
      exact mem_multisetSegments.2 ⟨(Multiset.card_le_card hN).trans h3, hlow _ h3 M h4 N hN⟩
  refine ⟨m, F, fun M => ?_, h4, h5, fun i => ⟨h6 i, ?_⟩⟩
  · rw [← h3, mem_multisetSegments]
    constructor
    · rintro ⟨k, hk, hM⟩
      obtain rfl := card_eq_of_mem_multisetSegment hM
      exact ⟨hk, hM⟩
    · exact fun hM => ⟨_, hM⟩
  · rw [h6 i, card_multisetFacet_sdiff (mem_multisetSegments.1 ((h3 _).2 ⟨i, rfl⟩)).1]

/-- **Theorem 8.34, the implication (iv) ⇒ (i)** (p. 267), for complexes with vertices in an
arbitrary set: the h-vector of a shellable complex is an M-sequence. -/
theorem theorem_8_34_iv_i {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    ∃ g, IsMSequence g ∧ ∀ i, K.hNumber (d + 1) i = g i :=
  TopComb.FaceNumbers.exists_isMSequence_hNumber_of_isShellable hK hne

/-- **Example** (p. 268). The sequence `(1, 3, 3, h_3)` is an M-sequence if and only if
`h_3 ≤ 4`. -/
theorem page_268_example (h₃ : ℕ) :
    (IsMSequence fun k => [1, 3, 3, h₃].getD k 0) ↔ h₃ ≤ 4 := by
  rw [isMSequence_iff]
  have h1 : pseudopower 2 3 = 4 := by decide +kernel
  have h2 : 3 ≤ pseudopower 1 3 := by decide +kernel
  constructor
  · rintro ⟨-, h⟩
    have := h 2 two_ne_zero
    simpa [h1] using this
  · intro h
    refine ⟨rfl, fun i hi => ?_⟩
    match i, hi with
    | 1, _ => simpa using h2
    | 2, _ => simpa [h1] using h
    | i + 3, _ => simp

end LecturesOnPolytopes
