module

public import TopComb.Por.StretchedConverse
public import TopComb.Convex.Kirchberger

@[expose] public section

/-!
# Tverberg tuples of the stretched moment curve

The tuple form of the results of `Por/StretchedConverse.lean`, as used in arXiv:2205.04776
(Lemma 13) and in the proofs of arXiv:1710.09434 and arXiv:1712.03456.

* `IsColorfulTuple r d S`: listing `⋃ S j` increasingly, the induced coloring is colorful (in
  particular `⋃ S j` has exactly `(r - 1)(d + 1) + 1` elements).
* `card_le_of_isTverbergTuple_stretchedPts`: a Tverberg `r`-tuple of the stretched moment curve
  has at least `(r - 1)(d + 1) + 1` points.
* `isTverbergTuple_stretchedPts_iff`: pairwise disjoint index sets form a Tverberg tuple if and
  only if they contain a colorful tuple (by the multipartite Kirchberger theorem,
  `exists_isTverbergTuple_card_le`).
* `isColorfulTuple_iff_minimal`: the minimal Tverberg tuples are exactly the colorful tuples.
-/

noncomputable section

open Finset

namespace TopComb

/-- `S` is a colorful `r`-tuple in dimension `d`: listing `⋃ S j` increasingly as
`e 0 < e 1 < ⋯`, the coloring `k ↦ j` (for `e k ∈ S j`) is colorful. -/
def IsColorfulTuple (r d : ℕ) {N : ℕ} (S : Fin r → Finset (Fin N)) : Prop :=
  ∃ (e : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N) (c : Fin ((r - 1) * (d + 1) + 1) → Fin r),
    Colorful r d c ∧ ∀ j, S j = (Finset.univ.filter fun k => c k = j).map e.toEmbedding

namespace StretchedTuples

variable {r d N : ℕ}

/-- Pairwise disjoint index sets, listed increasingly, with the induced coloring. -/
theorem exists_enum (hr : 1 ≤ r) (S : Fin r → Finset (Fin N))
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ (n : ℕ) (e : Fin n ↪o Fin N) (c : Fin n → Fin r), n = ∑ j, #(S j) ∧
      ∀ j, S j = (univ.filter fun k => c k = j).map e.toEmbedding := by
  classical
  set P := univ.biUnion S with hP
  have hdisj : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S :=
    fun i _ j _ hij => hS i j hij
  set col : Fin N → Fin r := fun i => if h : ∃ j, i ∈ S j then h.choose else ⟨0, by omega⟩
    with hcoldef
  have hcol : ∀ j, ∀ i ∈ S j, col i = j := by
    intro j i hi
    have h : ∃ j, i ∈ S j := ⟨j, hi⟩
    simp only [hcoldef, dite_eq_left h]
    by_contra hne
    exact disjoint_left.1 (hS _ _ hne) h.choose_spec hi
  set e := P.orderEmbOfFin rfl
  refine ⟨#P, e, fun k => col (e k), card_biUnion hdisj, fun j => ?_⟩
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · intro hi
    have hiP : i ∈ P := mem_biUnion.2 ⟨j, mem_univ _, hi⟩
    rw [← map_orderEmbOfFin_univ P rfl, mem_map] at hiP
    obtain ⟨k, -, rfl⟩ := hiP
    exact ⟨k, hcol j _ hi, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hP' : e k ∈ P := orderEmbOfFin_mem P rfl k
    obtain ⟨j', -, hj'⟩ := mem_biUnion.1 hP'
    rw [hcol j' _ hj'] at hk
    rw [← hk]
    exact hj'

theorem image_eq {n : ℕ} {S : Fin r → Finset (Fin N)} {e : Fin n ↪o Fin N} {c : Fin n → Fin r}
    (hSj : ∀ j, S j = (univ.filter fun k => c k = j).map e.toEmbedding) (j : Fin r) :
    (stretchedPts d N ∘ e) '' {k | c k = j} = stretchedPts d N '' ↑(S j) := by
  rw [hSj j, coe_map, coe_filter, Set.image_comp]
  simp

theorem sum_card_filter {n : ℕ} (c : Fin n → Fin r) :
    ∑ j, #(univ.filter fun k => c k = j) = n := by
  rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, card_univ, Fintype.card_fin]

end StretchedTuples

open StretchedTuples

/-- **Lower bound for Tverberg tuples**: a Tverberg `r`-tuple of the stretched moment curve has at
least `(r - 1)(d + 1) + 1` points (the bound "no subset of size `N̂ - 1` admits a Tverberg
partition" of the proof of Theorem 5.1 of arXiv:1712.03456). -/
theorem card_le_of_isTverbergTuple_stretchedPts {r d N : ℕ} (hr : 1 ≤ r)
    {S : Fin r → Finset (Fin N)} (hS : IsTverbergTuple (stretchedPts d N) S) :
    (r - 1) * (d + 1) + 1 ≤ ∑ j, (S j).card := by
  obtain ⟨n, e, c, hn, hSj⟩ := exists_enum hr S hS.1
  obtain ⟨p, hp⟩ := hS.2
  rw [Set.mem_iInter] at hp
  by_contra h
  refine not_occurs_stretchedPts_of_lt (N := N) hr (by omega) c ⟨e, p, fun j => ?_⟩
  rw [image_eq hSj]
  exact hp j

theorem isColorfulTuple_of_card_eq {r d N : ℕ} (hr : 1 ≤ r) {S : Fin r → Finset (Fin N)}
    (hS : IsTverbergTuple (stretchedPts d N) S) (hcard : ∑ j, (S j).card = (r - 1) * (d + 1) + 1) :
    IsColorfulTuple r d S := by
  obtain ⟨n, e, c, hn, hSj⟩ := exists_enum hr S hS.1
  obtain rfl : n = (r - 1) * (d + 1) + 1 := hn.trans hcard
  obtain ⟨p, hp⟩ := hS.2
  rw [Set.mem_iInter] at hp
  refine ⟨e, c, colorful_of_occurs_stretchedPts ⟨e, p, fun j => ?_⟩, hSj⟩
  rw [image_eq hSj]
  exact hp j

theorem isTverbergTuple_of_isColorfulTuple {r d N : ℕ} (hr : 1 ≤ r)
    {S : Fin r → Finset (Fin N)} (h : IsColorfulTuple r d S) :
    IsTverbergTuple (stretchedPts d N) S ∧ ∑ j, (S j).card = (r - 1) * (d + 1) + 1 := by
  obtain ⟨e, c, hc, hSj⟩ := h
  refine ⟨⟨fun i j hij => ?_, ?_⟩, ?_⟩
  · rw [hSj i, hSj j, disjoint_map]
    exact disjoint_filter.2 fun k _ hi hj => hij (hi.symm.trans hj)
  · obtain ⟨p, hp⟩ := exists_mem_convexHull_of_colorful hr e hc
    refine ⟨p, Set.mem_iInter.2 fun j => ?_⟩
    rw [← image_eq hSj]
    exact hp j
  · simp only [hSj, card_map]
    exact sum_card_filter c

/-- **Tverberg tuples of the stretched moment curve**: pairwise disjoint index sets have
intersecting convex hulls if and only if they contain a colorful tuple (the reduction to
`(r - 1)(d + 1) + 1` vertices in the proofs of arXiv:1710.09434 and arXiv:1712.03456; Lemma 13 of
arXiv:2205.04776). -/
theorem isTverbergTuple_stretchedPts_iff {r d N : ℕ} (hr : 1 ≤ r) (S : Fin r → Finset (Fin N))
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    IsTverbergTuple (stretchedPts d N) S ↔ ∃ S' : Fin r → Finset (Fin N),
      (∀ j, S' j ⊆ S j) ∧ IsColorfulTuple r d S' := by
  constructor
  · intro h
    obtain ⟨S', hS'S, hS', hcard⟩ := exists_isTverbergTuple_card_le _ h
    rw [Module.finrank_fin_fun] at hcard
    have := card_le_of_isTverbergTuple_stretchedPts hr hS'
    exact ⟨S', hS'S, isColorfulTuple_of_card_eq hr hS' (by omega)⟩
  · rintro ⟨S', hS'S, hS'⟩
    obtain ⟨⟨-, p, hp⟩, -⟩ := isTverbergTuple_of_isColorfulTuple hr hS'
    rw [Set.mem_iInter] at hp
    exact ⟨hS, p, Set.mem_iInter.2 fun j =>
      convexHull_mono (Set.image_mono (coe_subset.2 (hS'S j))) (hp j)⟩

/-- **The minimal Tverberg tuples are the colorful tuples** (the property of the stretched moment
curve used in Lemma 13 of arXiv:2205.04776). -/
theorem isColorfulTuple_iff_minimal {r d N : ℕ} (hr : 1 ≤ r) (S : Fin r → Finset (Fin N)) :
    IsColorfulTuple r d S ↔ IsTverbergTuple (stretchedPts d N) S ∧
      ∀ S' : Fin r → Finset (Fin N), (∀ j, S' j ⊆ S j) → S' ≠ S →
        ¬ IsTverbergTuple (stretchedPts d N) S' := by
  constructor
  · intro h
    obtain ⟨hT, hcard⟩ := isTverbergTuple_of_isColorfulTuple hr h
    refine ⟨hT, fun S' hS'S hne hS' => ?_⟩
    have h1 := card_le_of_isTverbergTuple_stretchedPts hr hS'
    have h2 : ∑ j, (S' j).card < ∑ j, (S j).card := by
      obtain ⟨j, hj⟩ : ∃ j, S' j ≠ S j := by
        by_contra h'
        push Not at h'
        exact hne (funext h')
      exact sum_lt_sum (fun i _ => card_le_card (hS'S i))
        ⟨j, mem_univ _, card_lt_card ((hS'S j).ssubset_of_ne hj)⟩
    omega
  · rintro ⟨hT, hmin⟩
    obtain ⟨S', hS'S, hS'⟩ := (isTverbergTuple_stretchedPts_iff hr S hT.1).1 hT
    by_cases h : S' = S
    · rwa [← h]
    · exact absurd (isTverbergTuple_of_isColorfulTuple hr hS').1 (hmin S' hS'S h)

end TopComb
