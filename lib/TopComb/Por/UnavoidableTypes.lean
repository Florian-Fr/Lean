module

public import TopComb.Combinatorics.ColorfulCount
public import TopComb.Convex.TverbergPartitions
public import TopComb.Por.StretchedTuples
public import TopComb.Por.TverbergUniversal

@[expose] public section

/-!
# Avoidable and unavoidable Tverberg types

Let `T = (r - 1)(d + 1) + 1`. A *Tverberg type* is a partition of `{0, …, T - 1}` into `r` parts,
encoded by the map `c : Fin T → Fin r` that gives the part of every position. It holds for a
sequence of `T` points of `ℝ^d` if the convex hulls of the parts have a common point (`HullsMeet
c`). A property of `T`-term sequences is *unavoidable* if every long enough sequence in general
position has a subsequence with this property, and *avoidable* otherwise. The type `c` is *colorful*
(`Colorful r d c`) if every window `{(r-1)k, …, (r-1)k + (r-1)}` meets every part exactly once.

B. Bukh, P.-S. Loh and G. Nivasch, *Classifying unavoidable Tverberg partitions* (2017),
arXiv:1611.01078, prove that the negations of the colorful types are avoidable and that the other
types are avoidable (Theorem 1.2), conjecture that the colorful types are unavoidable and that
the negations of the other types are unavoidable (Conjecture 1.3), and prove this in several cases
(Theorem 1.4). A. Pór, *Universality of vector sequences and universality of Tverberg partitions*,
arXiv:1805.07197, proves the conjecture. Here:

* `hullsMeet_stretchedPts_iff`: in the stretched sequence `stretchedPts d N` of any length, every
  `T`-term subsequence has exactly the colorful types.
* `not_hullsMeet_avoidable_of_colorful`, `hullsMeet_avoidable_of_not_colorful`: Theorem 1.2.
* `exists_subseq_hullsMeet_iff_colorful`: every long enough sequence in general position has an
  `m`-term subsequence, all of whose `T`-term subsequences have exactly the colorful types.
* `hullsMeet_unavoidable_of_colorful`, `not_hullsMeet_unavoidable_of_not_colorful`: Conjecture 1.3,
  which contains all cases of Theorem 1.4.
* `ncard_tverbergPartitions_stretchedPts`: every `T`-term subsequence of the stretched sequence has
  exactly `((r - 1)!)^d` Tverberg partitions, the number in Sierksma's conjecture.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-- The hulls of the classes of `c` meet for the points `x ∘ g` if and only if the images of the
classes are a Tverberg tuple of `x`. -/
theorem hullsMeet_comp_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n N : ℕ} (c : Fin n → Fin r)
    (x : Fin N → E) (g : Fin n ↪o Fin N) :
    HullsMeet c (x ∘ g) ↔ IsTverbergTuple x fun j => ({k | c k = j} : Finset (Fin n)).map
      g.toEmbedding := by
  have himg : ∀ j, (x ∘ g) '' {k | c k = j} =
      x '' ((({k | c k = j} : Finset (Fin n)).map g.toEmbedding : Finset (Fin N)) : Set _) :=
    fun j => by rw [Set.image_comp]; simp
  have hd : ∀ i j, i ≠ j → Disjoint (({k | c k = i} : Finset (Fin n)).map g.toEmbedding)
      (({k | c k = j} : Finset (Fin n)).map g.toEmbedding) := fun i j hij => by
    rw [disjoint_map, disjoint_filter]
    exact fun k _ hi hj => hij (hi.symm.trans hj)
  simp only [HullsMeet, IsTverbergTuple, himg]
  exact ⟨fun ⟨y, hy⟩ => ⟨hd, y, Set.mem_iInter.2 hy⟩, fun ⟨_, y, hy⟩ => ⟨y, Set.mem_iInter.1 hy⟩⟩

/-- The classes of a coloring of a `T`-term subsequence form a colorful tuple if and only if the
coloring is colorful. -/
theorem isColorfulTuple_map_iff {N : ℕ} (c : Fin ((r - 1) * (d + 1) + 1) → Fin r)
    (g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N) :
    IsColorfulTuple r d (fun j => ({k | c k = j} : Finset _).map g.toEmbedding) ↔
      Colorful r d c := by
  refine ⟨?_, fun h => ⟨g, c, h, fun _ => rfl⟩⟩
  rintro ⟨e, c', hc', h⟩
  have hmem : ∀ k, ∃ k', c' k' = c k ∧ e k' = g k := fun k => by
    have : g k ∈ (univ.filter fun k' => c' k' = c k).map e.toEmbedding := by
      rw [← h (c k)]
      exact mem_map_of_mem _ (by simp)
    obtain ⟨k', hk', h'⟩ := mem_map.1 this
    exact ⟨k', (mem_filter.1 hk').2, h'⟩
  have hge : g = e := by
    refine OrderEmbedding.range_inj_of_wellFoundedLT.1 (Set.eq_of_subset_of_card_le ?_ ?_)
    · rintro _ ⟨k, rfl⟩
      obtain ⟨k', -, hk'⟩ := hmem k
      exact ⟨k', hk'⟩
    · rw [Set.card_range_of_injective e.injective, Set.card_range_of_injective g.injective]
  subst hge
  convert hc'
  funext k
  obtain ⟨k', h1, h2⟩ := hmem k
  rw [← h1, g.injective h2]

/-- **The stretched sequence** (Theorem 1.2 of B. Bukh, P.-S. Loh and G. Nivasch, arXiv:1611.01078,
for the stretched moment curve): for every `T`-term subsequence, the convex hulls of the parts of a
type meet if and only if the type is colorful. -/
theorem hullsMeet_stretchedPts_iff (hr : 1 ≤ r) {N : ℕ}
    (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) (g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N) :
    HullsMeet c (stretchedPts d N ∘ g) ↔ Colorful r d c :=
  ⟨fun ⟨y, hy⟩ => colorful_of_occurs_stretchedPts ⟨g, y, hy⟩,
    fun h => exists_mem_convexHull_of_colorful hr g h⟩

/-- **Theorem 1.2** of B. Bukh, P.-S. Loh and G. Nivasch, *Classifying unavoidable Tverberg
partitions* (2017), arXiv:1611.01078, first half: if the type `c` is colorful, there are sequences
in general position of every length that avoid the negation of `c`, that is, `c` holds for all of
their `T`-term subsequences. -/
theorem not_hullsMeet_avoidable_of_colorful (hr : 1 ≤ r) {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : Colorful r d c) (N : ℕ) : ∃ x : Fin N → Fin d → ℝ,
      (∀ k ≤ d + 1, ∀ s : Fin k ↪ Fin N, AffineIndependent ℝ (x ∘ s)) ∧
      ∀ g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N, HullsMeet c (x ∘ g) :=
  ⟨stretchedPts d N, fun _ hk s => affineIndependent_stretchedPts hk s,
    fun g => (hullsMeet_stretchedPts_iff hr c g).2 hc⟩

/-- **Theorem 1.2** of B. Bukh, P.-S. Loh and G. Nivasch (2017), arXiv:1611.01078, second half: if
the type `c` is not colorful, there are sequences in general position of every length that avoid
`c`. -/
theorem hullsMeet_avoidable_of_not_colorful (hr : 1 ≤ r) {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : ¬ Colorful r d c) (N : ℕ) : ∃ x : Fin N → Fin d → ℝ,
      (∀ k ≤ d + 1, ∀ s : Fin k ↪ Fin N, AffineIndependent ℝ (x ∘ s)) ∧
      ∀ g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N, ¬ HullsMeet c (x ∘ g) :=
  ⟨stretchedPts d N, fun _ hk s => affineIndependent_stretchedPts hk s,
    fun g h => hc ((hullsMeet_stretchedPts_iff hr c g).1 h)⟩

/-- **Homogeneous subsequences**: every long enough sequence of points of `ℝ^d` in general position
has an `m`-term subsequence such that, for every `r ≥ 1`, all of its `T`-term subsequences have
exactly the colorful Tverberg types. This is a form of Pór's theorem (arXiv:1805.07197). -/
theorem exists_subseq_hullsMeet_iff_colorful (d m : ℕ) : ∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin d → ℝ,
    (∀ k ≤ d + 1, ∀ s : Fin k ↪ Fin N, AffineIndependent ℝ (x ∘ s)) →
    ∃ e : Fin m ↪o Fin N, ∀ r, 1 ≤ r → ∀ (c : Fin ((r - 1) * (d + 1) + 1) → Fin r)
      (g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin m),
      HullsMeet c (x ∘ e ∘ g) ↔ Colorful r d c := by
  obtain ⟨M, hM⟩ := exists_subseq_isColorfulTuple_iff d m
  refine ⟨M, fun N hN x hx => ?_⟩
  obtain ⟨e, he⟩ := hM (x ∘ Fin.castLEOrderEmb hN) fun k hk s =>
    hx k hk (s.trans (Fin.castLEOrderEmb hN).toEmbedding)
  refine ⟨e.trans (Fin.castLEOrderEmb hN), fun r hr c g => ?_⟩
  set x' := (x ∘ Fin.castLEOrderEmb hN) ∘ e with hx'
  rw [show x ∘ (e.trans (Fin.castLEOrderEmb hN)) ∘ g = x' ∘ g from rfl, hullsMeet_comp_iff,
    ← isColorfulTuple_map_iff c g]
  set S : Fin r → Finset (Fin m) := fun j => ({k | c k = j} : Finset _).map g.toEmbedding with hS
  have hSc : ∑ j, #(S j) = (r - 1) * (d + 1) + 1 := by
    simp only [hS, card_map]
    exact StretchedTuples.sum_card_filter c
  refine ⟨fun hT => ?_, fun h => ((he r hr S).1 h).1⟩
  -- a Tverberg tuple of smallest total size inside `S`
  classical
  let F : Finset (Fin r → Finset (Fin m)) :=
    univ.filter fun S' => (∀ j, S' j ⊆ S j) ∧ IsTverbergTuple x' S'
  obtain ⟨S₀, hS₀, hmin⟩ := exists_min_image F (fun S' => ∑ j, #(S' j))
    ⟨S, mem_filter.2 ⟨mem_univ _, fun _ => subset_rfl, hT⟩⟩
  obtain ⟨-, hsub, hT₀⟩ := mem_filter.1 hS₀
  have hcol : IsColorfulTuple r d S₀ := (he r hr S₀).2 ⟨hT₀, fun S' hS' hne hT' => by
    have h1 := hmin S' (mem_filter.2 ⟨mem_univ _, fun j => (hS' j).trans (hsub j), hT'⟩)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact absurd h1 (not_le.2 (sum_lt_sum (fun i _ => card_le_card (hS' i))
      ⟨j, mem_univ _, card_lt_card ((hS' j).ssubset_of_ne hj)⟩))⟩
  have hc₀ : ∑ j, #(S₀ j) = (r - 1) * (d + 1) + 1 := by
    obtain ⟨e', c', -, h⟩ := hcol
    simp only [h, card_map]
    exact StretchedTuples.sum_card_filter c'
  have : S₀ = S := funext fun j => eq_of_subset_of_card_le (hsub j) (by
    by_contra hlt
    have := sum_lt_sum (fun i (_ : i ∈ univ) => card_le_card (hsub i))
      ⟨j, mem_univ _, not_le.1 hlt⟩
    omega)
  exact this ▸ hcol

/-- **Conjecture 1.3** of B. Bukh, P.-S. Loh and G. Nivasch, *Classifying unavoidable Tverberg
partitions* (2017), arXiv:1611.01078, first half; proved by A. Pór, arXiv:1805.07197. Every colorful
type occurs in every long enough sequence in general position. The cases `d ≤ 2`, the types with
parts of sizes `2, 3, 4, …, 4` for `d = 3`, the types with parts of sizes `3, 3, 3` for `d = r = 3`,
and the zigzag type for `d = 4` are Theorem 1.4 of arXiv:1611.01078. -/
theorem hullsMeet_unavoidable_of_colorful (hr : 1 ≤ r)
    {c : Fin ((r - 1) * (d + 1) + 1) → Fin r} (hc : Colorful r d c) :
    ∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin d → ℝ,
      (∀ k ≤ d + 1, ∀ s : Fin k ↪ Fin N, AffineIndependent ℝ (x ∘ s)) →
      ∃ g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N, HullsMeet c (x ∘ g) := by
  obtain ⟨M, hM⟩ := exists_subseq_hullsMeet_iff_colorful d ((r - 1) * (d + 1) + 1)
  refine ⟨M, fun N hN x hx => ?_⟩
  obtain ⟨e, he⟩ := hM N hN x hx
  exact ⟨e, (he r hr c (OrderIso.refl _).toOrderEmbedding).2 hc⟩

/-- **Conjecture 1.3** of B. Bukh, P.-S. Loh and G. Nivasch (2017), arXiv:1611.01078, second half;
proved by A. Pór, arXiv:1805.07197. If the type `c` is not colorful, then every long enough sequence
in general position has a `T`-term subsequence for which the convex hulls of the parts of `c` have
no common point. The cases listed in `hullsMeet_unavoidable_of_colorful` are Theorem 1.4 of
arXiv:1611.01078. -/
theorem not_hullsMeet_unavoidable_of_not_colorful (hr : 1 ≤ r)
    {c : Fin ((r - 1) * (d + 1) + 1) → Fin r} (hc : ¬ Colorful r d c) :
    ∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin d → ℝ,
      (∀ k ≤ d + 1, ∀ s : Fin k ↪ Fin N, AffineIndependent ℝ (x ∘ s)) →
      ∃ g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N, ¬ HullsMeet c (x ∘ g) := by
  obtain ⟨M, hM⟩ := exists_subseq_hullsMeet_iff_colorful d ((r - 1) * (d + 1) + 1)
  refine ⟨M, fun N hN x hx => ?_⟩
  obtain ⟨e, he⟩ := hM N hN x hx
  exact ⟨e, fun h => hc ((he r hr c (OrderIso.refl _).toOrderEmbedding).1 h)⟩

/-- If the types of `T` points are exactly the colorful ones, there are `((r - 1)!)^d` Tverberg
partitions. -/
theorem ncard_tverbergPartitions_of_iff_colorful {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hr : 1 ≤ r) {x : Fin ((r - 1) * (d + 1) + 1) → E}
    (hx : ∀ c : Fin ((r - 1) * (d + 1) + 1) → Fin r, HullsMeet c x ↔ Colorful r d c) :
    (tverbergPartitions x r).ncard = (r - 1).factorial ^ d := by
  have h := factorial_mul_ncard_tverbergPartitions x r
  simp only [hx] at h
  rw [ncard_colorful hr] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) h

/-- **Sierksma's number is attained on the stretched sequence**: any `T = (r - 1)(d + 1) + 1` points
of the stretched moment curve have exactly `((r - 1)!)^d` partitions into `r` parts whose convex
hulls have a common point (cf. Theorem 4.15 of arXiv:1611.01078 for the stretched grid). -/
theorem ncard_tverbergPartitions_stretchedPts (hr : 1 ≤ r) {N : ℕ}
    (g : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N) :
    (tverbergPartitions (stretchedPts d N ∘ g) r).ncard = (r - 1).factorial ^ d :=
  ncard_tverbergPartitions_of_iff_colorful hr fun c => hullsMeet_stretchedPts_iff hr c g

end TopComb
