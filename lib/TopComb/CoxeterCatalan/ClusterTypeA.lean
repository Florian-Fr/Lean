module

public import TopComb.CoxeterCatalan.ClusterComplex
public import TopComb.SubwordComplexes.Multitriangulations

/-!
# Multi-cluster complexes of type A are complexes of multitriangulations

Consider the symmetric group on `Fin (r + 2)` with the simple reflections `s 0, …, s r`, the
transpositions of adjacent elements, and the word `0 1 … r` of the long cycle. The sorting word of
the longest element is `(0 … r) (0 … r-1) … (0)`. The word of the `k`-relevant diagonals of the
convex polygon with `2 k + r + 2` vertices in lexicographic order is the word of the multi-cluster
complex.

* `TopComb.CoxeterCatalan.sortingWord_revPerm`: the sorting word.
* `TopComb.CoxeterCatalan.subword_relevantDiagonals`: the word of the relevant diagonals.
* `TopComb.CoxeterCatalan.exists_multitriangulationComplex_eq_map`: **the complex of the sets of
  diagonals without `k + 1` pairwise crossing ones is the multi-cluster complex of the long cycle**,
  up to a strictly monotone relabeling of the vertices.
* `TopComb.CoxeterCatalan.exists_dissectionComplex_eq_map`: **for `k = 1`, the complex of the
  dissections of the convex polygon with `r + 4` vertices is the cluster complex.** By
  `TopComb.Polytopes.tightSystem_associahedron` the dissections correspond to the faces of the
  associahedron.

## References

* C. Ceballos, J.-P. Labbé, C. Stump, *Subword complexes, cluster complexes, and generalized
  multi-associahedra*, J. Algebraic Combin. 39 (2014), 17–51.
* C. Stump, *A new perspective on k-triangulations*, J. Combin. Theory Ser. A 118 (2011),
  1794–1800.
-/

@[expose] public section

open Finset TauCeti PreAbstractSimplicialComplex CoxeterSystem

namespace TopComb.CoxeterCatalan

open SubwordComplex Multitriangulation Polytopes

/-- The word `0 1 … m-1` in the letters `0, …, r`. -/
def initialWord (r m : ℕ) : List (Fin (r + 1)) := (List.range m).map (Fin.ofNat (r + 1))

/-- The word `(0 … m-1) (0 … m-2) … (0)` in the letters `0, …, r`. -/
def staircaseWord (r : ℕ) : ℕ → List (Fin (r + 1))
  | 0 => []
  | m + 1 => initialWord r (m + 1) ++ staircaseWord r m

variable {r m : ℕ} {i : Fin (r + 1)}

theorem mem_initialWord (hm : m ≤ r + 1) : i ∈ initialWord r m ↔ (i : ℕ) < m := by
  rw [initialWord, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have := List.mem_range.1 hj
    rwa [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  · exact fun h => ⟨i, List.mem_range.2 h, Fin.ofNat_val_eq_self i⟩

theorem lt_of_mem_staircaseWord (hm : m ≤ r + 1) (h : i ∈ staircaseWord r m) : (i : ℕ) < m := by
  induction m with
  | zero => exact absurd h List.not_mem_nil
  | succ m ih =>
    rcases List.mem_append.1 h with h | h
    · exact (mem_initialWord hm).1 h
    · exact (ih (by omega) h).trans m.lt_succ_self

theorem initialWord_eq_finRange (r : ℕ) : initialWord r (r + 1) = List.finRange (r + 1) := by
  refine List.ext_getElem (by simp [initialWord]) fun j h₁ h₂ => Fin.ext ?_
  have : j < r + 1 := by simpa using h₂
  simp [initialWord, Nat.mod_eq_of_lt this]

theorem staircaseWord_eq_flatMap (r m : ℕ) :
    staircaseWord r m = (List.range m).flatMap fun a => initialWord r (m - a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [staircaseWord, ih, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp

/-! ### The word of the relevant diagonals -/

/-- The relevant diagonals as a list, row by row. -/
def diagonalList (k r : ℕ) : List (ℕ ×ₗ ℕ) := (List.range (k + r + 1)).flatMap fun a =>
  (List.range (min (r + 1) (k + r + 1 - a))).map fun j => toLex (a, a + k + 1 + j)

theorem mem_diagonalList {k r : ℕ} {x : ℕ ×ₗ ℕ} :
    x ∈ diagonalList k r ↔ x ∈ relevantDiagonals k (2 * k + r + 2) := by
  rw [mem_relevantDiagonals, diagonalList, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at ha hj
    simp only [ofLex_toLex]
    omega
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(ofLex x).1, List.mem_range.2 (by omega), List.mem_map.2
      ⟨(ofLex x).2 - (ofLex x).1 - k - 1, List.mem_range.2 (by omega), ?_⟩⟩
    refine ofLex.injective (Prod.ext rfl ?_)
    simp only [ofLex_toLex]
    omega

theorem pairwise_diagonalList (k r : ℕ) : (diagonalList k r).Pairwise (· < ·) := by
  rw [diagonalList, List.pairwise_flatMap]
  refine ⟨fun a _ => List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => ?_),
    List.pairwise_lt_range.imp fun h x hx y hy => ?_⟩
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by simp only; omega⟩)
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem sort_relevantDiagonals (k r : ℕ) :
    (relevantDiagonals k (2 * k + r + 2)).sort = diagonalList k r := by
  have h : relevantDiagonals k (2 * k + r + 2) = (diagonalList k r).toFinset := by
    ext x
    rw [List.mem_toFinset, mem_diagonalList]
  have h₁ := pairwise_diagonalList k r
  rw [h]
  exact (List.toFinset_sort _ (h₁.imp ne_of_lt)).2 (h₁.imp le_of_lt)

/-- **The word of the relevant diagonals** in lexicographic order consists of `k` copies of the word
`0 1 … r` and the word `(0 … r) (0 … r-1) … (0)`. -/
theorem subword_relevantDiagonals_eq (k r : ℕ) :
    subword (letter k r) (relevantDiagonals k (2 * k + r + 2)) =
      (List.replicate k (initialWord r (r + 1))).flatten ++ staircaseWord r (r + 1) := by
  have h₁ : ((relevantDiagonals k (2 * k + r + 2)).sort).map (letter k r) =
      (List.range (k + (r + 1))).flatMap fun a => initialWord r (min (r + 1) (k + r + 1 - a)) := by
    rw [sort_relevantDiagonals, diagonalList, List.map_flatMap, add_assoc]
    congr 1
    funext a
    rw [List.map_map, initialWord]
    refine List.map_congr_left fun j _ => ?_
    change Fin.ofNat (r + 1) (a + k + 1 + j - a - k - 1) = _
    congr 1
    omega
  rw [subword, h₁, List.range_add, List.flatMap_append, List.flatMap_map,
    staircaseWord_eq_flatMap]
  congr 1
  · rw [List.flatMap_def]
    congr 1
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range], fun σ hσ => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hσ
    rw [List.mem_range] at ha
    rw [min_eq_left (by omega)]
  · refine List.flatMap_congr fun a ha => ?_
    congr 1
    omega

/-! ### The sorting word -/

/-- The word `(0 … r) (0 … r-1) … (0)` is a reduced word of the longest element. -/
theorem isReduced_staircaseWord (r : ℕ) :
    (permCoxeterSystem (r + 2)).IsReduced (staircaseWord r (r + 1)) ∧
      (permCoxeterSystem (r + 2)).wordProd (staircaseWord r (r + 1)) = Fin.revPerm := by
  have h₁ := subword_relevantDiagonals_eq 0 r
  rw [List.replicate_zero, List.flatten_nil, List.nil_append] at h₁
  have h₂ := card_relevantDiagonals 0 r
  rw [zero_mul, add_zero] at h₂
  have h₃ : (permCoxeterSystem (r + 2)).demazureProd (staircaseWord r (r + 1)) = Fin.revPerm := by
    rw [← h₁]
    exact demazure_relevantDiagonals 0 r
  have h₄ : (permCoxeterSystem (r + 2)).IsReduced (staircaseWord r (r + 1)) := by
    rw [← CoxeterSystem.length_demazureProd_eq_length_iff, h₃, ← h₂, ← h₁, length_subword]
  exact ⟨h₄, by rw [← h₃, CoxeterSystem.demazureProd_eq_wordProd_of_isReduced _ h₄]⟩

theorem isReduced_staircaseWord_of_le (hm : m ≤ r + 1) :
    (permCoxeterSystem (r + 2)).IsReduced (staircaseWord r m) := by
  induction hm using Nat.decreasingInduction with
  | self => exact (isReduced_staircaseWord r).1
  | of_succ m _ ih =>
    have := ih.drop (initialWord r (m + 1)).length
    rwa [staircaseWord, List.drop_left] at this

/-- **The sorting word of the longest element of the symmetric group** for the word `0 1 … r` is
`(0 … r) (0 … r-1) … (0)`. -/
theorem sortingWord_revPerm (r : ℕ) :
    sortingWord (permCoxeterSystem (r + 2)) (List.finRange (r + 1)) Fin.revPerm =
      staircaseWord r (r + 1) := by
  suffices H : ∀ m ≤ r + 1, sortingWord (permCoxeterSystem (r + 2)) (List.finRange (r + 1))
      ((permCoxeterSystem (r + 2)).wordProd (staircaseWord r m)) = staircaseWord r m by
    rw [← (isReduced_staircaseWord r).2]
    exact H _ le_rfl
  intro m hm
  induction m with
  | zero => exact sortingWord_one _
  | succ m ih =>
    obtain ⟨σ, hσ⟩ : ∃ σ, List.finRange (r + 1) = initialWord r (m + 1) ++ σ := by
      refine ⟨(List.finRange (r + 1)).drop (m + 1), ?_⟩
      conv_lhs => rw [← List.take_append_drop (m + 1) (List.finRange (r + 1))]
      congr 1
      rw [← initialWord_eq_finRange, initialWord, initialWord, ← List.map_take, List.take_range,
        min_eq_left hm]
    have hnd := List.nodup_finRange (r + 1)
    have hmem : ∀ i, i ∈ initialWord r (m + 1) ++ σ := fun i => hσ ▸ List.mem_finRange i
    rw [hσ] at hnd ih ⊢
    refine (sortingWord_append_append hmem (isReduced_staircaseWord_of_le hm)
      fun i hi hi' => ?_).trans (congrArg _ (ih (by omega)))
    have h₁ := lt_of_mem_staircaseWord (by omega) hi'
    exact List.disjoint_of_nodup_append hnd ((mem_initialWord hm).2 (by omega)) hi

/-! ### The comparison -/

/-- The word of the relevant diagonals is the word of the multi-cluster complex. -/
theorem subword_relevantDiagonals (k r : ℕ) :
    subword (letter k r) (relevantDiagonals k (2 * k + r + 2)) =
      multiclusterWord (permCoxeterSystem (r + 2)) k (List.finRange (r + 1)) Fin.revPerm := by
  rw [subword_relevantDiagonals_eq, multiclusterWord, sortingWord_revPerm, initialWord_eq_finRange]

/-- **Multi-cluster complexes of type `A`.** The complex of the sets of `k`-relevant diagonals of
the convex polygon with `2 k + r + 2` vertices without `k + 1` pairwise crossing ones is the
multi-cluster complex of the long cycle `s 0 s 1 … s r`. (C. Stump; C. Ceballos, J.-P. Labbé and
C. Stump.) -/
theorem exists_multitriangulationComplex_eq_map (k r : ℕ) :
    ∃ e : Fin (multiclusterWord (permCoxeterSystem (r + 2)) k (List.finRange (r + 1))
        Fin.revPerm).length ↪o ℕ ×ₗ ℕ,
      univ.map e.toEmbedding = relevantDiagonals k (2 * k + r + 2) ∧
      multitriangulationComplex k (2 * k + r + 2) =
        (multiclusterComplex (permCoxeterSystem (r + 2)) k (List.finRange (r + 1))
          Fin.revPerm).map e := by
  obtain ⟨e, h, -, he⟩ := exists_subwordComplex_eq_map (permCoxeterSystem (r + 2)) (letter k r)
    (relevantDiagonals k (2 * k + r + 2)) Fin.revPerm (subword_relevantDiagonals k r)
  exact ⟨e, h, (multitriangulationComplex_eq_subwordComplex k r).trans he⟩

/-- **The cluster complex of type `A`.** The dissection complex of the convex polygon with `r + 4`
vertices is isomorphic to the cluster complex of the long cycle `s 0 s 1 … s r` of the symmetric
group on `Fin (r + 2)`. (C. Ceballos, J.-P. Labbé and C. Stump.) -/
theorem exists_dissectionComplex_eq_map (r : ℕ) :
    ∃ φ : Diagonal (r + 4) ≃ Fin (multiclusterWord (permCoxeterSystem (r + 2)) 1
        (List.finRange (r + 1)) Fin.revPerm).length,
      ∀ N : Finset (Diagonal (r + 4)), N ∈ dissectionComplex (r + 4) ↔
        N.map φ.toEmbedding ∈ clusterComplex (permCoxeterSystem (r + 2)) (List.finRange (r + 1))
          Fin.revPerm := by
  obtain ⟨e, h, he⟩ := exists_multitriangulationComplex_eq_map 1 r
  rw [show 2 * 1 + r + 2 = r + 4 by omega] at h he
  have h₁ (d : Diagonal (r + 4)) : ∃ a, e a = diagonalEmbedding (r + 4) d := by
    have h₃ := mem_range_diagonalEmbedding.1 ⟨d, rfl⟩
    rw [← h] at h₃
    obtain ⟨a, -, ha⟩ := mem_map.1 h₃
    exact ⟨a, ha⟩
  choose φ hφ using h₁
  have hφ' : Function.Bijective φ := by
    refine ⟨fun d d' hd => (diagonalEmbedding (r + 4)).injective (by rw [← hφ, ← hφ, hd]),
      fun a => ?_⟩
    obtain ⟨d, hd⟩ := mem_range_diagonalEmbedding.2 (h ▸ mem_map_of_mem e.toEmbedding (mem_univ a))
    exact ⟨d, e.injective ((hφ d).trans hd)⟩
  refine ⟨Equiv.ofBijective φ hφ', fun N => ?_⟩
  rw [← map_mem_multitriangulationComplex_one_iff, he, mem_map_iff]
  have h₂ : N.map (diagonalEmbedding (r + 4)) =
      (N.map (Equiv.ofBijective φ hφ').toEmbedding).image e := by
    rw [map_eq_image, map_eq_image, image_image]
    exact image_congr fun d _ => (hφ d).symm
  rw [h₂]
  constructor
  · rintro ⟨T, hT, hT'⟩
    rwa [← image_injective e.injective hT']
  · exact fun h => ⟨_, h, rfl⟩

end TopComb.CoxeterCatalan
