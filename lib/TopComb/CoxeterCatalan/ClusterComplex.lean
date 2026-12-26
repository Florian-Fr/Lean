module

public import TopComb.CoxeterCatalan.SortingWord
public import TopComb.SubwordComplexes.BallsAndSpheres

/-!
# Cluster complexes and multi-cluster complexes as subword complexes

Let `cs` be a finite Coxeter system with longest element `w₀`, let `ω` be a word that contains every
simple reflection exactly once, and let `c` be the Coxeter element with the word `ω`. The *cluster
complex* of `c` is the subword complex of the word that consists of `ω` and the `ω`-sorting word of
`w₀`, for the element `w₀`. The *multi-cluster complex* has `k` copies of `ω` in the place of one.

* `TopComb.CoxeterCatalan.multiclusterComplex cs k ω w₀`,
  `TopComb.CoxeterCatalan.clusterComplex cs ω w₀`.
* `TopComb.CoxeterCatalan.isCombinatorialSphere_multiclusterComplex`,
  `TopComb.CoxeterCatalan.nonempty_homeomorph_sphere_multiclusterComplex`: **the multi-cluster
  complex is a sphere of dimension `k n - 1`**, where `n` is the number of the simple reflections.
* `TopComb.CoxeterCatalan.isVertexDecomposable_multiclusterComplex`: **it is vertex decomposable.**
* `TopComb.CoxeterCatalan.card_eq_iff_isReduced_multiclusterComplex`: its facets are the complements
  of the reduced words of `w₀`.
* `TopComb.CoxeterCatalan.exists_subwordComplex_eq_map`: a subword complex depends only on the word,
  up to a relabeling of the vertices.

That these complexes are the cluster complexes of S. Fomin and A. Zelevinsky and of N. Reading is a
theorem of C. Ceballos, J.-P. Labbé and C. Stump. Here the subword complex is the definition; the
comparison with the compatible sets of almost positive roots is
`TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff`, and for the symmetric group
it is compared with the triangulations of a polygon in
`TopComb.CoxeterCatalan.exists_multitriangulationComplex_eq_map`.

## References

* C. Ceballos, J.-P. Labbé, C. Stump, *Subword complexes, cluster complexes, and generalized
  multi-associahedra*, J. Algebraic Combin. 39 (2014), 17–51.
* S. Fomin, A. Zelevinsky, *Y-systems and generalized associahedra*, Ann. of Math. 158 (2003),
  977–1018.
* A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, Adv. Math. 184 (2004), 161–176.
-/

@[expose] public section

open Finset TauCeti PreAbstractSimplicialComplex CoxeterSystem

namespace TopComb.CoxeterCatalan

open SubwordComplex

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G)

/-! ### Subword complexes of lists -/

section Words

/-- The word of all positions of a list is the list. -/
theorem subword_get_univ (Q : List B) : subword Q.get univ = Q := by
  rw [subword, Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_get]

/-- The letters of the image of a set of positions under a strictly monotone map. -/
theorem subword_map {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (e : κ ↪o ι) (q : ι → B)
    (T : Finset κ) : subword q (T.map e.toEmbedding) = subword (q ∘ e) T := by
  induction T using Finset.induction_on_min with
  | empty => rw [map_empty, subword_empty, subword_empty]
  | insert a T ha ih =>
    rw [map_insert, subword_insert_min ha, subword_insert_min fun x hx => ?_, ih]
    · rfl
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact e.lt_iff_lt.2 (ha y hy)

/-- **A subword complex depends only on the word**, up to a relabeling of the positions: if `Q` is
the word of the letters of `S`, then the complex is the image of the one of the list `Q` under a
strictly monotone map. -/
theorem exists_subwordComplex_eq_map {ι : Type*} [LinearOrder ι] (q : ι → B) (S : Finset ι) (w : G)
    {Q : List B} (hQ : subword q S = Q) : ∃ e : Fin Q.length ↪o ι,
      univ.map e.toEmbedding = S ∧ (∀ a, q (e a) = Q.get a) ∧
      subwordComplex cs q S w = (subwordComplex cs Q.get univ w).map e := by
  subst hQ
  let e : Fin (subword q S).length ↪o ι := S.orderEmbOfFin (length_subword S).symm
  have h₁ : univ.map e.toEmbedding = S := map_orderEmbOfFin_univ S (length_subword S).symm
  have h₂ (a) : q (e a) = (subword q S).get a := by
    rw [List.get_eq_getElem]
    simp only [subword, List.getElem_map]
    rfl
  refine ⟨e, h₁, h₂, SetLike.ext fun F => ?_⟩
  have h₃ (T : Finset (Fin (subword q S).length)) :
      subword q (T.map e.toEmbedding) = subword (subword q S).get T := by
    rw [subword_map]
    exact congrArg (fun r => subword r T) (funext h₂)
  have h₄ (T : Finset (Fin (subword q S).length)) :
      S \ T.map e.toEmbedding = (univ \ T).map e.toEmbedding := by
    rw [map_sdiff, h₁]
  rw [mem_map_iff]
  constructor
  · intro hF
    obtain ⟨hne, hFS, h⟩ := mem_subwordComplex_iff.1 hF
    obtain ⟨T, -, rfl⟩ := subset_map_iff.1 (h₁.symm ▸ hFS)
    refine ⟨T, mem_subwordComplex_iff.2 ⟨map_nonempty.1 hne, subset_univ _, ?_⟩,
      (map_eq_image _ _).symm⟩
    rwa [h₄, h₃] at h
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hne, -, h⟩ := mem_subwordComplex_iff.1 hT
    have h₅ : T.image e = T.map e.toEmbedding := (map_eq_image _ _).symm
    rw [h₅]
    refine mem_subwordComplex_iff.2 ⟨map_nonempty.2 hne, ?_, ?_⟩
    · exact (map_subset_map.2 (subset_univ T)).trans h₁.subset
    · rwa [h₄, h₃]

end Words

/-! ### Multi-cluster complexes -/

/-- The word of the multi-cluster complex: `k` copies of the word `ω` and the `ω`-sorting word of
`w₀`. -/
noncomputable def multiclusterWord (k : ℕ) (ω : List B) (w₀ : G) : List B :=
  (List.replicate k ω).flatten ++ sortingWord cs ω w₀

/-- **The multi-cluster complex** (C. Ceballos, J.-P. Labbé and C. Stump): the subword complex for
`w₀` of the word of `k` copies of `ω` and the `ω`-sorting word of `w₀`. -/
noncomputable def multiclusterComplex (k : ℕ) (ω : List B) (w₀ : G) :
    PreAbstractSimplicialComplex (Fin (multiclusterWord cs k ω w₀).length) :=
  subwordComplex cs (multiclusterWord cs k ω w₀).get univ w₀

/-- **The cluster complex** of the Coxeter element with the word `ω`: the subword complex for the
longest element `w₀` of the word of `ω` and the `ω`-sorting word of `w₀`. -/
noncomputable abbrev clusterComplex (ω : List B) (w₀ : G) :
    PreAbstractSimplicialComplex (Fin (multiclusterWord cs 1 ω w₀).length) :=
  multiclusterComplex cs 1 ω w₀

variable {cs} {k : ℕ} {ω : List B} {w₀ : G}

theorem length_eq_natCard (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) : ω.length = Nat.card B := by
  classical
  let _ : Fintype B := ⟨ω.toFinset, fun i => List.mem_toFinset.2 (hω' i)⟩
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hω]
  rfl

/-- The number of the letters. -/
theorem length_multiclusterWord (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) :
    (multiclusterWord cs k ω w₀).length = cs.length w₀ + k * Nat.card B := by
  rw [multiclusterWord, List.length_append, length_sortingWord hω', List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul, length_eq_natCard hω hω', add_comm]

/-- The Demazure product of the word is the longest element. -/
theorem demazureProd_multiclusterWord (hω' : ∀ i, i ∈ ω) (hw : cs.IsLongest w₀) :
    cs.demazureProd (multiclusterWord cs k ω w₀) = w₀ := by
  refine BruhatLE.antisymm (cs := cs) (hw.bruhatLE _) ?_
  exact cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.2
    ⟨_, List.sublist_append_right _ _, wordProd_sortingWord hω' w₀⟩

/-- **Multi-cluster complexes are vertex decomposable.** -/
theorem isVertexDecomposable_multiclusterComplex :
    IsVertexDecomposable (multiclusterComplex cs k ω w₀) :=
  isVertexDecomposable_subwordComplex

/-! ### The positions of the two parts of the word -/

section Positions

variable (cs) in
theorem multiclusterWord_one (ω : List B) (w₀ : G) :
    multiclusterWord cs 1 ω w₀ = ω ++ sortingWord cs ω w₀ := by
  rw [multiclusterWord, List.replicate_one, List.flatten_singleton]

theorem length_multiclusterWord_one : (multiclusterWord cs 1 ω w₀).length =
    ω.length + (sortingWord cs ω w₀).length := by
  rw [multiclusterWord_one, List.length_append]

variable (cs ω w₀) in
/-- The positions of the word `ω` in the word of the cluster complex. -/
noncomputable def leftPos :
    Fin ω.length ↪o Fin (multiclusterWord cs 1 ω w₀).length :=
  OrderEmbedding.ofStrictMono (fun a => ⟨a, by rw [length_multiclusterWord_one]; omega⟩)
    fun _ _ hab => hab

variable (cs ω w₀) in
/-- The positions of the sorting word in the word of the cluster complex. -/
noncomputable def rightPos :
    Fin (sortingWord cs ω w₀).length ↪o Fin (multiclusterWord cs 1 ω w₀).length :=
  OrderEmbedding.ofStrictMono
    (fun a => ⟨ω.length + a, by rw [length_multiclusterWord_one]; omega⟩)
    fun _ _ hab => Nat.add_lt_add_left hab _

theorem leftPos_lt_rightPos (a : Fin ω.length) (b : Fin (sortingWord cs ω w₀).length) :
    leftPos cs ω w₀ a < rightPos cs ω w₀ b := by
  change (a : ℕ) < ω.length + b
  omega

theorem get_leftPos (a : Fin ω.length) :
    (multiclusterWord cs 1 ω w₀).get (leftPos cs ω w₀ a) = ω.get a := by
  change (multiclusterWord cs 1 ω w₀)[(a : ℕ)]'_ = ω[(a : ℕ)]
  simp only [multiclusterWord_one]
  exact List.getElem_append_left a.2

theorem get_rightPos (a : Fin (sortingWord cs ω w₀).length) :
    (multiclusterWord cs 1 ω w₀).get (rightPos cs ω w₀ a) = (sortingWord cs ω w₀).get a := by
  change (multiclusterWord cs 1 ω w₀)[ω.length + (a : ℕ)]'_ = (sortingWord cs ω w₀)[(a : ℕ)]
  simp only [multiclusterWord_one]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

theorem eq_leftPos_or_eq_rightPos (p : Fin (multiclusterWord cs 1 ω w₀).length) :
    (∃ a, leftPos cs ω w₀ a = p) ∨ ∃ b, rightPos cs ω w₀ b = p := by
  have hp : (p : ℕ) < ω.length + (sortingWord cs ω w₀).length :=
    p.2.trans_eq length_multiclusterWord_one
  by_cases h₁ : (p : ℕ) < ω.length
  · exact Or.inl ⟨⟨p, h₁⟩, rfl⟩
  · exact Or.inr ⟨⟨p - ω.length, by omega⟩, Fin.ext (Nat.add_sub_cancel' (not_lt.1 h₁))⟩

theorem subword_union_map (T : Finset (Fin ω.length))
    (J : Finset (Fin (sortingWord cs ω w₀).length)) :
    subword (multiclusterWord cs 1 ω w₀).get
        (T.map (leftPos cs ω w₀).toEmbedding ∪ J.map (rightPos cs ω w₀).toEmbedding) =
      subword ω.get T ++ subword (sortingWord cs ω w₀).get J := by
  rw [subword_union, subword_map, subword_map]
  · congr 1
    · exact congrArg (fun q => subword q T) (funext get_leftPos)
    · exact congrArg (fun q => subword q J) (funext get_rightPos)
  · intro x hx y hy
    obtain ⟨a, -, rfl⟩ := mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := mem_map.1 hy
    exact leftPos_lt_rightPos a b

end Positions

/-! ### The sphere -/

section Sphere

variable (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) {d : ℕ} (hd : k * Nat.card B = d + 1)
include hω hω' hd

theorem card_univ_eq : (univ : Finset (Fin (multiclusterWord cs k ω w₀).length)).card =
    cs.length w₀ + d + 1 := by
  rw [Finset.card_univ, Fintype.card_fin, length_multiclusterWord hω hω', hd, add_assoc]

/-- **The facets** of the multi-cluster complex, the faces with `k n` elements, are the complements
of the reduced words of the longest element. -/
theorem card_eq_iff_isReduced_multiclusterComplex
    {F : Finset (Fin (multiclusterWord cs k ω w₀).length)} :
    F ∈ multiclusterComplex cs k ω w₀ ∧ F.card = d + 1 ↔
      cs.IsReduced (subword (multiclusterWord cs k ω w₀).get Fᶜ) ∧
        cs.wordProd (subword (multiclusterWord cs k ω w₀).get Fᶜ) = w₀ := by
  rw [multiclusterComplex, mem_and_card_iff (card_univ_eq hω hω' hd), compl_eq_univ_sdiff]
  exact and_iff_right (subset_univ F)

/-- The multi-cluster complex is pure. -/
theorem isPure_multiclusterComplex : (multiclusterComplex cs k ω w₀).IsPure d :=
  isPure_subwordComplex (card_univ_eq hω hω' hd)

/-- **Multi-cluster complexes are spheres.** Let `n` be the number of the simple reflections and let
`w₀` be the longest element. The multi-cluster complex of `k` copies of `ω` is a combinatorial
sphere of dimension `d = k n - 1`. (C. Ceballos, J.-P. Labbé and C. Stump, *Subword complexes,
cluster complexes, and generalized multi-associahedra*, 2014.) -/
theorem isCombinatorialSphere_multiclusterComplex (hw : cs.IsLongest w₀) :
    (multiclusterComplex cs k ω w₀).IsCombinatorialSphere d :=
  isCombinatorialSphere_subwordComplex (card_univ_eq hω hω' hd)
    (by rw [subword_get_univ, demazureProd_multiclusterWord hω' hw])

/-- The space of a multi-cluster complex is homeomorphic to a sphere of dimension `k n - 1`. -/
theorem nonempty_homeomorph_sphere_multiclusterComplex (hw : cs.IsLongest w₀) :
    Nonempty (Nerve.Poly (multiclusterComplex cs k ω w₀) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  nonempty_homeomorph_sphere (card_univ_eq hω hω' hd)
    (by rw [subword_get_univ, demazureProd_multiclusterWord hω' hw])

end Sphere

end TopComb.CoxeterCatalan
