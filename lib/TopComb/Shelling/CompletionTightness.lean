module

public import TopComb.Shelling.DecomposableCompletion
public import TopComb.Shelling.QuietComplexDecomposition

/-!
# The number of additional vertices is optimal

A pure `d`-dimensional `k`-decomposable complex, `d ≥ 2` and `k ≥ 1`, can be extended to the
`d`-skeleton of a simplex after `d - 2` vertices are added, see
`TopComb.IsDecomposable.extendsTo_skeleton`. For `d ≥ 3` there are 1-decomposable complexes for
which `d - 3` additional vertices do not suffice, even if only shellability has to be maintained.

* `TopComb.not_extendsTo_inflationSkeleton`: the `d`-dimensional inflation of a quiet complex cannot
  be extended to the skeleton of the simplex with at most `d - 3` additional vertices.
* `TopComb.not_extendsTo_inflationSkeleton_quietTriangles`: **the inflation of the quiet complex
  with 21 triangles** (Theorem 4.12 of arXiv:2609.32721).
* `TopComb.exists_isDecomposable_not_extendsTo`: **the number `n + d - 2` of vertices in Theorem 3.6
  cannot be replaced by `n + d - 3`, for every `d ≥ 3` and every `k ≥ 1`**.
* `TopComb.not_isShellingCompletable_inflationSkeleton_quietTriangles`: the same in terms of
  shellings.

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 4.4.
* D. Bolognini, P. Sentinelli, *Non-extendably shellable skeleta of simplices*, arXiv:2605.24732.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {V : Type*} [DecidableEq V] {d : ℕ} {A : Finset V}

omit [DecidableEq V] in
theorem addFacets_append_singleton {K : PreAbstractSimplicialComplex V} {l : List (Finset V)}
    {S : Finset V} :
    addFacets K (l ++ [S]) = addFacets K l ⊔ PreAbstractSimplicialComplex.simplex S := by
  refine SetLike.ext fun T => ?_
  simp only [PreAbstractSimplicialComplex.mem_sup, mem_addFacets, mem_simplex, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro (h | ⟨h1, H, h2 | rfl, h3⟩)
    exacts [.inl (.inl h), .inl (.inr ⟨h1, H, h2, h3⟩), .inr ⟨h1, h3⟩]
  · rintro ((h | ⟨h1, H, h2, h3⟩) | ⟨h1, h3⟩)
    exacts [.inl h, .inr ⟨h1, H, .inl h2, h3⟩, .inr ⟨h1, S, .inr rfl, h3⟩]

section Quiet

variable {M : Type*} [Fintype M] [DecidableEq M] {C : M → Finset V}
  {Γ : PreAbstractSimplicialComplex M}

/-- **Inflations of quiet complexes cannot be completed with `d - 3` additional vertices** (the
argument of Theorem 4.12 of arXiv:2609.32721). Let `Γ` be a pure two-dimensional complex that
contains all vertices and edges, but not all triangles, and at most two triangles of any four
vertices. Let `C` be a family of pairwise disjoint classes with `d - 1` elements, `d ≥ 3`, and let
`A` be a set of at most `d - 3` elements, for example of further vertices. Then the `d`-dimensional
inflation of `Γ` cannot be extended to the `d`-skeleton of the simplex one facet at a time while
maintaining shellability. -/
theorem not_extendsTo_inflationSkeleton (hΓ : IsQuiet Γ)
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d) (hCd : ∀ i, #(C i) = d - 1)
    (hAd : #A ≤ d - 3) :
    ¬ ExtendsTo (fun K => K.IsShellable d) (inflationSkeleton d C Γ)
      (simplexSkeleton d (classUnion C ∪ A)) := by
  rintro ⟨l, -, hl, hsh⟩
  set E := inflationSkeleton d C Γ with hE
  set U := classUnion C with hU
  have hEpure : E.IsPure d :=
    isPure_inflationSkeleton_of_card hC hΓ.isPure (by omega) fun i _ => hCd i
  -- a triple that is not a face
  obtain ⟨T, hT, hTΓ⟩ := hΓ.exists_notMem
  have hUcard : d + 1 ≤ #(U ∪ A) := by
    have h1 : #(T.biUnion C) = 3 * (d - 1) := by
      rw [card_biUnion fun i _ j _ hij => hC hij, sum_congr rfl fun i _ => hCd i, sum_const, hT,
        smul_eq_mul]
    have h2 : #(T.biUnion C) ≤ #(U ∪ A) := card_le_card
      ((biUnion_subset_classUnion (C := C) T).trans (subset_union_left (s₂ := A)))
    omega
  have hl' : ∀ H, H ∈ l ↔ (H ⊆ U ∪ A ∧ #H = d + 1) ∧ H ∉ E := fun H => by
    rw [hl, maximal_mem_simplexSkeleton_iff hUcard]
  -- some facet does not belong to the coning of the inflation
  have hex : ∃ i, ∃ h : i < l.length, l[i] ∩ U ∉ augFaces E := by
    have h1 : ∀ i, ∃ x, x ∈ C i := fun i => card_pos.1 (by
      rw [hCd]
      omega)
    choose x hx using h1
    have h2 : T.image x ⊆ U ∪ A := fun y hy => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact mem_union_left _ (mem_classUnion.2 ⟨i, hx i⟩)
    obtain ⟨H, h3, h4, h5⟩ := exists_subsuperset_card_eq h2
      (card_image_le.trans (by omega : #T ≤ d + 1)) hUcard
    have h6 : H ∩ U ∉ augFaces E := by
      intro h6
      rw [mem_augFaces_inflationSkeleton inter_subset_right
        ((card_le_card inter_subset_left).trans h5.le)] at h6
      have h7 : T ∈ augFaces Γ := augFaces_down _ h6 _ fun i hi =>
        mem_classSupport.2 ⟨x i, mem_inter.2 ⟨h3 (mem_image_of_mem x hi),
          mem_classUnion.2 ⟨i, hx i⟩⟩, hx i⟩
      exact hTΓ ((mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 h7)
    have h7 : H ∈ l := (hl' H).2 ⟨⟨h4, h5⟩, fun h => h6 (augFaces_down _ (.inr h) _
      inter_subset_left)⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h7
    exact ⟨i, hi, h6⟩
  -- the first such facet
  classical
  obtain ⟨hi, hSE⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  set i := Nat.find hex
  set S := l[i] with hS
  obtain ⟨⟨hSU, hSd⟩, -⟩ := (hl' S).1 (List.getElem_mem hi)
  set K := addFacets E (l.take i) with hK
  have hKS := hsh (i + 1) (by omega) hi
  rw [List.take_succ_eq_append_getElem hi, addFacets_append_singleton] at hKS
  have hKpure : K.IsPure d := isPure_addFacets hEpure fun H hH =>
    ((hl' H).1 (List.mem_of_mem_take hH)).1.2
  -- the faces of `K` in the classes are the faces of the inflation
  have hKU : ∀ R ⊆ U, (R ∈ augFaces K ↔ R ∈ augFaces E) := by
    intro R hR
    refine ⟨?_, fun h => h.imp id .inl⟩
    rintro (h | h | ⟨-, H, hH, hRH⟩)
    · exact .inl h
    · exact .inr h
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hH
      rw [List.length_take] at hj
      rw [List.getElem_take] at hRH
      have h1 := hmin j (by omega)
      push Not at h1
      exact augFaces_down _ (h1 (by omega)) _ (subset_inter hRH hR)
  have hKne : K ≠ ⊥ := fun h => by
    obtain ⟨a, -⟩ := card_pos.1 (by omega : 0 < #T)
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [hCd a]; omega : 0 < #(C a))
    have h1 : {x} ∈ K := .inl ((singleton_mem_inflationSkeleton hC hx).2
      (hΓ.mem_of_card_le _ (singleton_nonempty a) (by simp)))
    rw [h] at h1
    exact h1
  -- the facet contains two minimal nonfaces
  have h4 : 4 ≤ #(S ∩ U) := by
    have h1 := card_inter_add_card_sdiff S U
    have h2 : S \ U ⊆ A := fun x hx =>
      (mem_union.1 (hSU (mem_sdiff.1 hx).1)).resolve_left (mem_sdiff.1 hx).2
    have := card_le_card h2
    omega
  obtain ⟨N₁, N₂, h5, h6, h7, h8, h9⟩ := exists_minimal_nonfaces_inflationSkeleton hC
    hΓ.mem_of_card_le hΓ.ncard_le (by omega) (N := S ∩ U) inter_subset_right h4
    ((card_le_card inter_subset_left).trans hSd.le) fun h => hSE (.inr h)
  have hmin' : ∀ N ⊆ S ∩ U, Minimal (· ∉ augFaces E) N → Minimal (· ∉ augFaces K) N := by
    intro N hN hNE
    have hNU := hN.trans inter_subset_right
    refine ⟨fun h => hNE.prop ((hKU N hNU).1 h), fun R hR hRN => hNE.le_of_le ?_ hRN⟩
    exact fun h => hR ((hKU R (hRN.trans hNU)).2 h)
  exact not_isShellable_sup_simplex_of_minimal hKpure hKne hSd (hmin' N₁ h6 h8) (hmin' N₂ h7 h9) h5
    (h6.trans inter_subset_left) (h7.trans inter_subset_left) hKS

omit [DecidableEq M] in
/-- The vertices of the inflation are the elements of the classes. -/
theorem singleton_mem_inflationSkeleton_iff (hΓ : ∀ i, {i} ∈ Γ)
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) {x : V} :
    {x} ∈ inflationSkeleton d C Γ ↔ x ∈ classUnion C := by
  constructor
  · intro h
    exact singleton_subset_iff.1 (mem_inflationSkeleton.1 h).1.1
  · intro h
    obtain ⟨i, hi⟩ := mem_classUnion.1 h
    exact (singleton_mem_inflationSkeleton hC hi).2 (hΓ i)

end Quiet

/-- **The number of additional vertices is optimal** (Theorem 4.12 of arXiv:2609.32721). Let
`d ≥ 3`, let `C` be a family of 8 pairwise disjoint classes with `d - 1` elements, and let `E` be
the `d`-dimensional inflation of the quiet complex with 21 triangles. It is a 1-decomposable complex
with `8 (d - 1)` vertices. Let `A` be a set of at most `d - 3` elements, for example of further
vertices. Then the facets of the `d`-skeleton of the simplex that are not in `E` cannot be ordered
as `F₁, …, F_t` such that the complex generated by `E` and `F₁, …, F_i` is shellable for
`1 ≤ i ≤ t`. -/
theorem not_extendsTo_inflationSkeleton_quietTriangles {C : Fin 8 → Finset V}
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d) (hCd : ∀ i, #(C i) = d - 1)
    (hAd : #A ≤ d - 3) :
    ¬ ExtendsTo (fun K => K.IsShellable d) (inflationSkeleton d C (ofFacets quietTriangles))
      (simplexSkeleton d (classUnion C ∪ A)) :=
  not_extendsTo_inflationSkeleton isQuiet_quietTriangles hC hd hCd hAd

/-- **The number `n + d - 2` of vertices in Theorem 3.6 cannot be replaced by `n + d - 3`** (Theorem
4.12 of arXiv:2609.32721). For every `d ≥ 3` there is a pure `d`-dimensional 1-decomposable complex
`K` with the `n = 8 (d - 1)` vertices `0, …, n - 1` that cannot be extended to the `d`-skeleton of
the simplex on `n + d - 3` vertices one facet at a time while maintaining shellability. In
particular `K` is `k`-decomposable for every `k ≥ 1`, and it cannot be extended while maintaining
`k`-decomposability. -/
theorem exists_isDecomposable_not_extendsTo (hd : 3 ≤ d) :
    ∃ (n : ℕ) (K : PreAbstractSimplicialComplex ℕ), n = 8 * (d - 1) ∧ K.IsPure d ∧
      (∀ v, v < n ↔ {v} ∈ K) ∧ (∀ k, 1 ≤ k → IsDecomposable k K) ∧
      ¬ ExtendsTo (fun M => M.IsShellable d) K (simplexSkeleton d (range (n + d - 3))) ∧
      ∀ k, ¬ ExtendsTo (IsDecomposable k) K (simplexSkeleton d (range (n + d - 3))) := by
  set m := d - 1 with hm
  let C : Fin 8 → Finset ℕ := fun i => Ico (i.1 * m) (i.1 * m + m)
  have hC : Pairwise fun i j => Disjoint (C i) (C j) := by
    have h1 : ∀ i j : Fin 8, i < j → Disjoint (C i) (C j) := fun i j hij => by
      refine disjoint_left.2 fun x hx hx' => ?_
      have h2 := (mem_Ico.1 hx).2
      have h3 := (mem_Ico.1 hx').1
      have h4 : (i.1 + 1) * m ≤ j.1 * m := Nat.mul_le_mul_right m hij
      rw [Nat.succ_mul] at h4
      omega
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [h1 i j h, (h1 j i h).symm]
  have hCd : ∀ i, #(C i) = d - 1 := fun i => by simp [C, hm]
  have hU : classUnion C = range (8 * m) := by
    ext x
    rw [mem_classUnion, mem_range]
    constructor
    · rintro ⟨i, hi⟩
      have h2 := (mem_Ico.1 hi).2
      have h4 : (i.1 + 1) * m ≤ 8 * m := Nat.mul_le_mul_right m i.2
      rw [Nat.succ_mul] at h4
      omega
    · intro hx
      have hm0 : 0 < m := by omega
      refine ⟨⟨x / m, (Nat.div_lt_iff_lt_mul hm0).2 hx⟩, mem_Ico.2 ⟨Nat.div_mul_le_self x m, ?_⟩⟩
      have := Nat.div_add_mod x m
      have := Nat.mod_lt x hm0
      rw [Nat.mul_comm m] at *
      change x < x / m * m + m
      omega
  have hpure : (inflationSkeleton d C (ofFacets quietTriangles)).IsPure d :=
    isPure_inflationSkeleton_of_card hC isQuiet_quietTriangles.isPure (by omega) fun i _ => hCd i
  have hnot := not_extendsTo_inflationSkeleton_quietTriangles hC hd hCd
    (A := Ico (8 * m) (8 * m + d - 3)) (by rw [Nat.card_Ico]; omega)
  have hUA : classUnion C ∪ Ico (8 * m) (8 * m + d - 3) = range (8 * m + d - 3) := by
    rw [hU]
    ext x
    simp only [mem_union, mem_range, mem_Ico]
    omega
  rw [hUA] at hnot
  refine ⟨8 * m, _, rfl, hpure, fun v => ?_, fun k hk =>
    (isDecomposable_inflationSkeleton_quietTriangles hC hd hCd).mono hk, hnot, fun k hk =>
    hnot (hk.isShellable hpure (isPure_simplexSkeleton ?_))⟩
  · rw [singleton_mem_inflationSkeleton_iff (fun i => isQuiet_quietTriangles.mem_of_card_le _
      (singleton_nonempty i) (by simp)) hC, hU, mem_range]
  · rw [card_range]
    omega

/-- **Shellings that cannot be completed** (Theorem 4.12 of arXiv:2609.32721). Let `V` be a finite
set and `C` a family of 8 pairwise disjoint classes with `d - 1` elements in `V`, `d ≥ 3`, such that
at most `d - 3` elements of `V` belong to no class. Then the `d`-dimensional inflation of the quiet
complex with 21 triangles is 1-decomposable, and none of its shellings is an initial part of a
shelling of the `d`-skeleton of the simplex on `V`. -/
theorem not_isShellingCompletable_inflationSkeleton_quietTriangles [Fintype V]
    {C : Fin 8 → Finset V} (hC : Pairwise fun i j => Disjoint (C i) (C j)) (hd : 3 ≤ d)
    (hCd : ∀ i, #(C i) = d - 1) (hAd : #(classUnion C)ᶜ ≤ d - 3) :
    IsDecomposable 1 (inflationSkeleton d C (ofFacets quietTriangles)) ∧
      ¬ IsShellingCompletable (inflationSkeleton d C (ofFacets quietTriangles)) d := by
  have hdec := isDecomposable_inflationSkeleton_quietTriangles hC hd hCd
  refine ⟨hdec, fun h => ?_⟩
  have hpure : (inflationSkeleton d C (ofFacets quietTriangles)).IsPure d :=
    isPure_inflationSkeleton_of_card hC isQuiet_quietTriangles.isPure (by omega) fun i _ => hCd i
  obtain ⟨x, hx⟩ := card_pos.1 (by rw [hCd 0]; omega : 0 < #(C 0))
  have h1 := (isShellingCompletable_iff_extendsTo (hdec.isShellable hpure)
    (inflationSkeleton_ne_bot hC hx (isQuiet_quietTriangles.mem_of_card_le _
      (singleton_nonempty 0) (by simp)))).1 h
  refine not_extendsTo_inflationSkeleton_quietTriangles hC hd hCd hAd ?_
  rwa [union_compl, simplexSkeleton_univ]

end TopComb
