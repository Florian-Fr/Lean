module

public import SmallCoverColoring.Resolutions
public import TopComb.Polytopes.CyclicPolars
public import TopComb.QuasitoricManifolds.OrbitPolytopes
public import TopComb.QuasitoricManifolds.Resolution.ChromaticNumbers

/-!
# The upper bound for the chromatic number is attained

This file contains Theorem 1 of arXiv:2611.31219: for every `n ≥ 4` there is a simple polytope of
dimension `n` with the chromatic number `2ⁿ - 1` that is the orbit space of a small cover.

The chromatic number of a polytope `P` is the chromatic number of `facetIntersectionGraph P`, the
graph of the facets where two facets are adjacent if they intersect. `IsNonsingularLabelling R P ν`
means that `ν` is a characteristic map over `R`: for every vertex the labels of the facets through
this vertex form a basis. `HasSmallCover P ν` means that the space defined by `ν` is a compact
Hausdorff manifold with a locally standard action of `{1, -1}ⁿ` whose orbit space is homeomorphic to
`P`, by a homeomorphism that respects the facets, with the isotropy groups given by `ν`.

## Main results

* `SmallCoverColoring.chromaticNumber_le`: the bounds of Davis and Januszkiewicz.
* `SmallCoverColoring.exists_of_spanning`, `SmallCoverColoring.exists_image_eq`: characteristic maps
  with a given image.
* `SmallCoverColoring.theorem_1`, `SmallCoverColoring.theorem_1_smallCover`,
  `SmallCoverColoring.theorem_1_exists`: Theorem 1.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex Relation TopComb.Polytopes TopComb.Polytope TopComb.PolytopeTverberg
  TopComb.QuasitoricManifolds

namespace SmallCoverColoring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem add_two_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- The number of nonzero vectors of `(ℤ/2)ⁿ`. -/
theorem ncard_ne_zero (n : ℕ) : {x : Fin n → ZMod 2 | x ≠ 0}.ncard = 2 ^ n - 1 := by
  have h1 : {x : Fin n → ZMod 2 | x ≠ 0} = {0}ᶜ := by ext; simp
  rw [h1, ncard_compl, ncard_singleton, Nat.card_eq_fintype_card]
  simp [ZMod.card]

/-- The nonzero vectors span `(ℤ/2)ⁿ`. -/
theorem span_ne_zero (n : ℕ) : Submodule.span (ZMod 2) {x : Fin n → ZMod 2 | x ≠ 0} = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  by_cases hx : x = 0
  · rw [hx]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span hx

/-- Two different nonzero vectors over `ℤ/2` are linearly independent. -/
theorem linearIndependent_pair_of_ne {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] {x y : U}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : LinearIndependent (ZMod 2) ![x, y] := by
  rw [LinearIndependent.pair_iff' hx]
  intro a ha
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · exact hy (by rw [← ha, zero_smul])
  · exact hxy (by rw [← ha, one_smul])

/-- **The bounds of Davis and Januszkiewicz**: if a simple polytope `P` of dimension `n` has a
characteristic map over `ℤ/2`, then `n ≤ χ(P) ≤ 2ⁿ - 1`. -/
theorem chromaticNumber_le {n : ℕ} {P : Set E} (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = n) {ν : Set E → Fin n → ZMod 2}
    (hν : IsNonsingularLabelling (ZMod 2) P ν) :
    (n : ℕ∞) ≤ (facetIntersectionGraph P).chromaticNumber ∧
      (facetIntersectionGraph P).chromaticNumber ≤ (2 ^ n - 1 : ℕ) := by
  refine ⟨hd ▸ affineDim_le_chromaticNumber hP hs, ?_⟩
  rw [← ncard_ne_zero n]
  exact hν.chromaticNumber_le_ncard hP (toFinite _) fun F hF => hν.ne_zero hP hF

/-- **Labels from a spanning set**, after Proposition 13 of arXiv:2611.31219. Let `n ≥ 4`, let `X`
be a set of `N + 1 ≥ n + 1` nonzero vectors that spans `(ℤ/2)ⁿ`, let `P₀` be a polytope that is
combinatorially polar to the cyclic polytope of dimension `n` with `N + 1` vertices, and let `ν` be
a bijection of the facets of `P₀` onto `X`. Then a simple polytope `P` of dimension `n` can be
obtained from `P₀` by truncations of faces of codimension at least `3`, such that `P` admits a
characteristic map `Λ` over `ℤ/2` that extends `ν` and has the image `X`, and `χ(P) = |X|`. -/
theorem exists_of_spanning {n N : ℕ} (hn : 4 ≤ n) (hnN : n ≤ N) {X : Set (Fin n → ZMod 2)}
    (hX : X.ncard = N + 1) (hX0 : 0 ∉ X) (hXs : Submodule.span (ZMod 2) X = ⊤)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {P₀ : Set E} (hP₀ : IsPolytope P₀)
    (hpol : IsCombinatoriallyPolar (cyclicPolytope n t) P₀) (ν : {F : Set E // IsFacet P₀ F} ≃ X) :
    ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2), ReflTransGen (TruncationStep 3) P₀ P ∧
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling (ZMod 2) P Λ ∧
      (∀ F, Λ (F.1 ∩ P) = ν F) ∧ Λ '' {F | IsFacet P F} = X ∧
      (facetIntersectionGraph P).chromaticNumber = X.ncard := by
  classical
  have hs := isSimple_of_isCombinatoriallyPolar_cyclicPolytope ht hP₀ hpol
  have hd := affineDim_of_isCombinatoriallyPolar_cyclicPolytope ht hnN hP₀ hpol
  let ν' : Set E → Fin n → ZMod 2 := fun F => if h : IsFacet P₀ F then ν ⟨F, h⟩ else 0
  have hν' {F : Set E} (hF : IsFacet P₀ F) : ν' F = ν ⟨F, hF⟩ := dite_eq_left hF
  have hνX : ∀ F, IsFacet P₀ F → ν' F ∈ X := fun F hF => hν' hF ▸ (ν _).2
  have h0 : ∀ F, IsFacet P₀ F → ν' F ≠ 0 := fun F hF h => hX0 (h ▸ hνX F hF)
  obtain ⟨P, Λ, hst, hns, hΛX, hlab⟩ := exists_truncationSteps_of_labelling (m := 3) hP₀ hs
    (by rw [hd, Module.finrank_fin_fun]) hXs hνX h0 (fun F G hF hG hFG _ => by
      rw [LinearIndepOn.pair_iff _ hFG, ← LinearIndependent.pair_iff]
      refine linearIndependent_pair_of_ne (h0 F hF) (h0 G hG) fun h => hFG ?_
      rw [hν' hF, hν' hG] at h
      exact congrArg Subtype.val (ν.injective (Subtype.ext h))) fun _ _ h => h
  obtain ⟨hP, hsP, hdP, -⟩ := truncationSteps_isSimple hst hP₀ hs
  have hpres := truncationSteps_preservesFacetIntersections le_rfl hst hP₀ hs
  refine ⟨P, Λ, hst, hP, hsP, hdP.trans hd, hns, fun F => (hlab F.1 F.2).trans (hν' F.2), ?_,
    le_antisymm (hns.chromaticNumber_le_ncard hP (toFinite _) hΛX) ?_⟩
  · refine subset_antisymm (by rintro _ ⟨F, hF, rfl⟩; exact hΛX F hF) fun x hx => ?_
    obtain ⟨F, hF⟩ := ν.surjective ⟨x, hx⟩
    exact ⟨F.1 ∩ P, hpres.isFacet F.1 F.2, by rw [hlab F.1 F.2, hν' F.2, hF]⟩
  refine le_trans ?_ hpres.chromaticNumber_le
  have := (finite_facets hP₀).to_subtype
  have := Fintype.ofFinite {F // IsFacet P₀ F}
  rw [hs.facetIntersectionGraph_eq hP₀ (by omega),
    facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope ht hn hnN hP₀ hpol,
    SimpleGraph.chromaticNumber_top, ← Nat.card_eq_fintype_card, hX]
  exact (congrArg Nat.cast ((Nat.card_coe_set_eq {F | IsFacet P₀ F}).trans
    (ncard_facets_of_isCombinatoriallyPolar_cyclicPolytope ht (by omega) hnN hP₀ hpol))).ge

/-- **Theorem 1 of arXiv:2611.31219.** Let `n ≥ 4`, let `P₀` be a polytope that is combinatorially
polar to the cyclic polytope of dimension `n` with `2ⁿ - 1` vertices, and let `ν` be an arbitrary
bijection of the facets of `P₀` onto the nonzero vectors of `(ℤ/2)ⁿ`. Then a simple polytope `P` of
dimension `n` can be obtained from `P₀` by truncations of faces of codimension at least `3`, such
that `P` admits a characteristic map `Λ` over `ℤ/2` that extends `ν`, and `χ(P) = 2ⁿ - 1`. -/
theorem theorem_1 {n N : ℕ} (hn : 4 ≤ n) (hN : N + 1 = 2 ^ n - 1) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) {P₀ : Set E} (hP₀ : IsPolytope P₀)
    (hpol : IsCombinatoriallyPolar (cyclicPolytope n t) P₀)
    (ν : {F : Set E // IsFacet P₀ F} ≃ {x : Fin n → ZMod 2 // x ≠ 0}) :
    ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2), ReflTransGen (TruncationStep 3) P₀ P ∧
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling (ZMod 2) P Λ ∧
      (∀ F, Λ (F.1 ∩ P) = ν F) ∧
      (facetIntersectionGraph P).chromaticNumber = (2 ^ n - 1 : ℕ) := by
  obtain ⟨P, Λ, h1, h2, h3, h4, h5, h6, -, h7⟩ := exists_of_spanning hn
    (by have := add_two_le_two_pow hn; omega) ((ncard_ne_zero n).trans hN.symm) (fun h => h rfl)
    (span_ne_zero n) ht hP₀ hpol ν
  exact ⟨P, Λ, h1, h2, h3, h4, h5, h6, by rw [h7, ncard_ne_zero]⟩

/-- Every spanning set `X` of more than `n ≥ 4` nonzero vectors of `(ℤ/2)ⁿ` is the image of a
characteristic map of a simple polytope of dimension `n` with the chromatic number `|X|`, after
Proposition 13 of arXiv:2611.31219. -/
theorem exists_image_eq {n : ℕ} (hn : 4 ≤ n) {X : Set (Fin n → ZMod 2)} (hX : n + 1 ≤ X.ncard)
    (hX0 : 0 ∉ X) (hXs : Submodule.span (ZMod 2) X = ⊤) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2),
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling (ZMod 2) P Λ ∧
      Λ '' {F | IsFacet P F} = X ∧ (facetIntersectionGraph P).chromaticNumber = X.ncard := by
  obtain ⟨N, hN⟩ : ∃ N, X.ncard = N + 1 := ⟨X.ncard - 1, by omega⟩
  have ht : StrictMono fun i : Fin (N + 1) => (i : ℝ) := fun i j h =>
    Nat.cast_lt.2 (Fin.lt_def.1 h)
  obtain ⟨P₀, hP₀, hpol⟩ := exists_isCombinatoriallyPolar_cyclicPolytope (d := n) ht (by omega)
  have h2 : Nat.card {F // IsFacet P₀ F} = Nat.card X :=
    (Nat.card_coe_set_eq {F | IsFacet P₀ F}).trans <|
      (ncard_facets_of_isCombinatoriallyPolar_cyclicPolytope ht (by omega) (by omega) hP₀
        hpol).trans (hN.symm.trans (Nat.card_coe_set_eq X).symm)
  have := (finite_facets hP₀).to_subtype
  obtain ⟨P, Λ, -, hP, hs, hd, hns, -, himg, hχ⟩ :=
    exists_of_spanning hn (by omega) hN hX0 hXs ht hP₀ hpol (Finite.card_eq.1 h2).some
  exact ⟨P, Λ, hP, hs, hd, hns, himg, hχ⟩

/-- **Theorem 1 of arXiv:2611.31219, with the small cover.** The polytope `P` and the characteristic
map `Λ` of `theorem_1` can be chosen such that `P` is the orbit space of the small cover with the
characteristic map `Λ`. -/
theorem theorem_1_smallCover {n N : ℕ} (hn : 4 ≤ n) (hN : N + 1 = 2 ^ n - 1) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) {P₀ : Set E} (hP₀ : IsPolytope P₀)
    (hpol : IsCombinatoriallyPolar (cyclicPolytope n t) P₀)
    (ν : {F : Set E // IsFacet P₀ F} ≃ {x : Fin n → ZMod 2 // x ≠ 0}) :
    ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2), ReflTransGen (TruncationStep 3) P₀ P ∧
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling (ZMod 2) P Λ ∧
      (∀ F, Λ (F.1 ∩ P) = ν F) ∧ HasSmallCover P Λ ∧
      (facetIntersectionGraph P).chromaticNumber = (2 ^ n - 1 : ℕ) := by
  obtain ⟨P, Λ, h1, h2, h3, h4, h5, h6, h7⟩ := theorem_1 hn hN ht hP₀ hpol ν
  exact ⟨P, Λ, h1, h2, h3, h4, h5, h6, h5.hasSmallCover (by omega) h2 h3 h4, h7⟩

/-- **Theorem 1 of arXiv:2611.31219, the existence statement.** For every `n ≥ 4` there is a simple
polytope of dimension `n` with the chromatic number `2ⁿ - 1` that is the orbit space of a small
cover. -/
theorem theorem_1_exists {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧
      (∃ Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2,
        IsNonsingularLabelling (ZMod 2) P Λ ∧ HasSmallCover P Λ) ∧
      (facetIntersectionGraph P).chromaticNumber = (2 ^ n - 1 : ℕ) := by
  obtain ⟨P, Λ, hP, hs, hd, hns, -, hχ⟩ := exists_image_eq hn
    (X := {x : Fin n → ZMod 2 | x ≠ 0})
    (by rw [ncard_ne_zero]; have := add_two_le_two_pow hn; omega)
    (fun h => h rfl) (span_ne_zero n)
  exact ⟨P, hP, hs, hd, ⟨Λ, hns, hns.hasSmallCover (by omega) hP hs hd⟩,
    by rw [hχ, ncard_ne_zero]⟩

end SmallCoverColoring
