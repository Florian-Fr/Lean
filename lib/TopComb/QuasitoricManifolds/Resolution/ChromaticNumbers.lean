module

public import TopComb.Polytopes.CubeSchlegelDiagrams
public import TopComb.Polytopes.CyclicPolars
public import TopComb.QuasitoricManifolds.Resolution.LabelColorings

/-!
# Chromatic numbers of simple polytopes with nonsingular labellings

Every number `c ≥ n` is the chromatic number of the intersection graph of the facets of a simple
polytope of dimension `n ≥ 4`. By a resolution the polytope can be chosen with a nonsingular
labelling by `c` vectors, if the vector space has sufficiently many pairwise independent vectors.

## Main results

* `TopComb.QuasitoricManifolds.exists_isSimple_chromaticNumber_eq`: simple polytopes with a given
  chromatic number: polars of cyclic polytopes and the cube.
* `TopComb.QuasitoricManifolds.exists_labels`: sets of labels.
* `TopComb.QuasitoricManifolds.exists_truncationSteps_chromaticNumber_eq`: every simple polytope can
  be truncated to a polytope with a nonsingular labelling and the same chromatic number.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Theorem 8 and Corollary 7;
  `exists_truncationSteps_chromaticNumber_eq` is a form of Theorem 8.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope TopComb.PolytopeTverberg Relation

namespace TopComb.QuasitoricManifolds

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chromatic number does not decrease if the intersections of the facets are preserved. -/
theorem PreservesFacetIntersections.chromaticNumber_le {P Q : Set E}
    (h : PreservesFacetIntersections P Q) :
    (facetIntersectionGraph P).chromaticNumber ≤ (facetIntersectionGraph Q).chromaticNumber :=
  SimpleGraph.chromaticNumber_mono_of_hom h.embedding.toHom

/-- Every facet of the cube is given by a coordinate and a sign. -/
theorem exists_eq_of_isFacet_cube {n : ℕ} {F : Set (Fin n → ℝ)} (hF : IsFacet (cube n) F) :
    ∃ (j : Fin n) (s : ℝ), (s = 1 ∨ s = -1) ∧ F = {x ∈ cube n | signedCoord n s j x = 1} := by
  classical
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn (b) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
  let Φ : Fin n × Bool → Set (Fin n → ℝ) := fun p =>
    {x ∈ cube n | signedCoord n (sgn p.2) p.1 x = 1}
  have hΦ : Function.Injective Φ := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have h1 : (Pi.single j (sgn b) : Fin n → ℝ) ∈ Φ (j, b) := by
      refine ⟨mem_cube.2 fun i => ?_, ?_⟩
      · by_cases hi : i = j
        · subst hi
          rcases hsgn b with h | h <;> simp [h]
        · simp [Pi.single_eq_of_ne hi]
      · rcases hsgn b with h | h <;> simp [h]
    have h2 : sgn b' * (Pi.single j (sgn b) : Fin n → ℝ) j' = 1 := (h ▸ h1).2
    have hj : j' = j := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at h2
    subst hj
    rw [Pi.single_eq_same] at h2
    cases b <;> cases b' <;> simp [sgn] at h2 ⊢ <;> norm_num at h2
  have hsub : range Φ ⊆ {H | IsFacet (cube n) H} := by
    rintro _ ⟨p, rfl⟩
    exact isFacet_cube (hsgn p.2) p.1
  have h1 : range Φ = {H | IsFacet (cube n) H} := by
    refine eq_of_subset_of_ncard_le hsub ?_ (finite_facets (isPolytope_cube n))
    rw [ncard_facets_cube, ← image_univ, ncard_image_of_injective _ hΦ, ncard_univ]
    simp [mul_comm]
  obtain ⟨p, hp⟩ := h1.ge hF
  exact ⟨p.1, sgn p.2, hsgn p.2, hp.symm⟩

/-- The facets of the cube can be coloured by the coordinates. -/
theorem colorable_cube (n : ℕ) : (facetIntersectionGraph (cube n)).Colorable n := by
  choose j s hs hF using fun (F : Set (Fin n → ℝ)) (hF : IsFacet (cube n) F) =>
    exists_eq_of_isFacet_cube hF
  refine ⟨.mk (fun F => j F.1 F.2) fun {F G} hFG heq => hFG.1 ?_⟩
  obtain ⟨x, hxF, hxG⟩ := hFG.2
  have h1 := hxF
  have h2 := hxG
  rw [hF F.1 F.2] at h1
  rw [hF G.1 G.2] at h2
  have h1' : s F.1 F.2 * x (j F.1 F.2) = 1 := h1.2
  have h2' : s G.1 G.2 * x (j F.1 F.2) = 1 := heq ▸ h2.2
  have h3 : s F.1 F.2 = s G.1 G.2 := by
    have h4 : x (j F.1 F.2) ≠ 0 := right_ne_zero_of_mul_eq_one h1'
    exact mul_right_cancel₀ h4 (h1'.trans h2'.symm)
  rw [Subtype.ext_iff, hF F.1 F.2, hF G.1 G.2, h3, heq]

/-- **Simple polytopes with a given chromatic number.** For `c ≥ n ≥ 4` there is a simple polytope
of dimension `n` whose facets have the chromatic number `c`: for `c > n` a polar of a cyclic
polytope with `c` vertices, and for `c = n` a polytope with the face lattice of the cube. -/
theorem exists_isSimple_chromaticNumber_eq {n c : ℕ} (hn : 4 ≤ n) (hc : n ≤ c) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin n)), IsPolytope Q ∧ IsSimple Q ∧ affineDim Q = n ∧
      (facetIntersectionGraph Q).chromaticNumber = c := by
  rcases hc.eq_or_lt with rfl | hc
  · have hC := isPolytope_cube n
    have hdC := affineDim_cube n
    have h1 := exists_isCombinatoriallyPolar hC ⟨0, mem_cube.2 (by simp)⟩
    rw [hdC] at h1
    obtain ⟨R, hR, hne, hdR, hCR⟩ := h1
    have h2 := exists_isCombinatoriallyPolar hR hne
    rw [hdR] at h2
    obtain ⟨Q, hQ, -, hdQ, hRQ⟩ := h2
    have hs : IsSimple Q := (hRQ.symm.isSimple_iff hQ hR).2
      ((hCR.isSimple_iff hC hR).1 (isSimple_cube n))
    obtain ⟨e⟩ := hRQ.nonempty_graph_iso_facetGraph hR hQ (by omega)
    obtain ⟨e'⟩ := hCR.symm.nonempty_graph_iso_facetGraph hR hC (by omega)
    refine ⟨Q, hQ, hs, hdQ, le_antisymm ?_ ?_⟩
    · rw [hs.facetIntersectionGraph_eq hQ (by omega)]
      have h3 := colorable_cube n
      rw [(isSimple_cube n).facetIntersectionGraph_eq hC (by omega)] at h3
      exact (h3.of_hom (e'.toHom.comp e.symm.toHom)).chromaticNumber_le
    · have h3 := affineDim_le_chromaticNumber hQ hs
      rwa [hdQ] at h3
  · obtain ⟨N, rfl⟩ : ∃ N, c = N + 1 := ⟨c - 1, by omega⟩
    have ht : StrictMono fun i : Fin (N + 1) => (i : ℝ) := fun i j h =>
      Nat.cast_lt.2 (Fin.lt_def.1 h)
    obtain ⟨Q, hQ, h⟩ := exists_isCombinatoriallyPolar_cyclicPolytope (d := n) ht (by omega)
    have hs := isSimple_of_isCombinatoriallyPolar_cyclicPolytope ht hQ h
    have hd := affineDim_of_isCombinatoriallyPolar_cyclicPolytope ht (by omega) hQ h
    refine ⟨Q, hQ, hs, hd, ?_⟩
    have := (finite_facets hQ).to_subtype
    have := Fintype.ofFinite {F // IsFacet Q F}
    rw [hs.facetIntersectionGraph_eq hQ (by omega),
      facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope ht hn (by omega) hQ h,
      SimpleGraph.chromaticNumber_top, ← Nat.card_eq_fintype_card]
    exact congrArg Nat.cast ((Nat.card_coe_set_eq {F | IsFacet Q F}).trans
      (ncard_facets_of_isCombinatoriallyPolar_cyclicPolytope ht (by omega) (by omega) hQ h))

variable {k : Type*} {U : Type u} [Field k] [AddCommGroup U] [Module k U]

/-- **Sets of labels.** Let `Y` be a finite set that spans `U`. For every `c` between `dim U` and
the number of elements of `Y` there is a spanning subset with `c` elements. -/
theorem exists_labels {Y : Finset U} (hY : Submodule.span k (Y : Set U) = ⊤) {c : ℕ}
    (h1 : Module.finrank k U ≤ c) (h2 : c ≤ Y.card) :
    ∃ X ⊆ Y, X.card = c ∧ Submodule.span k (X : Set U) = ⊤ := by
  obtain ⟨b, hbY, hb, hli⟩ := exists_linearIndependent k (Y : Set U)
  have hfin : b.Finite := Y.finite_toSet.subset hbY
  lift b to Finset U using hfin
  have hbc : b.card = Module.finrank k U := by
    have h3 := finrank_span_eq_card hli
    rw [Subtype.range_coe, hb, hY, finrank_top] at h3
    rw [h3]
    simp
  obtain ⟨X, hbX, hXY, hXc⟩ := Finset.exists_subsuperset_card_eq (by exact_mod_cast hbY)
    (hbc.le.trans h1) h2
  refine ⟨X, hXY, hXc, top_le_iff.1 ?_⟩
  rw [← hY, ← hb]
  exact Submodule.span_mono (by exact_mod_cast hbX)

variable [FiniteDimensional k U]

/-- **Truncations with the same chromatic number.** Let `Y` be a finite spanning set of pairwise
linearly independent vectors, and let `Q` be a simple polytope of dimension `dim U` whose chromatic
number `c` is at most the number of elements of `Y`. Then `Q` can be truncated at faces of
codimension at least three to a polytope `P` with the same chromatic number and with a nonsingular
labelling by elements of `Y`. If all circuits of elements of `Y` with at least three elements have
at least `m` elements, then only faces of codimension at least `m` are truncated. -/
theorem exists_truncationSteps_chromaticNumber_eq [FiniteDimensional ℝ E] {Y : Finset U}
    (hY : Submodule.span k (Y : Set U) = ⊤) (hY2 : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      LinearIndependent k ![x, y]) (hY0 : 0 ∉ Y) {m : ℕ} (hm3 : 3 ≤ m)
    (hm : ∀ (ν : Set E → U) (C : Finset (Set E)), (∀ F ∈ C, ν F ∈ Y) → IsCircuit k ν C →
      3 ≤ C.card → m ≤ C.card) {Q : Set E} (hQ : IsPolytope Q) (hs : IsSimple Q)
    (hd : affineDim Q = Module.finrank k U) {c : ℕ}
    (hc : (facetIntersectionGraph Q).chromaticNumber = c) (hcY : c ≤ Y.card) :
    ∃ (P : Set E) (ν : Set E → U), ReflTransGen (TruncationStep m) Q P ∧ IsPolytope P ∧
      IsSimple P ∧ affineDim P = affineDim Q ∧ PreservesFacetIntersections Q P ∧
      IsNonsingularLabelling k P ν ∧ (∀ F, IsFacet P F → ν F ∈ Y) ∧
      (facetIntersectionGraph P).chromaticNumber = c := by
  classical
  have h1 : Module.finrank k U ≤ c := by
    have := affineDim_le_chromaticNumber hQ hs
    rw [hc, hd] at this
    exact_mod_cast this
  obtain ⟨X, hXY, hXc, hX⟩ := exists_labels hY h1 hcY
  have hcol : (facetIntersectionGraph Q).Colorable (Fintype.card X) := by
    rw [Fintype.card_coe, hXc]
    exact SimpleGraph.chromaticNumber_le_iff_colorable.1 hc.le
  let col : (facetIntersectionGraph Q).Coloring X := hcol.toColoring le_rfl
  let ν : Set E → U := fun F => if h : IsFacet Q F then col ⟨F, h⟩ else 0
  have hν {F : Set E} (hF : IsFacet Q F) : ν F = col ⟨F, hF⟩ := dite_eq_left hF
  have hνX : ∀ F, IsFacet Q F → ν F ∈ (X : Set U) := fun F hF => hν hF ▸ (col _).2
  obtain ⟨P, ν', hst, hns, hlab, -⟩ := exists_truncationSteps_of_labelling hQ hs hd hX hνX
    (fun F hF h0 => hY0 (h0 ▸ hXY (hνX F hF))) (fun F G hF hG hFG hne => by
      have hadj : (facetIntersectionGraph Q).Adj ⟨F, hF⟩ ⟨G, hG⟩ :=
        ⟨fun h => hFG (congrArg Subtype.val h), hne⟩
      have h3 : ν F ≠ ν G := by
        rw [hν hF, hν hG]
        exact fun h => col.valid hadj (Subtype.ext h)
      rw [LinearIndepOn.pair_iff _ hFG, ← LinearIndependent.pair_iff]
      exact hY2 _ (hXY (hνX F hF)) _ (hXY (hνX G hG)) h3) (m := m) fun C hC h3 =>
        hm ν C (fun F hF => hXY (hνX F (hC.isFacet F hF))) hC.isCircuit h3
  obtain ⟨hP, hsP, hdP, -⟩ := truncationSteps_isSimple hst hQ hs
  have hpres := truncationSteps_preservesFacetIntersections hm3 hst hQ hs
  refine ⟨P, ν', hst, hP, hsP, hdP, hpres, hns, fun F hF => hXY (hlab F hF),
    le_antisymm ?_ (hc ▸ hpres.chromaticNumber_le)⟩
  have h4 := hns.chromaticNumber_le_ncard hP X.finite_toSet hlab
  rwa [ncard_coe_finset, hXc] at h4

end TopComb.QuasitoricManifolds
