module

public import TopComb.Polytope.RainbowFacets
public import FairDivisionKKM.Polytopal

/-!
# Fair division and generalizations of Sperner- and KKM-type results, Section 4: simplicial
# polytopes

Theorems 4.2 and 4.4 of M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang,
Z. Wellner, *Fair division and generalizations of Sperner- and KKM-type results*,
arXiv:1701.04955, with the two unnumbered remarks on the number of rainbow facets.

* **Theorem 4.2** (`theorem_4_2`): the boundary of a simplicial `d`-polytope `P` is a subdivision
  of the boundary of a `d`-simplex `Δ_d` in which a given facet `σ` of `P` is a facet of `Δ_d`.
  The vertices of `Δ_d` are the vertices of `σ` and one further vertex `w` of `P`; the subdivision
  is `TopComb.Pseudomanifold.IsFaceCarriedSubdivision`: every face `ρ` of the boundary complex is
  carried by a face `κ ρ` of `Δ_d`, `κ` is monotone, and the faces over each face `τ` of `Δ_d`
  form a combinatorial `(|τ| - 1)`-ball whose boundary consists of the faces over the facets of
  `τ`. The piece over `σ` is `σ` alone and the piece over each vertex `b` of `Δ_d` is `b`.
  `theorem_4_2_sphere` is the same statement for every combinatorial `(d - 1)`-sphere with a
  facet `σ`, proved as in the paper by induction on `d` through the link and the antistar of a
  vertex of `σ`.
* **Theorem 4.4** (`theorem_4_4`): a Sperner colored triangulation of a simplicial `d`-polytope
  `P` without stacking vertices has at least `(f_{d-1}(P) - 2) / (d - 1)` rainbow facets;
  `theorem_4_4_strict`: the inequality is strict unless `P` is a simplex.
* The remark after Theorem 4.2 (`theorem_4_4_facets_div`): at least `f_{d-1}(P) / (d + 1)`
  rainbow facets.
* The remark after Theorem 4.4 (`theorem_4_4_general`): the condition on stacking vertices is not
  needed.

The setting is that of `FairDivisionKKM.theorem_4_1`: a `d`-polytope is a polytope in `ℝ^d` with
nonempty interior, its faces are its exposed faces, and a triangulation is a finite Mathlib
geometric simplicial complex with space `P`. A polytope is simplicial (`IsSimplicial`) if the
vertices of each proper face are affinely independent; `f_{d-1}(P)` is the number of facets
(`Convex.IsFacet`). Stacking vertices of `P` are those of its boundary complex
(`IsPolytopeStackingVertex`), as in the paper.

The proof of Theorem 4.4 is the library's `TopComb.Polytope.numFacets_le_rainbowColorSets`,
which derives the bound from Theorem 4.7: the boundary complex of `P` is a closed
`(d - 1)`-pseudomanifold (it is a combinatorial sphere,
`TopComb.Polytope.isCombinatorialSphere_boundaryComplex`), and the boundary of the triangulation
is a carried subdivision of it. Theorem 4.2 is the library's
`TopComb.Pseudomanifold.exists_isFaceCarriedSubdivision_simplexBoundary` applied to the boundary
complex.
-/

@[expose] public section

noncomputable section

open TopComb.Polytope TopComb.Pseudomanifold PreAbstractSimplicialComplex

namespace FairDivisionKKM

variable {d : ℕ}

/-- A stacking vertex of a simplicial `d`-polytope `P` (arXiv:1701.04955, §4): a stacking vertex
of its boundary complex, the `(d - 1)`-pseudomanifold whose faces are the vertex sets of the
proper faces of `P`. -/
def IsPolytopeStackingVertex (P : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsStackingVertex (boundaryComplex P) (d - 1) v

/-- A polytope in `ℝ^d` with nonempty interior has a `d`-dimensional affine span. -/
theorem finrank_vectorSpan_of_interior {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) = d := by
  rw [← direction_affineSpan, (hP.convex.interior_nonempty_iff_affineSpan_eq_top).mp hint,
    AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- The color sets of rainbow facets of a triangulation in `ℝ^d` are at most as many as its
rainbow facets: a face with `d + 1` vertices is a facet. -/
theorem ncard_rainbowColorSets_le {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))}
    (hfin : K.faces.Finite) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard ≤
      {σ | IsRainbowFacet K c σ}.ncard := by
  classical
  set R := {F | TopComb.Pseudomanifold.IsRainbowFacet K.toPreAbstractSimplicialComplex d c F}
  have hsub : R ⊆ {σ | IsRainbowFacet K c σ} := by
    rintro F ⟨hF, hFc, hFi⟩
    refine ⟨Geometry.SimplicialComplex.mem_facets.mpr ⟨hF, fun G hG hFG => ?_⟩,
      Finset.card_image_iff.mp (by rw [hFi, hFc])⟩
    have hind := (K.indep hG).card_le_finrank_succ.trans (Nat.add_le_add_right
      ((Submodule.finrank_le _).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).le) 1)
    rw [Fintype.card_coe] at hind
    exact (Finset.eq_of_subset_of_card_le hFG (by omega))
  have hfin' : {σ | IsRainbowFacet K c σ}.Finite :=
    hfin.subset fun σ hσ => Geometry.SimplicialComplex.facets_subset hσ.1
  have heq : rainbowColorSets K.toPreAbstractSimplicialComplex d c =
      (fun F => F.image c) '' R := by
    ext S
    exact ⟨fun ⟨F, hF, hS⟩ => ⟨F, hF, hS⟩, fun ⟨F, hF, hS⟩ => ⟨F, hF, hS⟩⟩
  rw [heq]
  exact (Set.ncard_image_le (hfin'.subset hsub)).trans (Set.ncard_le_ncard hsub hfin')

/-- The library bounds in the variables of the paper: `f ≤ (d - 1) N + 2`, `f + 1 ≤ (d - 1) N + 2`
if `P` has no stacking vertex and is not a simplex, and `f ≤ (d + 1) N`, where `N` is the number of
color sets of rainbow facets. -/
theorem theorem_4_4_aux (hd : 2 ≤ d) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) (hsimp : IsSimplicial P)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hfin : K.faces.Finite)
    (hspace : K.space = P) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hc : IsPolytopeSpernerColoring P K c) :
    {H | Convex.IsFacet P H}.ncard ≤ (d - 1) * (rainbowColorSets K.toPreAbstractSimplicialComplex
        d c).ncard + 2 ∧
      ((∀ v, ¬ IsPolytopeStackingVertex P v) → (P.extremePoints ℝ).ncard ≠ d + 1 →
        {H | Convex.IsFacet P H}.ncard + 1 ≤
          (d - 1) * (rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard + 2) ∧
      {H | Convex.IsFacet P H}.ncard ≤
        (d + 1) * (rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard := by
  classical
  have hdim := finrank_vectorSpan_of_interior hP hint
  have hf := numFacets_boundaryComplex hP hsimp (by omega) hdim
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  unfold IsPolytopeStackingVertex
  rw [Nat.add_sub_cancel] at hf ⊢
  rw [← hf]
  refine ⟨(numFacets_le_rainbowColorSets hP hsimp hfin hspace (by omega) hdim hc).1,
    fun hst hsx => numFacets_succ_le_rainbowColorSets hP hsimp hfin hspace (by omega) hdim hc hst
      hsx, numFacets_le_mul_rainbowColorSets hP hsimp hfin hspace (by omega) hdim hc⟩

/-- **The condition on stacking vertices is not needed** (the remark after Theorem 4.4 of
arXiv:1701.04955). A Sperner colored triangulation `K` of a simplicial `d`-polytope `P` has at
least `(f_{d-1}(P) - 2) / (d - 1)` rainbow facets. -/
theorem theorem_4_4_general (hd : 2 ≤ d) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) (hsimp : IsSimplicial P)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hfin : K.faces.Finite)
    (hspace : K.space = P) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hc : IsPolytopeSpernerColoring P K c) :
    (({H | Convex.IsFacet P H}.ncard : ℚ) - 2) / (d - 1) ≤ {σ | IsRainbowFacet K c σ}.ncard := by
  have h1 := (theorem_4_4_aux hd hP hint hsimp K hfin hspace c hc).1
  have h2 := ncard_rainbowColorSets_le hfin c
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ (by linarith)]
  have h1' : ({H | Convex.IsFacet P H}.ncard : ℚ) ≤
      ((d - 1 : ℕ) : ℚ) * (rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard + 2 := by
    exact_mod_cast h1
  have h2' : ((rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard : ℚ) ≤
      {σ | IsRainbowFacet K c σ}.ncard := by exact_mod_cast h2
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h1'
  nlinarith

/-- **Theorem 4.4** of arXiv:1701.04955. Let `P` be a simplicial `d`-polytope without stacking
vertices and `K` a Sperner colored triangulation of `P`. Then `K` has at least
`(f_{d-1}(P) - 2) / (d - 1)` rainbow facets. -/
theorem theorem_4_4 (hd : 2 ≤ d) {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (hsimp : IsSimplicial P)
    (_hstack : ∀ v, ¬ IsPolytopeStackingVertex P v)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hfin : K.faces.Finite)
    (hspace : K.space = P) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hc : IsPolytopeSpernerColoring P K c) :
    (({H | Convex.IsFacet P H}.ncard : ℚ) - 2) / (d - 1) ≤ {σ | IsRainbowFacet K c σ}.ncard :=
  theorem_4_4_general hd hP hint hsimp K hfin hspace c hc

/-- **Theorem 4.4**, strict form, as in its proof in arXiv:1701.04955: if `P` has no stacking
vertices and is not a simplex (it has more than `d + 1` vertices), the inequality is strict. -/
theorem theorem_4_4_strict (hd : 2 ≤ d) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) (hsimp : IsSimplicial P)
    (hstack : ∀ v, ¬ IsPolytopeStackingVertex P v) (hsimplex : (P.extremePoints ℝ).ncard ≠ d + 1)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hfin : K.faces.Finite)
    (hspace : K.space = P) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hc : IsPolytopeSpernerColoring P K c) :
    (({H | Convex.IsFacet P H}.ncard : ℚ) - 2) / (d - 1) < {σ | IsRainbowFacet K c σ}.ncard := by
  have h1 := (theorem_4_4_aux hd hP hint hsimp K hfin hspace c hc).2.1 hstack hsimplex
  have h2 := ncard_rainbowColorSets_le hfin c
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
  rw [div_lt_iff₀ (by linarith)]
  have h1' : ({H | Convex.IsFacet P H}.ncard : ℚ) + 1 ≤
      ((d - 1 : ℕ) : ℚ) * (rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard + 2 := by
    exact_mod_cast h1
  have h2' : ((rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard : ℚ) ≤
      {σ | IsRainbowFacet K c σ}.ncard := by exact_mod_cast h2
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h1'
  nlinarith

/-- **Multiple counting** (the remark after Theorem 4.2 of arXiv:1701.04955). A Sperner colored
triangulation `K` of a simplicial `d`-polytope `P` has at least `f_{d-1}(P) / (d + 1)` rainbow
facets. -/
theorem theorem_4_4_facets_div (hd : 2 ≤ d) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) (hsimp : IsSimplicial P)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hfin : K.faces.Finite)
    (hspace : K.space = P) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hc : IsPolytopeSpernerColoring P K c) :
    ({H | Convex.IsFacet P H}.ncard : ℚ) / (d + 1) ≤ {σ | IsRainbowFacet K c σ}.ncard := by
  have h1 := (theorem_4_4_aux hd hP hint hsimp K hfin hspace c hc).2.2
  have h2 := ncard_rainbowColorSets_le hfin c
  rw [div_le_iff₀ (by positivity)]
  have h1' : ({H | Convex.IsFacet P H}.ncard : ℚ) ≤
      ((d : ℚ) + 1) * (rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard := by
    exact_mod_cast h1
  have h2' : ((rainbowColorSets K.toPreAbstractSimplicialComplex d c).ncard : ℚ) ≤
      {σ | IsRainbowFacet K c σ}.ncard := by exact_mod_cast h2
  nlinarith

/-- **Theorem 4.2** of arXiv:1701.04955, for combinatorial spheres. Let `B` be a combinatorial
`(d - 1)`-sphere and `σ` a facet of `B`. Then `B` is a subdivision of the boundary of a
`d`-simplex `Δ_d` in which `σ` is a facet of `Δ_d`: the vertices of `Δ_d` are those of `σ` and a
further vertex `w` of `B`, the piece of `B` over the facet `σ` of `Δ_d` is the simplex `σ`, and
the piece over each vertex `b` of `Δ_d` is the vertex `b`. -/
theorem theorem_4_2_sphere {ι : Type*} [DecidableEq ι] (hd : 1 ≤ d)
    {B : PreAbstractSimplicialComplex ι} (hB : B.IsCombinatorialSphere (d - 1)) {σ : Finset ι}
    (hσ : σ ∈ B) (hσc : σ.card = d) :
    ∃ w, w ∉ σ ∧ ({w} : Finset ι) ∈ B ∧ ∃ κ : Finset ι → Finset ι,
      IsFaceCarriedSubdivision B (simplexBoundary (insert w σ)) κ ∧
      (∀ b ∈ insert w σ, faceCarriedSub B κ {b} = simplex {b}) ∧
      faceCarriedSub B κ σ = simplex σ :=
  exists_isFaceCarriedSubdivision_simplexBoundary hB hσ (by omega)

/-- **Theorem 4.2** of arXiv:1701.04955. Let `P` be a simplicial `d`-polytope and `H` a facet of
`P` with vertex set `σ`. Then the boundary complex of `P` is a subdivision of the boundary of a
`d`-simplex `Δ_d` in which `σ` is a facet of `Δ_d`: the vertices of `Δ_d` are those of `σ` and a
further vertex `w ∉ H` of `P`, the piece over the facet `σ` of `Δ_d` is the simplex `σ`, and the
piece over each vertex `b` of `Δ_d` is the vertex `b`. -/
theorem theorem_4_2 [DecidableEq (EuclideanSpace ℝ (Fin d))] (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (hsimp : IsSimplicial P) {H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : Convex.IsFacet P H) :
    ∃ w ∈ P.extremePoints ℝ, w ∉ H ∧
      ∃ κ : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)),
        IsFaceCarriedSubdivision (boundaryComplex P)
          (simplexBoundary (insert w (faceVertices P H))) κ ∧
        (∀ b ∈ insert w (faceVertices P H),
          faceCarriedSub (boundaryComplex P) κ {b} = simplex {b}) ∧
        faceCarriedSub (boundaryComplex P) κ (faceVertices P H) = simplex (faceVertices P H) :=
  exists_isFaceCarriedSubdivision_boundaryComplex hP hsimp hd
    (finrank_vectorSpan_of_interior hP hint) hH

/-- The vertex set of a facet of a simplicial `d`-polytope is a facet of its boundary complex,
with `d` vertices. -/
theorem faceVertices_mem_boundaryComplex_of_isFacet {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty) (hsimp : IsSimplicial P)
    {H : Set (EuclideanSpace ℝ (Fin d))} (hH : Convex.IsFacet P H) :
    faceVertices P H ∈ boundaryComplex P ∧ (faceVertices P H).card = d :=
  card_faceVertices_of_isFacet hP hsimp (finrank_vectorSpan_of_interior hP hint) hH

end FairDivisionKKM
