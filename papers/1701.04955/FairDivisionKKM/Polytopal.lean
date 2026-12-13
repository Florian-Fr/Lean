module

public import TopComb.Polytope.Sperner
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Fair division and generalizations of Sperner- and KKM-type results, Section 4: polytopes

Theorem 4.1 (De Loera, Peterson and Su) of M. Asada, F. Frick, V. Pisharody, M. Polevy,
D. Stoner, L. H. Tsang, Z. Wellner, *Fair division and generalizations of Sperner- and KKM-type
results*, arXiv:1701.04955: a Sperner colored triangulation of a `d`-polytope with `n` vertices
has at least `n - d` rainbow facets.

A `d`-polytope is a polytope `P ⊆ ℝ^d` with nonempty interior, its faces are its exposed faces
(`Convex.IsFace`, including `P`), and its vertices are its extreme points. A triangulation of `P`
is a finite Mathlib geometric simplicial complex whose space is `P`. The proof is the library's
`TopComb.Polytope.polytopal_sperner`.
-/

noncomputable section

open TopComb.Polytope

namespace FairDivisionKKM

variable {d : ℕ}

/-- A Sperner coloring of a triangulation `K` of a polytope `P` in the sense of Section 4 of
arXiv:1701.04955: if a vertex `v` of `K` lies in a face `F` of `P`, then `c v` is a vertex
of `F`. -/
def IsPolytopeSpernerColoring (P : Set (EuclideanSpace ℝ (Fin d)))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v ∈ K.vertices, ∀ F, Convex.IsFace P F → v ∈ F → c v ∈ F.extremePoints ℝ

/-- A rainbow facet in the sense of Section 4 of arXiv:1701.04955: a facet (maximal face) of `K`
on whose vertices `c` is injective. -/
def IsRainbowFacet (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  σ ∈ K.facets ∧ Set.InjOn c (σ : Set (EuclideanSpace ℝ (Fin d)))

/-- **Theorem 4.1** of arXiv:1701.04955 (De Loera, Peterson and Su). Let `P` be a `d`-polytope
with `n` vertices and `K` a Sperner colored triangulation of `P`. Then `K` has at least `n - d`
rainbow facets. -/
theorem theorem_4_1 {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
    (hfin : K.faces.Finite) (hspace : K.space = P)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hc : IsPolytopeSpernerColoring P K c) :
    (P.extremePoints ℝ).ncard - d ≤ {σ | IsRainbowFacet K c σ}.ncard := by
  have h := polytopal_sperner hP hint K hfin hspace c
    (fun v hv => hc v hv P (IsExposed.refl (𝕜 := ℝ) P) (hspace ▸ K.vertices_subset_space hv))
    (fun v hv F hF hvF => extremePoints_subset (hc v hv F hF hvF))
  rw [finrank_euclideanSpace_fin] at h
  have heq : {σ | IsRainbowFacet K c σ} = {σ ∈ K.facets | Set.InjOn c (σ : Set _)} := rfl
  rw [heq]
  omega

end FairDivisionKKM
