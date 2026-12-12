module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Linear thrackles and their ridges

The facets of a finite pure complex are represented by finite vertex sets of equal cardinality.
The linear thrackle conditions require affine independence on each facet and pairwise simplex
intersections of codimension one, as in Section 5 of arXiv:1608.04279.
-/

noncomputable section

open Finset Module

namespace ReayThrackles

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The ridges of a family of facets with `d` vertices. -/
def facetRidges (d : ℕ) (F : Finset (Finset V)) : Finset (Finset V) :=
  F.biUnion fun σ => σ.powersetCard (d - 1)

@[simp]
lemma mem_facetRidges {F : Finset (Finset V)} {τ : Finset V} :
    τ ∈ facetRidges d F ↔ ∃ σ ∈ F, τ ⊆ σ ∧ τ.card = d - 1 := by
  simp [facetRidges]

lemma facetRidges_mono {F G : Finset (Finset V)} (h : F ⊆ G) :
    facetRidges d F ⊆ facetRidges d G := by
  intro τ hτ
  obtain ⟨σ, hσ, hτσ, hc⟩ := mem_facetRidges.mp hτ
  exact mem_facetRidges.mpr ⟨σ, h hσ, hτσ, hc⟩

omit [DecidableEq V] in
lemma card_ridges_of_facet {σ : Finset V} (hd : 1 ≤ d) (hσ : σ.card = d) :
    (σ.powersetCard (d - 1)).card = d := by
  rw [card_powersetCard, hσ, Nat.choose_symm hd, Nat.choose_one_right]

/-- Double counting facet-ridge incidences when every ridge belongs to at most two facets.
This is the first case in the proof of Theorem 5.1 of arXiv:1608.04279. -/
theorem facet_card_mul_le_two_mul_ridges_of_degree_le_two
    {F : Finset (Finset V)} (hd : 1 ≤ d) (hcard : ∀ σ ∈ F, σ.card = d)
    (hdegree : ∀ τ ∈ facetRidges d F, (F.filter fun σ => τ ⊆ σ).card ≤ 2) :
    d * F.card ≤ 2 * (facetRidges d F).card := by
  have h := Finset.card_mul_le_card_mul (s := F) (t := facetRidges d F)
    (fun σ τ => τ ⊆ σ) (m := d) (n := 2) ?_ ?_
  · simpa [Nat.mul_comm] using h
  · intro σ hσ
    have heq : (facetRidges d F).bipartiteAbove (fun σ τ => τ ⊆ σ) σ =
        σ.powersetCard (d - 1) := by
      ext τ
      simp only [mem_bipartiteAbove, mem_facetRidges, mem_powersetCard]
      constructor
      · rintro ⟨⟨_, _, _, hc⟩, hτσ⟩
        exact ⟨hτσ, hc⟩
      · rintro ⟨hτσ, hc⟩
        exact ⟨⟨σ, hσ, hτσ, hc⟩, hτσ⟩
    rw [heq, card_ridges_of_facet hd (hcard σ hσ)]
  · exact hdegree

/-- A finite linear `(d - 1)`-thrackle, described by its facets and vertex images.
The pairwise intersection requirement is the affine dimension form of the ball condition in
Section 5 of arXiv:1608.04279. -/
structure LinThrackle (V : Type*) [DecidableEq V] (d : ℕ) where
  facets : Finset (Finset V)
  card_facet : ∀ σ ∈ facets, σ.card = d
  p : V → EuclideanSpace ℝ (Fin d)
  embed : ∀ σ ∈ facets, AffineIndependent ℝ (fun v : (σ : Set V) => p v)
  meet : ∀ σ ∈ facets, ∀ τ ∈ facets, σ ≠ τ →
    (convexHull ℝ (p '' (σ : Set V)) ∩ convexHull ℝ (p '' (τ : Set V))).Nonempty ∧
    finrank ℝ (vectorSpan ℝ
      (convexHull ℝ (p '' (σ : Set V)) ∩ convexHull ℝ (p '' (τ : Set V)))) = d - 2

namespace LinThrackle

variable (K : LinThrackle V d)

/-- The simplex image of a face. -/
def hull (σ : Finset V) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (K.p '' (σ : Set V))

/-- The subfamily of a linear thrackle on a subset of its facets. -/
def restrict (F : Finset (Finset V)) (hF : F ⊆ K.facets) : LinThrackle V d where
  facets := F
  card_facet σ hσ := K.card_facet σ (hF hσ)
  p := K.p
  embed σ hσ := K.embed σ (hF hσ)
  meet σ hσ τ hτ hστ := K.meet σ (hF hσ) τ (hF hτ) hστ

end LinThrackle

end ReayThrackles
