module

public import TopComb.Simplicial.AffineExtension
public import TopComb.Simplicial.Geometric
public import TopComb.Simplicial.MonotoneFaceMap
public import TopComb.MassPartition.MomentCurve.Crossing

/-!
# Chapter 1: Simplicial complexes

Statements of Chapter 1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003;
corrected 2nd printing 2008). Geometric simplicial complexes are Mathlib's
`Geometry.SimplicialComplex ℝ E`, given by the vertex sets of their simplices; abstract
simplicial complexes are `AbstractSimplicialComplex V`. In both, faces are nonempty: the book's
empty face is left implicit.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.Simplicial TauCeti TauCeti.PreAbstractSimplicialComplex
open AbstractSimplicialComplex
open scoped RealInnerProductSpace

namespace UsingBorsukUlam

/-- **Lemma 1.3.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 8. Points `v₀, …, v_k ∈ ℝ^d`
are affinely independent if and only if the vectors `v₁ - v₀, …, v_k - v₀` are linearly independent,
and if and only if the vectors `(1, vᵢ) ∈ ℝ × ℝ^d = ℝ^{d+1}` are linearly independent. -/
theorem lemma_1_3_2 {d k : ℕ} (v : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    (AffineIndependent ℝ v ↔ LinearIndependent ℝ fun i : Fin k => v i.succ - v 0) ∧
      (AffineIndependent ℝ v ↔ LinearIndependent ℝ fun i => ((1 : ℝ), v i)) :=
  ⟨affineIndependent_fin_iff v, affineIndependent_iff_linearIndependent_prod_one v⟩

/-- **Lemma 1.3.6**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 10. The faces of a simplex
form a simplicial complex: for an affinely independent finite set `S ⊆ ℝ^d`, the nonempty subsets of
`S` are the faces of a geometric simplicial complex. -/
theorem lemma_1_3_6 {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hS : AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) :
    ∃ Δ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)),
      Δ.faces = {s | s.Nonempty ∧ s ⊆ S} :=
  exists_simplicialComplex_faces_simplex S hS

/-- **Proposition 1.5.4**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 15. Let `Δ₁`, `Δ₂` be
(finite) geometric simplicial complexes in `ℝ^{d₁}`, `ℝ^{d₂}` and `f` a simplicial map of their
vertices (faces go to faces). The affine extension `‖f‖` (Definition 1.5.3: `∑ wᵥ v ↦ ∑ wᵥ f(v)` on
each simplex) is a continuous map of the polyhedra `‖Δ₁‖ → ‖Δ₂‖`; if `f` is injective, so is `‖f‖`;
and if `f` is an isomorphism (with simplicial inverse `g`), then `‖f‖` is a homeomorphism. -/
theorem proposition_1_5_4 {d₁ d₂ : ℕ}
    (Δ₁ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d₁)))
    (Δ₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d₂))) (hΔ₁ : Δ₁.faces.Finite)
    (hΔ₂ : Δ₂.faces.Finite) (f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (hf : ∀ s ∈ Δ₁.faces, s.image f ∈ Δ₂.faces) :
    (∃ g : C(Δ₁.space, Δ₂.space), ∀ x, (g x : EuclideanSpace ℝ (Fin d₂)) = affineExtension Δ₁ f x) ∧
    (Set.InjOn f Δ₁.vertices → Set.InjOn (affineExtension Δ₁ f) Δ₁.space) ∧
    ∀ g : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₁),
      (∀ t ∈ Δ₂.faces, t.image g ∈ Δ₁.faces) → (∀ v ∈ Δ₁.vertices, g (f v) = v) →
      (∀ y ∈ Δ₂.vertices, f (g y) = y) →
      ∃ e : Δ₁.space ≃ₜ Δ₂.space, ∀ x, (e x : EuclideanSpace ℝ (Fin d₂)) = affineExtension Δ₁ f x :=
  ⟨⟨⟨fun x => ⟨affineExtension Δ₁ f x, affineExtension_mem_space hf x.2⟩,
      ((continuousOn_affineExtension hΔ₁ f).comp_continuous continuous_subtype_val
        fun x => x.2).subtype_mk _⟩, fun _ => rfl⟩,
    injOn_affineExtension hf,
    fun _ hg hgf hfg => exists_homeomorph_affineExtension hΔ₁ hΔ₂ hf hg hgf hfg⟩

/-- **Theorem 1.6.1** (geometric realization theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 16. Every finite simplicial complex of dimension at most `d` (all faces have at most `d + 1`
vertices) has a geometric realization in `ℝ^{2d+1}`. -/
theorem theorem_1_6_1 {V : Type*} [DecidableEq V] [Finite V] {d : ℕ}
    (K : AbstractSimplicialComplex V) (hK : ∀ F ∈ K, F.card ≤ d + 1) :
    ∃ (Δ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * d + 1))))
      (f : V → EuclideanSpace ℝ (Fin (2 * d + 1))), IsGeometricRealization K Δ f :=
  exists_isGeometricRealization_euclidean K hK

/-- **Lemma 1.6.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 16. If `f : V → ℝ^d` is
injective and `f(F ∪ G)` is affinely independent for all faces `F, G` of `K`, then the simplices
`conv f(F)`, `F ∈ K`, form a geometric realization of `K` in `ℝ^d`. -/
theorem lemma_1_6_2 {V : Type*} [DecidableEq V] {d : ℕ} (K : AbstractSimplicialComplex V)
    (f : V → EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f)
    (hind : ∀ F ∈ K, ∀ G ∈ K,
      AffineIndependent ℝ ((↑) : ((F ∪ G).image f : Set (EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin d))) :
    ∃ Δ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)),
      IsGeometricRealization K Δ f :=
  exists_isGeometricRealization_of_affineIndependent K f hf hind

/-- **Lemma 1.6.4**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 17. Let
`γ(t) = (t, t², …, t^d)` be the moment curve in `ℝ^d` and consider hyperplanes `⟪u, y⟫ = b` with
`u ≠ 0`. A hyperplane meets `γ` in at most `d` points; any at most `d + 1` distinct points of `γ`
are affinely independent; and if a hyperplane meets `γ` in `d` distinct points, then `γ` crosses it
from one open side to the other at each of them. Points of `γ` are given by their parameters (`γ` is
injective for `d ≥ 1`). -/
theorem lemma_1_6_4 (d : ℕ) :
    (∀ (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (T : Finset ℝ), u ≠ 0 →
        (∀ t ∈ T, ⟪u, MassPartition.momentCurve d t⟫ = b) → T.card ≤ d) ∧
      (∀ T : Finset ℝ, T.card ≤ d + 1 →
        AffineIndependent ℝ fun t : T => MassPartition.momentCurve d t) ∧
      ∀ (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (T : Finset ℝ), u ≠ 0 →
        (∀ t ∈ T, ⟪u, MassPartition.momentCurve d t⟫ = b) → T.card = d → ∀ t₀ ∈ T,
        ∃ ε > 0, ∀ s ∈ Set.Ioo (t₀ - ε) t₀, ∀ s' ∈ Set.Ioo t₀ (t₀ + ε),
          (⟪u, MassPartition.momentCurve d s⟫ - b) *
            (⟪u, MassPartition.momentCurve d s'⟫ - b) < 0 :=
  ⟨fun _ _ _ hu hT => MassPartition.card_le_of_mem_hyperplane hu hT,
    fun _ hT => affineIndependent_momentPt hT,
    fun _ _ _ hu hT hcard _ ht₀ => MassPartition.crosses_of_card_eq hu hT hcard ht₀⟩

/-- **Proposition 1.7.3**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 19. A monotone map of
posets is a simplicial map of their order complexes: it maps chains to chains. -/
theorem proposition_1_7_3 {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq Q] (f : P →o Q) :
    ∀ σ ∈ orderComplex P, σ.image f ∈ orderComplex Q := fun _ hσ => by
  have h := (AbstractSimplicialComplex.orderComplexMap f).map_face hσ
  rwa [AbstractSimplicialComplex.coe_orderComplexMap] at h

open scoped Classical in
/-- **Corollary 1.7.4**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 19. A monotone assignment
`F ↦ f(F)` of faces of `K₂` to the faces of `K₁` is a simplicial map of the barycentric subdivisions
`sd K₁ → sd K₂`, and so induces a continuous map `‖K₁‖ → ‖K₂‖`: the realization of this simplicial
map, read through the canonical homeomorphisms `‖sd Kᵢ‖ ≅ ‖Kᵢ‖`. It sends the barycenter of each
face `F` to the barycenter of `f(F)`. -/
theorem corollary_1_7_4 {ι κ : Type*} {K₁ : AbstractSimplicialComplex ι}
    {K₂ : AbstractSimplicialComplex κ}
    (f : SetLike.Face K₁.toPreAbstractSimplicialComplex →o
      SetLike.Face K₂.toPreAbstractSimplicialComplex) :
    (∀ c ∈ barycentricSubdivision K₁.toPreAbstractSimplicialComplex,
        c.image f ∈ barycentricSubdivision K₂.toPreAbstractSimplicialComplex) ∧
      ∃ g : C(K₁.Realization, K₂.Realization),
        ⇑g = barycentricSubdivisionRealizationHomeomorph K₂ ∘
          (monotoneFaceSimplicialMap f).realizationMap ∘
            (barycentricSubdivisionRealizationHomeomorph K₁).symm ∧
        ∀ F, (g (barycentricSubdivisionRealizationHomeomorph K₁ (vertex _ F)) : κ →₀ ℝ) =
          faceBarycenter K₂ (f F) :=
  ⟨proposition_1_7_3 f, monotoneFaceMap f, rfl, monotoneFaceMap_faceBarycenter f⟩

end UsingBorsukUlam
