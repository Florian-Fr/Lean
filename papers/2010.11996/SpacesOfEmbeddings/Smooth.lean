import TopComb.Embedding.Immersion

/-!
# Spaces of immersions

Lemma 5.4 and Corollary 5.5 of arXiv:2010.11996. For a `C¹` manifold `M` modelled on
`ℝ^{p+1}`, `Imm (p+1) M d` is the space of `C¹` immersions `M → ℝ^d` with the `C¹` compact-open
topology (`TopComb.Embedding.Imm`), and `immFlip (p+1) M d d` is the antipodal action. A
nonsingular skew-linear map `ℝ^{p+1} × S^q → ℝ^d` is encoded as in `lemma_5_1`: a family
`S : S^q → (ℝ^{p+1} →ₗ ℝ^d)` of injective linear maps, jointly continuous and odd in the sphere
parameter.
-/

noncomputable section

open Topology Manifold TopComb TopComb.Examples TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Lemma 5.4 of arXiv:2010.11996: for a nonempty `C¹` manifold `M` of dimension `p+1`,
`coind Imm_d(M, ℝ^d) ≥ q` gives a nonsingular skew-linear map `ℝ^{p+1} × S^q → ℝ^d`. -/
theorem lemma_5_4 {p d q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E (p+1)) M]
    [IsManifold 𝓘(ℝ, E (p+1)) 1 M] [Nonempty M] (h : CoindexGE (immFlip (p+1) M d d) q) :
    ∃ S : Sphere q → E (p+1) →ₗ[ℝ] E d,
      Continuous (fun z : Sphere q × E (p+1) => S z.1 z.2) ∧ (∀ y v, S (-y) v = -S y v) ∧
      ∀ y, Function.Injective (S y) :=
  exists_skewLinear_of_coindexGE_imm h

/-- Corollary 5.5 of arXiv:2010.11996: a nonsingular skew-linear map `ℝ^{p+1} × S^q → ℝ^d`
exists exactly when `coind Imm_d(ℝ^{p+1}, ℝ^d) ≥ q`. So the largest such `q` is
`coind Imm_d(ℝ^{p+1}, ℝ^d)`. -/
theorem corollary_5_5 (p d q : ℕ) :
    CoindexGE (immFlip (p+1) (E (p+1)) d d) q ↔
      ∃ S : Sphere q → E (p+1) →ₗ[ℝ] E d,
        Continuous (fun z : Sphere q × E (p+1) => S z.1 z.2) ∧ (∀ y v, S (-y) v = -S y v) ∧
        ∀ y, Function.Injective (S y) :=
  ⟨exists_skewLinear_of_coindexGE_imm, fun ⟨S, hS, hodd, hns⟩ =>
    coindexGE_imm_of_skewLinear S hS hodd hns⟩

end SpacesOfEmbeddings
