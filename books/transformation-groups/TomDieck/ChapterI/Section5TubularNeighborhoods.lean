module

public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.TubularNeighborhood

/-!
# Chapter I, Section 5: equivariant tubular neighbourhoods

Exercise 5 of (5.18) of Chapter I of T. tom Dieck, *Transformation Groups* (p. 45). `G` is a compact
Lie group and `V` is an orthogonal representation of `G`: a finite-dimensional Euclidean space with
a linear continuous action by isometries. A `G`-submanifold `M ⊆ V` is given by an equivariant
smooth embedding `f : M → V` of a smooth `G`-manifold. The tangent space `T_x M` is identified with
the image of `df_x` in `V`, and `N_x(M)` is its orthogonal complement,
`TauCeti.normalSubspace IM f x`.

`E = {(x, v) | x ∈ M, v ∈ N_x(M)}` is the total space `Bundle.TotalSpace F fun x ↦ N_x(M)`, where
`F` is a vector space of dimension `dim V - dim M`, the model of the fibres.

* `exercise_I_5_18_5_submanifold`: `E` is a `G`-submanifold of `M × V`;
* `exercise_I_5_18_5_bundle`: `E → M` is a `G`-vector bundle;
* `exercise_I_5_18_5_addition`: `(x, v) ↦ x + v` on a neighbourhood of the zero section;
* `exercise_I_5_18_5`: equivariant tubular neighbourhoods.
-/

public section

open Set Topology TopComb Manifold Bundle Module TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TomDieck

universe u v t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type t} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

include I

omit [CompactSpace G] in
/-- **Exercise I.(5.18) 5, first part** (p. 45). The set `E = {(x, v) | x ∈ M, v ∈ N_x(M)}` is a
`G`-submanifold of `M × V`: it is invariant under `g (x, v) = (g x, g v)`, and with the smooth
structure of the normal bundle the inclusion `E → M × V` is an equivariant smooth embedding and the
action of `G` on `E` is smooth. -/
theorem exercise_I_5_18_5_submanifold (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) :
    letI := embeddingNormalFiberBundle hf hF
    letI := embeddingNormalMulAction I hV hf F
    letI i : (TotalSpace F fun x ↦ normalSubspace IM f x) → M × V := fun p ↦ (p.proj, p.2)
    range i = {p | p.2 ∈ normalSubspace IM f p.1} ∧
      IsSmoothEmbedding (IM.prod 𝓘(ℝ, F)) (IM.prod 𝓘(ℝ, V)) ∞ i ∧
      (∀ (g : G) p, i (g • p) = g • i p) ∧
      ContMDiffSMul I (IM.prod 𝓘(ℝ, F)) ∞ G (TotalSpace F fun x ↦ normalSubspace IM f x) := by
  refine ⟨?_, isSmoothEmbedding_normalBundle hf hF, fun _ _ ↦ rfl,
    contMDiffSMul_normalBundle I hV hf hF⟩
  ext p
  exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2.2, fun hp ↦ ⟨⟨p.1, ⟨p.2, hp⟩⟩, rfl⟩⟩

omit [CompactSpace G] in
/-- **Exercise I.(5.18) 5, second part** (p. 45). The projection `E → M`, `(x, v) ↦ x`, is a
`G`-vector bundle: there is a `G`-vector bundle over `M` whose total space is equivariantly
homeomorphic to `E ⊆ M × V` over `M`, linearly on every fibre. -/
theorem exercise_I_5_18_5_bundle (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) :
    ∃ (B : EquivariantVectorBundle.{u, v, 0, t} ℝ G M)
      (e : B.Total ≃ₜ {p : M × V | p.2 ∈ normalSubspace IM f p.1}),
      (∀ b, (e b).1.1 = b.proj) ∧ (∀ (g : G) b, (e (g • b)).1 = g • (e b).1) ∧
        ∀ x, IsLinearMap ℝ fun v : B.Fiber x ↦ (e ⟨x, v⟩).1.2 := by
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V - finrank ℝ EM))) =
    finrank ℝ V - finrank ℝ EM := finrank_euclideanSpace_fin
  exact ⟨_, exists_homeomorph_embeddingNormalBundle I hV hf hF⟩

omit [ContinuousSMul G V] [FiniteDimensional ℝ E] in
/-- **Exercise I.(5.18) 5, third part** (p. 45). The map `E → V`, `(x, v) ↦ x + v`, is a
diffeomorphism from a neighbourhood `S` of the zero section onto an open set `W`. The neighbourhood
may be taken to be `S = {(x, v) | |v| < ρ(x)}` for a positive smooth function `ρ` on `M` with
`ρ(g x) = ρ(x)`, and `W` to be `G`-invariant. -/
theorem exercise_I_5_18_5_addition (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM) :
    letI := embeddingNormalFiberBundle hf hF
    ∃ ρ : M → ℝ, ContMDiff IM 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ (g : G) (x : M), ρ (g • x) = ρ x) ∧
      ∃ (S : Opens (TotalSpace F fun x ↦ normalSubspace IM f x)) (W : Opens V),
        (∀ p, p ∈ S ↔ ‖(p.2 : V)‖ < ρ p.proj) ∧ (∀ (g : G), ∀ y ∈ W, g • y ∈ W) ∧
        ∃ Φ : S ≃ₘ^∞⟮IM.prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ W,
          ∀ p : S, (Φ p : V) = f p.1.proj + (p.1.2 : V) := by
  obtain ⟨ρ, h1, h2, h3, S, W, h4, -, h5⟩ :=
    exists_diffeomorph_invariant_normalTube I hV hf hF isOpen_univ (subset_univ _)
  exact ⟨ρ, h1, h2, h3, S, W, h4, h5⟩

omit [ContinuousSMul G V] [FiniteDimensional ℝ E] in
/-- **Exercise I.(5.18) 5, equivariant tubular neighbourhoods** (p. 45). Every open neighbourhood
`O` of `M` in `V` contains an open `G`-neighbourhood `W` of `M` with an equivariant diffeomorphism
from the normal bundle `E` onto `W` which maps the zero vector over `x ∈ M` to `x`. -/
theorem exercise_I_5_18_5 (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {f : M →[G] V}
    (hf : IsSmoothEmbedding IM 𝓘(ℝ, V) ∞ f) (hF : finrank ℝ F = finrank ℝ V - finrank ℝ EM)
    {O : Set V} (hO : IsOpen O) (hfO : range f ⊆ O) :
    letI := embeddingNormalFiberBundle hf hF
    letI := embeddingNormalMulAction I hV hf F
    ∃ W : Opens V, (∀ x, f x ∈ W) ∧ (W : Set V) ⊆ O ∧ (∀ (g : G), ∀ y ∈ W, g • y ∈ W) ∧
      ∃ Φ : (TotalSpace F fun x ↦ normalSubspace IM f x) ≃ₘ^∞⟮IM.prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ W,
        (∀ (g : G) p, (Φ (g • p) : V) = g • (Φ p : V)) ∧
        ∀ x, (Φ (zeroSection F (fun x ↦ normalSubspace IM f x) x) : V) = f x :=
  exists_equivariant_diffeomorph_normalBundle I hV hf hF hO hfO

end TomDieck
