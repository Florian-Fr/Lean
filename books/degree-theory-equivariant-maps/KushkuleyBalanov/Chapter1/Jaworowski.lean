module

public import KushkuleyBalanov.Chapter1.Neighborhood
public import KushkuleyBalanov.Chapter1.Kuratowski
public import TopComb.TransformationGroups.TrivialFixed
public import TopComb.TransformationGroups.GENRExtension
public import TopComb.TransformationGroups.Mostow
public import TopComb.TransformationGroups.OrthogonalOrbitTypes

/-!
# Chapter 1, §1.3. Jaworowski's characterization

The fixed sets of an equivariant Euclidean neighborhood retract are Euclidean neighborhood
retracts. For the converse, Mostow supplies a closed equivariant embedding. Extending its
inverse from the embedded copy gives an equivariant neighborhood retraction.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace TopComb
open scoped ContDiff Manifold
open MulAction

namespace KushkuleyBalanov

variable {G Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]

/-- The fixed set of a subgroup H of a G-ENR is itself a Euclidean neighborhood
retract for the action of the Weyl group N(H)/H. -/
theorem IsGENR.isGENR_fixedSubMulAction (h : IsGENR G Y) (H : Subgroup G) :
    IsGENR (NormalizerQuotient H) (fixedSubMulAction H Y) := by
  obtain ⟨n, ρ, e, hρ, he, heG, U, ho, hU, hi, r, hr, hrG⟩ := h
  obtain ⟨j, hj, hjG, hV⟩ := exists_fixed_equivariant_retraction ρ H he heG ho hU hi r hr hrG
  exact ⟨_, normalizerQuotientFixedHom ρ H, j, continuous_normalizerQuotientFixedHom ρ H hρ,
    hj, hjG, hV⟩

/-- **Corollary 1.3**, necessity (p. 27). Each fixed set is a Euclidean neighborhood
retract, including the case where it is empty. -/
theorem IsGENR.isENR_fixedSubMulAction (h : IsGENR G Y) (H : Subgroup G) :
    IsENR (fixedSubMulAction H Y) :=
  (h.isGENR_fixedSubMulAction H).isENR

/-- An equivariant neighborhood extension of the inverse of a closed equivariant
embedding gives the retraction in the definition of a G-ENR. -/
theorem isGENR_of_isClosedEmbedding {n : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) {e : Y → EuclideanSpace ℝ (Fin n)} (he : IsClosedEmbedding e)
    (heG : ∀ (g : G) (y : Y), e (g • y) = orthogonalOp ρ g (e y))
    (hext : letI := orthogonalMulAction ρ
      ∀ (A : Set (EuclideanSpace ℝ (Fin n))), IsClosed A →
      ∀ (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (f : C(A, Y)),
      (∀ g : G, ∀ a : A, f ⟨g • (a : EuclideanSpace ℝ (Fin n)), hi g a a.2⟩ = g • f a) →
      ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (_ : IsOpen U) (hu : A ⊆ U)
        (hiu : ∀ g : G, ∀ a ∈ U, g • a ∈ U) (F : C(U, Y)),
        (∀ g : G, ∀ x : U, F ⟨g • (x : EuclideanSpace ℝ (Fin n)), hiu g x x.2⟩ = g • F x) ∧
          ∀ a : A, F (Set.inclusion hu a) = f a) : IsGENR G Y := by
  let _ := orthogonalMulAction ρ
  have hG : ∀ g : G, ∀ z ∈ range e, g • z ∈ range e := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨g • y, heG g y⟩
  let f : C(range e, Y) := he.isEmbedding.toHomeomorph.symm
  have hfe (y : Y) : f ⟨e y, mem_range_self y⟩ = y :=
    he.isEmbedding.toHomeomorph.symm_apply_apply y
  have hfc (a : range e) : e (f a) = a := congrArg Subtype.val
    (he.isEmbedding.toHomeomorph.apply_symm_apply a)
  obtain ⟨U, ho, hU, hi, r, hrG, hr⟩ := hext (range e) he.isClosed_range hG f fun g a => by
    apply he.injective
    rw [hfc, heG, hfc]
    rfl
  exact ⟨n, ρ, e, hρ, he.isEmbedding, heG, U, ho, hU, hi, r,
    fun y => (hr ⟨e y, mem_range_self y⟩).trans (hfe y), hrG⟩

section Converse

variable [CompactSpace G] [ContinuousSMul G Y] [MetrizableSpace Y] [SeparableSpace Y]
  [LocallyCompactSpace Y] {d : ℕ}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hd : HasCoveringDimLE Y d)
  (hfin : (range (orbitTypeOf G : Y → OrbitType G)).Finite)

include hG hd hfin

/-- **Corollary 1.3** (Jaworowski, p. 27), testing only closed subgroups. The orbit space
of the ambient orthogonal representation has finite covering dimension, so the local
extension theorem applies to the inverse of Mostow's embedding. -/
theorem corollary_1_3_closed :
    IsGENR G Y ↔ ∀ H : Subgroup G, IsClosed (H : Set G) → IsENR (fixedSubMulAction H Y) := by
  refine ⟨fun h H _ => h.isENR_fixedSubMulAction H, fun h => ?_⟩
  have := hG.isTopologicalGroup
  obtain ⟨m, cs, hL⟩ := hG.2
  let _ := cs
  have : LieGroup (𝓡 m) ∞ G := hL
  obtain ⟨n, ρ, e, hρ, he, heG⟩ := exists_isClosedEmbedding_orthogonal_of_lieGroup
    (𝓡 m) hd hfin
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have htypes := finite_range_orbitTypeOf_orthogonalMulAction ρ hG hρ
  have hmet := metrizableSpace_orbitRel_quotient_of_metrizableSpace
    (G := G) (X := EuclideanSpace ℝ (Fin n))
  have hdim := hasCoveringDimLE_orbitRel_quotient hG htypes.countable
    (coveringDim_le_iff.mp (coveringDim_euclideanSpace n).le)
  refine isGENR_of_isClosedEmbedding ρ hρ he heG fun A ha hi f hf =>
    theorem_1_3_local hG ha hi (htypes.subset (image_subset_range _ _)) (fun H x => ?_) f hf
  refine ⟨⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hdim⟩, h H ?_⟩
  obtain ⟨x, -, rfl⟩ := x
  exact isClosed_eq (continuous_id.smul (continuous_const (y := x))) continuous_const

/-- **Corollary 1.3** (Jaworowski, p. 27). A locally compact, separable metrizable
space of finite covering dimension and finite orbit type is a G-ENR exactly when the
fixed sets of its subgroups are ENRs. -/
theorem corollary_1_3 : IsGENR G Y ↔ ∀ H : Subgroup G, IsENR (fixedSubMulAction H Y) :=
  ⟨fun h H => h.isENR_fixedSubMulAction H, fun h =>
    (corollary_1_3_closed hG hd hfin).2 fun H _ => h H⟩

end Converse

/-- A compact Lie group acting on an equivariant Euclidean neighborhood retract has
only finitely many orbit types, since the embedding preserves all stabilizers. -/
theorem IsGENR.finite_orbitTypes [CompactSpace G] (h : IsGENR G Y)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (range (orbitTypeOf G : Y → OrbitType G)).Finite := by
  obtain ⟨n, ρ, e, hρ, he, heG, -⟩ := h
  let _ := orthogonalMulAction ρ
  refine (finite_range_orbitTypeOf_orthogonalMulAction ρ hG hρ).subset ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨e y, congrArg OrbitType.mk ?_⟩
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  change orthogonalOp ρ g (e y) = e y ↔ _
  rw [← heG, he.injective.eq_iff]

/-- Characterization without ambient assumptions. The trivial subgroup supplies an
ordinary Euclidean neighborhood retraction, hence separability, local compactness and the
dimension hypotheses of Corollary 1.3. -/
theorem isGENR_iff_finite_orbitTypes_fixed [CompactSpace G] [ContinuousSMul G Y]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsGENR G Y ↔ (range (orbitTypeOf G : Y → OrbitType G)).Finite ∧
      ∀ H : Subgroup G, IsENR (fixedSubMulAction H Y) := by
  refine ⟨fun h => ⟨h.finite_orbitTypes hG, h.isENR_fixedSubMulAction⟩, ?_⟩
  rintro ⟨hfin, h⟩
  obtain ⟨n, e, he, U, ho, hU, r, hr⟩ := h ⊥
  let φ := fixedSubMulActionBotHomeomorph G Y
  have hj : IsEmbedding (e ∘ φ.symm) := he.comp φ.symm.isEmbedding
  have : MetrizableSpace Y := hj.metrizableSpace
  have : SeparableSpace Y := hj.separableSpace
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  let j : Y → U := fun y => ⟨e (φ.symm y), hU (mem_range_self _)⟩
  have hjc : Continuous j := hj.continuous.subtype_mk _
  have hleft : Function.LeftInverse (φ ∘ r) j := fun y =>
    (congrArg φ (hr (φ.symm y))).trans (φ.apply_symm_apply y)
  have : LocallyCompactSpace Y :=
    (hleft.isClosedEmbedding (φ.continuous.comp r.continuous) hjc).locallyCompactSpace
  have hd := hj.hasCoveringDimLE (coveringDim_le_iff.mp (coveringDim_euclideanSpace n).le)
  exact (corollary_1_3 hG hd hfin).mpr h

end KushkuleyBalanov
