module

public import TopComb.TransformationGroups.VectorBundle.Isotypic

/-!
# Chapter I, Section 9: the isotypic decomposition

T. tom Dieck, *Transformation Groups*, I.(9.5) and the preceding display, pp. 68–69. The set
`Irr(G, ℂ)` of isomorphism classes of irreducible complex representations of the compact group `G`
is represented by a skeleton `models` (`TauCeti.IsIrrepSkeleton`): a family of continuous unitary
irreducible representations which contains exactly one member of each isomorphism class. A skeleton
exists (`TauCeti.isIrrepSkeleton_model`).
-/

@[expose] public section

open CategoryTheory TauCeti TopComb TopComb.LinearBundle TopComb.EquivariantVectorBundle
open scoped TensorProduct

namespace TomDieck

universe u v v' t

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type v'} [DecidableEq J] {models : J → IrrepModel ℂ G} (hm : IsIrrepSkeleton models)

include hm in
/-- The isotypic decomposition of a representation (p. 68): for a finite-dimensional continuous
complex representation `W` of `G`, the map `⨁_{V ∈ Irr(G,ℂ)} Hom_G(V, W) ⊗ V → W`, `f ⊗ v ↦ f v`,
is an isomorphism of representations. -/
theorem isotypicSum_I_9 {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W)
    (hρ : ∀ (ℓ : Module.Dual ℂ W) (w : W), Continuous fun g => ℓ (ρ g w)) :
    ∃ Φ : (Π₀ j, Representation.IntertwiningMap (models j).rep.toRepresentation ρ ⊗[ℂ]
        EuclideanSpace ℂ (Fin (models j).dim)) ≃ₗ[ℂ] W,
      (∀ j f v, Φ (DFinsupp.single j (f ⊗ₜ v)) = f v) ∧
        ∀ (g : G) a, Φ (DFinsupp.mapRange.linearMap (fun j => LinearMap.lTensor _
          (((models j).rep.toRepresentation : Representation ℂ G _) g)) a) = ρ g (Φ a) :=
  ⟨.ofBijective _ (Representation.bijective_isotypicSum hm ρ hρ),
    fun j f v => Representation.isotypicSum_single (fun j => (models j).rep.toRepresentation) ρ j
      (f ⊗ₜ v),
    fun g a => Representation.isotypicSum_mapRange (fun j => (models j).rep.toRepresentation) ρ g a⟩

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hX : ∀ (g : G) (x : X), g • x = x)

/-- **Display I.(9.5)** (p. 69). Let `E` be a complex `G`-vector bundle over the trivial `G`-space
`X`. Evaluation `f ⊗ v ↦ f v` is an isomorphism `⨁_{V ∈ Irr(G,ℂ)} Hom_G(V, E) ⊗ V ≅ E` of
`G`-vector bundles: a `G`-homeomorphism of the total spaces over `X` which is a linear isomorphism
on each fibre. Here `Hom_G(V, E)` is the vector bundle `E.homBundle hX V` with the fibres
`Hom_G(V, E_x)`, `Hom_G(V, E) ⊗ V` is the `G`-vector bundle `E.isotypicPart hX V`, and the direct
sum `E.isotypicBundle hX hm` is locally finite. -/
theorem display_I_9_5 (E : EquivariantVectorBundle.{u, v, 0, t} ℂ G X) :
    ∃ Φ : (E.isotypicBundle hX hm).Total ≃ₜ E.Total,
      (∀ (g : G) e, Φ (g • e) = g • Φ e) ∧ (∀ x, LinearEquivAt ℂ Φ x x) ∧
        ∀ x j (f : Representation.IntertwiningMap (models j).rep.toRepresentation
          (E.trivialRep hX x)) v, Φ ⟨x, DFinsupp.single j (f ⊗ₜ v)⟩ = ⟨x, f v⟩ := by
  have h : ⇑(E.isotypicHomeomorph hX hm) = E.isotypicTotal hX hm :=
    funext (E.isotypicHomeomorph_apply hX hm)
  refine ⟨E.isotypicHomeomorph hX hm, ?_⟩
  rw [h]
  exact ⟨E.isotypicTotal_smul hX hm, E.linearEquivAt_isotypicTotal hX hm, fun x j f v =>
    congrArg (Bundle.TotalSpace.mk x) (Representation.isotypicSum_single
      (fun j => (models j).rep.toRepresentation) (E.trivialRep hX x) j (f ⊗ₜ v))⟩

/-- **Display I.(9.5)** (p. 69), as an isomorphism in the category of `G`-vector bundles over `X`;
the fibres of `E` lie in a universe which contains the index set `J`. -/
theorem display_I_9_5_iso (E : EquivariantVectorBundle.{u, max v v', 0, t} ℂ G X) :
    ∃ i : isotypicBundle.{u, max v v', v'} E hX hm ≅ E,
      ∀ e, total i.hom e = E.isotypicTotal hX hm e :=
  ⟨E.isotypicIso hX hm, fun _ => total_isoMk_hom ..⟩

end TomDieck
