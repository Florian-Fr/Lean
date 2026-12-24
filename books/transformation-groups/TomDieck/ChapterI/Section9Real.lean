module

public import TopComb.TransformationGroups.VectorBundleSum.RealIsotypicBundle

/-!
# Chapter I, Section 9: the isotypic decomposition of real bundles

T. tom Dieck, *Transformation Groups*, I.(9.6) and the preceding text, p. 69. The set `Irr(G, ℝ)` of
isomorphism classes of irreducible real representations of the compact group `G` is represented by a
skeleton `models` (`TauCeti.IsIrrepSkeleton`): a family of continuous orthogonal irreducible
representations which contains exactly one member of each isomorphism class. A skeleton exists
(`TauCeti.isIrrepSkeleton_model`). For a real irreducible representation `V` the algebra
`D(V) = Hom_G(V, V)` is `Representation.IntertwiningMap σ σ`, and

`Hom_G(V, W) ⊗_{D(V)} V = (Hom_G(V, W) ⊗ V) / ⟨(f ∘ d) ⊗ v - f ⊗ d v⟩`

is `Representation.BalancedTensor`.
-/

@[expose] public section

open CategoryTheory TauCeti TopComb TopComb.LinearBundle TopComb.EquivariantVectorBundle
open scoped TensorProduct Quaternion

namespace TomDieck

universe u v v' t

/-- The endomorphism algebra `D(V) = Hom_G(V, V)` of an irreducible real representation `V` is
isomorphic to `ℝ`, `ℂ` or `ℍ` (p. 69). -/
theorem endomorphismAlgebra_I_9 {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (σ : Representation ℝ G V) (hσ : σ.IsIrreducible) :
    Nonempty (Representation.IntertwiningMap σ σ ≃ₐ[ℝ] ℝ) ∨
      Nonempty (Representation.IntertwiningMap σ σ ≃ₐ[ℝ] ℂ) ∨
        Nonempty (Representation.IntertwiningMap σ σ ≃ₐ[ℝ] ℍ[ℝ]) :=
  Representation.nonempty_algEquiv_intertwiningMap_real σ hσ

/-- The universal property of `Hom_G(V, W) ⊗_{D(V)} V` (p. 69): a linear map `β` on
`Hom_G(V, W) ⊗ V` with `β((f ∘ d) ⊗ v) = β(f ⊗ d v)` for `d ∈ D(V)` factors uniquely through it. -/
theorem balancedTensor_I_9_6 {G : Type*} [Group G] {V W U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U] (σ : Representation ℝ G V)
    (ρ : Representation ℝ G W) (β : Representation.IntertwiningMap σ ρ ⊗[ℝ] V →ₗ[ℝ] U)
    (hβ : ∀ f (d : Representation.IntertwiningMap σ σ) v, β (f.comp d ⊗ₜ v) = β (f ⊗ₜ d v)) :
    ∃! γ : Representation.BalancedTensor σ ρ →ₗ[ℝ] U, γ ∘ₗ Representation.balancedMk σ ρ = β :=
  Representation.existsUnique_balanced_lift σ ρ β hβ

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type v'} [DecidableEq J] {models : J → IrrepModel ℝ G} (hm : IsIrrepSkeleton models)

include hm in
/-- The isotypic decomposition of a real representation, the fibrewise form of (9.6), p. 69: for a
finite-dimensional continuous real representation `W` of `G`, the map
`⨁_{V ∈ Irr(G,ℝ)} Hom_G(V, W) ⊗_{D(V)} V → W`, `f ⊗ v ↦ f v`, is an isomorphism of
representations. -/
theorem isotypicSum_I_9_6 {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (ρ : Representation ℝ G W)
    (hρ : ∀ (ℓ : Module.Dual ℝ W) (w : W), Continuous fun g => ℓ (ρ g w)) :
    ∃ Φ : (Π₀ j, Representation.BalancedTensor (models j).rep.toRepresentation ρ) ≃ₗ[ℝ] W,
      (∀ j f v, Φ (DFinsupp.single j (Representation.balancedMk _ ρ (f ⊗ₜ v))) = f v) ∧
        ∀ (g : G) a, Φ (DFinsupp.mapRange.linearMap
          (fun j => Representation.balancedRep (models j).rep.toRepresentation ρ g) a) =
            ρ g (Φ a) :=
  ⟨.ofBijective _ (Representation.bijective_balancedSum hm ρ hρ),
    fun j f v => Representation.balancedSum_single (fun j => (models j).rep.toRepresentation) ρ j
      (Representation.balancedMk _ ρ (f ⊗ₜ v)),
    fun g a => Representation.balancedSum_mapRange (fun j => (models j).rep.toRepresentation) ρ g a⟩

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hX : ∀ (g : G) (x : X), g • x = x)

/-- The `G`-vector bundle `Hom_G(V, E) ⊗_{D(V)} V` of (9.6), p. 69: the projection from the tensor
product `Hom_G(V, E) ⊗ V` over `ℝ` is a `G`-map which is surjective, continuous and open, and which
is on the fibre over `x` the projection `Hom_G(V, E_x) ⊗ V → Hom_G(V, E_x) ⊗_{D(V)} V`. -/
theorem balancedPart_I_9_6 (E : EquivariantVectorBundle.{u, v, 0, t} ℝ G X) (m : IrrepModel ℝ G) :
    ∃ q : (tensorRep hX (E.homBundle hX m.rep.toRepresentation) m.rep.toRepresentation fun ℓ v =>
        ℓ.continuous_of_finiteDimensional.comp (continuous_clm_apply.1 m.continuous_rep v)).Total →
          (E.balancedPart hX m.rep.toRepresentation m.isIrreducible).Total,
      IsOpenQuotientMap q ∧ (∀ (g : G) e, q (g • e) = g • q e) ∧
        ∀ x a, q ⟨x, a⟩ = ⟨x, Representation.balancedMk m.rep.toRepresentation
          (E.trivialRep hX x) a⟩ :=
  ⟨E.balancedProj hX _ m.isIrreducible, E.isOpenQuotientMap_balancedProj hX _ m.isIrreducible,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Display I.(9.6)** (p. 69). Let `E` be a real `G`-vector bundle over the trivial `G`-space
`X`. Evaluation `f ⊗ v ↦ f v` is an isomorphism `⨁_{V ∈ Irr(G,ℝ)} Hom_G(V, E) ⊗_{D(V)} V ≅ E` of
`G`-vector bundles: a `G`-homeomorphism of the total spaces over `X` which is a linear isomorphism
on each fibre. Here `Hom_G(V, E) ⊗_{D(V)} V` is the `G`-vector bundle `E.balancedPart hX V` with
the fibres `Hom_G(V, E_x) ⊗_{D(V)} V`, and the direct sum `E.balancedBundle hX hm` is locally
finite. -/
theorem display_I_9_6 (E : EquivariantVectorBundle.{u, v, 0, t} ℝ G X) :
    ∃ Φ : (E.balancedBundle hX hm).Total ≃ₜ E.Total,
      (∀ (g : G) e, Φ (g • e) = g • Φ e) ∧ (∀ x, LinearEquivAt ℝ Φ x x) ∧
        ∀ x j (f : Representation.IntertwiningMap (models j).rep.toRepresentation
          (E.trivialRep hX x)) v,
            Φ ⟨x, DFinsupp.single j (Representation.balancedMk _ _ (f ⊗ₜ v))⟩ = ⟨x, f v⟩ := by
  have h : ⇑(E.balancedHomeomorph hX hm) = E.balancedTotal hX hm :=
    funext (E.balancedHomeomorph_apply hX hm)
  refine ⟨E.balancedHomeomorph hX hm, ?_⟩
  rw [h]
  exact ⟨E.balancedTotal_smul hX hm, E.linearEquivAt_balancedTotal hX hm, fun x j f v =>
    congrArg (Bundle.TotalSpace.mk x) (Representation.balancedSum_single
      (fun j => (models j).rep.toRepresentation) (E.trivialRep hX x) j
        (Representation.balancedMk _ _ (f ⊗ₜ v)))⟩

/-- **Display I.(9.6)** (p. 69), as an isomorphism in the category of `G`-vector bundles over `X`;
the fibres of `E` lie in a universe which contains the index set `J`. -/
theorem display_I_9_6_iso (E : EquivariantVectorBundle.{u, max v v', 0, t} ℝ G X) :
    ∃ i : balancedBundle.{u, max v v', v'} E hX hm ≅ E,
      ∀ e, total i.hom e = E.balancedTotal hX hm e :=
  ⟨E.balancedIso hX hm, fun _ => total_isoMk_hom ..⟩

end TomDieck
