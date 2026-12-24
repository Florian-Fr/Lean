module

public import TopComb.TransformationGroups.VectorBundleSum.BalancedTensor
public import TauCeti.Algebra.CentralSimple.Real
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The isotypic decomposition of a real representation of a compact group

Let `𝕜 = ℝ` or `ℂ`, let `V_j` be a skeleton of the irreducible unitary representations over `𝕜` of
the compact group `G`, and let `W` be a finite-dimensional continuous representation of `G`.

* `Representation.bijective_balancedSum`: evaluation is an isomorphism
  `⨁_j Hom_G(V_j, W) ⊗_{D(V_j)} V_j ≅ W`, where `D(V) = Hom_G(V, V)`.
* `Representation.finite_nontrivial_intertwiningMap_rclike`: only finitely many of the spaces
  `Hom_G(V_j, W)` are nonzero.
* `Representation.nonempty_algEquiv_intertwiningMap_real`: for an irreducible real representation
  `V`, the algebra `D(V)` is isomorphic to `ℝ`, `ℂ` or `ℍ`.
-/

@[expose] public section

noncomputable section

open Function TauCeti
open scoped TensorProduct MonoidAlgebra Quaternion

attribute [-instance] Module.complexToReal in
/-- **The theorem of Frobenius**: a finite-dimensional division algebra over `ℝ` is isomorphic to
`ℝ`, `ℂ` or `ℍ`. -/
theorem DivisionRing.nonempty_algEquiv_real_or_complex_or_quaternion (D : Type*) [DivisionRing D]
    [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] ℍ[ℝ]) := by
  let Z := Subalgebra.center ℝ D
  have hZ : IsField Z := IsField.of_isDomain_of_finite ℝ Z
  let _ : Field Z := hZ.toField
  have _ : Algebra.IsAlgebraic ℝ Z := Algebra.IsAlgebraic.of_finite ℝ Z
  rcases Real.nonempty_algEquiv_or Z with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have h1 : Module.finrank ℝ Z = 1 := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
    have h2 : Subalgebra.center ℝ D = ⊥ := Subalgebra.eq_bot_of_finrank_one h1
    have : Algebra.IsCentral ℝ D := ⟨h2.le⟩
    exact (nonempty_algEquiv_real_or_quaternion D).imp_right Or.inr
  · let φ : ℂ →ₐ[ℝ] D := Z.val.comp e.symm.toAlgHom
    let _ : Algebra ℂ D := φ.toRingHom.toAlgebra' fun c x =>
      (Subalgebra.mem_center_iff.1 (e.symm c).2 x).symm
    have : IsScalarTower ℝ ℂ D := .of_algebraMap_eq fun r => (φ.commutes r).symm
    have : Module.Finite ℂ D := Module.Finite.of_restrictScalars_finite ℝ ℂ D
    have h1 : Bijective (algebraMap ℂ D) := IsAlgClosed.algebraMap_bijective_of_isIntegral
    have h2 : Bijective φ := h1
    exact .inr (.inl ⟨(AlgEquiv.ofBijective φ h2).symm⟩)

namespace Representation

/-- **The endomorphism algebra of an irreducible real representation** `V` is isomorphic to `ℝ`,
`ℂ` or `ℍ`. -/
theorem nonempty_algEquiv_intertwiningMap_real {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (σ : Representation ℝ G V) (hσ : σ.IsIrreducible) :
    Nonempty (IntertwiningMap σ σ ≃ₐ[ℝ] ℝ) ∨ Nonempty (IntertwiningMap σ σ ≃ₐ[ℝ] ℂ) ∨
      Nonempty (IntertwiningMap σ σ ≃ₐ[ℝ] ℍ[ℝ]) := by
  classical
  have : IsSimpleModule ℝ[G] σ.asModule := (irreducible_iff_isSimpleModule_asModule _).1 hσ
  let e := IntertwiningMap.equivAlgEnd σ
  have h1 : FiniteDimensional ℝ (IntertwiningMap σ σ) :=
    .of_injective (⟨⟨fun f => f.toLinearMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
      IntertwiningMap σ σ →ₗ[ℝ] V →ₗ[ℝ] V) (IntertwiningMap.toLinearMap_injective σ σ)
  have h2 : FiniteDimensional ℝ (Module.End ℝ[G] σ.asModule) :=
    Module.Finite.equiv e.toLinearEquiv
  exact (DivisionRing.nonempty_algEquiv_real_or_complex_or_quaternion
    (Module.End ℝ[G] σ.asModule)).imp (·.map e.trans)
      (Or.imp (·.map e.trans) (·.map e.trans))

section Compact

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {W : Type*} [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]

/-- An irreducible continuous representation over `𝕜 = ℝ` or `ℂ` is isomorphic to a member of a
skeleton. -/
theorem exists_equiv_irrepModel_rclike {J : Type*} {models : J → IrrepModel 𝕜 G}
    (hm : IsIrrepSkeleton models) (τ : Representation 𝕜 G W) (hirr : τ.IsIrreducible)
    (hτ : ∀ (ℓ : Module.Dual 𝕜 W) (w : W), Continuous fun g => ℓ (τ g w)) :
    ∃ (j : J) (e : EuclideanSpace 𝕜 (Fin (models j).dim) ≃ₗ[𝕜] W),
      ∀ g v, e ((models j).rep g v) = τ g (e v) := by
  let b := Module.finBasis 𝕜 W
  let T : W ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) :=
    b.equivFun.trans (EuclideanSpace.equiv _ 𝕜).symm.toLinearEquiv
  let π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W))) := .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (T.conj (τ g))
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }
  have hπT : ∀ g v, π g (T v) = T (τ g v) := fun g v =>
    congrArg (fun w => T (τ g w)) (T.symm_apply_apply v)
  have hπ : Continuous π := by
    refine continuous_clm_apply.mpr fun y => ?_
    refine (EuclideanSpace.equiv _ 𝕜).symm.continuous.comp (continuous_pi fun i => ?_)
    exact hτ (b.coord i) (T.symm y)
  have hπirr : π.toRepresentation.IsIrreducible := by
    let e : Representation.Equiv τ π.toRepresentation :=
      .mk T fun g => LinearMap.ext fun v => (hπT g v).symm
    exact e.isIrreducible hirr
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace π hπ
  obtain ⟨j, e', hj⟩ := hm.exists_congr_eq _ (ContinuousLinearEquiv.congr e π)
    (ContinuousLinearEquiv.continuous_congr _ hπ) he
    (ContinuousLinearEquiv.isIrreducible_congr _ hπirr)
  let R := (T.trans e.toLinearEquiv).trans e'.toLinearEquiv
  have hR : ∀ g w, (models j).rep g (R w) = R (τ g w) := by
    intro g w
    rw [← hj]
    simp [R, hπT]
  exact ⟨j, R.symm, fun g v => by
    rw [LinearEquiv.symm_apply_eq, ← hR, LinearEquiv.apply_symm_apply]⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Members of a skeleton with isomorphic modules over the group algebra are equal. -/
theorem eq_of_nonempty_asModule_equiv_rclike {J : Type*} {models : J → IrrepModel 𝕜 G}
    (hm : IsIrrepSkeleton models) (i j : J)
    (h : Nonempty ((models i).rep.toRepresentation.asModule ≃ₗ[𝕜[G]]
      (models j).rep.toRepresentation.asModule)) : i = j := by
  by_contra hij
  obtain ⟨e⟩ := h
  let f := (IntertwiningMap.equivLinearMapAsModule (models i).rep.toRepresentation
    (models j).rep.toRepresentation).symm e.toLinearMap
  have hf : Bijective f.toLinearMap := e.bijective
  let L := LinearEquiv.ofBijective f.toLinearMap hf
  refine (hm.pairwise_isEmpty_equiv hij).false
    (ContRepresentation.Equiv.mk L.toContinuousLinearEquiv fun g => ?_)
  ext1 v
  exact f.isIntertwining _ _ g v

/-- Every simple submodule of a continuous representation over `𝕜 = ℝ` or `ℂ` is isomorphic to a
member of a skeleton. -/
theorem exists_asModule_equiv_of_isSimpleModule_rclike {J : Type*} {models : J → IrrepModel 𝕜 G}
    (hm : IsIrrepSkeleton models) (ρ : Representation 𝕜 G W)
    (hρ : ∀ (ℓ : Module.Dual 𝕜 W) (w : W), Continuous fun g => ℓ (ρ g w))
    (m : Submodule 𝕜[G] ρ.asModule) (h : IsSimpleModule 𝕜[G] m) :
    ∃ j, Nonempty ((models j).rep.toRepresentation.asModule ≃ₗ[𝕜[G]] m) := by
  let N : Subrepresentation ρ := Subrepresentation.ofSubmodule' m
  let ι : IntertwiningMap N.toRepresentation ρ :=
    { toLinearMap := N.toSubmodule.subtype, isIntertwining' := fun g => rfl }
  let F := IntertwiningMap.equivLinearMapAsModule N.toRepresentation ρ ι
  have hF : Injective F := N.toSubmodule.injective_subtype
  have hrange : LinearMap.range F = m := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact v.2
    · exact fun hw => ⟨(⟨w, hw⟩ : N.toSubmodule), rfl⟩
  let e : N.toRepresentation.asModule ≃ₗ[𝕜[G]] m :=
    (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ hrange)
  have hirr : N.toRepresentation.IsIrreducible :=
    (irreducible_iff_isSimpleModule_asModule _).2 (IsSimpleModule.congr e)
  have hcont : ∀ (ℓ : Module.Dual 𝕜 N.toSubmodule) (w : N.toSubmodule),
      Continuous fun g => ℓ (N.toRepresentation g w) := by
    intro ℓ w
    obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
    refine (hρ ℓ' w).congr fun g => ?_
    rw [← hℓ']
    rfl
  obtain ⟨j, θ, hθ⟩ := exists_equiv_irrepModel_rclike hm N.toRepresentation hirr hcont
  let θ' : IntertwiningMap (models j).rep.toRepresentation N.toRepresentation :=
    { toLinearMap := θ.toLinearMap, isIntertwining' := fun g => LinearMap.ext fun v => hθ g v }
  exact ⟨j, ⟨(LinearEquiv.ofBijective (IntertwiningMap.equivLinearMapAsModule _ _ θ')
    θ.bijective).trans e⟩⟩

/-- **The isotypic decomposition over `ℝ` and `ℂ`**: for a skeleton `V_j` of the irreducible
representations of the compact group `G` over `𝕜` and a finite-dimensional continuous
representation `W`, evaluation is an isomorphism `⨁_j Hom_G(V_j, W) ⊗_{D(V_j)} V_j ≅ W`. -/
theorem bijective_balancedSum {J : Type*} [DecidableEq J] {models : J → IrrepModel 𝕜 G}
    (hm : IsIrrepSkeleton models) (ρ : Representation 𝕜 G W)
    (hρ : ∀ (ℓ : Module.Dual 𝕜 W) (w : W), Continuous fun g => ℓ (ρ g w)) :
    Bijective (balancedSum (fun j => (models j).rep.toRepresentation) ρ) := by
  have h1 : IsSemisimpleModule 𝕜[G] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1
      (isSemisimpleRepresentation_of_continuous ρ hρ)
  exact ⟨injective_balancedSum ρ (fun j => (models j).isIrreducible)
    (eq_of_nonempty_asModule_equiv_rclike hm),
    surjective_balancedSum ρ (exists_asModule_equiv_of_isSimpleModule_rclike hm ρ hρ)⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Only finitely many of the spaces `Hom_G(V_j, W)` are nonzero. -/
theorem finite_nontrivial_intertwiningMap_rclike {J : Type*} {models : J → IrrepModel 𝕜 G}
    (hm : IsIrrepSkeleton models) (ρ : Representation 𝕜 G W) :
    {j | Nontrivial (IntertwiningMap (models j).rep.toRepresentation ρ)}.Finite := by
  have hind := iSupIndep_range_balancedEval (σ := fun j => (models j).rep.toRepresentation) ρ
    (fun j => (models j).isIrreducible) (eq_of_nonempty_asModule_equiv_rclike hm)
  refine (Submodule.finite_ne_bot_of_iSupIndep hind).subset fun j hj hbot => ?_
  obtain ⟨f, hf⟩ := @exists_ne _ hj 0
  refine hf (IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  have : homEval (models j).rep.toRepresentation ρ (f ⊗ₜ v) ∈
      LinearMap.range (balancedEval (models j).rep.toRepresentation ρ) :=
    ⟨balancedMk _ ρ (f ⊗ₜ v), rfl⟩
  rw [hbot] at this
  exact (Submodule.mem_bot 𝕜).1 this

end Compact

end Representation
