module

public import TopComb.AlgebraicHelly.ShatterSingularChains
public import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Supported singular chains compute singular homology

Identifies the ambient-supported chain diagram's homology at each
intersection with ordinary singular homology of the subspace. This
supplies the Betti-number interpretation of the finite rank-transfer
bound.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Convexity

universe u

namespace TopComb.AlgebraicHelly

variable (X : TopCat.{u}) (K : Type u) [Field K] (B : Set X)

/-- Inclusion of the subspace into the given space. -/
def shatterSubtypeInclusion : TopCat.of B ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The singular chains of a subspace inject into ambient singular chains. -/
theorem subtypePushforward_injective (q : ℕ) :
    Function.Injective (singularPushforward K (shatterSubtypeInclusion X B) q) := by
  apply Finsupp.mapDomain_injective
  intro σ τ h
  ext p
  exact ContinuousMap.congr_fun h p

/-- The image of subspace singular chains is exactly the chains supported on
singular simplices entirely contained in that subspace. -/
theorem subtypePushforward_range (q : ℕ) :
    LinearMap.range (singularPushforward K (shatterSubtypeInclusion X B) q) =
      supportedSingularChains X K B q := by
  classical
  rw [singularPushforward, Finsupp.range_lmapDomain, supportedSingularChains,
    Finsupp.supported_eq_span_single]
  congr 1
  ext z
  constructor
  · rintro ⟨σ,rfl⟩
    refine ⟨(shatterSubtypeInclusion X B).hom.comp σ, ?_, rfl⟩
    rintro _ ⟨p,rfl⟩
    exact (σ p).property
  · rintro ⟨σ,hσ,rfl⟩
    let τ : C(StdSimplex ℝ (Fin (q+1)), TopCat.of B) :=
      ⟨fun p => ⟨σ p,hσ ⟨p,rfl⟩⟩, σ.continuous.subtype_mk _⟩
    refine ⟨τ, ?_⟩
    congr 1

/-- A one-object diagram of supported chains. -/
def supportedSetDiagram :
    SubchainDiagram (K := K) (C := SingularChainSpace X K)
      (ι := Unit) (singularBoundary X K) where
  V _ q := supportedSingularChains X K B q
  antitone _ _ := le_rfl
  boundary _ q := supportedSingularChains_boundary X K B q

theorem subtypePushforward_cycle (q : ℕ) (z : singularCycles (TopCat.of B) K q) :
    singularPushforward K (shatterSubtypeInclusion X B) q z.val ∈
      SubchainDiagram.cycleSpace (supportedSetDiagram X K B) () q := by
  refine ⟨?_, ?_⟩
  · change singularPushforward K (shatterSubtypeInclusion X B) q z.val ∈
      supportedSingularChains X K B q
    rw [← subtypePushforward_range]
    exact ⟨z.val,rfl⟩
  · cases q with
    | zero => exact Submodule.mem_top
    | succ q =>
      have hz : singularBoundary (TopCat.of B) K q z.val = 0 := z.property
      change singularBoundary X K q
        (singularPushforward K (shatterSubtypeInclusion X B) (q+1) z.val) = 0
      have h := DFunLike.congr_fun
        (singularBoundary_comp_pushforward K (shatterSubtypeInclusion X B) q) z.val
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero] at h
      exact h

/-- The pushforward on cycles is a linear equivalence with ambient
supported cycles. -/
def subtypeCycleEquiv (q : ℕ) :
    singularCycles (TopCat.of B) K q ≃ₗ[K]
      SubchainDiagram.cycleSpace (supportedSetDiagram X K B) () q := by
  let f := (singularPushforward K (shatterSubtypeInclusion X B) q).comp
      (singularCycles (TopCat.of B) K q).subtype
  let g := f.codRestrict _ (subtypePushforward_cycle X K B q)
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro z z' h
    apply Subtype.ext
    apply subtypePushforward_injective X K B q
    exact congrArg Subtype.val h
  · intro z
    have hz : z.val ∈ supportedSingularChains X K B q := z.property.1
    rw [← subtypePushforward_range] at hz
    obtain ⟨y,hy⟩ := hz
    have hyc : y ∈ singularCycles (TopCat.of B) K q := by
      cases q with
      | zero => exact Submodule.mem_top
      | succ q =>
        change singularBoundary (TopCat.of B) K q y = 0
        apply subtypePushforward_injective X K B q
        have hh := DFunLike.congr_fun
          (singularBoundary_comp_pushforward K (shatterSubtypeInclusion X B) q) y
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hy] at hh
        have hz0 : singularBoundary X K q z.val = 0 := z.property.2
        rw [hz0] at hh
        exact hh.symm.trans (map_zero _).symm
    exact ⟨⟨y,hyc⟩, Subtype.ext hy⟩

theorem subtypeCycleEquiv_boundary_iff (q : ℕ) (z : singularCycles (TopCat.of B) K q) :
    subtypeCycleEquiv X K B q z ∈
      SubchainDiagram.cycleBoundaries (supportedSetDiagram X K B) () q ↔
    z.val ∈ LinearMap.range (singularBoundary (TopCat.of B) K q) := by
  change singularPushforward K (shatterSubtypeInclusion X B) q z.val ∈
      Submodule.map (singularBoundary X K q) (supportedSingularChains X K B (q+1)) ↔ _
  constructor
  · rintro ⟨x,hx,heq⟩
    rw [← subtypePushforward_range] at hx
    obtain ⟨y,hy⟩ := hx
    refine ⟨y, subtypePushforward_injective X K B q ?_⟩
    have hh := DFunLike.congr_fun
      (singularBoundary_comp_pushforward K (shatterSubtypeInclusion X B) q) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hy] at hh
    exact hh.symm.trans heq
  · rintro ⟨y,hyz⟩
    have hy : singularPushforward K (shatterSubtypeInclusion X B) (q+1) y ∈
        supportedSingularChains X K B (q+1) := by
      rw [← subtypePushforward_range]
      exact ⟨y,rfl⟩
    refine ⟨_,hy, ?_⟩
    exact (DFunLike.congr_fun
      (singularBoundary_comp_pushforward K (shatterSubtypeInclusion X B) q) y).trans
        (congrArg (singularPushforward K (shatterSubtypeInclusion X B) q) hyz)

/-- Quotient spaces are equivalent when a linear equivalence identifies
the denominator submodules. -/
def quotientEquivOfMatchedSubmodules {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (P : Submodule F V) (Q : Submodule F W) (e : V ≃ₗ[F] W)
    (hiff : ∀ z, e.symm z ∈ P ↔ z ∈ Q) :
    (V ⧸ P) ≃ₗ[F] (W ⧸ Q) := by
  have he : Submodule.map e.toLinearMap P = Q := by
    ext z
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply (hiff _).mp
      simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hx
    · intro hz
      exact ⟨e.symm z,(hiff z).mpr hz,e.apply_symm_apply z⟩
  exact Submodule.Quotient.equiv P Q e he

/-- A surjective linear map induces an equivalence from the quotient
by its kernel, written for a separately specified submodule. -/
def quotientEquivOfSurj {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (P : Submodule F V) (f : V →ₗ[F] W) (hker : P = f.ker)
    (hs : Function.Surjective f) : (V ⧸ P) ≃ₗ[F] W := by
  subst P
  exact LinearMap.quotKerEquivOfSurjective f hs

set_option maxHeartbeats 1000000 in
/-- The supported homology is isomorphic to ordinary singular homology
by the cycle-class map. -/
def supportedHomologyEquiv (q : ℕ) :
    SubchainDiagram.homologySpace (supportedSetDiagram X K B) () q ≃ₗ[K]
      (((singularHomologyFunctor (ModuleCat.{u} K) q).obj (ModuleCat.of K K)).obj (TopCat.of B)) := by
  let P := SubchainDiagram.cycleBoundaries (supportedSetDiagram X K B) () q
  let e := subtypeCycleEquiv X K B q
  let f := (singularCycleClass (TopCat.of B) K q).comp e.symm.toLinearMap
  have hker : P = f.ker := by
    ext z
    have h := (subtypeCycleEquiv_boundary_iff X K B q (e.symm z))
    change e (e.symm z) ∈ P ↔ _ at h
    rw [e.apply_symm_apply] at h
    change z ∈ P ↔ singularCycleClass (TopCat.of B) K q (e.symm z) = 0
    exact h.trans (singularCycleClass_eq_zero_iff (TopCat.of B) K (e.symm z)).symm
  apply quotientEquivOfSurj (F := K) (V := SubchainDiagram.cycleSpace (supportedSetDiagram X K B) () q)
    (P := P) (f := f) hker
  exact (singularCycleClass_surjective (TopCat.of B) K q).comp e.symm.surjective

/-- In particular the supported homology has exactly the dimension of the
ordinary singular homology of the subspace. -/
theorem finrank_supportedHomology (q : ℕ) :
    Module.finrank K (SubchainDiagram.homologySpace (supportedSetDiagram X K B) () q) =
      Module.finrank K
      (((singularHomologyFunctor (ModuleCat.{u} K) q).obj (ModuleCat.of K K)).obj (TopCat.of B)) :=
  (supportedHomologyEquiv X K B q).finrank_eq

end TopComb.AlgebraicHelly
