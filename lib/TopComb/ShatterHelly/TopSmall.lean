module

public import TopComb.ShatterHelly.TopThin
public import TopComb.AlgebraicHelly.ShatterSingularHomology
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv

/-!
# Chains that are small with respect to a family of open sets

Singular chains are used as finitely supported functions on the singular simplices. A chain is small
with respect to a family of sets if each of its simplices lies in one of the sets. If the union of
a family of open sets has no homology in degree `m`, then every small cycle of positive degree `m`
is the boundary of a small chain.

## Main results

* `TopComb.ShatterHelly.exists_small_boundary`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace Set Convexity Simplicial
open TopComb TopComb.AlgebraicHelly

universe u

namespace TopComb.ShatterHelly

variable (X : TopCat.{u}) (K : Type u) [Field K]

/-- The singular chains whose simplices lie in members of the given family of sets. -/
def smallChains {κ : Type*} (U : κ → Set X) (q : ℕ) : Submodule K (SingularChainSpace X K q) :=
  Finsupp.supported K K {σ | ∃ i, range σ ⊆ U i}

variable {X K}

theorem supported_le_smallChains {κ : Type*} (U : κ → Set X) (i : κ) (q : ℕ) :
    supportedSingularChains X K (U i) q ≤ smallChains X K U q :=
  Finsupp.supported_mono fun _ h => ⟨i, h⟩

section Cover

variable {κ : Type*} (U : κ → Set X)

/-- The inclusion of the small singular chains, as a map to the free module on the simplices. -/
def smallInclusion (q : ℕ) :
    ((X.smallSingularSubcomplex U : SSet).chainComplex (ModuleCat.of K K)).X q →ₗ[K]
      SingularChainSpace X K q :=
  ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of K K)).f q ≫
    (singularChainXIso X K q).hom).hom

theorem smallInclusion_boundary (q : ℕ)
    (c : ((X.smallSingularSubcomplex U : SSet).chainComplex (ModuleCat.of K K)).X (q + 1)) :
    singularBoundary X K q (smallInclusion U (q + 1) c) =
      smallInclusion U q
        ((((X.smallSingularSubcomplex U : SSet).chainComplex
          (ModuleCat.of K K)).d (q + 1) q) c) := by
  have h : ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of K K)).f (q + 1) ≫
      (singularChainXIso X K (q + 1)).hom) ≫ ModuleCat.ofHom (singularBoundary X K q) =
      ((X.smallSingularSubcomplex U : SSet).chainComplex (ModuleCat.of K K)).d (q + 1) q ≫
        ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of K K)).f q ≫
          (singularChainXIso X K q).hom) := by
    rw [Category.assoc, singularChainXIso_hom_boundary, ← Category.assoc, ← Category.assoc,
      HomologicalComplex.Hom.comm]
  exact ConcreteCategory.congr_hom h c

/-- The chain given by one small simplex. -/
theorem ι_smallInclusion (q : ℕ) (s : (X.smallSingularSubcomplex U : SSet) _⦋q⦌) :
    (X.smallSingularSubcomplex U : SSet).ιChainComplex s ≫
      ModuleCat.ofHom (smallInclusion (K := K) U q) =
    ModuleCat.ofHom (Finsupp.lsingle (R := K) ((singularSimplexEquiv X q).symm s.1)) := by
  change _ ≫ (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of K K)).f q ≫
    (singularChainXIso X K q).hom = _
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, ← ιChainComplex_singularChainXIso_hom,
    Equiv.apply_symm_apply]
  rfl

theorem range_smallInclusion (q : ℕ) :
    LinearMap.range (smallInclusion (K := K) U q) = smallChains X K U q := by
  apply le_antisymm
  · have h : ModuleCat.ofHom ((smallChains X K U q).mkQ.comp (smallInclusion U q)) = 0 := by
      refine SSet.chainComplex_hom_ext fun s => ?_
      rw [ModuleCat.ofHom_comp, ← Category.assoc, ι_smallInclusion, comp_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      refine (Submodule.Quotient.mk_eq_zero _).2 (Finsupp.single_mem_supported K a ?_)
      exact (TopCat.mem_smallSingularSubcomplex_iff X U _).1 s.2
    rintro _ ⟨c, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 (ConcreteCategory.congr_hom h c)
  · rw [smallChains, Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    let s : (X.smallSingularSubcomplex U : SSet) _⦋q⦌ := ⟨singularSimplexEquiv X q σ, by
      rw [TopCat.mem_smallSingularSubcomplex_iff, singularSimplexEquiv, Equiv.apply_symm_apply]
      exact hσ⟩
    refine ⟨((X.smallSingularSubcomplex U : SSet).ιChainComplex
      (R := ModuleCat.of K K) s).hom (1 : K), ?_⟩
    have h := ConcreteCategory.congr_hom (ι_smallInclusion (K := K) U q s) (1 : K)
    refine h.trans ?_
    change Finsupp.single ((singularSimplexEquiv X q).symm (singularSimplexEquiv X q σ)) (1 : K) = _
    rw [Equiv.symm_apply_apply]

variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)

include hU hcov

theorem smallInclusion_injective (q : ℕ) : Function.Injective (smallInclusion (K := K) U q) := by
  have h := congrArg (fun f => f.f q)
    (TauCeti.chainComplexMap_comp_smallSingularChainHomotopyEquiv_inv (ModuleCat.of K K) U hU hcov)
  have h1 : Function.Injective
      ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of K K)).f q) :=
    Function.LeftInverse.injective
      (g := (TauCeti.smallSingularChainHomotopyEquiv (ModuleCat.of K K) U hU hcov).inv.f q)
      fun c => ConcreteCategory.congr_hom h c
  exact (ConcreteCategory.bijective_of_isIso (singularChainXIso X K q).hom).1.comp h1

theorem exists_small_boundary_of_cover {m : ℕ} (hm : IsZero (fieldHomology K X (m + 1)))
    {c : SingularChainSpace X K (m + 1)} (hc : c ∈ smallChains X K U (m + 1))
    (h : singularBoundary X K m c = 0) :
    ∃ b ∈ smallChains X K U (m + 2), singularBoundary X K (m + 1) b = c := by
  let Q := (X.smallSingularSubcomplex U : SSet).chainComplex (ModuleCat.of K K)
  have hz : IsZero (Q.homology (m + 1)) :=
    IsZero.of_iso hm (TauCeti.smallSingularHomologyIso (ModuleCat.of K K) U hU hcov (m + 1))
  have he : Q.ExactAt (m + 1) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hz
  have he' := (HomologicalComplex.exactAt_iff' Q (m + 2) (m + 1) m (by simp) (by simp)).1 he
  rw [ShortComplex.moduleCat_exact_iff] at he'
  rw [← range_smallInclusion] at hc
  obtain ⟨c', rfl⟩ := hc
  rw [smallInclusion_boundary] at h
  obtain ⟨b', hb'⟩ := he' c' (smallInclusion_injective U hU hcov m (h.trans (map_zero _).symm))
  refine ⟨smallInclusion U (m + 2) b', ?_, ?_⟩
  · rw [← range_smallInclusion]
    exact LinearMap.mem_range_self _ _
  · rw [smallInclusion_boundary]
    exact congrArg _ hb'

end Cover

/-- **Small chains.** If the union of a family of open sets has no homology in the degree
`m + 1`, then every small cycle of this degree is the boundary of a small chain. -/
theorem exists_small_boundary {κ : Type*} (U : κ → Set X) (hU : ∀ i, IsOpen (U i)) {m : ℕ}
    (hm : IsZero (fieldHomology K ↥(⋃ i, U i) (m + 1)))
    {c : SingularChainSpace X K (m + 1)} (hc : c ∈ smallChains X K U (m + 1))
    (h : singularBoundary X K m c = 0) :
    ∃ b ∈ smallChains X K U (m + 2), singularBoundary X K (m + 1) b = c := by
  classical
  let W : Set X := ⋃ i, U i
  let j := shatterSubtypeInclusion X W
  let V : κ → Set (TopCat.of W) := fun i => Subtype.val ⁻¹' U i
  have hrange : ∀ q, Submodule.map (singularPushforward K j q) (smallChains (TopCat.of W) K V q) =
      smallChains X K U q := by
    intro q
    rw [smallChains, Finsupp.supported_eq_span_single, Submodule.map_span, smallChains,
      Finsupp.supported_eq_span_single]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨σ, ⟨i, hσ⟩, rfl⟩, rfl⟩
      refine ⟨j.hom.comp σ, ⟨i, ?_⟩, (singularPushforward_single K j σ).symm⟩
      rintro _ ⟨p, rfl⟩
      exact hσ ⟨p, rfl⟩
    · rintro ⟨σ, ⟨i, hσ⟩, rfl⟩
      let τ : C(StdSimplex ℝ (Fin (q+1)), TopCat.of W) :=
        ⟨fun p => ⟨σ p, mem_iUnion.2 ⟨i, hσ ⟨p,rfl⟩⟩⟩, σ.continuous.subtype_mk _⟩
      refine ⟨Finsupp.single τ 1, ⟨τ, ⟨i, ?_⟩, rfl⟩, singularPushforward_single K j τ⟩
      rintro _ ⟨p, rfl⟩
      exact hσ ⟨p, rfl⟩
  rw [← hrange] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  have hb : ∀ q y, singularBoundary X K q (singularPushforward K j (q + 1) y) =
      singularPushforward K j q (singularBoundary (TopCat.of W) K q y) := fun q y =>
    DFunLike.congr_fun (singularBoundary_comp_pushforward K j q) y
  rw [hb] at h
  obtain ⟨b', hb', hbc⟩ := exists_small_boundary_of_cover V
    (fun i => (hU i).preimage continuous_subtype_val)
    (by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (show x.1 ∈ ⋃ i, U i from x.2)
      exact ⟨i, hi⟩) hm hc'
    (subtypePushforward_injective X K W m (h.trans (map_zero _).symm))
  refine ⟨singularPushforward K j (m + 2) b', ?_, ?_⟩
  · rw [← hrange]
    exact ⟨b', hb', rfl⟩
  · rw [hb, hbc]

end TopComb.ShatterHelly
