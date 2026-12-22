module

public import TopComb.BurnsideRing.CartanContinuousAverage
public import TopComb.BurnsideRing.CartanContinuousDiscrete
public import TopComb.BurnsideRing.CartanContinuousRetract
public import TopComb.BurnsideRing.CartanContinuousHomotopy

/-!
# Chapter IV, Section 10. Equivariant K⁰ on compact G-spaces

Tom Dieck, *Transformation Groups*, Corollary (10.21), for finite groups.
We use the continuous idempotent model. A bundle is given by its presentation
as an equivariant retract of the product with a finite-dimensional complex
representation. All matrix entries of the idempotent vary continuously.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.BurnsideRing CategoryTheory TauCeti
open scoped Classical

/-- **Corollary IV (10.21)** in degree zero for a finite group on a compact
Hausdorff space. The factors are indexed by p-regular Cartan classes. -/
def corollary_IV_10_21_continuous (G : Type*) [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) (ContinuousK G X) ≃+*
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (ContinuousK G X) :=
  continuousKCartanEquiv G X p

variable {G : Type*} [Group G]
  {X : Type*} [TopologicalSpace X] [MulAction G X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- Naturality of the splitting under continuous equivariant pullback. -/
theorem corollary_IV_10_21_continuous_natural [Finite G] {p : ℕ} [Fact p.Prime]
    (f : X →[G] Y) (hf : Continuous f)
    (a : LocalizedModule (pSubmonoid G p) (ContinuousK G Y)) (i : RegularCartanClass G p) :
    continuousKCartanEquiv G X p (LocalizedModule.map _ (pullContinuousKLinear f hf) a) i =
      LocalizedModule.map _ (pullContinuousKLinear f hf) (continuousKCartanEquiv G Y p a i) :=
  continuousKCartanEquiv_natural f hf a i

/-- The continuous and discrete models agree on finite discrete spaces. -/
def comparison_IV_10_21 (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] [Finite X] [DiscreteTopology X] :
    ContinuousK G X ≃+* DiscreteK ℂ G X :=
  continuousKDiscreteEquiv G X

/-- Homotopy invariance of the continuous model, including families over
an arbitrary preconnected parameter space. -/
theorem homotopy_IV_10_21 [CompactSpace X] {T : Type*}
    [TopologicalSpace T] [PreconnectedSpace T] (f : T → X →[G] Y)
    (hf : Continuous (fun p : T × X => f p.1 p.2)) (s t : T) :
    pullContinuousK (f s) (ContinuousBundle.continuous_slice f hf s) =
      pullContinuousK (f t) (ContinuousBundle.continuous_slice f hf t) :=
  pullContinuousK_homotopy f hf s t

/-- Every equivariant K-class is a bundle minus a product bundle. -/
theorem normal_form_IV_10_21 (x : ContinuousK G X) :
    ∃ (E : ContinuousBundle G X) (V : FDRep ℂ G),
      x = SplitK0.of E - productBundleK G X (SplitK0.of V) :=
  continuousK_exists_bundle_sub_product x

/-- Finite averaging turns a presentation of the underlying bundle, with
continuous action matrices, into an equivariant presentation. -/
theorem averaging_IV_10_21 {G : Type} [Group G] [Fintype G] {X : Type*}
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (B : DiscreteBundle ℂ G X) (P : Averaging.Presentation B U) (hc : P.ContinuousAction) :
    ∃ E : ContinuousBundle G X, E.family = B :=
  ⟨P.equivariant hc, P.equivariant_family hc⟩

end TomDieck
