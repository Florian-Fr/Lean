module

public import TopComb.Cohomology.PoincareDuality
public import TopComb.FramedManifolds.Index

@[expose] public section

/-!
# Duality for manifolds with cylindrical ends

Let `M` be an oriented `n`-manifold and `K ⊆ M` a compact set such that `M ∖ K` can be pushed out of
every larger compact set by a homotopy of `M` that preserves `M ∖ K`. Then capping with the
fundamental class `μ_K` is injective on `Hᵖ(M, M ∖ K; L)`
(`TopComb.FramedManifolds.injective_capFundamentalClassOn`). The restriction of `μ_K` to `M ∖ K` is
a class `z ∈ Hₙ₋₁(M ∖ K)`, and a class `a` of `M ∖ K` is the restriction of a class of `M` as soon
as the image of `z ⌢ a` in the homology of `M` vanishes
(`TopComb.FramedManifolds.exists_restriction_of_cap_eq_zero`).
-/

noncomputable section

open CategoryTheory Limits Module MonoidalCategory Set TauCeti Topology TopologicalSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.FramedManifolds

set_option quotPrecheck false in
/-- The coefficients of the fundamental classes. -/
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ)

/-- **Duality for manifolds with cylindrical ends**: if `M ∖ K` can be pushed out of every compact
set `K' ⊇ K` by a homotopy of `M` that preserves `M ∖ K`, then capping with the fundamental class
along `K` is injective on `Hᵖ(M, M ∖ K; L)`. -/
theorem injective_capFundamentalClassOn (K : Compacts (TopCat.of M))
    (hK : ∀ K' : Set M, IsCompact K' → ∃ (g : C(M, M)) (H : (ContinuousMap.id M).Homotopy g),
      (∀ t, ∀ x ∉ K, H (t, x) ∉ K) ∧ ∀ x ∉ K, g x ∉ K') (p q : ℕ) (h : p + q = n) :
    Function.Injective (o.capFundamentalClassOn hn L K.isCompact p q h) := by
  refine (injective_iff_map_eq_zero _).2 fun α hα => ?_
  have h₁ : o.dualityMap hn L p q h (TopCat.compactSupportCohomologyι p K α) = 0 :=
    (ConcreteCategory.congr_hom (o.compactSupportCohomologyι_dualityMap hn L p q h K) α).trans hα
  have h₂ := (injective_iff_map_eq_zero _).1 (bijective_dualityMap o hn L p q h).1 _ h₁
  obtain ⟨K', hKK', h₃⟩ := (TopCat.compactSupportCohomologyι_eq_zero_iff α).1 h₂
  obtain ⟨g, H, hH, hg⟩ := hK K' K'.isCompact
  have hgK : MapsTo (TopCat.ofHom g) ((K : Set M)ᶜ) ((K : Set M)ᶜ) := fun x hx => by
    have := hH 1 x hx
    rwa [H.apply_one] at this
  have h₄ := (TopPair.ofSubsetHomotopy (g₀ := 𝟙 (TopCat.of M)) (g₁ := TopCat.ofHom g)
    (B := ((K : Set M)ᶜ)) (B' := ((K : Set M)ᶜ)) H hH).congr_singularCohomologyMap ℤ₀ ℤ L p
  have h₅ := TopPair.ofSubsetMap_id (X := TopCat.of M) (B := ((K : Set M)ᶜ)) (fun _ hx => hx)
  have h₆ := TopPair.ofSubsetMap_comp (TopCat.ofHom g) (𝟙 (TopCat.of M))
    (show MapsTo (TopCat.ofHom g) ((K : Set M)ᶜ) ((K' : Set M)ᶜ) from hg)
    (TopCat.mapsTo_id_compl_compacts hKK') hgK
  have h₇ := ConcreteCategory.congr_hom h₄ α
  rw [h₅, TopPair.singularCohomologyMap_id] at h₇
  refine h₇.trans ((congrArg (fun φ => TopPair.singularCohomologyMap φ p α) h₆).trans ?_)
  rw [TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply, h₃, map_zero]

/-- The boundary `z ∈ Hₘ(M ∖ K)` of the fundamental class along `K`. -/
def boundaryClass (K : Compacts (TopCat.of M)) {m : ℕ} (hm : m + 1 = n) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj ℤ₀).obj
      (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).snd :=
  (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).singularHomologyδ ℤ₀ n m hm
    (o.fundamentalClassOn hn K.isCompact)

/-- **Classes of the end that extend**: with `z` the boundary of the fundamental class along `K`, a
class `a ∈ Hᵖ(M ∖ K; L)` is the restriction of a class of `M` if the image of `z ⌢ a` in the
homology of `M` vanishes. -/
theorem exists_restriction_of_cap_eq_zero (K : Compacts (TopCat.of M))
    (hK : ∀ K' : Set M, IsCompact K' → ∃ (g : C(M, M)) (H : (ContinuousMap.id M).Homotopy g),
      (∀ t, ∀ x ∉ K, H (t, x) ∉ K) ∧ ∀ x ∉ K, g x ∉ K') {p q m : ℕ} (h : p + q = m)
    (hm : m + 1 = n) (a : (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).snd.singularCohomology
      ℤ₀ ℤ L p)
    (ha : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).map
      ((TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).snd.singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q m h
        a (boundaryClass o hn K hm)) = 0) :
    ∃ c : (TopCat.of M).singularCohomology ℤ₀ ℤ L p,
      TopCat.singularCohomologyMap (TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)).map p c = a := by
  subst hm
  let P := TopPair.ofSubset ((K : Set (TopCat.of M))ᶜ)
  have h₁ := ConcreteCategory.congr_hom
    (TopPair.singularCap_singularCohomologyδ P ℤ (ρ_ _).inv (ρ_ L).hom p q m h a)
    (o.fundamentalClassOn hn K.isCompact)
  have h₃ := (o.capFundamentalClassOn_apply hn L K.isCompact (p + 1) q (by omega) _).trans
    (h₁.trans ha)
  have h₂ := (injective_iff_map_eq_zero _).1
    (injective_capFundamentalClassOn o hn L K hK (p + 1) q (by omega)) _ h₃
  exact (ShortComplex.moduleCat_exact_iff _).1
    (P.singularCohomology_exact_subspace ℤ₀ ℤ L p (p + 1) rfl) a h₂

end TopComb.FramedManifolds
