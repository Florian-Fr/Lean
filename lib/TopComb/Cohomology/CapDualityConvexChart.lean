module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Duality
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

@[expose] public section

/-!
# Compact-support cap duality in convex charts

On an open subset embedded in a real normed space with star-convex image,
compact supports enlarge to preimages of compact star hulls. Excision and
local cohomology therefore give vanishing outside the model dimension.
Convex chart domains have this vanishing and the Euclidean cap isomorphism.
-/

noncomputable section

open CategoryTheory Limits Module Set TauCeti TopCat TopologicalSpace Topology
open scoped Manifold

universe v

namespace TopComb

/-- For an open embedding with star-convex image in a finite-dimensional real normed space,
compactly supported cohomology vanishes outside the model dimension. -/
theorem isZero_compactSupportCohomology_of_openEmbedding_starConvex
    {E U : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U] {j : U → E} (hj : IsOpenEmbedding j) {y : E}
    (hstar : StarConvex ℝ y (range j)) {k : Type v} [CommRing k]
    (R L : ModuleCat.{v} k) [Module.Projective k R] {p : ℕ} (hp : p ≠ finrank ℝ E) :
    IsZero ((TopCat.of U).compactSupportCohomology R k L p) := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u⟩⟩
  · exact (isZero_singularCohomology_of_isEmpty R k L (TopCat.of U) p).of_iso
      (compactSupportCohomologyIsoOfCompactSpace p)
  have hy : y ∈ range j := hstar.mem ⟨j u, u, rfl⟩
  let f : TopCat.of U ⟶ TopCat.of E := TopCat.ofHom ⟨j, hj.continuous⟩
  have hf : IsOpenEmbedding f := hj
  have hzero (a : (TopCat.of U).compactSupportCohomology R k L p) : a = 0 := by
    obtain ⟨K₀, -, b, rfl⟩ := exists_compactSupportCohomologyι_eq a ⊥
    let S : Compacts E := Compacts.starHull (E := E) ℝ y (K₀.map f f.hom.continuous)
    have hS : (S : Set E) ⊆ range j := Compacts.starHull_subset hstar hy (by
      rintro _ ⟨u, -, rfl⟩
      exact ⟨u, rfl⟩)
    let K : Compacts (TopCat.of U) := ⟨j ⁻¹' S, hj.isInducing.isCompact_preimage' S.isCompact hS⟩
    have hKK : K₀ ≤ K := fun u hu =>
      Compacts.le_starHull (E := E) ℝ y _ ⟨u, hu, rfl⟩
    have hKS : (K.map f f.hom.continuous : Set E) = S := image_preimage_eq_of_subset hS
    let g := TopPair.singularCohomologyMap (R := R) (k := k) (M := L)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (B := (S : Set E)ᶜ) (B' := {y}ᶜ)
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2
          (Compacts.mem_starHull_self (E := E) ℝ y _)))) p
    have hg : IsIso g := isIso_singularCohomologyMap_compl_of_starConvex R k L
      (Compacts.starConvex_starHull (E := E) ℝ y _) (Compacts.mem_starHull_self (E := E) ℝ y _)
      S.isCompact.isBounded p
    have hyZero : IsZero ((TopPair.ofSubset (X := TopCat.of E) {y}ᶜ).singularCohomology R k L p) :=
      isZero_singularCohomology_complSingleton_of_ne R L (OpenPartialHomeomorph.refl E)
        (x := y) (Set.mem_univ _) rfl hp
    have hSzero : IsZero ((TopPair.ofSubset (X := TopCat.of E) (S : Set E)ᶜ).singularCohomology R k L p) :=
      hyZero.of_iso (asIso g).symm
    have hKimageZero : IsZero ((TopPair.ofSubset (X := TopCat.of E)
        (K.map f f.hom.continuous : Set E)ᶜ).singularCohomology R k L p) := by
      rw [hKS]
      exact hSzero
    have hi : IsIso (singularCohomologyComplCompactsMap (R := R) (k := k) (M := L) hf.injective K p) :=
      isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map (R := R) (k := k) (M := L) hf K p
    have hKzero : IsZero ((TopPair.ofSubset (X := TopCat.of U) (K : Set U)ᶜ).singularCohomology R k L p) :=
      hKimageZero.of_iso (asIso (singularCohomologyComplCompactsMap
        (R := R) (k := k) (M := L) hf.injective K p)).symm
    have hb : TopPair.singularCohomologyMap (R := R) (k := k) (M := L)
        (TopPair.ofSubsetMap (𝟙 (TopCat.of U)) (mapsTo_id_compl_compacts hKK)) p b = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp hKzero).elim _ _
    rw [← singularCohomologyMap_comp_compactSupportCohomologyι_apply p hKK, hb, map_zero]
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hzero a).trans (hzero b).symm⟩

/-- For an open embedding with convex image, compactly supported cohomology
vanishes outside the dimension of the target normed space. -/
theorem isZero_compactSupportCohomology_of_openEmbedding_convex
    {E U : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U] {j : U → E} (hj : IsOpenEmbedding j) (hc : Convex ℝ (range j))
    {k : Type v} [CommRing k] (R L : ModuleCat.{v} k) [Module.Projective k R]
    {p : ℕ} (hp : p ≠ finrank ℝ E) :
    IsZero ((TopCat.of U).compactSupportCohomology R k L p) := by
  rcases (range j).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · exact isZero_compactSupportCohomology_of_openEmbedding_starConvex hj
      (he ▸ starConvex_empty (0 : E)) R L hp
  · exact isZero_compactSupportCohomology_of_openEmbedding_starConvex hj (hc.starConvex hy) R L hp

private theorem isOpenEmbedding_chartDomain {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
    (e : OpenPartialHomeomorph M E)
    (U : Opens M) (hU : (U : Set M) ⊆ e.source) :
    IsOpenEmbedding ((e : M → E) ∘ (Subtype.val : U → M)) :=
  e.isOpenEmbedding_comp U.isOpen.isOpenEmbedding_subtypeVal (by rwa [Subtype.range_coe])

section Charts

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

/-- In an open set whose image in a chart is convex, cap duality is bijective
for every homological orientation and integral coefficient module. -/
theorem bijective_dualityMap_of_convex_chart_image (e : OpenPartialHomeomorph M E)
    (U : Opens M) (hU : (U : Set M) ⊆ e.source) (hc : Convex ℝ (e '' (U : Set M)))
    {d p q : ℕ} (o : HomologicalOrientation U E d) (hd : finrank ℝ E = d)
    (L : ModuleCat.{0} ℤ) (hpq : p + q = d) : Function.Bijective (o.dualityMap hd L p q hpq) :=
  o.bijective_dualityMap_of_convex hd L hpq (isOpenEmbedding_chartDomain e U hU)
    (by rwa [range_comp, Subtype.range_coe])

private theorem eq_linear_int_on_moduleCat (l l' : Linear ℤ (ModuleCat.{0} ℤ)) : l = l' := by
  cases l with
  | mk m hc hd =>
    cases l' with
    | mk m' hc' hd' =>
      have he : m = m' := funext fun X => funext fun Y => Subsingleton.elim _ _
      subst m'
      rfl

omit [T2Space M] [ChartedSpace E M] in
/-- In an open set whose image in a chart is convex, compactly supported cohomology
with integral coefficients vanishes outside the model dimension. -/
theorem isZero_compactSupportCohomology_of_convex_chart_image (e : OpenPartialHomeomorph M E)
    (U : Opens M) (hU : (U : Set M) ⊆ e.source) (hc : Convex ℝ (e '' (U : Set M)))
    (L : ModuleCat.{0} ℤ) {p : ℕ} (hp : p ≠ finrank ℝ E) :
    IsZero ((TopCat.of U).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
  have hz := isZero_compactSupportCohomology_of_openEmbedding_convex (isOpenEmbedding_chartDomain e U hU)
    (by rwa [range_comp, Subtype.range_coe]) (ModuleCat.of ℤ (ULift.{0} ℤ)) L hp
  rw [eq_linear_int_on_moduleCat ModuleCat.instLinear Linear.preadditiveIntLinear] at hz
  exact hz

/-- The preimage of a convex set lying in a chart target has bijective cap duality
and vanishing of compactly supported cohomology outside the model dimension. -/
theorem capDuality_of_convex_extChartAt (x : M) (C : Set E) (U : Opens M)
    (hc : Convex ℝ C) (hCt : C ∩ range (𝓘(ℝ, E)) ⊆ (extChartAt (𝓘(ℝ, E)) x).target)
    (hU : (U : Set M) = (chartAt E x).source ∩ extChartAt (𝓘(ℝ, E)) x ⁻¹' C)
    {d : ℕ} (o : HomologicalOrientation U E d) (hd : finrank ℝ E = d) (L : ModuleCat.{0} ℤ) :
    (∀ p q : ℕ, ∀ hpq : p + q = d, Function.Bijective (o.dualityMap hd L p q hpq)) ∧
      ∀ p : ℕ, p ≠ d →
        IsZero ((TopCat.of U).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) := by
  let e := chartAt E x
  have hU' : (U : Set M) = e.source ∩ (e : M → E) ⁻¹' C := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hU
  have hC' : C ⊆ e.target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, inter_univ, preimage_id_eq, id_eq] using hCt
  have hsub : (U : Set M) ⊆ e.source := by rw [hU']; exact inter_subset_left
  have himage : e '' (U : Set M) = C := by
    rw [hU', image_inter_preimage, e.image_source_eq_target, inter_eq_right.mpr hC']
  have hconvex : Convex ℝ (e '' (U : Set M)) := by rw [himage]; exact hc
  refine ⟨fun p q hpq => bijective_dualityMap_of_convex_chart_image e U hsub hconvex o hd L hpq,
    fun p hp => isZero_compactSupportCohomology_of_convex_chart_image e U hsub hconvex L ?_⟩
  rwa [hd]

end Charts

end TopComb
