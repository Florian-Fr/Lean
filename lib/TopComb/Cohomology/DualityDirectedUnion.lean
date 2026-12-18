module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import Mathlib.Geometry.Manifold.HasGroupoid

@[expose] public section

/-!
# Poincaré duality on a directed union of open subsets

Compactly supported cohomology and singular homology both commute with directed
open unions. Naturality of the cap product with the orientation classes lets
bijectivity pass from the members of a directed open cover to their union.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set TopologicalSpace Topology TopCat
  TauCeti

namespace TopComb

/-- If the compact-support duality map is bijective on each member of a directed
open cover with its induced orientation, it is bijective on the whole manifold. -/
theorem bijective_dualityMap_of_directed_open_cover
    {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
    (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ)
    {p q : ℕ} (h : p + q = n)
    {ι : Type} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {U : ι → Opens (TopCat.of M)} (hU : Monotone U) (hcover : ⨆ i, U i = ⊤)
    (hdual : ∀ i, Function.Bijective ((o.comap (U i).isOpenEmbedding').dualityMap hn L p q h)) :
    Function.Bijective (o.dualityMap hn L p q h) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L
  let incl (i : ι) : C(U i, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : ι ⥤ TopCat.{0} :=
    { obj i := TopCat.of (U i)
      map f := TopCat.ofHom (ContinuousMap.inclusion (hU f.le)) }
  let c : Cocone F :=
    { pt := TopCat.of M
      ι := { app i := TopCat.ofHom (incl i) } }
  have hK (K : Set c.pt) (hK : IsCompact K) : ∃ j, K ⊆ Set.range (c.ι.app j) := by
    obtain ⟨j, hj⟩ := Compacts.exists_subset_of_iSup_eq_top hU.directed_le hcover ⟨K, hK⟩
    exact ⟨j, fun x hx => ⟨⟨x, hj hx⟩, rfl⟩⟩
  have hc := isColimitMapCoconeSingularHomology L q c
    (fun i => (U i).isOpenEmbedding'.isEmbedding) hK
  let D (i : ι) := (o.comap (U i).isOpenEmbedding').dualityMap hn L p q h
  let e (i : ι) := TopCat.compactSupportCohomologyExtend
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) (f := TopCat.ofHom (incl i))
    (U i).isOpenEmbedding' p
  have hnat (i : ι) (z : (TopCat.of (U i)).compactSupportCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
      o.dualityMap hn L p q h (e i z) = H.map (TopCat.ofHom (incl i)) (D i z) :=
    ConcreteCategory.congr_hom
      (o.compactSupportCohomologyExtend_dualityMap hn L (j := incl i) (U i).isOpenEmbedding' p q h) z
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨i, y, rfl⟩ := exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top hU hcover x
    let z : (TopCat.of (U i)).compactSupportCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p := y
    have hz := (hnat i z).symm.trans hx
    obtain ⟨j, f, _, hj⟩ := Concrete.isColimit_exists_of_rep_eq (j := i) _ hc (D i z) 0
      (by rw [map_zero]; exact hz)
    let g : C(U i, U j) := ContinuousMap.inclusion (hU f.le)
    have hg : IsOpenEmbedding g := Opens.isOpenEmbedding_of_le (hU f.le)
    have hj' := (o.comap (U j).isOpenEmbedding').compactSupportCohomologyExtend_dualityMap
      hn L (j := g) hg p q h
    rw [HomologicalOrientation.comap_comap_of_comp_eq _ _ hg (U i).isOpenEmbedding' rfl] at hj'
    let eg := TopCat.compactSupportCohomologyExtend
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) (f := TopCat.ofHom g) hg p
    have hgy : D j (eg z) = H.map (TopCat.ofHom g) (D i z) :=
      ConcreteCategory.congr_hom hj' z
    rw [map_zero] at hj
    have hy : eg z = 0 := (injective_iff_map_eq_zero _).1 (hdual j).1 _ (hgy.trans hj)
    have he : e i = eg ≫ e j :=
      TopCat.compactSupportCohomologyExtend_comp (f := TopCat.ofHom g)
        (g := TopCat.ofHom (incl j)) hg (U j).isOpenEmbedding' p (U i).isOpenEmbedding'
    change e i z = 0
    rw [he, ConcreteCategory.comp_apply, hy, map_zero]
  · intro x
    obtain ⟨i, y, hy⟩ := Concrete.isColimit_exists_rep _ hc x
    obtain ⟨z, rfl⟩ := (hdual i).2 y
    exact ⟨e i z, (hnat i z).trans hy⟩

end TopComb
