module

public import MetricReconstruction.LatschevGeometry
public import MetricReconstruction.ThickeningHomotopy
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TopComb.MetricThickening.RealizationComplex

import TauCeti.Order.Chain

@[expose] public section

/-!
# Replacing faces by centers in a barycentric subdivision

Choose a vertex of each original Rips face. Starting with these vertices
on the barycentric subdivision, replace the vertices by the face centers
in decreasing order of cardinality. Consecutive replacements are contiguous
provided face centers are close to the vertices of their face and to the
centers of all smaller faces.
-/

noncomputable section

open Metric TopComb TauCeti.SetLike AbstractSimplicialComplex
open PreAbstractSimplicialComplex (AreContiguous SameContiguityClass SimplicialMap)
open scoped ContinuousMap

namespace MetricReconstruction

variable {Y : Type*} [MetricSpace Y] {r : ℝ}

/-- The barycentric subdivision of a closed Vietoris–Rips complex. -/
abbrev ripsFaceSubdivision (Y : Type*) [MetricSpace Y] (r : ℝ) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (vietorisRipsLe Y r)

private def replaceCenters (original center : Face (vietorisRipsLe Y r) → Y) (k : ℕ)
    (σ : Face (vietorisRipsLe Y r)) : Y :=
  if σ.val.card ≤ k then original σ else center σ

private theorem dist_replaceCenters_le_of_nested
    (original center : Face (vietorisRipsLe Y r) → Y)
    (horiginal : ∀ σ, original σ ∈ σ.val)
    (hface : ∀ σ y, y ∈ σ.val → dist y (center σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (center σ) (center τ) ≤ r)
    {σ τ : Face (vietorisRipsLe Y r)} (hστ : σ.val ⊆ τ.val)
    {i j k : ℕ} (hi : k ≤ i ∧ i ≤ k + 1) (hj : k ≤ j ∧ j ≤ k + 1) :
    dist (replaceCenters original center i σ) (replaceCenters original center j τ) ≤ r := by
  by_cases hσ : σ.val.card ≤ i <;> by_cases hτ : τ.val.card ≤ j
  · simpa only [replaceCenters, ite_eq_left hσ, ite_eq_left hτ] using
      τ.property.2 (original σ) (hστ (horiginal σ)) (original τ) (horiginal τ)
  · simpa only [replaceCenters, ite_eq_left hσ, ite_eq_right hτ] using
      hface τ (original σ) (hστ (horiginal σ))
  · have hcard : τ.val.card ≤ σ.val.card := by omega
    have he : σ = τ := Subtype.ext (Finset.eq_of_subset_of_card_le hστ hcard)
    rw [replaceCenters, replaceCenters, ite_eq_right hσ, ite_eq_left hτ, he, dist_comm]
    exact hface τ (original τ) (horiginal τ)
  · simpa only [replaceCenters, ite_eq_right hσ, ite_eq_right hτ] using hcenter σ τ hστ

private theorem dist_replaceCenters_le
    (original center : Face (vietorisRipsLe Y r) → Y)
    (horiginal : ∀ σ, original σ ∈ σ.val)
    (hface : ∀ σ y, y ∈ σ.val → dist y (center σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (center σ) (center τ) ≤ r)
    {ρ : Finset (Face (vietorisRipsLe Y r))} (hρ : ρ ∈ ripsFaceSubdivision Y r)
    {σ τ : Face (vietorisRipsLe Y r)} (hσ : σ ∈ ρ) (hτ : τ ∈ ρ)
    {i j k : ℕ} (hi : k ≤ i ∧ i ≤ k + 1) (hj : k ≤ j ∧ j ≤ k + 1) :
    dist (replaceCenters original center i σ) (replaceCenters original center j τ) ≤ r := by
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hσ hτ with h | h
  · exact dist_replaceCenters_le_of_nested original center horiginal hface hcenter h hi hj
  · rw [dist_comm]
    exact dist_replaceCenters_le_of_nested original center horiginal hface hcenter h hj hi

private def replaceCentersMap [DecidableEq Y]
    (original center : Face (vietorisRipsLe Y r) → Y)
    (horiginal : ∀ σ, original σ ∈ σ.val)
    (hface : ∀ σ y, y ∈ σ.val → dist y (center σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (center σ) (center τ) ≤ r)
    (k : ℕ) :
    SimplicialMap (ripsFaceSubdivision Y r).toPreAbstractSimplicialComplex (vietorisRipsLe Y r)
    where
  toFun := replaceCenters original center k
  map_face' ρ hρ := by
    refine ⟨(ripsFaceSubdivision Y r).isRelLowerSet_faces.prop_of_mem hρ |>.image _, ?_⟩
    intro a ha b hb
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hb
    exact dist_replaceCenters_le original center horiginal hface hcenter hρ hσ hτ
      (k := k) ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩

/-- Choosing a center for each face gives a map on the barycentric subdivision.
When each center is joined to its face vertices and nested-face centers are joined
to each other, the center map is in the contiguity class of a vertex selector. -/
theorem exists_ripsSubdivision_centerMap_sameContiguityClass [Finite Y] [DecidableEq Y]
    (center : Face (vietorisRipsLe Y r) → Y)
    (hface : ∀ σ y, y ∈ σ.val → dist y (center σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (center σ) (center τ) ≤ r) :
    ∃ f g : SimplicialMap (ripsFaceSubdivision Y r).toPreAbstractSimplicialComplex
      (vietorisRipsLe Y r),
      (∀ σ, f σ = center σ) ∧ (∀ σ, g σ ∈ σ.val) ∧ SameContiguityClass f g := by
  classical
  let := Fintype.ofFinite Y
  have hchoose (σ : Face (vietorisRipsLe Y r)) : ∃ y, y ∈ σ.val := σ.property.1
  choose original horiginal using hchoose
  let m := replaceCentersMap original center horiginal hface hcenter
  have hm (k : ℕ) : AreContiguous (m k) (m (k + 1)) := by
    intro ρ hρ
    refine ⟨(ripsFaceSubdivision Y r).isRelLowerSet_faces.prop_of_mem hρ |>.image _
      |>.mono Finset.subset_union_left, ?_⟩
    have hselect {a : Y} (ha : a ∈ ρ.image (m k) ∪ ρ.image (m (k + 1))) :
        ∃ i, k ≤ i ∧ i ≤ k + 1 ∧
          ∃ σ ∈ ρ, a = replaceCenters original center i σ := by
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨k, le_rfl, by omega, σ, hσ, rfl⟩
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨k + 1, by omega, le_rfl, σ, hσ, rfl⟩
    intro a ha b hb
    obtain ⟨i, hki, hik, σ, hσ, rfl⟩ := hselect ha
    obtain ⟨j, hkj, hjk, τ, hτ, rfl⟩ := hselect hb
    exact dist_replaceCenters_le original center horiginal hface hcenter hρ hσ hτ
      ⟨hki, hik⟩ ⟨hkj, hjk⟩
  have hchain (i : ℕ) : SameContiguityClass (m 0) (m i) := by
    induction i with
    | zero => exact .refl _
    | succ i ih => exact ih.trans (.of_areContiguous (hm i))
  refine ⟨m 0, m (Fintype.card Y), ?_, ?_, hchain _⟩
  · intro σ
    change replaceCenters original center 0 σ = center σ
    exact ite_eq_right (not_le_of_gt (Finset.card_pos.mpr σ.property.1))
  · intro σ
    change replaceCenters original center (Fintype.card Y) σ ∈ σ.val
    simp [replaceCenters, Finset.card_le_univ, horiginal]

/-- The support of the point underneath a subdivision point is the greatest
face in the support of that subdivision point. -/
theorem exists_greatest_support_ripsSubdivision {r : ℝ} (hr : 0 ≤ r)
    (x : Realization (ripsFaceSubdivision Y r)) :
    ∃ σ ∈ x.1.support,
      (∀ τ ∈ x.1.support, τ.val ⊆ σ.val) ∧
      (barycentricSubdivisionRealizationHomeomorph (vietorisRipsLeComplex Y hr) x).1.support =
        σ.val := by
  classical
  have hmem := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem (ripsFaceSubdivision Y r) x))
  obtain ⟨σ, hσ, hmax⟩ := hmem.2.exists_isGreatest x.1.support.finite_toSet hmem.1
  refine ⟨σ, hσ, hmax, ?_⟩
  let K := vietorisRipsLeComplex Y hr
  let x' : Realization
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex)
    := x
  have hB := barycentricSubdivisionRealizationHomeomorph_apply K x'
  have hB' := barycentricSubdivisionRealizationMap_val K x'
  exact (congrArg (fun p : Realization K => p.1.support) hB).trans
    ((congrArg Finsupp.support hB').trans
      (support_barycentricSubdivisionLinearMap_eq_greatest K (Realization.nonneg _ x') hσ hmax))

/-- The realized center map and the canonical subdivision map to the original
thickening are homotopic. -/
theorem ripsSubdivision_centerMap_homotopic [Finite Y] [DecidableEq Y] (hr : 0 ≤ r)
    (f : SimplicialMap (ripsFaceSubdivision Y r).toPreAbstractSimplicialComplex
      (vietorisRipsLe Y r))
    (hface : ∀ σ y, y ∈ σ.val → dist y (f σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (f σ) (f τ) ≤ r) :
    let K := vietorisRipsLeComplex Y hr
    let B := barycentricSubdivisionRealizationHomeomorph K
    ((ComplexThickening.toThickening K).comp f.realizationMap).Homotopic
      ((ComplexThickening.toThickening K).comp ⟨B, B.continuous⟩) := by
  dsimp only
  obtain ⟨f', g, hf', hg, hfg⟩ :=
    exists_ripsSubdivision_centerMap_sameContiguityClass f hface hcenter
  have hf'' : f' = f := DFunLike.ext _ _ hf'
  subst f'
  let K := vietorisRipsLeComplex Y hr
  let e := barycentricSubdivisionRealizationHomeomorph K
  let B : C(Realization (ripsFaceSubdivision Y r), Realization K) := ⟨e, e.continuous⟩
  let toT := ComplexThickening.toThickening K
  have hfg' : (toT.comp f.realizationMap).Homotopic (toT.comp g.realizationMap) :=
    (ContinuousMap.Homotopic.refl toT).comp hfg.homotopic_realizationMap
  refine hfg'.trans (complexThickening_homotopic_of_support_union
    (toT.comp g.realizationMap) (toT.comp B) fun x => ?_)
  obtain ⟨σ, _, hσ, hB⟩ := exists_greatest_support_ripsSubdivision hr x
  change (g.realizationMap (L := K) x).1.support ∪ (B x).1.support ∈ vietorisRipsLe Y r
  have hmap := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap
    (K := ripsFaceSubdivision Y r) (L := K) g x
  have hB' : (B x).1.support = σ.val := hB
  rw [hmap, hB']
  have hsub : x.1.support.image g ⊆ σ.val := by
    intro y hy
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
    exact hσ τ hτ (hg τ)
  have hu : x.1.support.image g ∪ σ.val = σ.val := Finset.union_eq_right.mpr hsub
  exact hu.symm ▸ σ.property

end MetricReconstruction
