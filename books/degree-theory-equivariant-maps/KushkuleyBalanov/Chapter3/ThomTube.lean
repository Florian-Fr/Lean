module

public import KushkuleyBalanov.Chapter3.LocalTubeCap
public import TopComb.Index.EquivHopf.NormalChart

/-!
# Chapter 3, §3.2. Supported Thom cap in local normal coordinates

The cap of the ambient fundamental class with the Thom class projects to the
fundamental class of the base. A contraction along the fibres then identifies
the cap itself. Only the points of the compact support need normal charts.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N]
  (π : C(M, N)) (i : C(N, M)) (hi : Function.LeftInverse π i)
  [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]
  (o : HomologicalOrientation N E (finrank ℝ E))
  (w : HomologicalOrientation M (F × E) (finrank ℝ (F × E)))
  (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
    (finrank ℝ F))
  {A : Set N} (hA : IsCompact A)

/-- A projected cap along a retraction is determined on the base by its point values. -/
theorem project_retractCap_fundamentalClassOn
    (h : ∀ x ∈ A,
      retractPointCapProj π i hi x Module.finrank_prod.symm t (w (i x)).val = (o x).val) :
    TopPair.singularHomologyMap (retractProjection π A) intCoeff (finrank ℝ E)
      (retractCap π i hi hA.isClosed Module.finrank_prod.symm t
        (w.fundamentalClassOn rfl (hA.image i.continuous))) =
      o.fundamentalClassOn rfl hA := by
  apply o.eq_fundamentalClassOn rfl hA
  intro x hx
  rw [project_retractCap_point π i hi hA.isClosed hx,
    w.localHomologyRestriction_fundamentalClassOn rfl _ (mem_image_of_mem i hx)]
  exact h x hx

/-- In normal-first coordinates, the class reads as the positive normal
generator on the central fibre, and the tangent and normal orientations
give the specified ambient orientation. The chart and the normal
orientation may vary with the point. -/
def IsTubeThomClassAt (x : N) : Prop :=
  ∃ (s : HomologicalOrientation F F (finrank ℝ F))
    (g : C(E, N)) (hg : IsOpenEmbedding g) (_ : g 0 = x)
    (j : C(F × E, M)) (hj : IsOpenEmbedding j)
    (hzero : ∀ y, j (0, y) = i (g y)) (hπ : ∀ z, π (j z) = g z.2),
    TopPair.singularCohomologyMap
      (normalChartFibre j (tube_mapsTo_compl π i hi g j hj hzero hπ)) (finrank ℝ F) t =
        (s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0) ∧
    CupOriented Module.finrank_prod.symm (s 0) (o.comap hg 0) (w.comap hj (0, 0))

/-- The projected formula only needs the normal coordinates along the support. -/
theorem lemma_3_2_project
    (ht : ∀ x ∈ A, IsTubeThomClassAt π i hi o w t x) :
    TopPair.singularHomologyMap (retractProjection π A) intCoeff (finrank ℝ E)
      (retractCap π i hi hA.isClosed Module.finrank_prod.symm t
        (w.fundamentalClassOn rfl (hA.image i.continuous))) =
      o.fundamentalClassOn rfl hA := by
  apply project_retractCap_fundamentalClassOn π i hi o w t hA
  intro x hx
  obtain ⟨s, g, hg, he, j, hj, hz, hp, hf, hc⟩ := ht x hx
  exact retractPointCapProj_orientation π i hi s o w x g hg he j hj hz hp t
    (normalChart_restrict_of_fibre _ _ _ _ hf) hc

/-- **Lemma 3.2** in a tube with a fibrewise contraction and oriented
normal coordinates along a compact subset of the base. The target
is homology relative to the inverse image of the complement of the support. -/
theorem lemma_3_2
    (ht : ∀ x ∈ A, IsTubeThomClassAt π i hi o w t x)
    (H : (i.comp π).Homotopy (ContinuousMap.id M)) (hH : ∀ t x, π (H (t, x)) = π x) :
    retractCap π i hi hA.isClosed Module.finrank_prod.symm t
        (w.fundamentalClassOn rfl (hA.image i.continuous)) =
      TopPair.singularHomologyMap (retractSection π i hi A) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) := by
  rw [← lemma_3_2_project π i hi o w t hA ht]
  exact (ConcreteCategory.congr_hom
    (retractProjectionIso π i hi H hH A (finrank ℝ E)).hom_inv_id _).symm

end KushkuleyBalanov
