module

public import TopComb.TopologicalPach.DiagonalSmallChain
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative

@[expose] public section

/-!
# Relative fundamental cycles for noncompact targets

A relative fundamental class along any compact subset of a manifold exists
over the field with two elements, independently of orientability and
compactness of the ambient manifold. The relative small-chain theorem
lets one choose its representative subordinate to an open cover.
-/

noncomputable section
open CategoryTheory Limits Module Set Topology TopologicalSpace TauCeti
open AlgebraicTopology HomologicalComplex Simplicial
open scoped Simplicial

namespace TopComb.TopologicalPach

/-- The mod-two local generator along a compact subset of an arbitrary
manifold. Every local restriction to a point in the subset is nonzero. -/
theorem exists_modTwo_localFundamentalClass {M E : Type}
    [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
    (hd : finrank ℝ E = d) {K : Set M} (hK : IsCompact K) :
    ∃ μ : (localHomology K₂ K d : ModuleCat.{0} F₂),
      ∀ x (hx : x ∈ K), localHomologyRestriction K₂ (singleton_subset_iff.2 hx) d μ ≠ 0 := by
  classical
  let e (x : M) := localHomologySingletonLinearEquiv K₂ hd (LinearEquiv.refl F₂ F₂) x
  let a (x : M) : (localHomology K₂ ({x} : Set M) d : ModuleCat.{0} F₂) := (e x).symm 1
  have ha (x : M) : a x ≠ 0 := (e x).symm.map_ne_zero_iff.mpr one_ne_zero
  have hunique (x : M) (w : (localHomology K₂ ({x} : Set M) d : ModuleCat.{0} F₂))
      (hw : w ≠ 0) : w = a x := by
    apply (e x).injective
    change e x w = e x ((e x).symm 1)
    rw [LinearEquiv.apply_symm_apply]
    exact (show ∀ b : F₂, b ≠ 0 → b = 1 by decide) _ ((e x).map_ne_zero_iff.mpr hw)
  obtain ⟨μ,hμ⟩ := exists_localHomologyRestriction_eq_of_isCompact K₂ hd hK a
    (fun x hx => by
      obtain ⟨B,hB,_,hiso⟩ := exists_isCompact_mem_nhds_isIso_localHomologyRestriction
        (E := E) K₂ x d
      have hxB : x ∈ B := mem_of_mem_nhds hB
      have := hiso x hxB
      obtain ⟨b,hb⟩ := (ConcreteCategory.bijective_of_isIso
        (localHomologyRestriction K₂ (singleton_subset_iff.2 hxB) d)).2 (a x)
      have hb0 : b ≠ 0 := by
        intro hb'
        rw [hb', map_zero] at hb
        exact ha x hb.symm
      refine ⟨B, mem_nhdsWithin_of_mem_nhds hB, b, fun y hy _ => hunique y _ ?_⟩
      have := hiso y hy
      simpa only [map_zero] using (ConcreteCategory.bijective_of_isIso
        (localHomologyRestriction K₂ (singleton_subset_iff.2 hy) d)).1.ne hb0)
  exact ⟨μ, fun x hx => hμ x hx ▸ ha x⟩

/-- The closed mod-two fundamental class is a special case of the relative
fundamental class, with support the whole manifold. -/
theorem exists_modTwo_fundamentalClass {M E : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
    (hd : finrank ℝ E = d) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K₂ d : ModuleCat.{0} F₂),
      IsFundamentalClass μ := by
  obtain ⟨ν,hν⟩ := exists_modTwo_localFundamentalClass hd (K := (univ : Set M)) isCompact_univ
  let P := TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)
  have hπ : IsIso (P.singularHomologyπ K₂ d) := by
    have : IsEmpty P.snd := ⟨fun x => x.property (mem_univ x.val)⟩
    infer_instance
  obtain ⟨μ,hμ⟩ : ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K₂ d : ModuleCat.{0} F₂),
      P.singularHomologyπ K₂ d μ = ν :=
    (ConcreteCategory.bijective_of_isIso (P.singularHomologyπ K₂ d)).2 ν
  refine ⟨μ, ?_⟩
  let e (x : M) := localHomologySingletonLinearEquiv K₂ hd (LinearEquiv.refl F₂ F₂) x
  rw [isFundamentalClass_iff_isUnit_of_linearEquiv e]
  intro x
  apply isUnit_iff_ne_zero.2
  apply (e x).map_ne_zero_iff.2
  rw [singularHomologyToLocalHomology_apply K₂ x μ]
  change localHomologyRestriction K₂ (subset_univ ({x} : Set M)) d
    (P.singularHomologyπ K₂ d μ) ≠ 0
  rw [hμ]
  exact hν x (mem_univ x)


/-- A relative homology class over F₂ has a finite chain representative in
the small singular simplicial set for any prescribed open cover. -/
theorem exists_small_relative_sSet_cycle (P : TopPair.{0}) {ι : Type*}
    (U : ι → Set P.fst) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (d : ℕ) (μ : (P.singularChainComplex K₂).homology d) :
    let S := P.fst.smallSingularSubcomplex U
    let Q := (TopPair.toSSetPair.obj P).restrict S
    let j : Q ⟶ TopPair.toSSetPair.obj P := (TopPair.toSSetPair.obj P).restrictι S
    ∃ C : Finset (Q.right _⦋d⦌), ∃ z : (Q.chainComplex K₂).cycles d,
      (Q.chainComplexπ K₂).f d (∑ t ∈ C, Q.right.ιChainComplex (R := K₂) t 1) =
        (Q.chainComplex K₂).iCycles d z ∧
      SSetPair.homologyMap j K₂ d ((Q.chainComplex K₂).homologyπ d z) = μ := by
  classical
  dsimp only
  let S := P.fst.smallSingularSubcomplex U
  let Q := (TopPair.toSSetPair.obj P).restrict S
  let j : Q ⟶ TopPair.toSSetPair.obj P := (TopPair.toSSetPair.obj P).restrictι S
  have : IsIso (SSetPair.homologyMap j K₂ d) := by
    have hj := P.isIso_homologyMap_restrictι_smallSingularSubcomplex K₂ U hU hcov d
    rw [TopPair.smallSingularSubcomplex_eq] at hj
    exact hj
  obtain ⟨a,ha⟩ := (ConcreteCategory.bijective_of_isIso (SSetPair.homologyMap j K₂ d)).2 μ
  obtain ⟨z,hz⟩ := (Q.chainComplex K₂).moduleCat_homologyπ_surjective d a
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective ((Q.chainComplexπ K₂).f d)).mp inferInstance
    ((Q.chainComplex K₂).iCycles d z)
  obtain ⟨C,hC⟩ := exists_finset_sSetChain Q.right d c
  exact ⟨C,z,hC ▸ hc,hz ▸ ha⟩

/-- The sum of the faces of a relative mod-two cycle vanishes when
evaluated against any function vanishing on the subcomplex. -/
theorem sSet_relativeCycle_face_sum_zero (P : SSetPair.{0}) {d : ℕ}
    (C : Finset (P.right _⦋d+1⦌)) (z : (P.chainComplex K₂).cycles (d+1))
    (hz : (P.chainComplexπ K₂).f (d+1) (∑ t ∈ C, P.right.ιChainComplex (R := K₂) t 1) =
      (P.chainComplex K₂).iCycles (d+1) z)
    (g : P.right _⦋d⦌ → F₂)
    (hg : ∀ s : P.left _⦋d⦌, g (P.hom.app _ s) = 0) :
    ∑ t ∈ C, ∑ i : Fin (d+2), g (P.right.δ i t) = 0 := by
  classical
  let c := ∑ t ∈ C, P.right.ιChainComplex (R := K₂) t 1
  let b := (P.right.chainComplex K₂).d (d+1) d c
  have hb : (P.chainComplexπ K₂).f d b = 0 := by
    change ((P.right.chainComplex K₂).d (d+1) d ≫ (P.chainComplexπ K₂).f d) c = 0
    rw [← (P.chainComplexπ K₂).comm, ConcreteCategory.comp_apply]
    change (P.chainComplex K₂).d (d+1) d ((P.chainComplexπ K₂).f (d+1) c) = 0
    rw [hz, moduleCat_d_iCycles_apply]
  have hex : (ShortComplex.mk _ _ (P.chainComplex_condition_f K₂ d)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (P.isColimitCokernelCoforkChainComplexX K₂ d)
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex b hb
  have hev : sSetEval P.right g b = 0 := by
    rw [← hw]
    obtain ⟨D,hD⟩ := exists_finset_sSetChain P.left d w
    rw [hD, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro t _
    rw [show (SSet.chainComplexMap P.hom K₂).f d
      (P.left.ιChainComplex (R := K₂) t 1) =
      P.right.ιChainComplex (R := K₂) (P.hom.app _ t) 1 from
      ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f P.left P.right P.hom K₂ t) 1,
      sSetEval_simplex, hg]
  change sSetEval P.right g ((P.right.chainComplex K₂).d (d+1) d
    (∑ t ∈ C, P.right.ιChainComplex (R := K₂) t 1)) = 0 at hev
  rw [map_sum, map_sum] at hev
  exact (Finset.sum_congr rfl fun t _ => (sSetEval_boundary P.right g t).symm).trans hev

end TopComb.TopologicalPach
