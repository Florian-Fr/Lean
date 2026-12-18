module

public import MetricReconstruction.OrdinaryRipsCircleRetraction
public import MetricReconstruction.OrdinaryRipsTriangularBasis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Second homology of the critical circle Rips complex

A two-orbit sample defines a class in degree two for every positive phase. The
threshold maps to the two-orbit clique complex detect these classes by a triangular
pairing. The rank of every finite orbit sample gives spanning there, and compact
support gives spanning in the whole weak realization.
-/

public section

noncomputable section

open AbstractSimplicialComplex AlgebraicTopology CategoryTheory Limits Set TauCeti
open TopComb TopComb.Discontinuity
open scoped ContinuousMap

namespace MetricReconstruction

private abbrev H₂ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)

private def circleBouquetH₂Equiv (m : ℕ) :
    H₂.obj (TopCat.sphereBouquet m 2) ≃ₗ[ℤ] (Fin m →₀ ℤ) := by
  let R := ModuleCat.of.{0} ℤ ℤ
  have e : (reducedSingularHomologyFunctor R 2).obj (TopCat.sphereBouquet m 2) ≃ₗ[ℤ]
      ({i : Fin m // (fun _ : Fin m => 2) i = 2} →₀ ℤ) := by
    rw [TopCat.sphereBouquet_def]
    exact TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := ℤ) (fun _ : Fin m => 2) 2
  let f := ((reducedSingularHomologySuccIso R 1).app (TopCat.sphereBouquet m 2)).symm.toLinearEquiv
  exact f.trans (e.trans (Finsupp.domLCongr (Equiv.subtypeUnivEquiv fun _ => rfl)))

private abbrev PairComplex := Nerve.Circular.cliqueComplex 6 2

private def circlePairH₂Equiv : H₂.obj (TopCat.of (Realization PairComplex)) ≃ₗ[ℤ] ℤ := by
  let e := (Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even
    (n := 6) (k := 2) (by decide) 1 (by decide)).some
  let d : Realization PairComplex ≃ₕ TopCat.sphereBouquet 1 2 := e
  let u : (Fin 1 →₀ ℤ) ≃ₗ[ℤ] ℤ :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  exact (d.singularHomologyIso (ModuleCat.of ℤ ℤ) 2).toLinearEquiv.trans
    ((circleBouquetH₂Equiv 1).trans u)

private theorem linearCombination_injective_of_threshold {ι V : Type} [LinearOrder ι]
    [AddCommGroup V] [Module ℤ V] (v : ι → V) (p : ι → V →ₗ[ℤ] ℤ)
    (hpair : ∀ i j, p i (v j) = if i ≤ j then 1 else 0) :
    Function.Injective (Finsupp.linearCombination ℤ v) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro c hc
  by_contra hne
  have hs : c.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => hne (Finsupp.support_eq_empty.mp h)
  let i := c.support.max' hs
  have hi : i ∈ c.support := Finset.max'_mem _ _
  have heval : p i (Finsupp.linearCombination ℤ v c) = c i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hpair]
    · intro j hj hji
      have hjlt : j < i := lt_of_le_of_ne (Finset.le_max' _ _ hj) hji
      simp [hpair, hjlt.not_ge]
  rw [hc, map_zero] at heval
  exact (Finsupp.mem_support_iff.mp hi) heval.symm

private abbrev CircleVertex := AngSphere (EuclideanSpace ℝ (Fin 2))
local instance : DecidableEq (AngSphere (EuclideanSpace ℝ (Fin 2))) := Classical.decEq _
private abbrev CircleRealization := Realization criticalCircleRipsComplex
private abbrev Phase := Ioo 0 circleRipsCriticalScale

private abbrev CircleH₂ := H₂.obj (TopCat.of CircleRealization)

open PreAbstractSimplicialComplex in
private abbrev simplicialH₂Map {α β : Type} [DecidableEq β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (f : SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex) :
    H₂.obj (TopCat.of (Realization K)) ⟶ H₂.obj (TopCat.of (Realization L)) :=
  H₂.map (TopCat.ofHom f.realizationMap)

open PreAbstractSimplicialComplex in
private theorem simplicialH₂Map_comp {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {P : AbstractSimplicialComplex γ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex) :
    simplicialH₂Map (g.comp f) = simplicialH₂Map f ≫ simplicialH₂Map g := by
  simp [simplicialH₂Map]

private def circlePairGenerator : H₂.obj (TopCat.of (Realization PairComplex)) :=
  circlePairH₂Equiv.symm 1

private def phaseClass (b : Phase) : CircleH₂ :=
  simplicialH₂Map (circlePairInclusion b) circlePairGenerator

private def phaseDetector (a : Phase) : CircleH₂ →ₗ[ℤ] ℤ :=
  circlePairH₂Equiv.toLinearMap.comp (simplicialH₂Map (criticalCirclePairRetraction a)).hom

private theorem phaseDetector_phaseClass (a b : Phase) :
    phaseDetector a (phaseClass b) = if a ≤ b then 1 else 0 := by
  change circlePairH₂Equiv
    (simplicialH₂Map (criticalCirclePairRetraction a)
      (simplicialH₂Map (circlePairInclusion b) circlePairGenerator)) = _
  rw [← ModuleCat.comp_apply, ← simplicialH₂Map_comp]
  by_cases hab : a ≤ b
  · have he : (criticalCirclePairRetraction a).comp (circlePairInclusion b) =
        PreAbstractSimplicialComplex.SimplicialMap.id PairComplex.toPreAbstractSimplicialComplex := by
      apply DFunLike.ext
      intro i
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact criticalCirclePairRetraction_circlePairInclusion_of_le a a.property.1 b hab i
    rw [he]
    simp [simplicialH₂Map, circlePairGenerator, hab]
  · have hba : (b : ℝ) < a := lt_of_not_ge hab
    have hz : simplicialH₂Map ((criticalCirclePairRetraction a).comp (circlePairInclusion b)) =
        0 := criticalCirclePairRetraction_homologyMap_comp_eq_zero a b hba
    rw [hz]
    simp [hab]

private abbrev SampleVertices {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :=
  range (circleOrbitPoint hm a)

private abbrev SampleComplex {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :=
  criticalCircleRipsComplex.restrict (SampleVertices hm a)

private abbrev sampleInclusion {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    C(Realization (SampleComplex hm a), CircleRealization) :=
  (criticalCircleRipsComplex.restrictInclusion (SampleVertices hm a)).realizationMap

private def phaseIndex {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

private def samplePhase {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : StrictMono a)
    (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    (ha0 : a ⟨0, hm⟩ = 0) (i : Fin (m - 1)) : Phase :=
  ⟨a (phaseIndex i),
    ha0 ▸ ha (show (⟨0, hm⟩ : Fin m) < phaseIndex i from Nat.zero_lt_succ _),
    (hrange (phaseIndex i)).2⟩

private def sampleH₂Equiv {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale) :
    H₂.obj (TopCat.of (Realization (SampleComplex hm a))) ≃ₗ[ℤ] (Fin (m - 1) →₀ ℤ) := by
  have he := ordinaryRips_circleOrbitSample_homotopyEquiv hm ha hrange
  rw [← criticalCircleRipsComplex_restrict (SampleVertices hm a)] at he
  let e := he.some
  exact (e.singularHomologyIso (ModuleCat.of ℤ ℤ) 2).toLinearEquiv.trans (circleBouquetH₂Equiv _)

private theorem circlePhasePoint_mem_sample {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (i : Fin m) (k : Fin 3) :
    angularCirclePoint (a i + k.val * circleRipsCriticalScale) ∈ SampleVertices hm a := by
  exact angularCirclePoint_add_mul_mem_circleOrbitSample hm a i k

open PreAbstractSimplicialComplex in
private def pairToSample {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : StrictMono a)
    (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    (ha0 : a ⟨0, hm⟩ = 0) (j : Fin (m - 1)) :
    SimplicialMap PairComplex.toPreAbstractSimplicialComplex
      (SampleComplex hm a).toPreAbstractSimplicialComplex := by
  let b := samplePhase hm a ha hrange ha0 j
  have hmem (i : Fin 6) : circlePairInclusion b i ∈ SampleVertices hm a := by
    rw [circlePairInclusion_apply_phase]
    let k : Fin 3 := ⟨i.val / 2, by have := i.isLt; omega⟩
    split_ifs
    · simpa only [ha0, k] using circlePhasePoint_mem_sample hm a ⟨0, hm⟩ k
    · exact circlePhasePoint_mem_sample hm a (phaseIndex j) k
  refine
    { toFun := fun i => ⟨circlePairInclusion b i, hmem i⟩
      map_face' := fun σ hσ => ?_ }
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_restrict_iff, Finset.image_image]
  exact (circlePairInclusion b).map_face hσ

private def sampleClass {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : StrictMono a)
    (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    (ha0 : a ⟨0, hm⟩ = 0) (j : Fin (m - 1)) :
    H₂.obj (TopCat.of (Realization (SampleComplex hm a))) :=
  simplicialH₂Map (pairToSample hm a ha hrange ha0 j) circlePairGenerator

private theorem sampleInclusion_map_sampleClass {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    (ha0 : a ⟨0, hm⟩ = 0) (j : Fin (m - 1)) :
    H₂.map (TopCat.ofHom (sampleInclusion hm a)) (sampleClass hm a ha hrange ha0 j) =
      phaseClass (samplePhase hm a ha hrange ha0 j) := by
  change simplicialH₂Map (criticalCircleRipsComplex.restrictInclusion (SampleVertices hm a))
    (simplicialH₂Map (pairToSample hm a ha hrange ha0 j) circlePairGenerator) = _
  rw [← ModuleCat.comp_apply, ← simplicialH₂Map_comp]
  have he : (criticalCircleRipsComplex.restrictInclusion (SampleVertices hm a)).comp
      (pairToSample hm a ha hrange ha0 j) = circlePairInclusion (samplePhase hm a ha hrange ha0 j) := by
    apply DFunLike.ext
    intro i
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, coe_restrictInclusion]
    rfl
  rw [he]
  rfl

private theorem circleH₂_has_finite_sample (x : H₂.obj (TopCat.of CircleRealization)) :
    ∃ (m : ℕ) (hm : 0 < m) (a : Fin m → ℝ) (_ : StrictMono a)
      (_ : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale) (_ : a ⟨0, hm⟩ = 0)
      (y : H₂.obj (TopCat.of (Realization (SampleComplex hm a)))),
      H₂.map (TopCat.ofHom
        (criticalCircleRipsComplex.restrictInclusion (SampleVertices hm a)).realizationMap) y =
        x := by
  obtain ⟨S, hS, y, hy⟩ :=
    exists_isCompact_singularHomologyMap_subtypeVal_eq (ModuleCat.of.{0} ℤ ℤ) 2 x
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact hS
  obtain ⟨m, hm, a, ha, hrange, ha0, hsub⟩ := exists_circleOrbitSample_superset_phaseZero V
  let W := SampleVertices hm a
  let e := criticalCircleRipsComplex.restrictRealizationHomeomorph W
  have hsup (s : S) : (s.val.val.support : Set CircleVertex) ⊆ W :=
    fun z hz => hsub (hV s.val s.property hz)
  let f : C(S, Realization (SampleComplex hm a)) :=
    ⟨fun s => e.symm ⟨s.val, hsup s⟩, e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk hsup)⟩
  let i := sampleInclusion hm a
  have hcomp : TopCat.ofHom f ≫ TopCat.ofHom i =
      TopCat.ofHom (ContinuousMap.subtypeVal S) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro s
    change (criticalCircleRipsComplex.restrictInclusion W).realizationMap
      (e.symm ⟨s.val, hsup s⟩) = s.val
    rw [← restrictRealizationHomeomorph_apply, Homeomorph.apply_symm_apply]
  refine ⟨m, hm, a, ha, hrange, ha0, H₂.map (TopCat.ofHom f) y, ?_⟩
  change H₂.map (TopCat.ofHom i) (H₂.map (TopCat.ofHom f) y) = x
  rw [← ModuleCat.comp_apply, ← H₂.map_comp, hcomp]
  exact hy

private theorem sampleClass_span_eq_top {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    (ha0 : a ⟨0, hm⟩ = 0) :
    Submodule.span ℤ (range (sampleClass hm a ha hrange ha0)) = ⊤ := by
  let e := sampleH₂Equiv hm a ha hrange
  have hdim : Module.finrank ℤ (H₂.obj (TopCat.of (Realization (SampleComplex hm a)))) ≤ m - 1 := by
    rw [e.finrank_eq, Module.finrank_finsupp_self, Fintype.card_fin]
  let : Module.Free ℤ (H₂.obj (TopCat.of (Realization (SampleComplex hm a)))) :=
    Module.Free.of_equiv e.symm
  let : Module.Finite ℤ (H₂.obj (TopCat.of (Realization (SampleComplex hm a)))) :=
    Module.Finite.equiv e.symm
  let p (i : Fin (m - 1)) := (phaseDetector (samplePhase hm a ha hrange ha0 i)).comp
    (H₂.map (TopCat.ofHom (sampleInclusion hm a))).hom
  refine span_eq_top_of_triangular_coordinates hdim (sampleClass hm a ha hrange ha0) p ?_
  intro i j
  change phaseDetector (samplePhase hm a ha hrange ha0 i)
    (H₂.map (TopCat.ofHom (sampleInclusion hm a)) (sampleClass hm a ha hrange ha0 j)) = _
  rw [sampleInclusion_map_sampleClass, phaseDetector_phaseClass]
  change (if a (phaseIndex i) ≤ a (phaseIndex j) then (1 : ℤ) else 0) = _
  apply if_congr (ha.le_iff_le.trans ?_) rfl rfl
  change i.val + 1 ≤ j.val + 1 ↔ i.val ≤ j.val
  omega

private theorem phaseClasses_span :
    Function.Surjective (Finsupp.linearCombination ℤ phaseClass) := by
  intro x
  obtain ⟨m, hm, a, ha, hrange, ha0, y, hy⟩ := circleH₂_has_finite_sample x
  let f := Finsupp.linearCombination ℤ phaseClass
  let i := (H₂.map (TopCat.ofHom (sampleInclusion hm a))).hom
  have hs : Submodule.span ℤ (range (sampleClass hm a ha hrange ha0)) ≤
      (LinearMap.range f).comap i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨Finsupp.single (samplePhase hm a ha hrange ha0 j) 1, ?_⟩
    change Finsupp.linearCombination ℤ phaseClass _ =
      H₂.map (TopCat.ofHom (sampleInclusion hm a)) (sampleClass hm a ha hrange ha0 j)
    rw [sampleInclusion_map_sampleClass, Finsupp.linearCombination_single]
    exact @one_smul ℤ CircleH₂ _ CircleH₂.isModule.toMulAction _
  have hmem : y ∈ Submodule.span ℤ (range (sampleClass hm a ha hrange ha0)) := by
    rw [sampleClass_span_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := hs hmem
  exact ⟨c, hc.trans hy⟩

/-- The integral second homology of the ordinary closed Rips complex of the whole circle
at the scale of Example C.3 is freely generated by the positive phases. -/
def criticalCircleRipsSecondHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of (Realization criticalCircleRipsComplex))).homology 2
      ≃ₗ[ℤ] (Ioo 0 circleRipsCriticalScale →₀ ℤ) :=
  (LinearEquiv.ofBijective (Finsupp.linearCombination ℤ phaseClass)
    ⟨linearCombination_injective_of_threshold phaseClass phaseDetector phaseDetector_phaseClass,
      phaseClasses_span⟩).symm

end MetricReconstruction
