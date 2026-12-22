module

public import TopComb.Manifold.Multijet.Bumps
public import TopComb.Manifold.Multijet.Generic
public import TopComb.Manifold.Multijet.Graph
public import TopComb.Manifold.Multijet.Open
public import TopComb.Manifold.Multijet.Strong

/-!
# Transversality for ordered configurations

Any finite number of pairwise distinct moving points admit simultaneous local
interpolation. This gives transversality for the section of ordered evaluations
and regular zeros for any surjective linear combination of the evaluations.
-/

@[expose] public section

open Filter Set Topology ContMDiffMap
open scoped ContDiff Manifold

namespace TopComb.Multijet

variable {ι E H X V V' L G W : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [TopologicalSpace W] {a : ι → W → X}

local notation "Maps" => C^∞⟮I, X; 𝓘(ℝ, V), V⟯

open scoped TauCeti.ManifoldStrongWhitney in
/-- Realize translations of a surjective linear test throughout one neighborhood of a
configuration. Its size is independent of the map and of the translation vector. -/
theorem exists_local_translations (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (ha : ∀ i, Continuous (a i)) {A : (ι → V) →L[ℝ] V'} (hA : Function.Surjective A)
    (b : W → V') (w : W) (hi : Function.Injective (fun i => a i w)) :
    ∃ U : Set W, IsOpen U ∧ w ∈ U ∧
      ∀ f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯, ∃ P : V' → C^∞⟮I, X; 𝓘(ℝ, V), V⟯,
        Tendsto P (𝓝 0) (𝓝 f) ∧
        ∀ v : V', ∀ z ∈ U, testMap a A b (P v) z = testMap a A b f z + v := by
  classical
  obtain ⟨U, ψ, hU, hw, hc, hψ⟩ := exists_local_bumps (I := I) a ha w hi
  obtain ⟨B, hB⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hA)
  refine ⟨U, hU, hw, fun f => ⟨fun v => perturb f ψ (B v), ?_, ?_⟩⟩
  · exact (tendsto_perturb_strong f ψ hc).comp
      (by simpa using B.continuous_of_finiteDimensional.tendsto 0)
  · intro v z hz
    have he : sectionMap a (perturb f ψ (B v)) z = sectionMap a f z + B v := by
      ext i
      simp [sectionMap, hψ z hz]
    have hv : A (B v) = v := DFunLike.congr_fun hB v
    unfold testMap
    rw [he, map_add, hv, add_sub_right_comm]

variable [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace G] {K : ModelWithCorners ℝ L G} [ChartedSpace G W]
  [K.Boundaryless] [IsManifold K ∞ W] [SecondCountableTopology W] [I.Boundaryless]
  [t : TopologicalSpace C^∞⟮I, X; 𝓘(ℝ, V), V⟯]

/-- Generic regular zeros for a linear test of evaluations at moving points. The Whitney
topology can be weak or strong. Only points of the open set need to be distinct. -/
theorem generic_testMap (hs : manifoldStrongWhitneyTopology ≤ t)
    (hw : t ≤ manifoldWeakWhitneyTopology)
    (ha : ∀ i, ContMDiff K I ∞ (a i)) {A : (ι → V) →L[ℝ] V'} (hA : Function.Surjective A)
    {b : W → V'} (hb : ContMDiff K 𝓘(ℝ, V') ∞ b) {U : Set W} (hU : IsOpen U)
    (hi : ∀ w ∈ U, Function.Injective (fun i => a i w)) :
    ResidualGδ {f : Maps | RegularOn K U (testMap a A b f)} ∧
      (IsCompact U → IsOpen {f : Maps | RegularOn K U (testMap a A b f)}) := by
  have : LocallyCompactSpace G := K.locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace G W
  refine generic_regularOn (F := fun f : Maps => testMap a A b f)
    (fun f => contMDiff_testMap ha A hb f.contMDiff)
    ((isOpen_testMap ha A hb).mono (TopologicalSpace.prod_mono hw le_rfl)) hU ?_
  intro w hz
  obtain ⟨D, hD, hwD, h⟩ :=
    exists_local_translations I (fun i => (ha i).continuous) hA b w (hi w hz)
  refine ⟨D, hD, hwD, fun f => ?_⟩
  obtain ⟨P, ht, hp⟩ := h f
  exact ⟨P, ht.mono_right (nhds_mono hs), hp⟩

variable {R D J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace J] {B : ModelWithCorners ℝ D J} [TopologicalSpace R] [ChartedSpace J R]
  [FiniteDimensional ℝ V]

/-- The graph of the section of evaluations is generically transverse to any smooth map
into the product whose base points give distinct evaluations. For a compact test manifold
transversality is open as well. -/
theorem generic_graphTransverse (hs : manifoldStrongWhitneyTopology ≤ t)
    (hw : t ≤ manifoldWeakWhitneyTopology)
    {c : ι → R → X} (hc : ∀ i, ContMDiff B I ∞ (c i))
    {α : W → R} (hα : ContMDiff K B ∞ α)
    {b : W → ι → V} (hb : ContMDiff K 𝓘(ℝ, ι → V) ∞ b)
    (hi : ∀ w, Function.Injective (fun i => c i (α w))) :
    ResidualGδ {f : Maps | ∀ w, graphTransverseAt B K (sectionMap c f) α b w} ∧
      (CompactSpace W → IsOpen
        {f : Maps | ∀ w, graphTransverseAt B K (sectionMap c f) α b w}) := by
  let a : ι → W → X := fun i => c i ∘ α
  let A := ContinuousLinearMap.id ℝ (ι → V)
  have ha : ∀ i, ContMDiff K I ∞ (a i) := fun i => (hc i).comp hα
  have h := generic_testMap hs hw ha (A := A) Function.surjective_id hb isOpen_univ
    (fun w _ => hi w)
  have he : {f : Maps | ∀ w, graphTransverseAt B K (sectionMap c f) α b w} =
      {f : Maps | RegularOn K univ (testMap a A b f)} := by
    ext f
    simp only [mem_ofPred_eq, RegularOn, mem_univ, forall_const]
    exact forall_congr' fun w =>
      graphTransverseAt_iff (contMDiff_sectionMap hc f.contMDiff) hα hb w
  rw [he]
  exact ⟨h.1, fun _ => h.2 isCompact_univ⟩

end TopComb.Multijet
