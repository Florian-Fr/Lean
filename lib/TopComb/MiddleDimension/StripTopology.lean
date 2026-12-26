module

public import TopComb.MiddleDimension.HeightFunction
public import TopComb.MiddleDimension.IsotropicTube
public import TopComb.MiddleDimension.LevelHomology
public import TopComb.FramedSurgery.HomotopyGroups
public import TopComb.TransformationGroups.SemifreeDisks.StripHomotopy
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative

@[expose] public section

/-!
# The strip of a replacement

Let `X` be an `(m-1)`-connected manifold of dimension `2m`, and let `Z` be the replacement of a tube
in `X × ℝ` whose core has a primitive class `x ∈ Hₘ(X; ℤ)`, such that the parallel sphere is
homologous to `x × (-1)` in the complement of the core. The strip `|f| ≤ 1` of `Z` can be changed
such that the first level is a copy of `X` and a regular level lies above a single handle that kills
`x` (`TopComb.MiddleDimension.IsHeight.exists_level`).
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti Metric CategoryTheory TopologicalSpace Limits
open TopComb.FramedSurgery TopComb.FramedManifolds TopComb.LowestHandles
open DifferentialGeometry.Topology

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

/-- Relative homology of an inclusion of simply connected spaces without homology in the degrees
`0 < j < k`. -/
theorem isZero_pairHomology {M : Type} [TopologicalSpace M] {A B : Set M} (h : A ⊆ B)
    [PathConnectedSpace A] [PathConnectedSpace B] {j : ℕ}
    (hB : 0 < j → Subsingleton (AbsHomology B j))
    (hA : ∀ i, 0 < i → i + 1 = j → Subsingleton (AbsHomology A i)) :
    IsZero (PairHomology B (Subtype.val ⁻¹' A) j) := by
  let A' : Set B := Subtype.val ⁻¹' A
  have hp : PathConnectedSpace A' :=
    (insideHomeo h).surjective.pathConnectedSpace (insideHomeo h).continuous
  let P := TopPair.ofSubset (X := TopCat.of B) A'
  have h1 : PathConnectedSpace P.fst := ‹PathConnectedSpace B›
  have h2 : PathConnectedSpace P.snd := hp
  rcases j with - | j
  · exact P.isZero_singularHomology_zero intObj
  · have h3 : Subsingleton (AbsHomology B (j + 1)) := hB j.succ_pos
    refine P.isZero_singularHomology_of_epi_of_mono intObj rfl
      (epi_of_target_iso_zero _ ((ModuleCat.isZero_iff_subsingleton).2 h3).isoZero) ?_
    rcases j with - | j
    · exact P.map.mono_singularHomologyMap_of_isZero intObj
        (isZero_reducedSingularHomologyFunctor_zero _ _)
    · have h4 : Subsingleton (AbsHomology A' (j + 1)) :=
        have := hA (j + 1) (by omega) rfl
        (bijective_homMap_homeo (insideHomeo h) (j + 1)).2.subsingleton
      exact mono_of_source_iso_zero _ ((ModuleCat.isZero_iff_subsingleton).2 h4).isoZero

section Replacement

attribute [local instance] lineCharts

variable {E X Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [TopologicalSpace Z]
  [ChartedSpace (E × ℝ) Z] {n : ℕ}
  {φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → X × ℝ}
  {h : IsSphereTube (E := E × ℝ) φ} {s₁ : h.compl → Z}
  {s₂ : EuclideanSpace ℝ (Fin (n + 2 + 1)) × UnitSphere (n + 2) → Z} {f : Z → ℝ}

omit [T2Space X] in
theorem isNConnected_line {n : ℕ} (hn : 1 ≤ n) (hX : IsNConnected n X) :
    IsNConnected n (X × ℝ) := by
  have : SimplyConnectedSpace X := isNConnected_one_iff_simplyConnectedSpace.1 (hX.mono hn)
  have : SimplyConnectedSpace (X × ℝ) := inferInstance
  exact (isNConnected_iff_subsingleton hn).2 fun j h1 h2 ↦
    subsingleton_homology_prod_real ((isNConnected_iff_subsingleton hn).1 hX j h1 h2)

theorem one_le_abs_neg_one : (1 : ℝ) ≤ |-1| := by simp

/-- The lower end of the strip as a copy of `X`. -/
def lowerHomeo (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f)
    (hφ : ∀ p, |(φ p).2| < 1) : X ≃ₜ (f ⁻¹' {-1} : Set Z) :=
  hf.levelHomeomorph r hφ one_le_abs_neg_one

/-- **A handle that kills a primitive class.** The height function `f` of the replacement `Z` can be
changed in a compact part of the strip `|f| < 1` to a smooth function with a regular level above a
single handle, which kills the class `x` of the core in the copy `{f = -1}` of `X`. -/
theorem IsHeight.exists_level [FiniteDimensional ℝ E] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space Z] [SigmaCompactSpace Z] [IsManifold 𝓘(ℝ, E × ℝ) ∞ Z]
    (r : IsReplacement h s₁ s₂) (hf : IsHeight h s₁ s₂ f) {K : Set (X × ℝ)} (hK : IsCompact K)
    (hφK : range φ ⊆ K) (hφ : ∀ p, |(φ p).2| < 1) (hE : finrank ℝ E = n + 2 + (n + 2))
    (hn : 1 ≤ n) (hX : IsNConnected (n + 1) X)
    (hx : ∀ (m : ℤ) y, sphereClass h = m • y → IsUnit m) (ht : ∀ p, (φ p).2 ≠ -1)
    (hp : parallelClass h = homMap (slice h (-1) ht) (n + 2) (sphereClass h)) :
    ∃ (g : Z → ℝ) (d : ℝ), ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ g ∧ ModifiedWithin f (-1) 1 g ∧ d < 1 ∧
      IsHandleLevel 𝓘(ℝ, E × ℝ) g (-1) d (f ⁻¹' {-1}) (n + 2) (n + 2)
        (homMap (lowerHomeo r hf hφ : C(X, _)) (n + 2) (sphereClass h)) := by
  have hE' : finrank ℝ (E × ℝ) = n + 2 + 1 + (n + 2) := by
    rw [finrank_prod, hE, finrank_self]
    omega
  have hXs : SimplyConnectedSpace X :=
    isNConnected_one_iff_simplyConnectedSpace.1 (hX.mono (by omega))
  have hZ : IsNConnected (n + 1) Z := r.isNConnected (by omega) (isNConnected_line (by omega) hX)
    (by omega) (by omega)
  have hZs : SimplyConnectedSpace Z :=
    isNConnected_one_iff_simplyConnectedSpace.1 (hZ.mono (by omega))
  obtain ⟨ρ, hρ⟩ := hf.exists_retraction r hφ
  let B : Set Z := f ⁻¹' Icc (-1) 1
  let A : Set Z := f ⁻¹' {-1}
  have hAB : A ⊆ B := fun z hz ↦ by
    rw [mem_preimage, show f z = -1 from hz]
    norm_num
  have hBs : SimplyConnectedSpace B := SemifreeDisks.simplyConnectedSpace_of_retract (incl B) ρ hρ
  have hAs : SimplyConnectedSpace A :=
    (lowerHomeo r hf hφ).symm.toHomotopyEquiv.simplyConnectedSpace
  have hAs' : SimplyConnectedSpace (f ⁻¹' {1} : Set Z) :=
    (hf.levelHomeomorph r hφ (c := 1) (by simp)).symm.toHomotopyEquiv.simplyConnectedSpace
  have hi (j : ℕ) : Injective (homMap (incl B) j) := by
    refine LeftInverse.injective (g := homMap ρ j) fun v ↦ ?_
    rw [← homMap_comp, show ρ.comp (incl B) = .id _ from ContinuousMap.ext hρ, homMap_id]
  have hBj : ∀ j, 0 < j → j ≤ n + 1 → Subsingleton (AbsHomology B j) := fun j h1 h2 ↦
    have := (isNConnected_iff_subsingleton (by omega)).1 hZ j h1 h2
    (hi j).subsingleton
  have hAj : ∀ j, 0 < j → j ≤ n + 1 → Subsingleton (AbsHomology A j) := fun j h1 h2 ↦
    have := (isNConnected_iff_subsingleton (by omega)).1 hX j h1 h2
    (bijective_homMap_homeo (lowerHomeo r hf hφ) j).2.subsingleton
  let x := homMap (lowerHomeo r hf hφ : C(X, A)) (n + 2) (sphereClass h)
  have k₁ (m : ℤ) (y : AbsHomology A (n + 2)) (hy : x = m • y) : IsUnit m := by
    obtain ⟨y, rfl⟩ := (bijective_homMap_homeo (lowerHomeo r hf hφ) (n + 2)).2 y
    exact hx m y ((bijective_homMap_homeo (lowerHomeo r hf hφ) (n + 2)).1
      (hy.trans (map_zsmul (homMap (lowerHomeo r hf hφ : C(X, A)) (n + 2)).hom m y).symm))
  have k₂ : inclusionMap hAB (n + 2) x = 0 := by
    refine hi _ (Eq.trans ?_ (map_zero _).symm)
    change homMap (incl B) _ (homMap (ContinuousMap.inclusion hAB) _ _) = 0
    rw [← homMap_comp, ← homMap_comp]
    have h5 : ((incl B).comp (ContinuousMap.inclusion hAB)).comp (lowerHomeo r hf hφ : C(X, A)) =
        r.left.comp (slice h (-1) ht) := rfl
    rw [h5, homMap_comp, ← hp]
    obtain ⟨z, hz⟩ := r.nullhomotopic_parallel (pole _)
    have h6 : parallelClass h = homMap (h.parallel (pole _)) (n + 2) (sphereGen (n + 1)) := by
      refine (homMap_comp _ _ _ _).symm.trans ?_
      rfl
    rw [h6, ← homMap_comp, homMap_eq_of_homotopic hz, homMap_const (by omega)]
  obtain ⟨g, d, h1, h2, -, h3, h4⟩ := exists_isHandleLevel (ℓ := n + 2) (r := n + 2) (by omega)
    hf.contMDiff (by norm_num) (hf.tameStrip r hK hφK) (fun z hz ↦
      hf.mfderiv_ne_zero r (by rcases hz with hz | hz <;> simp [hz])) hBs hAs hAs' (by omega)
    (by omega) hE'.symm (fun j hj ↦ isZero_pairHomology hAB (fun h1 ↦ hBj j h1 (by omega))
      fun i h1 h2 ↦ hAj i h1 (by omega)) hAB
    x k₁ k₂
  exact ⟨g, d, h1, h2, h3, h4⟩

end Replacement

end TopComb.MiddleDimension
