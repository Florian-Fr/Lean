module

public import TopComb.Rips.Plateau.Basic
public import TopComb.Rips.Plateau.ZeroMean
public import TopComb.Rips.Plateau.ThirdMoment
public import TopComb.EquivariantRetracts.Basic
import TopComb.BurnsideRingLie.FiniteGroups
import TopComb.EquivariantRetracts.Characterization
import TopComb.EquivariantRetracts.Extension
import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
import TopComb.Index.RotationSphereGenus

@[expose] public section

/-!
# Recovering an inscribed regular simplex from a measure near its uniform measure

The antipodal map acts on the Borel probability measures of the unit sphere of `ℝ^{m+1}` by
push-forward. For `m ≥ 1` the space `F_m` of inscribed regular simplices is embedded in the space of
probability measures by `P ↦ empirical P`, with image `zeroMeanMeasures`.

* `isENR_simplexSpace`: the space `F_m` is a Euclidean neighborhood retract. It is a homogeneous
  space of the rotation group.
* `exists_odd_simplex_recovery`: there is an odd map from an invariant open neighbourhood of
  `zeroMeanMeasures` to `F_m` which sends `empirical P` to `P`.
* `exists_odd_retraction_zeroMeanMeasures`: `zeroMeanMeasures` is an odd retract of an invariant
  open neighbourhood. This is Lemma 2.5 of S. Lim, F. Mémoli, Q. Wang, *The first plateau for the
  Vietoris–Rips coindex of spheres*, arXiv:2612.10355.

As in the paper, the map factors through the third moment tensor, which is odd and injective on
`F_m`. In place of the nearest point in a tubular neighbourhood, the inverse of the third moment on
the image of `F_m` is extended to an invariant neighbourhood in the space of tensors by the
equivariant extension theorem `exists_equivariant_extension_near`.
-/

noncomputable section

open MeasureTheory Set Topology MulAction TopComb.Discontinuity TopComb.CriticalSphere
open TopComb.AlexandrovSpaces

namespace TopComb.Rips.Plateau

section Action

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace (AngSphere E)] [BorelSpace (AngSphere E)]

theorem measurable_units_smul (g : ℤˣ) : Measurable fun x : AngSphere E => g • x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [show (fun x : AngSphere E => (1 : ℤˣ) • x) = id from funext (one_smul ℤˣ)]
    exact measurable_id
  · rw [show (fun x : AngSphere E => (-1 : ℤˣ) • x) = fun x => -x from funext neg_one_units_smul]
    exact (Homeomorph.neg (AngSphere E)).measurable

/-- The antipodal action on the probability measures of the sphere by push-forward. -/
instance antipodalMeasureAction : MulAction ℤˣ (ProbabilityMeasure (AngSphere E)) where
  smul g μ := μ.map (g • ·)
  one_smul μ := Subtype.ext (by
    change (μ : Measure (AngSphere E)).map (fun x => (1 : ℤˣ) • x) = μ
    simp)
  mul_smul g h μ := Subtype.ext (by
    change (μ : Measure (AngSphere E)).map (fun x => (g * h) • x) =
      ((μ : Measure (AngSphere E)).map (h • ·)).map (g • ·)
    rw [Measure.map_map (measurable_units_smul g) (measurable_units_smul h)]
    exact congrArg (fun f => (μ : Measure (AngSphere E)).map f) (funext fun x => mul_smul g h x))

theorem coe_smul_probabilityMeasure (g : ℤˣ) (μ : ProbabilityMeasure (AngSphere E)) :
    ((g • μ : ProbabilityMeasure (AngSphere E)) : Measure (AngSphere E)) =
      (μ : Measure (AngSphere E)).map (g • ·) := rfl

theorem coe_neg_one_smul_probabilityMeasure (μ : ProbabilityMeasure (AngSphere E)) :
    (((-1 : ℤˣ) • μ : ProbabilityMeasure (AngSphere E)) : Measure (AngSphere E)) =
      (μ : Measure (AngSphere E)).map (fun x => -x) := by
  rw [coe_smul_probabilityMeasure]
  exact congrArg (fun f => (μ : Measure (AngSphere E)).map f) (funext neg_one_units_smul)

/-- Finite laws are mapped equivariantly to measures. -/
theorem toProbabilityMeasure_smul (g : ℤˣ) (μ : FiniteProbability (AngSphere E)) :
    (g • μ).toProbabilityMeasure = g • μ.toProbabilityMeasure :=
  Subtype.ext (FiniteProbability.toMeasure_map μ _ (measurable_units_smul g))

/-- The map `P ↦ empirical P` is odd. -/
theorem empirical_smul (g : ℤˣ) (ν : zeroMeanLaws E) : empirical (g • ν) = g • empirical ν :=
  toProbabilityMeasure_smul g ν.1.1

/-- The third moment tensor is odd. -/
theorem thirdMoment_smul (g : ℤˣ) (μ : ProbabilityMeasure (AngSphere E)) :
    thirdMoment ((g • μ : ProbabilityMeasure (AngSphere E)) : Measure (AngSphere E)) =
      g • thirdMoment (μ : Measure (AngSphere E)) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [coe_neg_one_smul_probabilityMeasure, thirdMoment_map_neg, Units.neg_smul, one_smul]

/-- The mean is odd. -/
theorem integral_coe_smul (g : ℤˣ) (μ : ProbabilityMeasure (AngSphere E)) :
    ∫ x, (x : E) ∂((g • μ : ProbabilityMeasure (AngSphere E)) : Measure (AngSphere E)) =
      g • ∫ x, (x : E) ∂(μ : Measure (AngSphere E)) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [coe_neg_one_smul_probabilityMeasure, Units.neg_smul, one_smul, ← integral_neg]
    exact (Homeomorph.neg (AngSphere E)).measurableEmbedding.integral_map _

theorem support_smul_probabilityMeasure (g : ℤˣ) (μ : ProbabilityMeasure (AngSphere E))
    (x : AngSphere E) :
    x ∈ ((g • μ : ProbabilityMeasure (AngSphere E)) : Measure (AngSphere E)).support ↔
      g • x ∈ (μ : Measure (AngSphere E)).support := by
  have hc (g : ℤˣ) : Continuous fun x : AngSphere E => g • x := continuous_const_smul g
  have key (g : ℤˣ) (μ : ProbabilityMeasure (AngSphere E)) (x : AngSphere E)
      (hx : g • x ∈ (μ : Measure (AngSphere E)).support) :
      x ∈ ((g • μ : ProbabilityMeasure (AngSphere E)) : Measure (AngSphere E)).support := by
    refine (nhds_basis_opens x).mem_measureSupport.2 fun U hU => ?_
    rw [coe_smul_probabilityMeasure, Measure.map_apply (measurable_units_smul g)
      hU.2.measurableSet]
    refine (Measure.mem_support_iff_forall _).1 hx _ ((hU.2.preimage (hc g)).mem_nhds ?_)
    change g • g • x ∈ U
    rw [smul_smul, ← sq, Int.units_sq, one_smul]
    exact hU.1
  refine ⟨fun h => ?_, key g μ x⟩
  have h' := key g (g • μ) (g • x) (by rwa [smul_smul, ← sq, Int.units_sq, one_smul])
  rwa [smul_smul, ← sq, Int.units_sq, one_smul] at h'

end Action

/-- The space of the regular simplices inscribed in `S^m` is a Euclidean neighborhood retract. -/
theorem isENR_simplexSpace (m : ℕ) : IsENR (SimplexSpace m) := by
  have : CompactSpace (RegularFrame.Rotation m) := RegularFrame.compactSpace_rotation m
  have : T2Space (RegularFrame.SimplexRotationQuotient m) :=
    (RegularFrame.simplexModuliHomeomorph m).symm.t2Space
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup (RegularFrame.Rotation m) :=
    BlockTorus.isFiniteDimRealLieGroup_specialOrthogonalGroup
  have := hG.isTopologicalGroup
  exact (isGENR_of_isPretransitive (X := RegularFrame.SimplexRotationQuotient m) hG).isENR
    |>.of_homeomorph (RegularFrame.simplexModuliHomeomorph m)

section Recovery

variable {m : ℕ} [MeasurableSpace (AngSphere (SphereAmbient m))]
  [BorelSpace (AngSphere (SphereAmbient m))]

/-- The space of the third moment tensors. -/
local notation "𝕋" => (SphereAmbient m →L[ℝ] SphereAmbient m →L[ℝ] SphereAmbient m)

/-- An odd map from an invariant open neighbourhood of the image of `F_m` in the space of tensors
back to `F_m`, inverse to the third moment. -/
theorem exists_odd_extension_thirdMoment (hm : 1 ≤ m) :
    ∃ (N : Set 𝕋) (_ : IsOpen N) (hN : ∀ g : ℤˣ, ∀ T ∈ N, g • T ∈ N) (F : C(N, SimplexSpace m)),
      (∀ (g : ℤˣ) (T : N), F ⟨g • (T : 𝕋), hN g T T.2⟩ = g • F T) ∧
        ∀ P : SimplexSpace m, ∃ h : thirdMoment P.1.1.toMeasure ∈ N, F ⟨_, h⟩ = P := by
  have := isCancelSMul_simplexSpace hm
  have hdim : 0 < Module.finrank ℝ (SphereAmbient m) := by simp
  let M (P : SimplexSpace m) : 𝕋 := thirdMoment P.1.1.toMeasure
  have hMc : Continuous M := continuous_thirdMoment.comp continuous_empirical
  have hMi : Function.Injective M := thirdMoment_injective hdim
  have hMo (g : ℤˣ) (P : SimplexSpace m) : M (g • P) = g • M P :=
    (congrArg (fun μ : ProbabilityMeasure (AngSphere (SphereAmbient m)) =>
      thirdMoment (μ : Measure (AngSphere (SphereAmbient m)))) (empirical_smul g P)).trans
        (thirdMoment_smul g (empirical P))
  have hMe : IsClosedEmbedding M := hMc.isClosedEmbedding hMi
  let e : SimplexSpace m ≃ₜ range M := hMe.isEmbedding.toHomeomorph
  have hi : ∀ g : ℤˣ, ∀ T ∈ range M, g • T ∈ range M := by
    rintro g _ ⟨P, rfl⟩
    exact ⟨g • P, hMo g P⟩
  have he (g : ℤˣ) (T : range M) : e.symm ⟨g • (T : 𝕋), hi g T T.2⟩ = g • e.symm T := by
    obtain ⟨P, rfl⟩ := e.surjective T
    rw [e.symm_apply_apply, ← e.symm_apply_apply (g • P)]
    exact congrArg e.symm (Subtype.ext (hMo g P).symm)
  have : ContinuousSMul ℤˣ 𝕋 := continuousSMul_of_discreteTopology _ _
  have : ContinuousSMul ℤˣ (SimplexSpace m) := continuousSMul_of_discreteTopology _ _
  have hfix : ∀ T ∉ range M, IsENR (fixedSubMulAction (stabilizer ℤˣ T) (SimplexSpace m)) := by
    intro T _
    by_cases hT : (-1 : ℤˣ) ∈ stabilizer ℤˣ T
    · exact .inl ⟨fun P => Z2.neg_one_smul_ne P.1 (P.2 _ hT)⟩
    · have hb : ∀ g ∈ stabilizer ℤˣ T, g = 1 := fun g hg =>
        (Int.units_eq_one_or g).resolve_right fun h => hT (h ▸ hg)
      exact (isENR_simplexSpace m).of_homeomorph
        { toFun := fun P => ⟨P, fun g hg => by rw [hb g hg, one_smul]⟩
          invFun := fun P => P.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_id.subtype_mk _
          continuous_invFun := continuous_subtype_val }
  obtain ⟨N, hN, hAN, hNi, F, hF, hFA⟩ := exists_equivariant_extension_near
    (G := ℤˣ) (M := 𝕋) (Y := SimplexSpace m) isFiniteDimRealLieGroup_of_finite
    (hasCoveringDimLE_finrank 𝕋) (Set.toFinite _) hMe.isClosed_range hi hfix
    ⟨e.symm, e.symm.continuous⟩ he
  refine ⟨N, hN, hNi, F, hF, fun P => ⟨hAN (mem_range_self P), ?_⟩⟩
  exact (hFA ⟨M P, mem_range_self P⟩).trans (e.symm_apply_apply P)

/-- **Lemma 2.5 of arXiv:2612.10355**, in the form used for the map to the join: there is an odd map
from an invariant open neighbourhood of the measures with mean zero at the critical scale to the
space `F_m` of inscribed regular simplices, and it recovers a simplex from its uniform measure. -/
theorem exists_odd_simplex_recovery (hm : 1 ≤ m) :
    ∃ (U : Set (ProbabilityMeasure (AngSphere (SphereAmbient m)))) (_ : IsOpen U)
      (hU : ∀ g : ℤˣ, ∀ μ ∈ U, g • μ ∈ U) (θ : C(U, SimplexSpace m)),
      (∀ (g : ℤˣ) (μ : U), θ ⟨g • (μ : ProbabilityMeasure (AngSphere (SphereAmbient m))),
        hU g μ μ.2⟩ = g • θ μ) ∧
      ∀ P : SimplexSpace m, ∃ h : empirical P ∈ U, θ ⟨empirical P, h⟩ = P := by
  obtain ⟨N, hN, hNi, F, hF, hFP⟩ := exists_odd_extension_thirdMoment (m := m) hm
  let T (μ : ProbabilityMeasure (AngSphere (SphereAmbient m))) : 𝕋 :=
    thirdMoment (μ : Measure (AngSphere (SphereAmbient m)))
  have hT : Continuous T := continuous_thirdMoment
  have hTo (g : ℤˣ) (μ) : T (g • μ) = g • T μ := thirdMoment_smul g μ
  refine ⟨T ⁻¹' N, hN.preimage hT, fun g μ hμ => ?_,
    F.comp ⟨fun μ => ⟨T μ, μ.2⟩, (hT.comp continuous_subtype_val).subtype_mk _⟩, fun g μ => ?_, hFP⟩
  · rw [mem_preimage, hTo]
    exact hNi g _ hμ
  · exact (congrArg F (Subtype.ext (hTo g μ.1))).trans (hF g ⟨T μ, μ.2⟩)

/-- **Lemma 2.5 of arXiv:2612.10355.** The space `Z_m` of the measures with mean zero at the
critical scale has an invariant open neighbourhood in the space of Borel probability measures on the
sphere with an odd retraction onto `Z_m`. -/
theorem exists_odd_retraction_zeroMeanMeasures (hm : 1 ≤ m) :
    ∃ (U : Set (ProbabilityMeasure (AngSphere (SphereAmbient m)))) (_ : IsOpen U)
      (hU : ∀ g : ℤˣ, ∀ μ ∈ U, g • μ ∈ U)
      (r : C(U, ProbabilityMeasure (AngSphere (SphereAmbient m)))),
      zeroMeanMeasures (SphereAmbient m) ⊆ U ∧
      (∀ μ, r μ ∈ zeroMeanMeasures (SphereAmbient m)) ∧
      (∀ μ : U, (μ : ProbabilityMeasure (AngSphere (SphereAmbient m))) ∈
        zeroMeanMeasures (SphereAmbient m) → r μ = μ) ∧
      ∀ (g : ℤˣ) (μ : U), r ⟨g • (μ : ProbabilityMeasure (AngSphere (SphereAmbient m))),
        hU g μ μ.2⟩ = g • r μ := by
  obtain ⟨U, hU, hUi, θ, hθ, hP⟩ := exists_odd_simplex_recovery (m := m) hm
  have hr := range_empirical (E := SphereAmbient m) (by simp)
  refine ⟨U, hU, hUi, ⟨fun μ => empirical (θ μ), continuous_empirical.comp θ.continuous⟩, ?_,
    fun μ => empirical_mem _, ?_, fun g μ => ?_⟩
  · rw [← hr]
    rintro _ ⟨P, rfl⟩
    exact (hP P).choose
  · rintro ⟨μ, hμ⟩ hz
    obtain ⟨P, rfl⟩ := hr.ge hz
    exact congrArg empirical (hP P).choose_spec
  · exact (congrArg empirical (hθ g μ)).trans (empirical_smul g _)

end Recovery

end TopComb.Rips.Plateau
