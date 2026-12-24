module

public import TopComb.TransformationGroups.ExercisesVOneSetup

/-!
# Exercise V.1: `π₀Γ(η|B₁)` is infinite

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise V.1
(p. 293), last part. Let `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)`, `X = D³ × S¹` with boundary
`B = S² × S¹` and the collar `TopComb.solidTorusCollar`, and let the regular bundle `ρ` be trivial,
`P = N × X₁` (`TopComb.TrivialPrincipal`). Then the set `π₀Γ(η|B₁)` of homotopy classes of
reductions of `ρ|B₁` to `S = [N(H) ∩ N(K)]/H` (Theorem V.6.1) is infinite
(`TopComb.infinite_sectionClasses_solidTorus`).

By Theorem V.6.1 (`TopComb.sectionClassEquiv`), `π₀Γ(η|B₁) = [B, N ⧸ S]`. The map
`TopComb.planeLineCoord : N ⧸ S → S¹`, `[m] ↦ (m e₀)²` (squared complex coordinate of `m e₀` in the
plane of `e₀, e₁`), is well defined since `S` acts by `± 1` on `e₀`. The maps
`(y, z) ↦ [R(z^d)]` (`R` the rotation, `TopComb.circleRotation`) have `planeLineCoord`-degree `2d`
along the circle `y₀ × S¹`, so they are pairwise non-homotopic.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)

/-- `m e₀ = ± e₀` for `m ∈ N(O(n - 2)) ∩ N(O(n - 1))`. -/
theorem smul_sigmaE0_eq_or_of_mem_normalizer (m : Subgroup.normalizer (Hn : Set Gn))
    (hm : (m : Gn) ∈ Subgroup.normalizer (orthogonalStabilizer n 1 : Set Gn)) :
    (m : Gn) • sigmaE0 hn = sigmaE0 hn ∨ (m : Gn) • sigmaE0 hn = -sigmaE0 hn := by
  have h := eq_of_forall_orthogonalStabilizer_one hn fun A hA =>
    smul_sigmaE0_fixed hn m (fun _ h => mem_one_smul_sigmaE0 hn h) hm A hA
  set a := ⟪sigmaE0 hn, (m : Gn) • sigmaE0 hn⟫
  have hnorm : ‖a • sigmaE0 hn‖ = 1 := by
    rw [← h, norm_orthogonalGroup_smul, norm_sigmaE0]
  rw [norm_smul, norm_sigmaE0, mul_one, Real.norm_eq_abs] at hnorm
  rcases abs_eq (zero_le_one' ℝ) |>.1 hnorm with ha | ha
  · left
    rw [h, ha, one_smul]
  · right
    rw [h, ha, neg_one_smul]

theorem frameCoord_mul_mem_subgroupOf (m : Subgroup.normalizer (Hn : Set Gn))
    {h : Subgroup.normalizer (Hn : Set Gn)}
    (hh : h ∈ (orthogonalStabilizer n 2).subgroupOf (Subgroup.normalizer _)) :
    frameCoord hn (m * h) = frameCoord hn m :=
  frameCoord_mul_of_mem hn (mem_two_smul_sigmaE0 hn (Subgroup.mem_subgroupOf.1 hh))

/-- `N(H)/H → S¹`, `[m] ↦ (m e₀)²`. -/
def normalizerLineCoord : Nn → Circle :=
  Quotient.lift (fun m => frameCoord hn m ^ 2) fun m m' h => by
    obtain ⟨k, hk, rfl⟩ : ∃ k, k ∈ (orthogonalStabilizer n 2).subgroupOf
        (Subgroup.normalizer _) ∧ m' = m * k :=
      ⟨m⁻¹ * m', QuotientGroup.leftRel_apply.1 h, by group⟩
    rw [frameCoord_mul_mem_subgroupOf hn m hk]

theorem normalizerLineCoord_mk (m : Subgroup.normalizer (Hn : Set Gn)) :
    normalizerLineCoord hn (m : Nn) = frameCoord hn m ^ 2 :=
  rfl

theorem continuous_normalizerLineCoord : Continuous (normalizerLineCoord hn) :=
  Continuous.quotient_lift ((continuous_frameCoord hn).pow 2) _

theorem normalizerLineCoord_mul_mem (k : Nn) {s : Nn}
    (hs : s ∈ normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) :
    normalizerLineCoord hn (k * s) = normalizerLineCoord hn k := by
  obtain ⟨m', hm', rfl⟩ := (mem_normalizerInfQuotient _).1 hs
  induction k using QuotientGroup.induction_on with
  | H m =>
  rw [← QuotientGroup.mk_mul, normalizerLineCoord_mk, normalizerLineCoord_mk]
  rcases smul_sigmaE0_eq_or_of_mem_normalizer hn m' hm' with h | h
  · rw [frameCoord_mul_of_mem hn h]
  · rw [frameCoord_mul_of_neg hn h, neg_sq]

/-- **The coordinate `N ⧸ S → S¹`**, `[m] ↦ (m e₀)²`. -/
def planeLineCoord : Nn ⧸ normalizerInfQuotient (orthogonalStabilizer_two_le_one hn) → Circle :=
  Quotient.lift (normalizerLineCoord hn) fun k k' h => by
    obtain ⟨s, hs, rfl⟩ : ∃ s, s ∈ normalizerInfQuotient (orthogonalStabilizer_two_le_one hn) ∧
        k' = k * s :=
      ⟨k⁻¹ * k', QuotientGroup.leftRel_apply.1 h, by group⟩
    exact (normalizerLineCoord_mul_mem hn k hs).symm

theorem planeLineCoord_mk (k : Nn) : planeLineCoord hn (k : Nn ⧸ normalizerInfQuotient
    (orthogonalStabilizer_two_le_one hn)) = normalizerLineCoord hn k :=
  rfl

theorem continuous_planeLineCoord : Continuous (planeLineCoord hn) :=
  Continuous.quotient_lift (continuous_normalizerLineCoord hn) _

/-- The map `S² × S¹ → N ⧸ S`, `(y, z) ↦ [R(z^d)]`. -/
def rotationMap (d : ℕ) :
    C(SolidTorusBoundary, Nn ⧸ normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) :=
  ⟨fun b => (((⟨circleRotation hn (b.2 ^ d), circleRotation_mem_normalizer hn _⟩ :
      Subgroup.normalizer (Hn : Set Gn)) : Nn) :
      Nn ⧸ normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)),
    QuotientGroup.continuous_mk.comp (QuotientGroup.continuous_mk.comp
      (((continuous_circleRotation hn).comp ((continuous_pow d).comp continuous_snd)).subtype_mk
        _))⟩

theorem planeLineCoord_rotationMap (d : ℕ) (b : SolidTorusBoundary) :
    planeLineCoord hn (rotationMap hn d b) = b.2 ^ (2 * d) := by
  have h : planeLineCoord hn (rotationMap hn d b) = frameCoord hn
      ⟨circleRotation hn (b.2 ^ d), circleRotation_mem_normalizer hn _⟩ ^ 2 := rfl
  rw [h, frameCoord_circleRotation, ← pow_mul, mul_comm]

/-- The point `e₀` of `S²`. -/
def sphereBase : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The circle `y₀ × S¹` in `S² × S¹`. -/
def boundaryCircle : C(Circle, SolidTorusBoundary) :=
  ⟨fun z => (sphereBase, z), continuous_const.prodMk continuous_id⟩

theorem circleDegree_rotationMap (d : ℕ) :
    (((⟨planeLineCoord hn, continuous_planeLineCoord hn⟩ : C(_, Circle)).comp
      (rotationMap hn d)).comp boundaryCircle).circleDegree = 2 * d := by
  have h : (((⟨planeLineCoord hn, continuous_planeLineCoord hn⟩ : C(_, Circle)).comp
      (rotationMap hn d)).comp boundaryCircle) = ⟨(· ^ ((2 * d : ℕ) : ℤ)), continuous_zpow _⟩ :=
    ContinuousMap.ext fun z => by
      change planeLineCoord hn (rotationMap hn d (sphereBase, z)) = z ^ ((2 * d : ℕ) : ℤ)
      rw [planeLineCoord_rotationMap, zpow_natCast]
  rw [h, ContinuousMap.circleDegree_zpow]
  push_cast
  ring

theorem injective_rotationMap_classes :
    Injective fun d : ℕ => (Quotient.mk _ (rotationMap hn d) :
      MapClasses SolidTorusBoundary
        (Nn ⧸ normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))) := by
  intro d d' h
  have hh : (rotationMap hn d).Homotopic (rotationMap hn d') := Quotient.exact h
  have h2 := (((ContinuousMap.Homotopic.refl ⟨planeLineCoord hn, continuous_planeLineCoord hn⟩).comp
    hh).comp (ContinuousMap.Homotopic.refl boundaryCircle)).circleDegree_eq
  rw [circleDegree_rotationMap, circleDegree_rotationMap] at h2
  omega

/-- **`[S² × S¹, N ⧸ S]` is infinite.** -/
theorem infinite_mapClasses_solidTorusBoundary :
    Infinite (MapClasses SolidTorusBoundary
      (Nn ⧸ normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))) :=
  Infinite.of_injective _ (injective_rotationMap_classes hn)

/-- **`π₀Γ(η|B₁)` is infinite** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.1 (p. 293), last part). Let `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)`, `X = D³ × S¹`
with the collar `TopComb.solidTorusCollar` of its boundary `B = S² × S¹`, and let the regular
bundle be trivial, `P = N × X₁`. Then the set of homotopy classes of reductions of `P|B₁` to
`S = [N(H) ∩ N(K)]/H`, the set `π₀Γ(η|B₁)` of Theorem V.6.1, is infinite. -/
theorem infinite_sectionClasses_solidTorus :
    Infinite (SectionClasses (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
      (regularTopProj solidTorusCollar
        (TrivialPrincipal.hasEquivariantCharts (N := Nn) (Y := solidTorusCollar.regular)))) := by
  have := infinite_mapClasses_solidTorusBoundary hn
  exact (sectionClassEquiv (orthogonalStabilizer_two_le_one hn) TrivialPrincipal.homeomorph
    TrivialPrincipal.homeomorph_mul TrivialPrincipal.proj_homeomorph).infinite_iff.2 this

end TopComb
