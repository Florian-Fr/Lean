module

public import TopComb.CircleBoundaryIndex.CollapseCohomology
public import TopComb.CircleBoundaryIndex.DoubleVanishing
public import TopComb.CircleBoundaryIndex.TangentComparison
public import TopComb.StageTangent.AlmostParallelizable
public import TopComb.ChernClasses.EvenSpheres

@[expose] public section

/-!
# Almost parallelizable manifolds with vanishing top power sum

Let `Y` be a closed connected manifold of dimension `4n`, `n ≥ 1`, such that the tangent bundle of
`Y ∖ y₀` is stably trivial. The stable tangent bundle of `Y` is the pull-back of a bundle over
`S^{4n}` along the collapse of `Y`. If the power sum `s_{2n}(TY ⊗ ℂ)` is zero, then the
complexification of this bundle has the power sum zero, so it is stably trivial. It follows that
`Y # Y` is stably parallelizable, and the index of `Y` is zero
(`TopComb.StageTangent.TangentModel.cupIndex_eq_zero`).
-/

noncomputable section

open Set Metric Function Topology Module TauCeti Manifold TopologicalSpace
open TopComb.FramedManifolds TopComb.StageTangent TopComb.CircleSigns

open scoped ContDiff Manifold RealInnerProductSpace

namespace TopComb

/-- The power sum of a bundle vanishes if the power sum of its Chern polynomial does. -/
theorem powerSum_eq_zero_iff {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nonempty X]
    {B : ComplexProjectionBundle X V} {r : ℕ} (hr : B.HasRank r) (k : ℕ) :
    CircleSigns.powerSum (polyOf ℂ B) k = 0 ↔ hr.powerSum ℂ k = 0 := by
  rw [polyOf_eq ℂ hr]
  constructor
  · intro h
    have h1 : hr.evenPowerSum ℂ k = 0 := h
    rw [ComplexProjectionBundle.HasRank.powerSum, h1]
    rfl
  · intro h
    exact (hr.evenClass_powerSum ℂ k).symm.trans (by rw [h, map_zero])

/-- The rank of the bundle with clutching map `α`. -/
theorem hasRank_clutchingBundle {E Z : Type} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {α : C({v : E // v ≠ 0}, (Z →L[ℝ] Z)ˣ)}
    {R : ProjectionBundle (OnePoint E) (WithLp 2 (Z × Z))}
    (h₁ : ∀ (v : E) w, w ∈ R.fiber v ↔ ∃ z, clutchingFrame α v z = w)
    (h₂ : ∀ w, w ∈ R.fiber .infty ↔ w.fst = 0) : R.HasRank (finrank ℝ Z) := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    let j : Z →ₗ[ℝ] WithLp 2 (Z × Z) :=
      (WithLp.linearEquiv 2 ℝ (Z × Z)).symm.toLinearMap ∘ₗ .inr ℝ Z Z
    have hj : Injective j := fun a b h ↦ congrArg (fun p : WithLp 2 (Z × Z) ↦ p.snd) h
    have h : R.fiber .infty = LinearMap.range j := Submodule.ext fun w ↦ (h₂ w).trans
      ⟨fun h ↦ ⟨w.snd, (WithLp.equiv 2 (Z × Z)).injective (Prod.ext h.symm rfl)⟩, by
        rintro ⟨z, rfl⟩; rfl⟩
    rw [h, LinearMap.finrank_range_of_inj hj]
  | coe v =>
    have h : R.fiber v = LinearMap.range (clutchingFrame α v).toLinearMap :=
      Submodule.ext fun w ↦ h₁ v w
    rw [h, LinearMap.finrank_range_of_inj (injective_clutchingFrame α v)]

variable {q : ℕ} {Y W : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (q + 2))) Y]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ Y] [MulAction Circle Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

/-- **The index of an almost parallelizable manifold.** Let `Y` be a closed connected manifold of
dimension `4n`, `n ≥ 1`, with a framing of `Y ∖ y₀`. If `s_{2n}(TY ⊗ ℂ) = 0`, then the index of `Y`
is zero. -/
theorem StageTangent.TangentModel.cupIndex_eq_zero {n : ℕ} {y₀ : Y} {U : Opens Y}
    (hU : (U : Set Y) = {y₀}ᶜ)
    (hF : HasFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) U (Fin 1 → ℝ) W) {l : ℕ}
    {B : CircleBundle Y l}
    (T : haveI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 1 Y := .of_le (n := ∞) (by simp)
      TangentModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) B) {r : ℕ} (hr : B.bundle.HasRank r)
    (hs : hr.powerSum ℂ (2 * n) = 0) (hm : 2 * n + 2 * n = q + 2) (μ : AbsH ℝ Y (q + 2) →ₗ[ℝ] ℝ) :
    cupIndex hm μ = 0 := by
  have : IsManifold 𝓘(ℝ, 𝔼) 1 Y := .of_le (n := ∞) (by simp)
  by_cases hY : Subsingleton (AbsH ℝ Y (q + 2))
  · have h1 : -μ = μ := LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]
    have h2 := cupIndex_neg hm μ
    rw [h1] at h2
    linarith
  -- the framing in the coordinates of a ball
  let W₀ := EuclideanSpace ℝ (Fin (finrank ℝ W))
  obtain ⟨e, he₀, he, hd'⟩ := exists_isOpenEmbedding_isLocalDiffeomorph (n := ⊤) (F := 𝔼) y₀
  obtain rfl : U = punctured e := Opens.ext (hU.trans (by rw [← he₀]; rfl))
  obtain ⟨θ, hθ⟩ : ∃ θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, 𝔼) x × (Fin 1 → ℝ) →ₗ[ℝ] W₀,
      IsFraming θ := hF.congr (.refl ℝ _) (LinearEquiv.ofFinrankEq W W₀ (by simp [W₀]))
  obtain ⟨L, h⟩ := exists_isBallComparison he hd' hθ
  let u : 𝔼 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; norm_num)
  let L₀ := L ⟨(1 / 2 : ℝ) • -u, smul_ne_zero (by norm_num) (neg_ne_zero.2 hu₀)⟩
  let γ : C({v : 𝔼 // v ≠ 0}, (W₀ →L[ℝ] W₀)ˣ) :=
    IsContinuousFamily.units (L := fun v : {v : 𝔼 // v ≠ 0} ↦
      L₀.symm.trans (L ⟨(1 / 2 : ℝ) • (v : 𝔼), smul_ne_zero (by norm_num) v.2⟩)) <|
        (h.isContinuousFamily.symm.comp continuous_const).trans
          (h.isContinuousFamily.comp (by fun_prop))
  have hγ : ∀ v z, (γ v : W₀ →L[ℝ] W₀) (L₀ z) =
      L ⟨(1 / 2 : ℝ) • (v : 𝔼), smul_ne_zero (by norm_num) v.2⟩ z := fun v z ↦
    congrArg (L _) (L₀.symm_apply_apply z)
  -- the bundle over the sphere
  obtain ⟨R, hR₁, hR₂⟩ := exists_clutchingBundle γ
  have hR := hasRank_clutchingBundle hR₁ hR₂
  have hj := isOpenEmbedding_halfBall he
  let f : C(Y, OnePoint 𝔼) := ⟨Cech.openCollapse (halfBall e), Cech.continuous_openCollapse hj⟩
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ := h.exists_tangentMap hθ hd' L₀ hγ
  have hsR : ∀ x, ∀ w ∈ (R.pullback f).fiber x, s x w = 0 → w = 0 := by
    intro x w hw h0
    by_cases hx : x ∈ range (halfBall e)
    · obtain ⟨v, rfl⟩ := hx
      have h1 : w ∈ R.fiber (v : OnePoint 𝔼) :=
        (Cech.openCollapse_apply hj.injective v) ▸ (show w ∈ R.fiber (f (halfBall e v)) from hw)
      obtain ⟨z, rfl⟩ := (hR₁ v w).1 h1
      rw [hs₁ v z h0, map_zero]
    · have h1 : w ∈ R.fiber .infty :=
        (Cech.openCollapse_of_notMem hx) ▸ (show w ∈ R.fiber (f x) from hw)
      exact hs₂ x hx w ((hR₂ w).1 h1) h0
  have hdim : finrank ℝ W₀ = finrank ℝ 𝔼 + 1 := by
    rw [← L₀.finrank_eq, finrank_prod]
    simp
  let b := stdOrthonormalBasis ℝ (WithLp 2 (W₀ × W₀))
  have h1 := T.powerSum_complexify b hsR hs₃ hs₄ (fun x ↦ (hR (f x)).trans hdim)
    (k := 2 * n) (by omega)
  rw [(powerSum_eq_zero_iff hr _).2 hs] at h1
  have h2 := (powerSum_eq_zero_iff ((hR.complexify b).pullback f) (2 * n)).1 h1
  rw [(hR.complexify b).powerSum_pullback ℂ f] at h2
  have h3 : (hR.complexify b).powerSum ℂ (2 * n) = 0 := by
    have h4 := injective_absPull_collapse (k := ℂ) 𝓘(ℝ, 𝔼) (d := 2 * (2 * n)) (by simp; omega)
      (by omega) hj fun h4 ↦ hY ?_
    · exact h4 (h2.trans (map_zero _).symm)
    · exact subsingleton_of_complexification ((show 2 * (2 * n) = q + 2 by omega) ▸ h4)
  -- the bundle is stably trivial
  let V := EuclideanSpace ℂ (Fin (2 * n))
  have : FiniteDimensional ℝ V := .complexToReal V
  let ε : 𝔼 ≃L[ℝ] V := .ofFinrankEq (by
    rw [finrank_real_of_complex]
    simp [V]
    omega)
  obtain ⟨k, ⟨φ⟩⟩ := ComplexProjectionBundle.stably_trivial_of_homeomorph ℂ
    ε.toHomeomorph.onePointCongr (V := V) (hR.complexify b) (m := 2 * n) (by omega)
      (by simp [V]) h3
  obtain ⟨a, ha⟩ := exists_stable_homotopy hR₁ hR₂ b φ (by
    rw [finrank_prod, finrank_prod, finrank_real_of_complex, finrank_real_of_complex]
    simp
    ring)
  have hh := homotopic_one_of_double (Q := EuclideanSpace ℂ (Fin k))
    (α := γ.comp (unitSphereIncl 𝔼)) (x₀ := ⟨-u, by simp [hu]⟩)
    (Units.ext <| ContinuousLinearMap.ext fun z ↦ L₀.apply_symm_apply z) ⟨a, ha⟩
  exact h.cupIndex_eq_zero_of_stable hθ hd' hu hu₀ hγ hh hm (by omega) (even_two_mul n) μ

end TopComb
