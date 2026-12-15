module

public import ZeroMeanRoots.Remark53
public import ZeroMeanRoots.Scheme

@[expose] public section

/-!
# Remark 5.3 for the metric thickening by closed balls of the torus

Let `𝓕_r` be the set of closed balls of radius `r` of `(S¹)^n` (`ballSets n r`) and
`P((S¹)^n, 𝓕_r)` the metric thickening (`thickening (ballSets n r)`). The group `(ℤ/p)^n` acts on
the torus by translations (`gridAction`) and on `P((S¹)^n, 𝓕_r)` by push-forward. For a finite set
`S ⊆ ℕ^n`, the test map `Γ μ = ∫ γ dμ` of `γ = (e^{2πi⟨α, ·⟩})_{α ∈ S} : (S¹)^n → ℂ^S`
(`trigMean S`) is continuous and equivariant for the block rotations `trigRep S p` of
`ℂ^S ≅ ℝ^{2|S|}`.

* `exists_zero_of_trigMean_eq_zero`: if `Γ` has a zero on `P((S¹)^n, 𝓕_r)`, then every
  multivariate trigonometric polynomial with spectrum in `S` has a zero on every closed ball of
  radius `r` (Lemma 3.1 and the translations of the torus).
* `remark_5_3_thickening`: if `P((S¹)^n, 𝓕_r)` is `c`-connected, then every multivariate
  trigonometric polynomial whose spectrum `S ⊆ ℕ^n ∖ {0}` has at most `(c + 1)/2` elements has a
  zero on every closed ball of radius `r`.
* `remark_5_3_equivariantMap`, `remark_5_3_not_isNConnected`: Remark 5.3, first part, in the
  printed contrapositive form. If some multivariate trigonometric polynomial with spectrum `S` is
  positive on some closed ball of radius `r`, then `Γ` is a `(ℤ/p)^n`-equivariant map
  `P((S¹)^n, 𝓕_r) → ℝ^{2|S|} ∖ {0}`, so `P((S¹)^n, 𝓕_r)` is not `(2|S| − 1)`-connected.
-/

noncomputable section

namespace ZeroMeanRoots

open Metric Module MeasureTheory

variable {n : ℕ}

instance : CompactSpace (Torus n) := (PiLp.homeomorph 2 _).symm.compactSpace

/-- The set `𝓕_r` of the closed balls of radius `r` of `(S¹)^n`. -/
def ballSets (n : ℕ) (r : ℝ) : Set (Set (Torus n)) := Set.range fun c => closedBall c r

/-- The action of `(ℤ/p)^n` on `(S¹)^n` by the translations `translate`. -/
instance gridAction (n p : ℕ) [NeZero p] : MulAction (GridGroup n p) (Torus n) where
  smul g t := translate g.toAdd t
  one_smul := translate_zero
  mul_smul g h t := translate_add g.toAdd h.toAdd t

theorem gridAction_smul {p : ℕ} [NeZero p] (g : GridGroup n p) (t : Torus n) :
    g • t = t + gridPt n p g.toAdd := rfl

instance {p : ℕ} [NeZero p] : ContinuousConstSMul (GridGroup n p) (Torus n) :=
  ⟨fun _ => continuous_id.add continuous_const⟩

theorem isClosed_of_mem_ballSets {r : ℝ} {A : Set (Torus n)} (hA : A ∈ ballSets n r) :
    IsClosed A := by
  obtain ⟨c, rfl⟩ := hA
  exact isClosed_closedBall

theorem isPreconnected_of_mem_ballSets {r : ℝ} {A : Set (Torus n)} (hA : A ∈ ballSets n r) :
    IsPreconnected A := by
  obtain ⟨c, rfl⟩ := hA
  exact isPreconnected_closedBall_torus c r

/-- The closed balls of radius `r` form a translation-invariant family. -/
theorem smul_image_mem_ballSets {p : ℕ} [NeZero p] {r : ℝ} (g : GridGroup n p)
    {A : Set (Torus n)} (hA : A ∈ ballSets n r) : (fun x => g • x) '' A ∈ ballSets n r := by
  obtain ⟨c, rfl⟩ := hA
  refine ⟨c + gridPt n p g.toAdd, ?_⟩
  simp only [gridAction_smul]
  exact ((IsometryEquiv.addRight (gridPt n p g.toAdd)).image_closedBall c r).symm

/-- The push-forward action of `(ℤ/p)^n` on the metric thickening `P((S¹)^n, 𝓕_r)`. -/
instance thickeningGridAction (n p : ℕ) [NeZero p] (r : ℝ) :
    MulAction (GridGroup n p) (thickening (ballSets n r)) :=
  thickeningAction (fun _ => isClosed_of_mem_ballSets) fun g _ => smul_image_mem_ballSets g

instance {p : ℕ} [NeZero p] {r : ℝ} :
    ContinuousConstSMul (GridGroup n p) (thickening (ballSets n r)) :=
  continuousConstSMul_thickeningAction (fun _ => isClosed_of_mem_ballSets)
    fun g _ => smul_image_mem_ballSets g

theorem thickeningGridAction_smul {p : ℕ} [NeZero p] {r : ℝ} (g : GridGroup n p)
    (μ : thickening (ballSets n r)) :
    ((g • μ : thickening (ballSets n r)) : ProbabilityMeasure (Torus n)) =
      μ.1.map (fun x => g • x) := rfl

/-- The test map `Γ μ = ∫ γ dμ` for `γ = (e^{2πi⟨α, ·⟩})_{α ∈ S}`. -/
def trigMean (S : Finset (Fin n → ℕ)) (μ : ProbabilityMeasure (Torus n)) : S → ℂ :=
  ∫ x, trigMap S x ∂(μ : Measure (Torus n))

theorem integrable_trigMap (S : Finset (Fin n → ℕ)) (μ : Measure (Torus n)) [IsFiniteMeasure μ] :
    Integrable (trigMap S) μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨trigMap S, continuous_trigMap S⟩).integrable μ

/-- `ℂ^S` as `ℝ^{2|S|}`. -/
private def trigEquiv (S : Finset (Fin n → ℕ)) : (S → ℂ) ≃L[ℝ] V (2 * S.card) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_trig, finrank_euclideanSpace_fin])

private theorem trigMean_eq (S : Finset (Fin n → ℕ)) (μ : ProbabilityMeasure (Torus n)) :
    trigMean S μ = (trigEquiv S).symm (meanMap (fun x => trigEquiv S (trigMap S x)) μ) := by
  rw [meanMap, ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.symm_apply_apply,
    trigMean]

theorem continuous_trigMean (S : Finset (Fin n → ℕ)) : Continuous (trigMean S) := by
  simp_rw [funext (trigMean_eq S)]
  exact (trigEquiv S).symm.continuous.comp
    (continuous_meanMap ((trigEquiv S).continuous.comp (continuous_trigMap S)))

theorem trigMean_map (S : Finset (Fin n → ℕ)) {p : ℕ} [NeZero p] (g : GridGroup n p)
    (μ : ProbabilityMeasure (Torus n)) :
    trigMean S (μ.map (fun x => g • x)) = trigRep S p g (trigMean S μ) := by
  have hm : Measurable fun x : Torus n => g • x := (continuous_const_smul g).measurable
  rw [trigMean, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable (continuous_trigMap S).aestronglyMeasurable]
  have h : ∀ x, trigMap S (g • x) = trigRep S p g (trigMap S x) := fun x => by
    rw [gridAction_smul, trigMap_add, trigRep_apply]
  simp_rw [h]
  exact (LinearMap.toContinuousLinearMap (trigRep S p g)).integral_comp_comm
    (integrable_trigMap S _)

/-- If the test map `Γ` has a zero on `P((S¹)^n, 𝓕_r)`, then every multivariate trigonometric
polynomial with spectrum contained in `S` has a zero on every closed ball of radius `r`. -/
theorem exists_zero_of_trigMean_eq_zero {r : ℝ} {S : Finset (Fin n → ℕ)}
    (h : ∃ μ ∈ thickening (ballSets n r), trigMean S μ = 0) {f : Torus n → ℝ}
    (hf : IsMultiTrigPoly S f) (x : Torus n) : ∃ t ∈ closedBall x r, f t = 0 := by
  have hγ : Continuous fun x => trigEquiv S (trigMap S x) :=
    (trigEquiv S).continuous.comp (continuous_trigMap S)
  obtain ⟨μ, hμ, hμ0⟩ := h
  have hΓ : meanMap (fun x => trigEquiv S (trigMap S x)) μ = 0 := by
    have h := congrArg (trigEquiv S) (trigMean_eq S μ)
    rwa [ContinuousLinearEquiv.apply_symm_apply, hμ0, map_zero, eq_comm] at h
  -- Lemma 3.1: every functional of `γ` vanishes somewhere on one ball `B(x₀, r)`
  obtain ⟨_, ⟨x₀, rfl⟩, hA⟩ := (lemma_3_1_zero hγ (fun _ => isClosed_of_mem_ballSets)
    fun _ => isPreconnected_of_mem_ballSets).1 ⟨μ, hμ, hΓ⟩
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_eq_trigMap hf
  -- the functional `ℓ ∘ (rotation by x − x₀) ∘ e⁻¹` as an inner product
  let ℓ' : V (2 * S.card) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((ℓ ∘ₗ trigRot S (x - x₀)) ∘ₗ ((trigEquiv S).symm : V (2 * S.card) →ₗ[ℝ] (S → ℂ)))
  obtain ⟨t, ht, ht0⟩ := hA ((InnerProductSpace.toDual ℝ _).symm ℓ')
  rw [InnerProductSpace.toDual_symm_apply] at ht0
  simp only [ℓ', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply]
    at ht0
  rw [show ((trigEquiv S).symm : V (2 * S.card) →ₗ[ℝ] (S → ℂ)) (trigEquiv S (trigMap S t)) =
    trigMap S t from (trigEquiv S).symm_apply_apply _] at ht0
  -- translate the ball to the center `x`
  refine ⟨t + (x - x₀), ?_, ?_⟩
  · have h := dist_add_right t x₀ (x - x₀)
    rw [add_sub_cancel] at h
    rw [mem_closedBall, h]
    exact ht
  · rw [hℓ, trigMap_add]
    exact ht0

/-- **Remark 5.3** of arXiv:2503.19729, first part, for the metric thickening. If the metric
thickening `P((S¹)^n, 𝓕_r)` by the closed balls of radius `r` is `c`-connected, then every
multivariate trigonometric polynomial with spectrum `S ⊆ ℕ^n ∖ {0}` of size at most `(c + 1)/2`
has a zero on every closed ball of radius `r`. -/
theorem remark_5_3_thickening {c : ℕ} {r : ℝ}
    (hconn : TopologicalSpace.IsNConnected c (thickening (ballSets n r)))
    (S : Finset (Fin n → ℕ)) (hS0 : 0 ∉ S) (hcard : (S.card : ℝ) ≤ (c + 1) / 2)
    {f : Torus n → ℝ} (hf : IsMultiTrigPoly S f) (x : Torus n) :
    ∃ t ∈ closedBall x r, f t = 0 := by
  obtain ⟨p, hp, hdiv⟩ := exists_prime_not_dvd S hS0
  have : Fact p.Prime := ⟨hp⟩
  have hW : finrank ℝ (S → ℂ) - 1 ≤ c := by
    rw [finrank_trig]
    have : (2 * S.card : ℝ) ≤ c + 1 := by linarith
    have : 2 * S.card ≤ c + 1 := by exact_mod_cast this
    omega
  -- Volovikov's theorem for the test map on the thickening
  obtain ⟨μ, hμ⟩ := TopComb.exists_eq_zero_of_representation mul_comm gridGroup_pow_eq_one
    (trigRep S p) (trigRep_fix S hdiv) (hconn.mono hW)
    ((continuous_trigMean S).comp continuous_subtype_val)
    (fun g μ => trigMean_map S g μ.1)
  exact exists_zero_of_trigMean_eq_zero ⟨μ.1, μ.2, hμ⟩ hf x

/-- **Remark 5.3** of arXiv:2503.19729, first part, contrapositive form. If some multivariate
trigonometric polynomial with spectrum `S` is positive on some closed ball of radius `r` of
`(S¹)^n`, then the metric thickening `P((S¹)^n, 𝓕_r)` admits a `(ℤ/p)^n`-equivariant map to
`ℂ^S ∖ {0} ≅ ℝ^{2|S|} ∖ {0}` (the test map `Γ`), for every `p ≥ 1`. -/
theorem remark_5_3_equivariantMap {r : ℝ} {S : Finset (Fin n → ℕ)} {f : Torus n → ℝ}
    (hf : IsMultiTrigPoly S f) {x : Torus n} (hpos : ∀ t ∈ closedBall x r, 0 < f t)
    (p : ℕ) [NeZero p] :
    ∃ Φ : thickening (ballSets n r) → (S → ℂ), Continuous Φ ∧
      (∀ (g : GridGroup n p) μ, Φ (g • μ) = trigRep S p g (Φ μ)) ∧ ∀ μ, Φ μ ≠ 0 := by
  refine ⟨fun μ => trigMean S μ.1, (continuous_trigMean S).comp continuous_subtype_val,
    fun g μ => trigMean_map S g μ.1, fun μ hμ => ?_⟩
  obtain ⟨t, ht, ht0⟩ := exists_zero_of_trigMean_eq_zero ⟨μ.1, μ.2, hμ⟩ hf x
  exact (hpos t ht).ne' ht0

/-- **Remark 5.3** of arXiv:2503.19729, first part, contrapositive form: if some multivariate
trigonometric polynomial with spectrum `S ⊆ ℕ^n ∖ {0}` is positive on some closed ball of radius `r`
of `(S¹)^n`, then the metric thickening `P((S¹)^n, 𝓕_r)` is not `(2|S| − 1)`-connected. -/
theorem remark_5_3_not_isNConnected {r : ℝ} {S : Finset (Fin n → ℕ)} (hS0 : 0 ∉ S)
    {f : Torus n → ℝ} (hf : IsMultiTrigPoly S f) {x : Torus n}
    (hpos : ∀ t ∈ closedBall x r, 0 < f t) :
    ¬ TopologicalSpace.IsNConnected (2 * S.card - 1) (thickening (ballSets n r)) := by
  intro hconn
  obtain ⟨p, hp, hdiv⟩ := exists_prime_not_dvd S hS0
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Φ, hΦ, hΦe, hΦ0⟩ := remark_5_3_equivariantMap hf hpos p
  obtain ⟨μ, hμ⟩ := TopComb.exists_eq_zero_of_representation mul_comm gridGroup_pow_eq_one
    (trigRep S p) (trigRep_fix S hdiv) (by rwa [finrank_trig]) hΦ hΦe
  exact hΦ0 μ hμ

end ZeroMeanRoots
