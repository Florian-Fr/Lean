module

public import TopComb.NormalFieldCuts.FixedSetBundles
public import TopComb.BaseBordism.TransverseZeroSets

/-!
# The zeros of a normal field as a transverse zero set in a Euclidean space

Let `T` be a smooth involution of the manifold `X` without boundary, `η` a transverse normal field
on the fixed set, and `θ : X → V` an equivariant embedding with the orthogonal retraction `r`. A
point `v` near `θ(X)` has the base point `x = r((v + σ v) / 2)` in the fixed set, and

`(dθ(η(x)), N(θ(r(v)) - θ(x)), (1 - d(θ ∘ r))(v - θ(r(v))))`,

where `N` is the projection onto `dθ(ν_x)`, is a section of the pull-back of `ν ⊕ ν ⊕ η`
(`TopComb.NormalFieldCuts.normalSection`). Its zeros near `θ(X)` are the images of the zeros of `η`,
and it is transverse to zero (`TopComb.NormalFieldCuts.exists_isTransverseZeroSet`).

This is the description of the normal bundle of the zeros in the proof of Bredon, *Introduction to
Compact Transformation Groups*, Lemma VI.8.5 (pp. 343-346).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module TauCeti TopComb.OddFunctionTubes TopComb.BaseBordism

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

section Estimates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a map `B` with `B ∘ B = B` near the fixed point `y`, the derivative at `y` is small on the
vectors `p - B(p)`. -/
theorem eventually_norm_fderiv_sub_le {B : V → V} {D : V →L[ℝ] V} {y : V}
    (hB : HasStrictFDerivAt B D y) (hy : B y = y) (hi : ∀ᶠ p in 𝓝 y, B (B p) = B p) :
    ∀ᶠ p in 𝓝 y, ‖D (p - B p)‖ ≤ 1 / 4 * ‖p - B p‖ := by
  have h1 : Tendsto (fun p => (p, B p)) (𝓝 y) (𝓝 (y, y)) := by
    have h2 := hB.continuousAt.tendsto
    rw [hy] at h2
    exact tendsto_id.prodMk_nhds h2
  filter_upwards [h1.eventually (hB.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 4)), hi] with p h3 h4
  simp only [h4, sub_self, zero_sub, norm_neg] at h3
  exact h3

/-- For a map `R` and points `p`, `q(p)` near `y` fixed by `R`, the derivative of `R` at `y` is
close to the identity on `p - q(p)`. -/
theorem eventually_norm_sub_fderiv_le {R q : V → V} {D : V →L[ℝ] V} {y : V}
    (hR : HasStrictFDerivAt R D y) (hq : Tendsto q (𝓝 y) (𝓝 y)) (hi : ∀ᶠ p in 𝓝 y, R (q p) = q p) :
    ∀ᶠ p in 𝓝 y, R p = p → ‖(p - q p) - D (p - q p)‖ ≤ 1 / 4 * ‖p - q p‖ := by
  have h1 : Tendsto (fun p => (p, q p)) (𝓝 y) (𝓝 (y, y)) := tendsto_id.prodMk_nhds hq
  filter_upwards [h1.eventually (hR.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 4)), hi] with p h3 h4
    h5
  simp only [h4, h5] at h3
  exact h3

end Estimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₀ : Type*} [TopologicalSpace H₀]
  (I : ModelWithCorners ℝ E H₀) {X : Type} [TopologicalSpace X] [ChartedSpace H₀ X]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The projection `v ↦ (v + σ v) / 2` onto the vectors fixed by `σ`. -/
def average (σ : V →L[ℝ] V) : V →L[ℝ] V := (1 / 2 : ℝ) • (.id ℝ V + σ)

theorem average_apply (σ : V →L[ℝ] V) (v : V) : average σ v = (1 / 2 : ℝ) • (v + σ v) := rfl

theorem average_of_eq {σ : V →L[ℝ] V} {v : V} (h : σ v = v) : average σ v = v := by
  rw [average_apply, h]
  module

theorem average_of_eq_neg {σ : V →L[ℝ] V} {v : V} (h : σ v = -v) : average σ v = 0 := by
  rw [average_apply, h, add_neg_cancel, smul_zero]

theorem invol_average {σ : V →L[ℝ] V} (hσ : ∀ v, σ (σ v) = v) (v : V) :
    σ (average σ v) = average σ v := by
  rw [average_apply, map_smul, map_add, hσ, add_comm]

/-- **The section of** `ν ⊕ ν ⊕ η` near `θ(X)` given by the normal field `η`. With the base point
`x = r((v + σ v) / 2)` it is `(dθ(η(x)), N(θ(r(v)) - θ(x)), (1 - d(θ ∘ r))(v - θ(r(v))))`. -/
def normalSection (σ : V →L[ℝ] V) (θ : X → V) (r : V → X) (η : ∀ x : X, TangentSpace I x) (v : V) :
    V × V × V :=
  (mvfderiv I θ (r (average σ v)) (η (r (average σ v))),
    normalProj σ (θ ∘ r) (θ (r (average σ v))) (θ (r v) - θ (r (average σ v))),
    (v - θ (r v)) - fderiv ℝ (θ ∘ r) (θ (r (average σ v))) (v - θ (r v)))

variable {I} {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X}
  {η : ∀ x : X, TangentSpace I x}

theorem IsOrthogonalRetraction.invol_retr_average (hr : IsOrthogonalRetraction I T σ θ O r)
    (hσ : ∀ v, σ (σ v) = v) {v : V} (hv : average σ v ∈ O) :
    T (r (average σ v)) = r (average σ v) := by
  rw [← hr.retr_invol _ hv, invol_average hσ]

/-- **The zeros of a transverse normal field as a transverse zero set.** Let `Y` be a compact set
of zeros of `η` on the stratum of codimension `q` of the fixed set, and `U₀` a neighbourhood of
`θ(Y)` without other zeros on this stratum. In a neighbourhood `U ⊆ U₀` of `θ(Y)` the section
`normalSection` of the pull-back of the bundle `ν ⊕ ν ⊕ η` over the stratum is transverse to zero,
and `θ(Y)` is the set of its zeros. -/
theorem exists_isTransverseZeroSet [FiniteDimensional ℝ E] [IsManifold I ∞ X]
    (hr : IsOrthogonalRetraction I T σ θ O r) (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ)
    (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) (hθT : ∀ x, θ (T x) = σ (θ x))
    (hσ : ∀ v, σ (σ v) = v) (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T)
    (hη : IsNormalField I T η) (ht : IsTransverseField I T η) (q : ℕ)
    {Y : Set X} (hY : IsCompact Y) (hYz : Y ⊆ zeroSet I T η ∩ stratum I T q) {U₀ : Set V}
    (hU₀ : IsOpen U₀) (hYU : θ '' Y ⊆ U₀)
    (hU₀Y : ∀ y ∈ zeroSet I T η ∩ stratum I T q, θ y ∈ U₀ → y ∈ Y) :
    ∃ U ⊆ U₀, ∃ g : C(U, stratum I T q), (∀ p : U, (g p : X) = r (average σ p)) ∧
      IsTransverseZeroSet (stratumProj hr hθ q) U g
        (fun v => normalBundle σ (θ ∘ r) (θ (r (average σ v))))
        (normalSection I σ θ r η) (θ '' Y) := by
  let R : V → V := θ ∘ r
  let B : V → V := fun v => θ (r (average σ v))
  let s : X → V := fun x => mvfderiv I θ x (η x)
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ s := hθ.mvfderiv hη.contMDiff (by simp)
  have hRs : ∀ v ∈ O, ContDiffAt ℝ ∞ R v := fun v hv => hr.contDiffAt_retr hθ hv
  have hBs : ∀ v, average σ v ∈ O → ContDiffAt ℝ ∞ B v := fun v hv =>
    (hRs _ hv).comp v (average σ).contDiff.contDiffAt
  have hBO : ∀ v, B v ∈ O := fun v => hr.apply_mem _
  -- the points over the stratum
  obtain ⟨G, hG, hGq⟩ := isOpen_induced_iff.1 (isClopen_stratum hT hsm (I := I) q).2
  let W₀ : Set V := (O ∩ average σ ⁻¹' O) ∩ (fun v => r (average σ v)) ⁻¹' G
  have hOa : IsOpen (O ∩ average σ ⁻¹' O) :=
    hr.isOpen.inter (hr.isOpen.preimage (average σ).continuous)
  have hW₀ : IsOpen W₀ := ContinuousOn.isOpen_inter_preimage (hr.contMDiffOn.continuousOn.comp
    (average σ).continuous.continuousOn fun v hv => hv.2) hOa hG
  have hfix : ∀ v ∈ W₀, r (average σ v) ∈ stratum I T q := fun v hv => by
    have h1 := hr.invol_retr_average hσ hv.1.2
    have h2 : (⟨_, h1⟩ : {x | T x = x}) ∈ Subtype.val ⁻¹' G := hv.2
    rw [hGq] at h2
    exact h2
  -- the points of `θ(Y)`
  have hθσ : ∀ x, T x = x → average σ (θ x) = θ x := fun x hx =>
    average_of_eq (by rw [← hθT, hx])
  have hbase : ∀ x, T x = x → r (average σ (θ x)) = x := fun x hx => by
    rw [hθσ x hx, hr.retr_apply]
  have hW₀Y : ∀ y ∈ stratum I T q, θ y ∈ W₀ := fun y hy => by
    refine ⟨⟨hr.apply_mem y, ?_⟩, ?_⟩
    · rw [mem_preimage, hθσ y hy.1]
      exact hr.apply_mem y
    · rw [mem_preimage, hbase y hy.1]
      have h2 : (⟨y, hy.1⟩ : {x | T x = x}) ∈ Subtype.val ⁻¹' G := by
        rw [hGq]
        exact hy
      exact h2
  -- the points at which the section determines `v`
  let W₁ : Set V := {v | (normalSection I σ θ r η v).2.2 = 0 →
    (normalSection I σ θ r η v).2.1 = 0 → v = B v}
  have hW₁ : ∀ y ∈ stratum I T q, W₁ ∈ 𝓝 (θ y) := by
    intro y hy
    have hyO := hr.apply_mem y
    have haO : average σ (θ y) ∈ O := by rwa [hθσ y hy.1]
    have hR0 : R (θ y) = θ y := congrArg θ (hr.retr_apply y)
    have hB0 : B (θ y) = θ y := congrArg θ (hbase y hy.1)
    let D : V →L[ℝ] V := fderiv ℝ R (θ y)
    have hR1 : HasStrictFDerivAt R D (θ y) := (hRs _ hyO).hasStrictFDerivAt
      (((hRs _ hyO).differentiableAt (by simp)).hasFDerivAt) (by simp)
    have hB1 : HasStrictFDerivAt B (D.comp (average σ)) (θ y) := by
      have h1 : HasStrictFDerivAt R D (average σ (θ y)) := by rwa [hθσ y hy.1]
      exact h1.comp (θ y) (average σ).hasStrictFDerivAt
    have hBt : Tendsto B (𝓝 (θ y)) (𝓝 (θ y)) := by
      have h1 := hB1.continuousAt.tendsto
      rwa [hB0] at h1
    have hRR : ∀ v, R (R v) = R v := fun v => congrArg θ (hr.retr_apply _)
    have hRB : ∀ v, R (B v) = B v := fun v => congrArg θ (hr.retr_apply _)
    have hBB : ∀ᶠ v in 𝓝 (θ y), B (B v) = B v := by
      filter_upwards [hW₀.mem_nhds (hW₀Y y hy)] with v hv
      exact congrArg θ (hbase _ (hfix v hv).1)
    have hN : ∀ᶠ v in 𝓝 (θ y), ‖normalProj σ R (B v) - normalProj σ R (θ y)‖ < 1 / 4 := by
      have h1 : ContinuousAt (fun v => ‖normalProj σ R (B v) - normalProj σ R (θ y)‖) (θ y) := by
        have h2 : ContinuousAt (normalProj σ R) (B (θ y)) := by
          rw [hB0]
          exact (contDiffAt_normalProj σ (hRs _ hyO)).continuousAt
        exact ((h2.comp hB1.continuousAt).sub continuousAt_const).norm
      refine h1.eventually_lt continuousAt_const ?_
      simp only [hB0, sub_self, norm_zero]
      norm_num
    have hD : ∀ᶠ v in 𝓝 (θ y), ‖fderiv ℝ R (B v) - D‖ < 1 / 4 := by
      have h1 : ContinuousAt (fun v => ‖fderiv ℝ R (B v) - D‖) (θ y) := by
        have h2 : ContinuousAt (fderiv ℝ R) (B (θ y)) := by
          rw [hB0]
          exact ((hRs _ hyO).fderiv_right (m := ∞) (by simp)).continuousAt
        exact ((h2.comp hB1.continuousAt).sub continuousAt_const).norm
      refine h1.eventually_lt continuousAt_const ?_
      simp only [hB0]
      change ‖D - D‖ < 1 / 4
      rw [sub_self, norm_zero]
      norm_num
    filter_upwards [hD, hN, eventually_norm_fderiv_sub_le hR1 hR0 (.of_forall hRR),
      eventually_norm_fderiv_sub_le hB1 hB0 hBB,
      eventually_norm_sub_fderiv_le hR1 hBt (.of_forall hRB)] with v h1 h2 h3 h4 h5 h6 h7
    have h8 : v = R v := by
      have h9 : v - R v = fderiv ℝ R (B v) (v - R v) := sub_eq_zero.1 h6
      have h10 := ((fderiv ℝ R (B v) - D).le_opNorm (v - R v)).trans
        (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
      have h11 : v - R v = (fderiv ℝ R (B v) - D) (v - R v) + D (v - R v) := by
        rw [sub_apply, sub_add_cancel]
        exact h9
      have h12 := norm_add_le ((fderiv ℝ R (B v) - D) (v - R v)) (D (v - R v))
      rw [← h11] at h12
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
    have h9 := h5 h8.symm
    have h10 : normalProj σ R (B v) (v - B v) = 0 := by
      have h11 : normalProj σ R (B v) (R v - B v) = 0 := h7
      rwa [← h8] at h11
    have h11 : normalProj σ R (θ y) (v - B v) =
        -((normalProj σ R (B v) - normalProj σ R (θ y)) (v - B v)) := by
      rw [sub_apply, h10, zero_sub, neg_neg]
    have h12 := ((normalProj σ R (B v) - normalProj σ R (θ y)).le_opNorm (v - B v)).trans
        (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
    have h13 : D (v - B v) = normalProj σ R (θ y) (v - B v) + D (average σ (v - B v)) := by
      rw [normalProj_apply, average_apply, map_smul, map_add]
      change D (v - B v) = (1 / 2 : ℝ) • (D (v - B v) - D (σ (v - B v))) + _
      module
    have h14 : v - B v = (v - B v - D (v - B v)) + (normalProj σ R (θ y) (v - B v) +
        D (average σ (v - B v))) := by
      rw [← h13, sub_add_cancel]
    have h15 := norm_add_le (v - B v - D (v - B v)) (normalProj σ R (θ y) (v - B v) +
        D (average σ (v - B v)))
    have h16 := norm_add_le (normalProj σ R (θ y) (v - B v)) (D (average σ (v - B v)))
    have h17 : ‖normalProj σ R (θ y) (v - B v)‖ ≤ 1 / 4 * ‖v - B v‖ := by
      rw [h11, norm_neg]
      exact h12
    have h18 : ‖D (average σ (v - B v))‖ ≤ 1 / 4 * ‖v - B v‖ := h4
    rw [← h14] at h15
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  let U : Set V := U₀ ∩ W₀ ∩ interior W₁
  have hU : IsOpen U := (hU₀.inter hW₀).inter isOpen_interior
  have hUW : ∀ v ∈ U, v ∈ W₀ := fun v hv => hv.1.2
  have hgc : Continuous fun p : U => r (average σ p) :=
    hr.contMDiffOn.continuousOn.comp_continuous ((average σ).continuous.comp
      continuous_subtype_val) fun p => (hUW p p.2).1.2
  let g : C(U, stratum I T q) := ⟨fun p => ⟨r (average σ p), hfix p (hUW p p.2)⟩,
    hgc.subtype_mk _⟩
  have hYm : ∀ y ∈ Y, θ y ∈ U ∧ normalSection I σ θ r η (θ y) = 0 := fun y hyY => by
    have hy := hYz hyY
    refine ⟨⟨⟨hYU ⟨y, hyY, rfl⟩, hW₀Y y hy.2⟩, mem_interior_iff_mem_nhds.2 (hW₁ y hy.2)⟩, ?_⟩
    have h1 : s y = 0 := (congrArg (mvfderiv I θ y) hy.1.2).trans (map_zero _)
    simp only [normalSection, hbase y hy.2.1, hr.retr_apply, sub_self, map_zero]
    refine Prod.ext ?_ rfl
    change s (r (average σ (θ y))) = 0
    rw [hbase y hy.2.1]
    exact h1
  have hzero : ∀ v ∈ U, normalSection I σ θ r η v = 0 →
      ∃ y ∈ zeroSet I T η ∩ stratum I T q, θ y = v := fun v hv h0 => by
    have h1 : v = B v := interior_subset hv.2 (congrArg (fun z => z.2.2) h0)
      (congrArg (fun z => z.2.1) h0)
    have h2 := hfix v (hUW v hv)
    have h3 : mvfderiv I θ (r (average σ v)) (η (r (average σ v))) = 0 := congrArg Prod.fst h0
    exact ⟨r (average σ v), ⟨⟨h2.1, hθi _ (h3.trans (map_zero _).symm)⟩, h2⟩, h1.symm⟩
  refine ⟨U, fun v hv => hv.1.1, g, fun p => rfl, hU, fun v hv => ?_, fun p => rfl, fun v hv => ?_,
    fun v hv => ?_, fun v hv h0 z => ?_, fun v => ⟨?_, fun h => ?_⟩,
    hY.image hθ.continuous⟩
  · exact ((contDiffAt_normalBundle σ (hRs _ (hBO v))).comp v
      (hBs v (hUW v hv).1.2)).contDiffWithinAt
  · have h1 := hBs v (hUW v hv).1.2
    have h2 := hRs v (hUW v hv).1.1
    have h3 : ContDiffAt ℝ ∞ (fun v => normalProj σ R (B v)) v :=
      (contDiffAt_normalProj σ (hRs _ (hBO v))).comp v h1
    have h4 : ContDiffAt ℝ ∞ (fun v => fderiv ℝ R (B v)) v :=
      ((hRs _ (hBO v)).fderiv_right (m := ∞) (by simp)).comp v h1
    have h5 : ContDiffAt ℝ ∞ (fun v => s (r (average σ v))) v :=
      (hr.contDiffAt_comp hs (hUW v hv).1.2).comp v (average σ).contDiff.contDiffAt
    have h6 : ContDiffAt ℝ ∞ (fun v => v - R v) v := contDiffAt_id.sub h2
    exact (h5.prodMk ((h3.clm_apply (h2.sub h1)).prodMk
      (h6.sub (h4.clm_apply h6)))).contDiffWithinAt
  · have h1 := (hfix v (hUW v hv)).1
    have h2 : normalProj σ R (θ (r (average σ v))) (s (r (average σ v))) = s (r (average σ v)) :=
      (hr.normalProj_eq_iff_exists hθ hθT hσ hsm hθi h1).2 ⟨_, hη.normal _ h1, rfl⟩
    refine Prod.ext h2 (Prod.ext (hr.normalProj_idem hθ hθT hσ h1 _) ?_)
    let L : V →L[ℝ] V := fderiv ℝ (θ ∘ r) (θ (r (average σ v)))
    change (v - θ (r v) - L (v - θ (r v))) - L (v - θ (r v) - L (v - θ (r v))) =
      v - θ (r v) - L (v - θ (r v))
    have hL : ∀ a, L (L a) = L a := hr.fderiv_retr_idem hθ _
    rw [map_sub L _ (L _), hL, sub_self, sub_zero]
  · obtain ⟨y, hy, rfl⟩ := hzero v hv h0
    have hTy := hy.2.1
    have hyO := hr.apply_mem y
    have haO : average σ (θ y) ∈ O := by rwa [hθσ y hTy]
    have hR0 : R (θ y) = θ y := congrArg θ (hr.retr_apply y)
    have hB0 : B (θ y) = θ y := congrArg θ (hbase y hTy)
    let N : V →L[ℝ] V := normalProj σ R (θ y)
    let D : V →L[ℝ] V := fderiv ℝ R (θ y)
    let D₁ : V →L[ℝ] V := fderiv ℝ (s ∘ r) (θ y)
    have hNN : ∀ a, N (N a) = N a := hr.normalProj_idem hθ hθT hσ hTy
    have hDD : ∀ a, D (D a) = D a := hr.fderiv_retr_idem hθ y
    have hDσ : ∀ a, D (σ a) = σ (D a) := hr.fderiv_retr_invol hθ hθT hTy
    have hNi : ∀ a, D (N a) = N a ∧ σ (N a) = -N a := fun a =>
      (hr.normalProj_eq_iff hθ hθT hσ hTy).1 (hNN a)
    -- the derivative of the section
    have hR1 : HasFDerivAt R D (θ y) := ((hRs _ hyO).differentiableAt (by simp)).hasFDerivAt
    have hB1 : HasFDerivAt B (D.comp (average σ)) (θ y) := by
      have h1 : HasFDerivAt R D (average σ (θ y)) := by rwa [hθσ y hTy]
      exact h1.comp (θ y) (average σ).hasFDerivAt
    have hs1 : HasFDerivAt (fun v => s (r (average σ v))) (D₁.comp (average σ)) (θ y) := by
      have h1 : HasFDerivAt (s ∘ r) D₁ (average σ (θ y)) := by
        rw [hθσ y hTy]
        exact ((hr.contDiffAt_comp hs hyO).differentiableAt (by simp)).hasFDerivAt
      exact h1.comp (θ y) (average σ).hasFDerivAt
    have hN1 : DifferentiableAt ℝ (fun v => normalProj σ R (B v)) (θ y) :=
      ((contDiffAt_normalProj σ (hRs _ (hBO _))).comp (θ y) (hBs _ haO)).differentiableAt (by simp)
    have hD1 : DifferentiableAt ℝ (fun v => fderiv ℝ R (B v)) (θ y) :=
      (((hRs _ (hBO _)).fderiv_right (m := ∞) (by simp)).comp (θ y) (hBs _ haO)).differentiableAt
        (by simp)
    have h1 := hN1.hasFDerivAt.clm_apply (hR1.sub hB1)
    have h2 := (hasFDerivAt_id (θ y)).sub hR1
    have h3 := h2.sub (hD1.hasFDerivAt.clm_apply h2)
    have hS : HasFDerivAt (normalSection I σ θ r η) _ (θ y) := hs1.prodMk (h1.prodMk h3)
    have hSa : ∀ a, fderiv ℝ (normalSection I σ θ r η) (θ y) a =
        (D₁ (average σ a), N (D a - D (average σ a)), (a - D a) - D (a - D a)) := fun a => by
      rw [hS.fderiv]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change (normalProj σ R (B (θ y))) (D a - D (average σ a)) +
          (fderiv ℝ (fun v => normalProj σ R (B v)) (θ y) a) (R (θ y) - B (θ y)) = _
        rw [hR0, hB0, sub_self, map_zero, add_zero]
      · change (a - D a) - ((fderiv ℝ R (B (θ y))) (a - D a) +
          (fderiv ℝ (fun v => fderiv ℝ R (B v)) (θ y) a) (θ y - R (θ y))) = _
        rw [hR0, hB0, sub_self, map_zero, add_zero]
    -- a preimage of `z`
    obtain ⟨u, hu, huz⟩ := (hr.normalProj_eq_iff_exists hθ hθT hσ hsm hθi hTy).1 (hNN z.1)
    obtain ⟨w, hw, hwu⟩ := ht y hy.1 u hu
    let b : V := mvfderiv I θ y w
    have hb1 : D b = b := hr.fderiv_retr_mvfderiv hθ y w
    have hb2 : σ b = b := (mvfderiv_mfderiv_invol hsm hθ hθT hTy w).symm.trans
      (congrArg (mvfderiv I θ y) hw)
    have hb3 : D₁ b = N z.1 := by
      refine (hr.fderiv_comp_apply hs hθ y w).trans ?_
      refine (mvfderiv_directional (hθ y) (hη.contMDiff y) hy.1.2 w).trans ?_
      rw [hwu]
      exact huz
    let n : V := z.2.2 - D z.2.2
    have hn1 : D n = 0 := by
      change D (z.2.2 - D z.2.2) = 0
      rw [map_sub, hDD, sub_self]
    have hn2 : D (average σ n) = 0 := by
      rw [average_apply, map_smul, map_add, hDσ, hn1, map_zero, add_zero, smul_zero]
    have hn3 : D₁ (average σ n) = 0 := by
      refine hr.fderiv_comp_normal hs fun u => ?_
      rw [← hr.fderiv_retr_mvfderiv hθ y u, ← hr.inner_fderiv hθ]
      exact (congrArg (fun a => ⟪a, mvfderiv I θ y u⟫_ℝ) hn2).trans (inner_zero_left _)
    have ha : average σ (b + N z.2.1 + n) = b + average σ n := by
      rw [map_add, map_add, average_of_eq hb2, average_of_eq_neg (hNi _).2, add_zero]
    refine ⟨b + N z.2.1 + n, ?_⟩
    rw [hSa, ha]
    have h4 : D₁ (b + average σ n) = N z.1 := by rw [map_add, hb3, hn3, add_zero]
    have h5 : D (b + N z.2.1 + n) = b + N z.2.1 := by
      rw [map_add, map_add, hb1, (hNi _).1, hn1, add_zero]
    have h6 : D (b + average σ n) = b := by rw [map_add, hb1, hn2, add_zero]
    rw [h4, h5, h6, add_sub_cancel_left, add_sub_cancel_left, hn1, sub_zero]
    change normalBundle σ R (B (θ y)) _ = normalBundle σ R (B (θ y)) _
    rw [hB0, normalBundle_apply, normalBundle_apply]
    change (N (N z.1), N (N (N z.2.1)), n - D n) = (N z.1, N z.2.1, z.2.2 - D z.2.2)
    rw [hNN, hNN, hNN, hn1, sub_zero]
  · rintro ⟨y, hy, rfl⟩
    exact hYm y hy
  · obtain ⟨y, hy, rfl⟩ := hzero v h.1 h.2
    exact ⟨y, hU₀Y y hy h.1.1.1, rfl⟩

end TopComb.NormalFieldCuts
