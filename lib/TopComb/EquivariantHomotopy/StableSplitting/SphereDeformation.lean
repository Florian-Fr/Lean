module

public import TopComb.EquivariantHomotopy.StableTheory.OrbitCollapse

/-!
# Deformations of representation spheres which send given subspaces to infinity

Let a finite group `W` act linearly on a finite dimensional real vector space `E`, let `w₀ ≠ 0` be
a fixed vector, and let `Aᵢ` be finitely many subspaces which do not contain `w₀` and whose union
is invariant. Then the identity of the sphere `S^E` is homotopic, through pointed `W`-maps, to a
map which sends all subspaces `Aᵢ` to `∞` (`TopComb.exists_sphereDeformation`): the vectors near
`⋃ Aᵢ` are moved in the direction `w₀`, the nearer the farther.

The deformation is used with the subspaces `V^J` of a representation `V` of a finite group `G`,
where `w₀` is fixed by the normalizer of a subgroup `H` but not by `J`. It makes a homotopy
constant at the points with isotropy group `J`; see the proof of the splitting theorem of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II(7.7).
-/

@[expose] public section

noncomputable section

open Set Topology Filter unitInterval OnePoint

namespace TopComb

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : E → ℝ) (w₀ : E)

/-- The denominator `max (t d(v)) (1 - t)` of the deformation. -/
def shiftScale (t : I) (v : E) : ℝ := max (t * d v) (1 - t)

/-- The deformation `(t, v) ↦ v + (t / max (t d(v)) (1 - t)) w₀` of `S^E`, with value `∞` where the
denominator is zero. -/
def sphereShift (p : I × OnePoint E) : OnePoint E :=
  p.2.elim ∞ fun v ↦ if shiftScale d p.1 v = 0 then ∞ else
    ((v + ((p.1 : ℝ) / shiftScale d p.1 v) • w₀ : E) : OnePoint E)

variable {d w₀}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The denominator is not negative. -/
theorem shiftScale_nonneg (t : I) (v : E) : 0 ≤ shiftScale d t v :=
  (sub_nonneg.2 t.2.2).trans (le_max_right _ _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The denominator vanishes only at `(1, v)` with `d v = 0`. -/
theorem shiftScale_eq_zero {t : I} {v : E} (hd : ∀ v, 0 ≤ d v) (h : shiftScale d t v = 0) :
    t = 1 ∧ d v = 0 := by
  have h1 : (1 : ℝ) - t ≤ 0 := h ▸ le_max_right _ _
  have h2 : (t : ℝ) * d v ≤ 0 := h ▸ le_max_left _ _
  have h3 : (t : ℝ) = 1 := le_antisymm t.2.2 (by linarith)
  exact ⟨Subtype.ext h3, le_antisymm (by simpa [h3] using h2) (hd v)⟩

/-- The finite values of the deformation. -/
theorem sphereShift_coe_eq {t : I} {v x : E} (h : sphereShift d w₀ (t, (v : OnePoint E)) = x) :
    shiftScale d t v ≠ 0 ∧ v + ((t : ℝ) / shiftScale d t v) • w₀ = x := by
  change (if shiftScale d t v = 0 then ∞ else
    ((v + ((t : ℝ) / shiftScale d t v) • w₀ : E) : OnePoint E)) = x at h
  split_ifs at h with h0
  · exact absurd h (OnePoint.infty_ne_coe x)
  · exact ⟨h0, OnePoint.coe_injective h⟩

variable [FiniteDimensional ℝ E]

/-- The deformation `sphereShift` is continuous if near the zeros of `d`, in the direction of `w₀`,
the norm is bounded below. -/
theorem continuous_sphereShift (hdc : Continuous d) (hd : ∀ v, 0 ≤ d v) (hw₀ : w₀ ≠ 0) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hdist : ∀ v, d v < 1 → ∃ a, ‖v - a‖ < 1 ∧
      ∀ μ : ℝ, c * ‖a‖ ≤ ‖a + μ • w₀‖) :
    Continuous (sphereShift d w₀) := by
  have hs : Continuous fun p : I × E ↦ shiftScale d p.1 p.2 := by
    unfold shiftScale
    fun_prop
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ ↦ ?_
  cases x with
  | infty =>
    refine tendsto_infty_of_norm fun R ↦ ?_
    set R' : ℝ := (R + c + 1 + ‖w₀‖) / c
    have hU : IsOpen (((↑) : E → OnePoint E) '' Metric.closedBall (0 : E) R')ᶜ :=
      OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [(hU.preimage (continuous_snd (X := I))).mem_nhds
      (show (t, (∞ : OnePoint E)) ∈ _ from OnePoint.infty_notMem_image_coe)] with ⟨s, x⟩ hx w hw
    cases x with
    | infty => exact absurd hw (OnePoint.infty_ne_coe w)
    | coe v =>
      obtain ⟨h0, rfl⟩ := sphereShift_coe_eq hw
      have h2 : R' < ‖v‖ := not_le.1 fun h ↦ hx ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
      have h3 : R + c + 1 + ‖w₀‖ < c * ‖v‖ := by
        rw [mul_comm]
        exact (div_lt_iff₀ hc).1 h2
      set μ : ℝ := (s : ℝ) / shiftScale d s v
      by_cases h1 : d v < 1
      · obtain ⟨a, ha, haμ⟩ := hdist v h1
        have h4 : ‖a + μ • w₀‖ ≤ ‖v + μ • w₀‖ + ‖v - a‖ := by
          have : a + μ • w₀ = (v + μ • w₀) - (v - a) := by abel
          rw [this]
          exact norm_sub_le _ _
        have h5 : ‖v‖ ≤ ‖v - a‖ + ‖a‖ := by simpa using norm_add_le (v - a) a
        have h6 := haμ μ
        have h7 := norm_nonneg w₀
        nlinarith
      · have h4 : μ ≤ 1 := by
          refine div_le_one_of_le₀ ?_ (shiftScale_nonneg s v)
          exact (le_mul_of_one_le_right s.2.1 (not_lt.1 h1)).trans (le_max_left _ _)
        have h5 : 0 ≤ μ := div_nonneg s.2.1 (shiftScale_nonneg s v)
        have h6 : ‖μ • w₀‖ ≤ ‖w₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg h5]
          exact mul_le_of_le_one_left (norm_nonneg _) h4
        have h7 : ‖v‖ ≤ ‖v + μ • w₀‖ + ‖μ • w₀‖ := by
          simpa using norm_sub_le (v + μ • w₀) (μ • w₀)
        have h8 : c * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hc1
        linarith
  | coe v =>
    have he : IsOpenEmbedding (Prod.map id (↑) : I × E → I × OnePoint E) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (he.continuousAt_iff (x := (t, v))).1 ?_
    by_cases h0 : shiftScale d t v = 0
    · obtain ⟨ht, -⟩ := shiftScale_eq_zero hd h0
      have h1 : sphereShift d w₀ (t, (v : OnePoint E)) = ∞ := ite_eq_left h0
      change Tendsto _ _ (𝓝 (sphereShift d w₀ (t, (v : OnePoint E))))
      rw [h1]
      refine tendsto_infty_of_norm fun R ↦ ?_
      have hw : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
      -- near `(1, v)` the denominator is small and the numerator is near `1`
      have e1 : ∀ᶠ p : I × E in 𝓝 (t, v), ‖p.2‖ < ‖v‖ + 1 :=
        (continuous_snd.norm).continuousAt.eventually_lt_const (lt_add_one _)
      have e2 : ∀ᶠ p : I × E in 𝓝 (t, v), (1 / 2 : ℝ) < p.1 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_const_lt
          (show (1 / 2 : ℝ) < (t : ℝ) by rw [ht]; norm_num)
      set M : ℝ := |R| + ‖v‖ + 1
      have hM : 0 < M := by positivity
      have e3 : ∀ᶠ p : I × E in 𝓝 (t, v), shiftScale d p.1 p.2 < ‖w₀‖ / (2 * M) :=
        hs.continuousAt.eventually_lt_const (h0.trans_lt (by positivity))
      filter_upwards [e1, e2, e3] with ⟨s, u⟩ h1 h2 h3 w hw'
      obtain ⟨h5, rfl⟩ := sphereShift_coe_eq hw'
      have h6 : 0 < shiftScale d s u := lt_of_le_of_ne (shiftScale_nonneg s u) (Ne.symm h5)
      have h7 : M < (s : ℝ) / shiftScale d s u * ‖w₀‖ := by
        rw [lt_div_iff₀ (by positivity)] at h3
        rw [div_mul_eq_mul_div, lt_div_iff₀ h6]
        nlinarith
      have h8 : ‖((s : ℝ) / shiftScale d s u) • w₀‖ = (s : ℝ) / shiftScale d s u * ‖w₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg s.2.1 h6.le)]
      have h9 := norm_sub_le (u + ((s : ℝ) / shiftScale d s u) • w₀) u
      rw [add_sub_cancel_left, h8] at h9
      have h10 := le_abs_self R
      dsimp only at h1
      change R < ‖u + ((s : ℝ) / shiftScale d s u) • w₀‖
      linarith
    · have h1 : ∀ᶠ p : I × E in 𝓝 (t, v), shiftScale d p.1 p.2 ≠ 0 :=
        hs.continuousAt.eventually_ne h0
      have h2 : ContinuousAt (fun p : I × E ↦
          ((p.2 + ((p.1 : ℝ) / shiftScale d p.1 p.2) • w₀ : E) : OnePoint E)) (t, v) := by
        refine OnePoint.continuous_coe.continuousAt.comp (continuousAt_snd.add
          (ContinuousAt.smul (ContinuousAt.div ?_ hs.continuousAt h0) continuousAt_const))
        exact (continuous_subtype_val.comp continuous_fst).continuousAt
      refine h2.congr ?_
      filter_upwards [h1] with p hp
      exact (ite_eq_right hp).symm

end Shift

/-- **Deformation of a representation sphere.** Let a finite group `W` act linearly on `E`, let
`w₀` be a fixed vector and let `Aᵢ` be finitely many subspaces not containing `w₀`, with
`W`-invariant union. Then there is a homotopy of pointed `W`-maps `S^E → S^E` from the identity to a
map which sends all `Aᵢ` to `∞`. -/
theorem exists_sphereDeformation {W : Type*} [Group W] [Finite W] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction W E]
    [SMulCommClass W ℝ E] [ContinuousConstSMul W E] {ι : Type*} [Finite ι] [Nonempty ι]
    (A : ι → Submodule ℝ E) (w₀ : E) (hw₀ : ∀ γ : W, γ • w₀ = w₀) (hA : ∀ i, w₀ ∉ A i)
    (hinv : ∀ (γ : W) i, ∀ a ∈ A i, ∃ j, γ • a ∈ A j) :
    ∃ F : C(I × OnePoint E, OnePoint E), (∀ x, F (0, x) = x) ∧ (∀ t, F (t, ∞) = ∞) ∧
      (∀ t (γ : W) x, F (t, γ • x) = γ • F (t, x)) ∧
      ∀ i, ∀ a ∈ A i, F (1, (a : OnePoint E)) = ∞ := by
  classical
  cases nonempty_fintype W
  let Z : Set E := ⋃ i, (A i : Set E)
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun i ↦ (A i).isClosed_of_finiteDimensional
  have hZn : Z.Nonempty := ⟨0, mem_iUnion.2 ⟨Classical.arbitrary ι, (A _).zero_mem⟩⟩
  have hZi : ∀ γ : W, ∀ a ∈ Z, γ • a ∈ Z := fun γ a ha ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    exact mem_iUnion.2 (hinv γ i a hi)
  let d : E → ℝ := fun v ↦ ∑ γ : W, Metric.infDist (γ • v) Z
  have hdc : Continuous d := continuous_finsetSum _ fun γ _ ↦
    (Metric.continuous_infDist_pt Z).comp (continuous_const_smul γ)
  have hd : ∀ v, 0 ≤ d v := fun v ↦ Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg
  have hdZ : ∀ v ∈ Z, d v = 0 := fun v hv ↦ Finset.sum_eq_zero fun γ _ ↦
    Metric.infDist_zero_of_mem (hZi γ v hv)
  have hdi : ∀ (γ : W) v, d (γ • v) = d v := fun γ v ↦ by
    refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun δ ↦ ?_
    rw [Equiv.coe_mulRight, mul_smul]
  have hK : ∀ i, ∃ K : ℝ, 0 < K ∧ ∀ a ∈ A i, ∀ μ : ℝ, ‖a‖ ≤ K * ‖a + μ • w₀‖ := fun i ↦ by
    let L : (A i × ℝ) →ₗ[ℝ] E := (A i).subtype.coprod (LinearMap.toSpanSingleton ℝ E w₀)
    have hL : LinearMap.ker L = ⊥ := by
      refine (LinearMap.ker_eq_bot'.2 ?_)
      rintro ⟨a, μ⟩ h
      change (a : E) + μ • w₀ = 0 at h
      have hμ : μ = 0 := by
        by_contra hμ
        refine hA i ?_
        have h1 : w₀ = -(μ⁻¹ • (a : E)) := by
          rw [eq_neg_iff_add_eq_zero, ← smul_right_injective E hμ |>.eq_iff, smul_add,
            smul_inv_smul₀ hμ, smul_zero, add_comm, h]
        rw [h1]
        exact (A i).neg_mem ((A i).smul_mem _ a.2)
      subst hμ
      rw [zero_smul, add_zero] at h
      exact Prod.ext (Subtype.ext h) rfl
    obtain ⟨K, hK, hKL⟩ := L.exists_antilipschitzWith hL
    refine ⟨K, hK, fun a ha μ ↦ ?_⟩
    have h := hKL.le_mul_norm_sub (⟨a, ha⟩, μ) 0
    rw [map_zero, add_zero, add_zero, norm_neg, norm_neg] at h
    exact (le_max_left _ _).trans h
  choose K hK0 hK using hK
  cases nonempty_fintype ι
  let M : ℝ := 1 + ∑ i, K i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (hK0 i).le)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hKM : ∀ i, K i ≤ M := fun i ↦
    (Finset.single_le_sum (fun i _ ↦ (hK0 i).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hw : w₀ ≠ 0 := fun h ↦ hA (Classical.arbitrary ι) (h ▸ (A _).zero_mem)
  have hF := continuous_sphereShift hdc hd hw (inv_pos.2 hM0) (inv_le_one_of_one_le₀ hM)
    (fun v hv ↦ by
      have h1 : Metric.infDist v Z < 1 := by
        refine lt_of_le_of_lt ?_ hv
        have := Finset.single_le_sum (f := fun γ : W ↦ Metric.infDist (γ • v) Z)
          (fun _ _ ↦ Metric.infDist_nonneg) (Finset.mem_univ 1)
        simpa only [one_smul] using this
      obtain ⟨a, ha, hva⟩ := (Metric.infDist_lt_iff hZn).1 h1
      obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      refine ⟨a, by rwa [← dist_eq_norm], fun μ ↦ ?_⟩
      rw [inv_mul_le_iff₀ hM0]
      exact (hK i a hi μ).trans (mul_le_mul_of_nonneg_right (hKM i) (norm_nonneg _)))
  refine ⟨⟨_, hF⟩, fun x ↦ ?_, fun t ↦ rfl, fun t γ x ↦ ?_, fun i a ha ↦ ?_⟩
  · cases x with
    | infty => rfl
    | coe v =>
      have h : shiftScale d 0 v = 1 := by simp [shiftScale]
      change (if shiftScale d 0 v = 0 then ∞ else
        ((v + (((0 : I) : ℝ) / shiftScale d 0 v) • w₀ : E) : OnePoint E)) = v
      rw [h, ite_eq_right one_ne_zero, Icc.coe_zero, zero_div, zero_smul, add_zero]
  · cases x with
    | infty => rfl
    | coe v =>
      have h : shiftScale d t (γ • v) = shiftScale d t v := by rw [shiftScale, hdi, shiftScale]
      change (if shiftScale d t (γ • v) = 0 then ∞ else
        ((γ • v + ((t : ℝ) / shiftScale d t (γ • v)) • w₀ : E) : OnePoint E)) =
        γ • (if shiftScale d t v = 0 then ∞ else
          ((v + ((t : ℝ) / shiftScale d t v) • w₀ : E) : OnePoint E))
      rw [h]
      split_ifs
      · rfl
      · rw [onePoint_smul_coe, smul_add, smul_comm, hw₀]
  · refine ite_eq_left ?_
    change max (((1 : I) : ℝ) * d a) (1 - ((1 : I) : ℝ)) = 0
    rw [hdZ a (mem_iUnion.2 ⟨i, ha⟩), mul_zero, Icc.coe_one, sub_self, max_self]

end TopComb
