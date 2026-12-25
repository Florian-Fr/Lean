module

public import TopComb.TransformationGroups.SphereInvolutions.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Cutoff
public import TauCeti.Analysis.Matrix.PositiveDeterminant
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Equivariant germs and compactly supported diffeomorphisms

Let `S` be a linear isometry of a euclidean space `E`. A germ at `0` that fixes `0` and commutes
with `S` is *realized* if it is the germ of a diffeomorphism of `E` with compact support that
commutes with `S` (`TopComb.RealizesGerm`).

* `TopComb.realizesGerm_of_fderiv_eq_id`: germs with derivative the identity are realized;
* `TopComb.realizesGerm_linInvolution`: for the linear involution of `ℝⁿ` that fixes the first `k`
  coordinates, a germ is realized if its derivative preserves the orientations of `ℝⁿ` and `ℝᵏ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : E ≃ₗᵢ[ℝ] E)

/-- **Realized germs.** The germ of `g` at `0` is the germ of a diffeomorphism that commutes with
`S` and is the identity outside a ball. -/
def RealizesGerm (g : E → E) : Prop :=
  ∃ φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ v, φ (S v) = S (φ v)) ∧ (∃ R, ∀ v, R ≤ ‖v‖ → φ v = v) ∧
    ⇑φ =ᶠ[𝓝 0] g

variable {S}

theorem RealizesGerm.id : RealizesGerm S (fun v => v) :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, ⟨0, fun _ _ => rfl⟩, .rfl⟩

theorem RealizesGerm.congr {g g' : E → E} (h : RealizesGerm S g) (hg : g =ᶠ[𝓝 0] g') :
    RealizesGerm S g' := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨φ, h1, h2, h3.trans hg⟩

theorem RealizesGerm.comp {g₁ g₂ : E → E} (h₁ : RealizesGerm S g₁) (h₂ : RealizesGerm S g₂)
    (h : g₂ 0 = 0) : RealizesGerm S (g₁ ∘ g₂) := by
  obtain ⟨φ₁, h1, ⟨R₁, h2⟩, h3⟩ := h₁
  obtain ⟨φ₂, h1', ⟨R₂, h2'⟩, h3'⟩ := h₂
  refine ⟨φ₂.trans φ₁, fun v => ?_, ⟨max R₁ R₂, fun v hv => ?_⟩, ?_⟩
  · exact (congrArg φ₁ (h1' v)).trans (h1 _)
  · exact (congrArg φ₁ (h2' v (le_of_max_le_right hv))).trans (h2 v (le_of_max_le_left hv))
  · have h4 : Tendsto φ₂ (𝓝 0) (𝓝 0) := by
      have h5 : φ₂ 0 = 0 := h3'.eq_of_nhds.trans h
      simpa only [ContinuousAt, h5] using φ₂.continuous.continuousAt (x := (0 : E))
    filter_upwards [h4.eventually h3, h3'] with v h5 h6
    exact h5.trans (congrArg g₁ h6)

/-- Conjugation of an equivariant diffeomorphism by a scaling. -/
theorem exists_diffeomorph_conj_smul (φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (h : ∀ v, φ (S v) = S (φ v))
    {r : ℝ} (hr : r ≠ 0) : ∃ φ' : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ v, φ' (S v) = S (φ' v)) ∧
      ∀ v, φ' v = r • φ (r⁻¹ • v) := by
  let c : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)).toDiffeomorph
  have h1 : ∀ v, (c.symm.trans φ).trans c v = r • φ (r⁻¹ • v) := fun _ => rfl
  refine ⟨(c.symm.trans φ).trans c, fun v => ?_, h1⟩
  rw [h1, h1, ← map_smul S, h, ← map_smul S]

/-- A smooth cutoff function that is invariant under linear isometries. -/
def radialCutoff (v : E) : ℝ := Real.smoothTransition (2 - ‖v‖ ^ 2)

theorem contDiff_radialCutoff : ContDiff ℝ ∞ (radialCutoff (E := E)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

omit [InnerProductSpace ℝ E] in
theorem radialCutoff_eq_one {v : E} (hv : ‖v‖ ≤ 1) : radialCutoff v = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg v])

omit [InnerProductSpace ℝ E] in
theorem radialCutoff_eq_zero {v : E} (hv : 2 ≤ ‖v‖) : radialCutoff v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg v])

omit [InnerProductSpace ℝ E] in
theorem tsupport_radialCutoff_subset : tsupport (radialCutoff (E := E)) ⊆ closedBall 0 2 :=
  closure_minimal (fun v hv => by
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hv (radialCutoff_eq_zero h.le)) isClosed_closedBall

variable [FiniteDimensional ℝ E]

/-- **Small equivariant perturbations of the identity.** A family of maps that commute with `S` and
that converges to the identity in the `C¹` sense near the ball of radius `2` consists eventually of
maps that agree on the unit ball with an equivariant diffeomorphism of compact support. -/
theorem eventually_exists_equivariant_diffeomorph {ι : Type*} {l : Filter ι} {f : ι → E → E}
    (hf : ∀ᶠ i in l, ∀ x ∈ closedBall (0 : E) 2, ContDiffAt ℝ ∞ (f i) x)
    (hS : ∀ᶠ i in l, ∀ x ∈ closedBall (0 : E) 2, f i (S x) = S (f i x))
    (h0 : TendstoUniformlyOn f id l (closedBall 0 2))
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fun _ => ContinuousLinearMap.id ℝ E) l
      (closedBall 0 2)) :
    ∀ᶠ i in l, ∃ φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ v, φ (S v) = S (φ v)) ∧
      (∀ v, 2 < ‖v‖ → φ v = v) ∧ ∀ v, ‖v‖ ≤ 1 → φ v = f i v := by
  have hsub := tsupport_radialCutoff_subset (E := E)
  have key := contDiff_radialCutoff (E := E).eventually_exists_cutoff_diffeomorph_of_contDiffAt
    ((isCompact_closedBall (0 : E) 2).of_isClosed_subset isClosed_closure hsub) (by simp)
    (hf.mono fun i hi x hx => hi x (hsub hx)) (h0.mono hsub) (h1.mono hsub)
  filter_upwards [key, hS] with i ⟨φ, h2, h3, h4⟩ hi
  refine ⟨φ, fun v => ?_, fun v hv => h4 v fun h => ?_, fun v hv => h3 v (radialCutoff_eq_one hv)⟩
  · have hχ : radialCutoff (S v) = radialCutoff v := by simp [radialCutoff]
    rw [h2, h2, hχ, map_add, map_smul, map_sub]
    by_cases hv : ‖v‖ ≤ 2
    · rw [hi v (mem_closedBall_zero_iff.2 hv)]
    · rw [radialCutoff_eq_zero (not_le.1 hv).le]
      simp
  · exact absurd (mem_closedBall_zero_iff.1 (hsub h)) (not_le.2 hv)

/-- **Germs with derivative the identity are realized.** -/
theorem realizesGerm_of_fderiv_eq_id {g : E → E} (hg : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ g v)
    (h0 : g 0 = 0) (hd : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E)
    (hS : ∀ᶠ v in 𝓝 0, g (S v) = S (g v)) : RealizesGerm S g := by
  let f : ℝ → E → E := fun r v => r⁻¹ • g (r • v)
  -- Points of the ball of radius `2` are contracted into small balls.
  have hsmall : ∀ {p : E → Prop}, (∀ᶠ v in 𝓝 0, p v) →
      ∀ᶠ r : ℝ in 𝓝[≠] 0, ∀ x ∈ closedBall (0 : E) 2, p (r • x) := fun {p} hp => by
    obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff_ball.1 hp
    have : ∀ᶠ r : ℝ in 𝓝 0, |r| < ε / 2 :=
      (continuous_abs.tendsto' 0 0 abs_zero).eventually_lt_const (by positivity)
    filter_upwards [nhdsWithin_le_nhds this] with r hr x hx
    refine hp _ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have := mem_closedBall_zero_iff.1 hx
    nlinarith [abs_nonneg r, norm_nonneg x]
  have hne : ∀ᶠ r : ℝ in 𝓝[≠] 0, r ≠ 0 := self_mem_nhdsWithin
  have hD : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 :=
    hd ▸ (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hfd : ∀ᶠ r : ℝ in 𝓝[≠] 0, ∀ x ∈ closedBall (0 : E) 2,
      fderiv ℝ (f r) x = fderiv ℝ g (r • x) := by
    filter_upwards [hsmall hg, hne] with r hr hr0 x hx
    have h1 := ((hr x hx).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun v : E => r • v) (r • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul r
    refine ((h1.comp x h2).const_smul r⁻¹).fderiv.trans ?_
    ext v
    simp [smul_smul, hr0]
  have key := eventually_exists_equivariant_diffeomorph (S := S) (f := f) (l := 𝓝[≠] (0 : ℝ))
    (by
      filter_upwards [hsmall hg] with r hr x hx
      exact contDiffAt_const.smul ((hr x hx).comp x (contDiffAt_const.smul contDiffAt_id)))
    (by
      filter_upwards [hsmall hS] with r hr x hx
      change r⁻¹ • g (r • S x) = S (r⁻¹ • g (r • x))
      rw [← map_smul, hr x hx, ← map_smul])
    (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD).def (show 0 < ε / 4 by positivity)
      filter_upwards [hsmall h1, hne] with r hr hr0 x hx
      have h2 := hr x hx
      simp only [zero_add, h0, sub_zero, ContinuousLinearMap.id_apply] at h2
      have h3 : f r x - x = r⁻¹ • (g (r • x) - r • x) := by
        simp [f, smul_sub, smul_smul, hr0]
      rw [dist_comm, dist_eq_norm, id, h3, norm_smul, norm_inv]
      rw [norm_smul] at h2
      have h4 := mem_closedBall_zero_iff.1 hx
      have h5 : 0 < ‖r‖ := norm_pos_iff.2 hr0
      rw [inv_mul_lt_iff₀ h5]
      nlinarith [mul_le_mul_of_nonneg_left h4 h5.le])
    (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h1 : ContinuousAt (fderiv ℝ g) 0 :=
        (hg.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
      have h2 := hsmall (Metric.tendsto_nhds.1 h1 ε hε)
      filter_upwards [h2, hfd] with r hr hr' x hx
      rw [hr' x hx, dist_comm, ← hd]
      exact hr x hx)
  obtain ⟨r, ⟨φ, h1, h2, h3⟩, hr⟩ := (key.and hne).exists
  -- Rescaling.
  obtain ⟨φ', h1', h2'⟩ := exists_diffeomorph_conj_smul φ h1 hr
  refine ⟨φ', h1', ⟨2 * ‖r‖ + 1, fun v hv => ?_⟩, ?_⟩
  · have h4 : 0 < ‖r‖ := norm_pos_iff.2 hr
    rw [h2', h2, smul_smul, mul_inv_cancel₀ hr, one_smul]
    rw [norm_smul, norm_inv, ← div_eq_inv_mul, lt_div_iff₀ h4]
    linarith
  · have h4 : ∀ᶠ v : E in 𝓝 0, ‖r⁻¹ • v‖ < 1 :=
      ((continuous_const_smul r⁻¹).norm.tendsto' 0 0 (by simp)).eventually_lt_const one_pos
    filter_upwards [h4] with v hv
    rw [h2', h3 _ hv.le]
    simp [f, smul_smul, hr]

/-- Linear maps near the identity that commute with `S` are realized. -/
theorem eventually_realizesGerm_linear :
    ∀ᶠ M : E →L[ℝ] E in 𝓝 (ContinuousLinearMap.id ℝ E), (∀ v, M (S v) = S (M v)) →
      RealizesGerm S M := by
  have key := eventually_exists_equivariant_diffeomorph (S := S)
    (f := fun (M : E →L[ℝ] E) (v : E) => M v)
    (l := 𝓝 (ContinuousLinearMap.id ℝ E) ⊓ 𝓟 {M | ∀ v, M (S v) = S (M v)})
    (.of_forall fun M x _ => M.contDiff.contDiffAt)
    (eventually_inf_principal.2 (.of_forall fun M hM x _ => hM x))
    (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [mem_inf_of_left (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))]
        with M hM x hx
      rw [dist_comm, dist_eq_norm]
      have h1 := (M - ContinuousLinearMap.id ℝ E).le_opNorm x
      rw [mem_ball_iff_norm] at hM
      have h2 := mem_closedBall_zero_iff.1 hx
      refine lt_of_le_of_lt h1 ?_
      nlinarith [norm_nonneg x, norm_nonneg (M - ContinuousLinearMap.id ℝ E)])
    (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [mem_inf_of_left (Metric.ball_mem_nhds _ hε)] with M hM x hx
      rw [M.fderiv, dist_comm]
      exact hM)
  rw [eventually_inf_principal] at key
  filter_upwards [key] with M hM hMS
  obtain ⟨φ, h1, h2, h3⟩ := hM hMS
  refine ⟨φ, h1, ⟨3, fun v hv => h2 v (by linarith)⟩, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos] with v hv
  exact h3 v (mem_closedBall_zero_iff.1 hv)

/-- **Linear maps joined to the identity** through invertible linear maps that commute with `S` are
realized. -/
theorem realizesGerm_of_path {γ : ℝ → E →L[ℝ] E} (hγ : Continuous γ)
    (h0 : γ 0 = ContinuousLinearMap.id ℝ E) (hu : ∀ t, IsUnit (γ t))
    (hS : ∀ t v, γ t (S v) = S (γ t v)) : RealizesGerm S (γ 1) := by
  have hloc : IsLocallyConstant fun t => RealizesGerm S (γ t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      have hinv : ContinuousAt (fun s => Ring.inverse (γ s)) t := by
        obtain ⟨u, hu⟩ := hu t
        exact ContinuousAt.comp (g := Ring.inverse) (hu ▸ NormedRing.inverse_continuousAt u)
          hγ.continuousAt
      have hSi : ∀ s v, Ring.inverse (γ s) (S v) = S (Ring.inverse (γ s) v) := fun s v => by
        have h1 : ∀ w, γ s (Ring.inverse (γ s) w) = w := fun w =>
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu s)) w
        have h2 : ∀ w, Ring.inverse (γ s) (γ s w) = w := fun w =>
          DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu s)) w
        rw [← h2 (S (Ring.inverse (γ s) v)), hS, h1]
      have h1 : Tendsto (fun s => γ s * Ring.inverse (γ t)) (𝓝 t)
          (𝓝 (ContinuousLinearMap.id ℝ E)) :=
        (hγ.mul continuous_const).tendsto' _ _ (Ring.mul_inverse_cancel _ (hu t))
      have h2 : Tendsto (fun s => γ t * Ring.inverse (γ s)) (𝓝 t)
          (𝓝 (ContinuousLinearMap.id ℝ E)) := by
        have : Tendsto (fun s => γ t * Ring.inverse (γ s)) (𝓝 t) (𝓝 (γ t * Ring.inverse (γ t))) :=
          tendsto_const_nhds.mul hinv
        rwa [Ring.mul_inverse_cancel _ (hu t)] at this
      have key : ∀ a b, RealizesGerm S (γ a * Ring.inverse (γ b) : E →L[ℝ] E) →
          RealizesGerm S (γ b) → RealizesGerm S (γ a) := fun a b h h' => by
        refine (h.comp h' (map_zero _)).congr (.of_forall fun v => ?_)
        exact congrArg (γ a) (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu b)) v)
      filter_upwards [h1.eventually (eventually_realizesGerm_linear (S := S)),
        h2.eventually (eventually_realizesGerm_linear (S := S))] with s h3 h4
      have h5 : ∀ a b v, (γ a * Ring.inverse (γ b)) (S v) = S ((γ a * Ring.inverse (γ b)) v) :=
        fun a b v => by simp only [mul_apply_eq_comp, hSi, hS]
      exact propext ⟨key t s (h4 (h5 t s)), key s t (h3 (h5 s t))⟩
  have h : RealizesGerm S (γ 1) = RealizesGerm S (γ 0) := hloc.apply_eq_of_preconnectedSpace 1 0
  rw [h, h0]
  exact .id

open scoped Matrix.Norms.Elementwise in
/-- A matrix that commutes with the linear involution is joined to `1` by invertible matrices that
commute with it, if the determinants of the matrix and of its upper left block are positive. -/
theorem exists_matrix_path {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h0 : ∀ i j : Fin n, ¬((i : ℕ) < k ↔ (j : ℕ) < k) → A i j = 0) (hn : 0 < A.det)
    (hk : 0 < (A.toSquareBlockProp fun i => (i : ℕ) < k).det) :
    ∃ γ : ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = A ∧
      (∀ t, IsUnit (γ t)) ∧ ∀ t (i j : Fin n), ¬((i : ℕ) < k ↔ (j : ℕ) < k) → γ t i j = 0 := by
  let p : Fin n → Prop := fun i => (i : ℕ) < k
  have hdet := A.twoBlockTriangular_det p fun i hi j hj => h0 i j fun h => hi (h.2 hj)
  have hk' : 0 < (A.toSquareBlockProp fun i => ¬p i).det :=
    pos_of_mul_pos_right (hdet ▸ hn : 0 < (A.toSquareBlockProp p).det * _) hk.le
  obtain ⟨γ₁, h1, h2, h3, h4⟩ := Matrix.exists_contDiff_det_pos _ hk
  obtain ⟨γ₂, h1', h2', h3', h4'⟩ := Matrix.exists_contDiff_det_pos _ hk'
  let e := Equiv.sumCompl p
  refine ⟨fun t => Matrix.reindex e e (Matrix.fromBlocks (γ₁ t) 0 0 (γ₂ t)), ?_, ?_, ?_,
    fun t => ?_, fun t i j hij => ?_⟩
  · exact (h1.continuous.matrix_fromBlocks continuous_const continuous_const
      h1'.continuous).matrix_reindex _ _
  · simp only [h2, h2', Matrix.fromBlocks_one]
    simp
  · ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, h3, h3']
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact (h0 _ _ fun h => j.2 (h.1 i.2)).symm
    · exact (h0 _ _ fun h => i.2 (h.2 j.2)).symm
    · rfl
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    exact (mul_pos (h4 t) (h4' t)).ne'.isUnit
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · exact absurd (iff_of_true i.2 j.2) hij
    · rfl
    · rfl
    · exact absurd (iff_of_false i.2 j.2) hij

theorem linInvolution_single {n k : ℕ} (j : Fin n) (a : ℝ) :
    linInvolution n k (EuclideanSpace.single j a) =
      EuclideanSpace.single j (if (j : ℕ) < k then a else -a) := by
  ext l
  by_cases hl : l = j
  · subst hl
    simp [linInvolution_apply]
  · simp only [linInvolution_apply]
    simp [hl]

/-- A linear map of `ℝⁿ` that commutes with the linear involution and preserves the orientations of
`ℝⁿ` and `ℝᵏ` is realized. -/
theorem realizesGerm_linear {n k : ℕ} (hk : k ≤ n) (M : Euc n →L[ℝ] Euc n)
    (hS : ∀ v, M (linInvolution n k v) = linInvolution n k (M v))
    (hn : SameSide (fun i => M (stdFrame n n i)) (stdFrame n n))
    (hk' : SameSide (fun i => M (stdFrame n k i)) (stdFrame n k)) :
    RealizesGerm (linInvolution n k) M := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) |>.symm M
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A = M :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).apply_symm_apply M
  have happ : ∀ (B : Matrix (Fin n) (Fin n) ℝ) v i,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) B v i = ∑ j, B i j * v j := fun B v i => rfl
  have hA : ∀ i j, A i j = M (EuclideanSpace.single j 1) i := fun i j => by
    rw [← hM, happ]
    simp
  have hstd : ∀ (m : ℕ) (h : m ≤ n) (i : Fin m),
      stdFrame n m i = EuclideanSpace.single (Fin.castLE h i) 1 := fun m h i =>
    dite_eq_left (i.2.trans_le h)
  have h0 : ∀ i j : Fin n, ¬((i : ℕ) < k ↔ (j : ℕ) < k) → A i j = 0 := fun i j hij => by
    have h1 : linInvolution n k (EuclideanSpace.single j 1) =
        (if (j : ℕ) < k then (1 : ℝ) else -1) • EuclideanSpace.single j 1 := by
      rw [linInvolution_single]
      ext l
      simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    have h2 := congrArg (· i) (hS (EuclideanSpace.single j 1))
    simp only [h1, map_smul, PiLp.smul_apply, smul_eq_mul, linInvolution_apply, ← hA] at h2
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp [hi, hj] at h2 hij ⊢ <;>
      linarith
  have hdet : ∀ (m : ℕ) (h : m ≤ n), SameSide (fun i => M (stdFrame n m i)) (stdFrame n m) →
      0 < (Matrix.of fun i j : Fin m => A (Fin.castLE h i) (Fin.castLE h j)).det := fun m h hs => by
    obtain ⟨B, hB, hB'⟩ := hs
    rw [← Matrix.det_transpose]
    convert hB
    ext i j
    have := congrArg (· (Fin.castLE h j)) (hB' i)
    simp only [hstd m h, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ← hA] at this
    rw [Matrix.transpose_apply, Matrix.of_apply, this]
    simp only [PiLp.single_apply, Fin.castLE_inj]
    simp
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_matrix_path (k := k) A h0 (hdet n le_rfl hn) (by
    let e : Fin k ≃ {i : Fin n // (i : ℕ) < k} :=
      { toFun i := ⟨Fin.castLE hk i, i.2⟩
        invFun i := ⟨i.1, i.2⟩
        left_inv i := rfl
        right_inv i := rfl }
    rw [← Matrix.det_submatrix_equiv_self e]
    exact hdet k hk hk')
  have key := realizesGerm_of_path (S := linInvolution n k)
    (γ := fun t => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (γ t))
    ((LinearMap.continuous_of_finiteDimensional
      ({ toFun B := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) B
         map_add' := map_add _
         map_smul' := map_smul _ } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Euc n →L[ℝ] Euc n)).comp h1)
    (by simp only [h2, map_one]; rfl) (fun t => (h4 t).map _) (fun t v => by
      ext i
      simp only [linInvolution_apply, happ]
      split_ifs with hi
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < k
        · simp [hj]
        · simp [h5 t i j (by simp [hi, hj])]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < k
        · simp [h5 t i j (by simp [hi, hj])]
        · simp [hj])
  simp only [h3, hM] at key
  exact key

/-- **Germs that preserve the orientations are realized.** A germ at `0` that commutes with the
linear involution of `ℝⁿ` is the germ of an equivariant diffeomorphism of compact support if its
derivative preserves the orientations of `ℝⁿ` and of the space `ℝᵏ` of the first `k`
coordinates. -/
theorem realizesGerm_linInvolution {n k : ℕ} (hk : k ≤ n) {g : Euc n → Euc n}
    (hg : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ g v) (h0 : g 0 = 0)
    (hS : ∀ᶠ v in 𝓝 0, g (linInvolution n k v) = linInvolution n k (g v))
    (hn : SameSide (fun i => fderiv ℝ g 0 (stdFrame n n i)) (stdFrame n n))
    (hk' : SameSide (fun i => fderiv ℝ g 0 (stdFrame n k i)) (stdFrame n k)) :
    RealizesGerm (linInvolution n k) g := by
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  -- The derivative commutes with the involution.
  have hMS : ∀ v, fderiv ℝ g 0 (linInvolution n k v) = linInvolution n k (fderiv ℝ g 0 v) := by
    let L : Euc n →L[ℝ] Euc n := (linInvolution n k).toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : HasFDerivAt (g ∘ L) ((fderiv ℝ g 0).comp L) 0 :=
      HasFDerivAt.comp 0 (by rw [map_zero]; exact hgd) L.hasFDerivAt
    have h2 : HasFDerivAt (L ∘ g) (L.comp (fderiv ℝ g 0)) 0 := L.hasFDerivAt.comp 0 hgd
    have h3 := (h2.congr_of_eventuallyEq (f₁ := g ∘ L) hS).unique h1
    exact fun v => (DFunLike.congr_fun h3 v).symm
  have hM := realizesGerm_linear hk _ hMS hn hk'
  obtain ⟨φ, h1, h2, h3⟩ := hM
  have hφ0 : φ 0 = 0 := h3.eq_of_nhds.trans (map_zero _)
  have hψ0 : φ.symm 0 = 0 := by
    conv_lhs => rw [← hφ0]
    exact φ.symm_apply_apply 0
  have hψ : ContDiff ℝ ∞ φ.symm := contMDiff_iff_contDiff.1 φ.symm.contMDiff
  have hψt : Tendsto φ.symm (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hψ0] using hψ.continuous.continuousAt (x := (0 : Euc n))
  have hψS : ∀ v, φ.symm (linInvolution n k v) = linInvolution n k (φ.symm v) := fun v => by
    refine φ.injective ((φ.apply_symm_apply _).trans ?_)
    exact ((h1 _).trans (congrArg _ (φ.apply_symm_apply v))).symm
  have key : RealizesGerm (linInvolution n k) (g ∘ φ.symm) := by
    refine realizesGerm_of_fderiv_eq_id ?_ ?_ ?_ ?_
    · filter_upwards [hψt.eventually hg] with v hv using hv.comp v hψ.contDiffAt
    · exact (congrArg g hψ0).trans h0
    · have hd := (hψ.differentiable (by simp) 0).hasFDerivAt
      have h4 : HasFDerivAt (g ∘ φ.symm) ((fderiv ℝ g 0).comp (fderiv ℝ φ.symm 0)) 0 :=
        HasFDerivAt.comp 0 (by rw [hψ0]; exact hgd) hd
      have h5 : HasFDerivAt (fun v => fderiv ℝ g 0 (φ.symm v))
          ((fderiv ℝ g 0).comp (fderiv ℝ φ.symm 0)) 0 := (fderiv ℝ g 0).hasFDerivAt.comp 0 hd
      have h6 : (fun v => fderiv ℝ g 0 (φ.symm v)) =ᶠ[𝓝 0] _root_.id := by
        filter_upwards [hψt.eventually h3] with v hv
        exact hv.symm.trans (φ.apply_symm_apply v)
      exact h4.fderiv.trans (h5.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq h6))
    · filter_upwards [hψt.eventually hS] with v hv
      change g (φ.symm _) = _
      rw [hψS, hv]
      rfl
  have := key.comp (g₂ := φ) ⟨φ, h1, h2, .rfl⟩ hφ0
  refine this.congr (.of_forall fun v => ?_)
  exact congrArg g (φ.symm_apply_apply v)

end TopComb
