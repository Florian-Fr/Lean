module

public import TopComb.TransformationGroups.SphereInvolutions.Discs

/-!
# The linear involution of the sphere

The linear involution of `Sⁿ` that fixes the first `k + 1` coordinates, with its standard
orientations, is an object `TopComb.SphereInvolution.linear n k`. The stereographic parametrization
`TopComb.stereo` with centre `(1, 0)` and its image under the rotation that changes the signs of the
first two coordinates are invariant charts; the change of charts is
`TopComb.SphereInvolution.inversion`.

* `TopComb.sameSide_fderiv_inversion`: the inversion preserves the orientations;
* `TopComb.FixedOrientation.ofCharts`: orientations of the fixed set given by two charts;
* `TopComb.SphereInvolution.isPositiveChart_stereo`: the stereographic chart is invariant;
* `TopComb.SphereInvolution.isEquivalence_rotDiffeo`: the rotation preserves the linear object.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

variable {n k : ℕ}

/-! ### The inversion -/

/-- The reflection of `ℝⁿ` in the first coordinate. -/
def reflectFirst (n : ℕ) : Euc n →L[ℝ] Euc n :=
  -((linInvolution n 1).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem reflectFirst_apply (v : Euc n) (i : Fin n) :
    reflectFirst n v i = if (i : ℕ) = 0 then -v i else v i := by
  change -(linInvolution n 1 v i) = _
  rw [linInvolution_apply]
  simp only [Nat.lt_one_iff]
  split_ifs <;> simp

theorem inversion_eq (v : Euc n) : inversion n v = (‖v‖ ^ 2)⁻¹ • reflectFirst n v := by
  ext i
  simp [inversion]

theorem norm_reflectFirst (v : Euc n) : ‖reflectFirst n v‖ = ‖v‖ := by
  change ‖-(linInvolution n 1 v)‖ = _
  rw [norm_neg, LinearIsometryEquiv.norm_map]

theorem reflectFirst_reflectFirst (v : Euc n) : reflectFirst n (reflectFirst n v) = v := by
  ext i
  simp only [reflectFirst_apply]
  split_ifs <;> simp

theorem linInvolution_reflectFirst (v : Euc n) :
    linInvolution n k (reflectFirst n v) = reflectFirst n (linInvolution n k v) := by
  ext i
  simp only [reflectFirst_apply, linInvolution_apply]
  split_ifs <;> simp

theorem norm_inversion (v : Euc n) : ‖inversion n v‖ = ‖v‖⁻¹ := by
  rw [inversion_eq, norm_smul, norm_reflectFirst, norm_inv, norm_pow, norm_norm]
  by_cases h : ‖v‖ = 0
  · simp [h]
  · field_simp

theorem inversion_ne_zero {v : Euc n} (hv : v ≠ 0) : inversion n v ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_inversion]
  exact inv_ne_zero (norm_ne_zero_iff.2 hv)

theorem inversion_inversion (v : Euc n) : inversion n (inversion n v) = v := by
  by_cases h : v = 0
  · subst h
    simp [inversion_eq]
  · have h' := norm_ne_zero_iff.2 h
    rw [inversion_eq, norm_inversion, inversion_eq, map_smul, reflectFirst_reflectFirst, smul_smul]
    rw [inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 h'), one_smul]

theorem linInvolution_inversion (v : Euc n) :
    linInvolution n k (inversion n v) = inversion n (linInvolution n k v) := by
  rw [inversion_eq, inversion_eq, map_smul, linInvolution_reflectFirst,
    LinearIsometryEquiv.norm_map]

theorem contDiffAt_inversion {v : Euc n} (hv : v ≠ 0) : ContDiffAt ℝ ∞ (inversion n) v := by
  have h : inversion n = fun v => (‖v‖ ^ 2)⁻¹ • reflectFirst n v := funext inversion_eq
  rw [h]
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))).smul
    (reflectFirst n).contDiff.contDiffAt

theorem isLocalDiffeomorphAt_inversion {v : Euc n} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (inversion n) v :=
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ :=
    { toFun := inversion n
      invFun := inversion n
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun _ h => inversion_ne_zero h
      map_target' := fun _ h => inversion_ne_zero h
      left_inv' := fun v _ => inversion_inversion v
      right_inv' := fun v _ => inversion_inversion v
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := fun _ h => (contDiffAt_inversion h).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := fun _ h => (contDiffAt_inversion h).contMDiffAt.contMDiffWithinAt })
    hv fun _ _ => rfl

theorem fderiv_inversion_apply {v : Euc n} (hv : v ≠ 0) (w : Euc n) :
    fderiv ℝ (inversion n) v w = (‖v‖ ^ 2)⁻¹ • (reflectFirst n w -
      (2 * inner ℝ v w * (‖v‖ ^ 2)⁻¹) • reflectFirst n v) := by
  have h : inversion n = fun v => (‖v‖ ^ 2)⁻¹ • reflectFirst n v := funext inversion_eq
  have h0 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have h2 : HasFDerivAt (fun v : Euc n => (‖v‖ ^ 2)⁻¹)
      ((-((‖v‖ ^ 2) ^ 2)⁻¹) • (2 • (innerSL ℝ v))) v :=
    (hasDerivAt_inv h0).comp_hasFDerivAt v (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have h1 := h2.smul (reflectFirst n).hasFDerivAt
  rw [h, show fderiv ℝ (fun v => (‖v‖ ^ 2)⁻¹ • reflectFirst n v) v = _ from h1.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, sub_eq_add_neg, ← neg_smul, smul_add,
    smul_smul]
  congr 2
  field_simp
  push_cast
  ring

/-- **The inversion preserves the orientations** of `ℝⁿ` and of the fixed space `ℝᵏ`. -/
theorem sameSide_fderiv_inversion (hk0 : k ≠ 0) (hk : k ≤ n) {v : Euc n} (hv : v ≠ 0)
    (hL : linInvolution n k v = v) :
    SameSide (fun i => fderiv ℝ (inversion n) v (stdFrame n k i)) (stdFrame n k) := by
  have : NeZero k := ⟨hk0⟩
  have h0 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  let u : Fin k → ℝ := fun i => v (Fin.castLE hk i)
  have hflip : ∀ i, reflectFirst n (stdFrame n k i) = flipFrame (stdFrame n k) i := fun i => by
    ext m
    have h1 : (i = 0) ↔ (i : ℕ) = 0 := by rw [Fin.ext_iff, Fin.val_zero]
    have h2 : (m = Fin.castLE hk i) ↔ (m : ℕ) = i := Fin.ext_iff
    simp only [reflectFirst_apply, flipFrame, stdFrame_eq hk, h1]
    by_cases hi : (i : ℕ) = 0
    · by_cases hm : (m : ℕ) = 0 <;> simp [PiLp.single_apply, h2, hi, hm]
    · by_cases hm : (m : ℕ) = 0
      · have h3 : ¬0 = (i : ℕ) := fun h => hi h.symm
        simp [h2, hi, hm, h3]
      · simp [hi, hm]
  have hv' : v = ∑ i, u i • stdFrame n k i := eq_sum_stdFrame hk hL
  have hin : ∀ i, inner ℝ v (stdFrame n k i) = u i := fun i => by
    rw [stdFrame_eq hk, EuclideanSpace.inner_single_right]
    simp [u]
  have hu : ∑ i, u i * u i = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hv', sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hv', real_inner_smul_left, real_inner_comm, hin]
  let B : Matrix (Fin k) (Fin k) ℝ :=
    1 + Matrix.replicateCol Unit (fun i => -(2 * (‖v‖ ^ 2)⁻¹) * u i) * Matrix.replicateRow Unit u
  have hB : B.det = -1 := by
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct]
    have : ∀ i, u i * (-(2 * (‖v‖ ^ 2)⁻¹) * u i) = -(2 * (‖v‖ ^ 2)⁻¹) * (u i * u i) :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hu]
    field_simp
    norm_num
  have h1 : (fun i => fderiv ℝ (inversion n) v (stdFrame n k i)) = fun i => (‖v‖ ^ 2)⁻¹ •
      ∑ l, B i l • flipFrame (stdFrame n k) l := funext fun i => by
    rw [fderiv_inversion_apply hv, hflip, hin]
    congr 1
    have h2 : reflectFirst n v = ∑ l, u l • flipFrame (stdFrame n k) l := by
      conv_lhs => rw [hv', map_sum]
      simp only [map_smul, hflip]
    rw [h2, Finset.smul_sum]
    simp only [B, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, add_smul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← neg_smul]
    congr 1
    ring
  rw [h1]
  refine (sameSide_smul (inv_pos.2 h0) _).trans ⟨B * flipMatrix k, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, hB, det_flipMatrix]
    norm_num
  · simp only [flipFrame_eq_sum]
    exact sum_mul_smul _ _ _ _

/-! ### Orientations given by two charts -/

/-- **Orientations of the fixed set given by two charts** `c₀`, `c₁ : ℝⁿ → M` that commute with `T`
and the linear involution, cover `M` and are related by the inversion. -/
def FixedOrientation.ofCharts {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) 1 M] (hk0 : k ≠ 0) (hk : k ≤ n) {T : M → M}
    (hT : MDifferentiable (𝓡 n) (𝓡 n) T) {c₀ c₁ : Euc n → M}
    (h₀ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ c₀) (h₁ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ c₁)
    (hi₀ : Function.Injective c₀) (hi₁ : Function.Injective c₁)
    (hT₀ : ∀ v, c₀ (linInvolution n k v) = T (c₀ v))
    (hT₁ : ∀ v, c₁ (linInvolution n k v) = T (c₁ v)) (hcov : ∀ x, x ∈ range c₀ ∨ x ∈ range c₁)
    (hinv : ∀ v, v ≠ 0 → c₁ v = c₀ (inversion n v)) (h0 : c₁ 0 ∉ range c₀) :
    FixedOrientation (𝓡 n) T k where
  Positive x b := T x = x ∧ ((∃ v, c₀ v = x ∧ SameSide (E := Euc n) b
      fun i => mfderiv (𝓡 n) (𝓡 n) c₀ v (stdFrame n k i : Euc n)) ∨ ∃ v, c₁ v = x ∧
    SameSide (E := Euc n) b fun i => mfderiv (𝓡 n) (𝓡 n) c₁ v (stdFrame n k i : Euc n))
  apply_eq_of_positive h := h.1
  orientsNear x hx := by
    have key : ∀ v, v ≠ 0 → linInvolution n k v = v → ∀ b : Fin k → Euc n,
        (SameSide b (fun i => mfderiv (𝓡 n) (𝓡 n) c₁ v (stdFrame n k i : Euc n)) ↔
          SameSide b fun i => mfderiv (𝓡 n) (𝓡 n) c₀ (inversion n v) (stdFrame n k i : Euc n)) := by
      intro v hv hL b
      have h2 : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) c₁ v w : Euc n) =
          mfderiv (𝓡 n) (𝓡 n) c₀ (inversion n v) (fderiv ℝ (inversion n) v w) := fun w => by
        have h3 := mfderiv_comp_apply v ((h₀ (inversion n v)).mdifferentiableAt (by simp))
          ((isLocalDiffeomorphAt_inversion hv).mdifferentiableAt (by simp)) w
        have h4 : c₁ =ᶠ[𝓝 v] c₀ ∘ inversion n := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hv] with w hw using hinv w hw
        rw [mfderiv_eq_fderiv] at h3
        refine Eq.trans ?_ h3
        rw [h4.mfderiv_eq]
        rfl
      have h5 := (sameSide_mfderiv_iff (h₀ (inversion n v))).2
        (sameSide_fderiv_inversion hk0 hk hv hL)
      simp only [h2]
      exact ⟨fun h => h.trans h5, fun h => h.trans h5.symm⟩
    let P := linearFixedOrientation
      (linInvolution n k).toContinuousLinearEquiv.toContinuousLinearMap (stdFrame n k)
      (linearIndependent_stdFrame hk) (mem_span_stdFrame_iff hk)
    have hLd : MDifferentiable (𝓡 n) (𝓡 n) (linInvolution n k) :=
      (linInvolution n k).contDiff.contMDiff.mdifferentiable (n := 1) (by simp)
    rcases hcov x with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have hv : linInvolution n k v = v := hi₀ (by rw [hT₀, hx])
      refine (P.orientsNear v hv).map hv (h₀ v) (.of_forall hLd) (.of_forall fun _ => hT _)
        (.of_forall hT₀) (.of_forall fun y hy b => ?_)
      refine Iff.trans ⟨fun h => ⟨by rw [← hT₀]; exact congrArg c₀ hy, Or.inl ⟨y, rfl,
        (sameSide_mfderiv_iff (h₀ y)).2 h.2⟩⟩, ?_⟩ Iff.rfl
      rintro ⟨-, ⟨w, hw, h⟩ | ⟨w, hw, h⟩⟩
      · obtain rfl := hi₀ hw
        exact ⟨hy, (sameSide_mfderiv_iff (h₀ w)).1 h⟩
      · have hw0 : w ≠ 0 := by
          rintro rfl
          exact h0 ⟨y, hw.symm⟩
        have hwL : linInvolution n k w = w := hi₁ ((hT₁ w).trans
          ((congrArg T hw).trans ((hT₀ y).symm.trans ((congrArg c₀ hy).trans hw.symm))))
        obtain rfl : inversion n w = y := hi₀ (by rw [← hinv w hw0, hw])
        exact ⟨hy, (sameSide_mfderiv_iff (h₀ _)).1 ((key w hw0 hwL _).1 h)⟩
    · have hv : linInvolution n k v = v := hi₁ (by rw [hT₁, hx])
      refine (P.orientsNear v hv).map hv (h₁ v) (.of_forall hLd) (.of_forall fun _ => hT _)
        (.of_forall hT₁) (.of_forall fun y hy b => ?_)
      refine Iff.trans ⟨fun h => ⟨by rw [← hT₁]; exact congrArg c₁ hy, Or.inr ⟨y, rfl,
        (sameSide_mfderiv_iff (h₁ y)).2 h.2⟩⟩, ?_⟩ Iff.rfl
      rintro ⟨-, ⟨w, hw, h⟩ | ⟨w, hw, h⟩⟩
      · have hy0 : y ≠ 0 := by
          rintro rfl
          exact h0 ⟨w, hw⟩
        obtain rfl : inversion n y = w := hi₀ (by rw [← hinv y hy0, hw])
        exact ⟨hy, (sameSide_mfderiv_iff (h₁ _)).1 ((key y hy0 hy _).2 h)⟩
      · obtain rfl := hi₁ hw
        exact ⟨hy, (sameSide_mfderiv_iff (h₁ w)).1 h⟩

/-! ### The stereographic charts -/

/-- The linear isometries of `ℝⁿ⁺¹` act on the sphere. -/
def isometrySph (U : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1)) (x : USph n) : USph n :=
  ⟨U x, by rw [mem_sphere_zero_iff_norm, U.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2⟩

theorem contMDiff_isometrySph (U : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1)) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (isometrySph U) :=
  (U.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _

/-- The rotation of `Sⁿ` that changes the signs of the first two coordinates. -/
def rot (n : ℕ) : USph n → USph n :=
  isometrySph ((linInvolution (n + 1) 2).trans (LinearIsometryEquiv.neg ℝ))

theorem coe_rot_zero (x : USph n) : (rot n x : Euc (n + 1)) 0 = -(x : Euc (n + 1)) 0 := by
  change -(linInvolution (n + 1) 2 x 0) = _
  simp

theorem coe_rot_succ (x : USph n) (i : Fin n) : (rot n x : Euc (n + 1)) i.succ =
    if (i : ℕ) = 0 then -(x : Euc (n + 1)) i.succ else (x : Euc (n + 1)) i.succ := by
  change -(linInvolution (n + 1) 2 x i.succ) = _
  have : (i : ℕ) + 1 < 2 ↔ (i : ℕ) = 0 := by omega
  rw [linInvolution_apply]
  simp only [Fin.val_succ, this]
  split_ifs <;> simp

/-- The linear involution of `Sⁿ` that fixes the first `k + 1` coordinates. -/
def linSph (n k : ℕ) : USph n → USph n := isometrySph (linInvolution (n + 1) (k + 1))

theorem coe_linSph_zero (x : USph n) : (linSph n k x : Euc (n + 1)) 0 = (x : Euc (n + 1)) 0 := by
  change linInvolution (n + 1) (k + 1) x 0 = _
  simp

theorem coe_linSph_succ (x : USph n) (i : Fin n) : (linSph n k x : Euc (n + 1)) i.succ =
    if (i : ℕ) < k then (x : Euc (n + 1)) i.succ else -(x : Euc (n + 1)) i.succ := by
  change linInvolution (n + 1) (k + 1) x i.succ = _
  simp

theorem sph_ext {x y : USph n} (h₀ : (x : Euc (n + 1)) 0 = (y : Euc (n + 1)) 0)
    (h : ∀ i : Fin n, (x : Euc (n + 1)) i.succ = (y : Euc (n + 1)) i.succ) : x = y :=
  Subtype.ext (PiLp.ext fun i => Fin.cases h₀ h i)

theorem rot_rot (x : USph n) : rot n (rot n x) = x := by
  refine sph_ext (by rw [coe_rot_zero, coe_rot_zero, neg_neg]) fun i => ?_
  simp only [coe_rot_succ]
  split_ifs <;> simp

theorem linSph_rot (x : USph n) : linSph n k (rot n x) = rot n (linSph n k x) := by
  refine sph_ext (by simp only [coe_rot_zero, coe_linSph_zero]) fun i => ?_
  simp only [coe_rot_succ, coe_linSph_succ]
  split_ifs <;> simp

theorem sph_norm_sq (x : USph n) :
    (x : Euc (n + 1)) 0 ^ 2 + ∑ i : Fin n, (x : Euc (n + 1)) i.succ ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (x : Euc (n + 1))
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_succ] at h
  linarith

/-- The stereographic parametrization with values in the euclidean space. -/
def stereoFun (n : ℕ) (v : Euc n) : Euc (n + 1) :=
  WithLp.toLp 2 (Fin.cons ((‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 + 1)⁻¹) fun i => 2 * v i * (‖v‖ ^ 2 + 1)⁻¹)

theorem stereoFun_mem (v : Euc n) : stereoFun n v ∈ sphere (0 : Euc (n + 1)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [stereoFun, Fin.cons_zero, Fin.cons_succ, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← EuclideanSpace.real_norm_sq_eq]
  have : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The stereographic parametrization** `v ↦ (|v|² - 1, 2v) / (|v|² + 1)` of `Sⁿ ∖ {(1, 0)}`. -/
def stereo (n : ℕ) : Euc n → USph n := codRestrict (stereoFun n) _ stereoFun_mem

theorem coe_stereo_zero (v : Euc n) :
    (stereo n v : Euc (n + 1)) 0 = (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 + 1)⁻¹ := rfl

theorem coe_stereo_succ (v : Euc n) (i : Fin n) :
    (stereo n v : Euc (n + 1)) i.succ = 2 * v i * (‖v‖ ^ 2 + 1)⁻¹ := rfl

theorem contMDiff_stereo : ContMDiff (𝓡 n) (𝓡 n) ∞ (stereo n) := by
  refine ContMDiff.codRestrict_sphere (ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)) _
  have h : ContDiff ℝ ∞ fun v : Euc n => (‖v‖ ^ 2 + 1)⁻¹ :=
    ((contDiff_norm_sq ℝ).add contDiff_const).inv fun v => by positivity
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ((contDiff_norm_sq ℝ).sub contDiff_const).mul h
  · exact (contDiff_const.mul (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).contDiff).mul h

/-- The stereographic projection. -/
def stereoInv (n : ℕ) (x : USph n) : Euc n :=
  WithLp.toLp 2 fun i => (x : Euc (n + 1)) i.succ * (1 - (x : Euc (n + 1)) 0)⁻¹

theorem one_sub_stereo (v : Euc n) :
    1 - (stereo n v : Euc (n + 1)) 0 = 2 * (‖v‖ ^ 2 + 1)⁻¹ := by
  have : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [coe_stereo_zero]
  field_simp
  ring

theorem stereoInv_stereo (v : Euc n) : stereoInv n (stereo n v) = v := by
  ext i
  have : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  change (stereo n v : Euc (n + 1)) i.succ * _ = _
  rw [one_sub_stereo, coe_stereo_succ]
  field_simp

theorem stereo_stereoInv {x : USph n} (hx : (x : Euc (n + 1)) 0 ≠ 1) :
    stereo n (stereoInv n x) = x := by
  have h0 : 1 - (x : Euc (n + 1)) 0 ≠ 0 := sub_ne_zero.2 hx.symm
  have h1 := sph_norm_sq x
  have h2 : ‖stereoInv n x‖ ^ 2 =
      (1 + (x : Euc (n + 1)) 0) * (1 - (x : Euc (n + 1)) 0)⁻¹ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [stereoInv, mul_pow, ← Finset.sum_mul]
    rw [show ∑ i : Fin n, (x : Euc (n + 1)) i.succ ^ 2 =
      (1 + (x : Euc (n + 1)) 0) * (1 - (x : Euc (n + 1)) 0) by linarith]
    field_simp
  have h3 : (‖stereoInv n x‖ ^ 2 + 1)⁻¹ = (1 - (x : Euc (n + 1)) 0) / 2 := by
    rw [h2]
    field_simp
    ring
  refine sph_ext ?_ fun i => ?_
  · rw [coe_stereo_zero, h3, h2]
    field_simp
    ring
  · rw [coe_stereo_succ, h3]
    change 2 * (_ * (1 - (x : Euc (n + 1)) 0)⁻¹) * _ = _
    field_simp

theorem contMDiffAt_stereoInv {x : USph n} (hx : (x : Euc (n + 1)) 0 ≠ 1) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (stereoInv n) x := by
  let g : Euc (n + 1) → Euc n := fun y => WithLp.toLp 2 fun i => y i.succ * (1 - y 0)⁻¹
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_euclidean.2 fun i =>
    (EuclideanSpace.proj i.succ : Euc (n + 1) →L[ℝ] ℝ).contDiff.contDiffAt.mul
      ((contDiffAt_const.sub (EuclideanSpace.proj 0 : Euc (n + 1) →L[ℝ] ℝ).contDiff.contDiffAt).inv
        (sub_ne_zero.2 hx.symm))
  exact hg.contMDiffAt.comp x contMDiff_coe_sphere.contMDiffAt

theorem isLocalDiffeomorph_stereo : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (stereo n) := fun v => by
  have hne : ∀ v : Euc n, (stereo n v : Euc (n + 1)) 0 ≠ 1 := fun v h => by
    have h1 := one_sub_stereo v
    rw [h, sub_self] at h1
    have : 2 * (‖v‖ ^ 2 + 1)⁻¹ ≠ 0 := by positivity
    exact this h1.symm
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ :=
    { toFun := stereo n
      invFun := stereoInv n
      source := univ
      target := {x | (x : Euc (n + 1)) 0 ≠ 1}
      map_source' := fun v _ => hne v
      map_target' := fun _ _ => trivial
      left_inv' := fun v _ => stereoInv_stereo v
      right_inv' := fun x hx => stereo_stereoInv hx
      open_source := isOpen_univ
      open_target := isOpen_ne_fun (by fun_prop) continuous_const
      contMDiffOn_toFun := contMDiff_stereo.contMDiffOn
      contMDiffOn_invFun := fun x hx => (contMDiffAt_stereoInv hx).contMDiffWithinAt })
    (mem_univ v) fun _ _ => rfl

theorem injective_stereo : Function.Injective (stereo n) :=
  Function.LeftInverse.injective stereoInv_stereo

theorem stereo_linInvolution (v : Euc n) :
    stereo n (linInvolution n k v) = linSph n k (stereo n v) := by
  refine sph_ext ?_ fun i => ?_
  · rw [coe_linSph_zero, coe_stereo_zero, coe_stereo_zero, LinearIsometryEquiv.norm_map]
  · rw [coe_linSph_succ, coe_stereo_succ, coe_stereo_succ, LinearIsometryEquiv.norm_map,
      linInvolution_apply]
    split_ifs <;> ring

theorem rot_stereo {v : Euc n} (hv : v ≠ 0) : rot n (stereo n v) = stereo n (inversion n v) := by
  have h : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine sph_ext ?_ fun i => ?_
  · rw [coe_rot_zero, coe_stereo_zero, coe_stereo_zero, norm_inversion]
    field_simp
    ring
  · rw [coe_rot_succ, coe_stereo_succ, coe_stereo_succ, norm_inversion, inversion_eq,
      PiLp.smul_apply, reflectFirst_apply, smul_eq_mul]
    split_ifs <;> field_simp <;> ring

theorem rot_stereo_zero : rot n (stereo n 0) ∉ range (stereo n) := by
  rintro ⟨v, hv⟩
  have h1 := one_sub_stereo v
  rw [hv, coe_rot_zero, coe_stereo_zero] at h1
  have : 0 < 2 * (‖v‖ ^ 2 + 1)⁻¹ := by positivity
  have h2 : 1 - -((‖(0 : Euc n)‖ ^ 2 - 1) * (‖(0 : Euc n)‖ ^ 2 + 1)⁻¹) = 0 := by norm_num
  linarith

theorem mem_range_stereo (x : USph n) : x ∈ range (stereo n) ∨ x ∈ range (rot n ∘ stereo n) := by
  by_cases hx : (x : Euc (n + 1)) 0 = 1
  · refine Or.inr ⟨stereoInv n (rot n x), ?_⟩
    rw [Function.comp_apply, stereo_stereoInv, rot_rot]
    rw [coe_rot_zero, hx]
    norm_num
  · exact Or.inl ⟨_, stereo_stereoInv hx⟩

/-- The rotation as a diffeomorphism. -/
def rotDiffeo (n : ℕ) : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n where
  toFun := rot n
  invFun := rot n
  left_inv := rot_rot
  right_inv := rot_rot
  contMDiff_toFun := contMDiff_isometrySph _
  contMDiff_invFun := contMDiff_isometrySph _

theorem isLocalDiffeomorph_rot : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (rot n) :=
  (rotDiffeo n).isLocalDiffeomorph

/-- The orientation of the fixed set of the linear involution of the sphere. -/
def linSphOrientation (hk0 : k ≠ 0) (hk : k ≤ n) : FixedOrientation (𝓡 n) (linSph n k) k :=
  .ofCharts hk0 hk ((contMDiff_isometrySph _).mdifferentiable (by simp)) isLocalDiffeomorph_stereo
    (fun v => (isLocalDiffeomorph_stereo v).comp _ _ (isLocalDiffeomorph_rot _)) injective_stereo
    ((Function.LeftInverse.injective rot_rot).comp injective_stereo) stereo_linInvolution
    (fun v => by
      change rot n (stereo n _) = linSph n k (rot n _)
      rw [stereo_linInvolution, linSph_rot])
    mem_range_stereo (fun v hv => rot_stereo hv) rot_stereo_zero

theorem linSph_self : linSph n n = id := funext fun x =>
  sph_ext (coe_linSph_zero x) fun i => by rw [coe_linSph_succ, ite_eq_left i.2]; rfl

namespace SphereInvolution

/-- **The linear object** `(Sⁿ, Sᵏ)` with the standard orientations. -/
def linear (hk0 : k ≠ 0) (hk : k ≤ n) : SphereInvolution n k where
  toFun := linSph n k
  contMDiff := contMDiff_isometrySph _
  involutive x := Subtype.ext (linInvolution_linInvolution _)
  exists_apply_eq := ⟨stereo n 0, by rw [← stereo_linInvolution, map_zero]⟩
  orientation := linSph_self (n := n) ▸ linSphOrientation (by omega) le_rfl
  fixedOrientation := linSphOrientation hk0 hk

theorem linear_orientation_positive (hk0 : k ≠ 0) (hk : k ≤ n) {x : USph n}
    {b : Fin n → TangentSpace (𝓡 n) x} : (linear hk0 hk).orientation.Positive x b ↔
      (linSphOrientation (n := n) (k := n) (by omega) le_rfl).Positive x b := by
  have : ∀ (T : USph n → USph n) (h : linSph n n = T) (o : FixedOrientation (𝓡 n) (linSph n n) n),
      (h ▸ o : FixedOrientation (𝓡 n) T n).Positive x b ↔ o.Positive x b := by
    rintro _ rfl o
    rfl
  exact this _ linSph_self _

/-- The stereographic parametrization is an invariant chart of the linear object. -/
theorem isPositiveChart_stereo (hk0 : k ≠ 0) (hk : k ≤ n) :
    (linear hk0 hk).IsPositiveChart (stereo n) where
  isLocalDiffeomorph := isLocalDiffeomorph_stereo
  injective := injective_stereo
  apply_eq := stereo_linInvolution
  positive v := (linear_orientation_positive hk0 hk).2
    ⟨by rw [linSph_self]; rfl, Or.inl ⟨v, rfl, .refl _⟩⟩
  fixedPositive v hv := ⟨by rw [← stereo_linInvolution, hv], Or.inl ⟨v, rfl, .refl _⟩⟩

theorem isPositiveChart_rot_stereo (hk0 : k ≠ 0) (hk : k ≤ n) :
    (linear hk0 hk).IsPositiveChart (rot n ∘ stereo n) where
  isLocalDiffeomorph v := (isLocalDiffeomorph_stereo v).comp _ _ (isLocalDiffeomorph_rot _)
  injective := (Function.LeftInverse.injective rot_rot).comp injective_stereo
  apply_eq v := by
    change rot n (stereo n _) = linSph n k (rot n _)
    rw [stereo_linInvolution, linSph_rot]
  positive v := (linear_orientation_positive hk0 hk).2
    ⟨by rw [linSph_self]; rfl, Or.inr ⟨v, rfl, .refl _⟩⟩
  fixedPositive v hv := ⟨by
    change linSph n k (rot n _) = rot n _
    rw [linSph_rot, ← stereo_linInvolution, hv], Or.inr ⟨v, rfl, .refl _⟩⟩

/-- The rotation is an equivalence of the linear object with itself. -/
theorem isEquivalence_rotDiffeo (hk0 : k ≠ 0) (hk : k < n) :
    (linear hk0 hk.le).IsEquivalence (linear hk0 hk.le) (rotDiffeo n) := by
  have h1 := isPositiveChart_stereo hk0 hk.le
  have h2 := isPositiveChart_rot_stereo hk0 hk.le
  have hd : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) (rot n ∘ stereo n) 0 w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) (rotDiffeo n) (stereo n 0) (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 w) :=
    fun w => mfderiv_comp_apply 0 ((rotDiffeo n).mdifferentiable (by simp) _)
      ((isLocalDiffeomorph_stereo 0).mdifferentiableAt (by simp)) w
  exact isEquivalence_of_point (by omega) (isPreconnected_fixed hk0 hk _)
    (fun x => (linSph_rot x).symm) (h1.positive 0)
    ((h2.positive 0).congr_point rfl fun i => (hd _).symm) (h1.fixedPositive 0 (map_zero _))
    ((h2.fixedPositive 0 (map_zero _)).congr_point rfl fun i => (hd _).symm)

end SphereInvolution

end TopComb
