module

public import TopComb.TransformationGroups.SphereInvolutions.PolarExtension
public import TopComb.TransformationGroups.SphereInvolutions.Sum

/-!
# Objects that represent zero

* `TopComb.SphereInvolution.equivalent_linear`: the linear involution of `Sⁿ` with fixed set `Sᵏ`,
  `0 < k < n`, defines the same object up to `≈` for all orientations;
* `TopComb.SphereInvolution.LEquivalent.exists_extendsOverDisc`: an object that is `L`-equivalent to
  the linear one is equivalent to the restriction of a smooth involution of the disc.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

namespace SphereInvolution

variable {n k : ℕ}

/-- The linear involutions of `Sⁿ` as diffeomorphisms. -/
def linDiffeo (n m : ℕ) : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n where
  toFun := linSph n m
  invFun := linSph n m
  left_inv _ := Subtype.ext (linInvolution_linInvolution _)
  right_inv _ := Subtype.ext (linInvolution_linInvolution _)
  contMDiff_toFun := contMDiff_isometrySph _
  contMDiff_invFun := contMDiff_isometrySph _

theorem linSph_comm (m : ℕ) (x : USph n) :
    linSph n m (linSph n k x) = linSph n k (linSph n m x) :=
  sph_ext (by simp only [coe_linSph_zero]) fun i => by
    simp only [coe_linSph_succ]
    split_ifs <;> rfl

/-- A linear map `r` of `ℝⁿ` that corresponds to a diffeomorphism `U` of `Sⁿ` gives an equivalence
of the linear object with the object that has the image of the standard orientations. -/
theorem isEquivalence_linear (hk0 : k ≠ 0) (hk : k < n) {B : SphereInvolution n k}
    (hB : ∀ x, B x = linSph n k x) {L : Euc n →ₗ[ℝ] Euc n}
    (hL : ∀ w, L w = (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 w : Euc n))
    {r : Euc n →L[ℝ] Euc n} {U : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n}
    (hU : ∀ v, stereo n (r v) = U (stereo n v)) (hc : ∀ x, U (linSph n k x) = linSph n k (U x))
    (h₁ : B.orientation.Positive (stereo n 0) fun i => L (r (stdFrame n n i)))
    (h₂ : B.fixedOrientation.Positive (stereo n 0) fun i => L (r (stdFrame n k i))) :
    (linear hk0 hk.le).IsEquivalence B U := by
  have he := isPositiveChart_stereo (n := n) hk0 hk.le
  have h0 : stereo n 0 = U (stereo n 0) := by rw [← hU, map_zero]
  have key : ∀ w : Euc n, @Eq (Euc n)
      (mfderiv (𝓡 n) (𝓡 n) U (stereo n 0) (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 w))
      (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 (r w)) :=
    fun w => (mfderiv_mfderiv_stereo hU 0 w).trans
      (mfderiv_stereo_of_eq_zero (map_zero r) _)
  refine isEquivalence_of_point (by omega) ((linear hk0 hk.le).isPreconnected_fixed hk0 hk)
    (fun x => (hc x).trans (hB _).symm) (he.positive 0)
      (h₁.congr_point h0 fun i => (key _).trans (hL _).symm)
    (he.fixedPositive 0 (map_zero _)) (h₂.congr_point h0 fun i => (key _).trans (hL _).symm)

/-- The differential of the stereographic parametrization at the origin. -/
theorem exists_stereo_differential (n : ℕ) : ∃ L : Euc n →ₗ[ℝ] Euc n,
    ∀ w, L w = (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 w : Euc n) :=
  ⟨(mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 : Euc n →L[ℝ] Euc n).toLinearMap, fun _ => rfl⟩

theorem reflectFirst_stdFrame {j : ℕ} [NeZero j] (hj : j ≤ n) (i : Fin j) :
    reflectFirst n (stdFrame n j i) = flipFrame (stdFrame n j) i := by
  ext l
  rw [reflectFirst_apply, flipFrame, stdFrame_eq hj]
  by_cases hi : i = 0
  · subst hi
    by_cases hl : (l : ℕ) = 0 <;> simp [hl, Fin.ext_iff]
  · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    by_cases hl : (l : ℕ) = 0 <;> simp [hl, hi, Fin.ext_iff, this, eq_comm]

theorem stereo_reflectFirst (v : Euc n) :
    stereo n (reflectFirst n v) = (linDiffeo n 1).trans (linDiffeo n 0) (stereo n v) := by
  change _ = linSph n 0 (linSph n 1 (stereo n v))
  rw [← stereo_linInvolution, ← stereo_linInvolution]
  refine congrArg (stereo n) ?_
  ext l
  simp only [reflectFirst_apply, linInvolution_apply]
  by_cases hl : (l : ℕ) = 0 <;> simp [hl]

/-- **The linear object does not depend on the orientations**: for `0 < k < n` each object given by
the linear involution of `Sⁿ` is equivalent to the linear object with the standard
orientations. -/
theorem equivalent_linear (hk0 : k ≠ 0) (hk : k < n) {B : SphereInvolution n k}
    (hB : ∀ x, B x = linSph n k x) : B.Equivalent (linear hk0 hk.le) := by
  have : NeZero k := ⟨hk0⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L, hL⟩ := exists_stereo_differential n
  have he := isPositiveChart_stereo (n := n) hk0 hk.le
  have hB' : B.toFun = linSph n k := funext hB
  have hx : B (stereo n 0) = stereo n 0 := by rw [hB, ← stereo_linInvolution, map_zero]
  have hf₁ : IsFixedFrame (𝓡 n) (id : USph n → USph n) (stereo n 0)
    (fun i => L (stdFrame n n i)) := (funext fun i => (hL _).symm) ▸ (he.positive 0).isFixedFrame
  have hf₂ : IsFixedFrame (𝓡 n) B.toFun (stereo n 0) (fun i => L (stdFrame n k i)) := by
    rw [hB', show (fun i => L (stdFrame n k i)) = _ from funext fun i => hL _]
    exact (he.fixedPositive 0 (map_zero _)).isFixedFrame
  -- The two reflections of `ℝⁿ`.
  let r₂ : Euc n →L[ℝ] Euc n := (linInvolution n (n - 1)).toContinuousLinearEquiv
  have hr₂ : ∀ i, r₂ (stdFrame n k i) = stdFrame n k i := fun i => by
    change linInvolution n (n - 1) _ = _
    rw [stdFrame_eq hk.le, linInvolution_single, ite_eq_left]
    have := i.2
    change (i : ℕ) < n - 1
    omega
  have hs₂ : ∀ v, stereo n (r₂ v) = linDiffeo n (n - 1) (stereo n v) := fun v =>
    stereo_linInvolution v
  have hflip : ∀ {j : ℕ} [NeZero j] (hj : j ≤ n),
      (fun i => L (reflectFirst n (stdFrame n j i))) = flipFrame fun i => L (stdFrame n j i) :=
    fun {j _} hj => (funext fun i => congrArg L (reflectFirst_stdFrame hj i)).trans
      (flipFrame_map L _).symm
  refine Equivalent.symm ?_
  by_cases h₁ : B.orientation.Positive (stereo n 0) fun i => L (stdFrame n n i)
  · by_cases h₂ : B.fixedOrientation.Positive (stereo n 0) fun i => L (stdFrame n k i)
    · exact ⟨_, isEquivalence_linear hk0 hk hB hL (r := .id ℝ _) (U := Diffeomorph.refl _ _ _)
        (fun _ => rfl) (fun _ => rfl) h₁ h₂⟩
    · refine ⟨_, isEquivalence_linear hk0 hk hB hL (r := (reflectFirst n).comp r₂)
        (U := (linDiffeo n (n - 1)).trans ((linDiffeo n 1).trans (linDiffeo n 0)))
        (fun v => ?_) (fun x => ?_) ?_ ?_⟩
      · change stereo n (reflectFirst n (r₂ v)) =
          (linDiffeo n 1).trans (linDiffeo n 0) (linDiffeo n (n - 1) (stereo n v))
        rw [stereo_reflectFirst, hs₂]
      · change linSph n 0 (linSph n 1 (linSph n (n - 1) (linSph n k x))) = _
        rw [linSph_comm (k := k) (n - 1), linSph_comm (k := k) 1, linSph_comm (k := k) 0]
        rfl
      · have h3 := sameSide_reflect_last (L ∘ₗ (reflectFirst n).toLinearMap)
        refine (h₁.iff_sameSide _).2 (h3.trans ?_)
        have h4 := congrArg flipFrame (hflip (j := n) le_rfl)
        rw [flipFrame_flipFrame] at h4
        exact h4 ▸ .refl _
      · have h3 := (FixedOrientation.positive_flipFrame_iff (o := B.fixedOrientation) hx hf₂).2 h₂
        have h5 : (fun i => L (reflectFirst n (r₂ (stdFrame n k i)))) =
          flipFrame fun i => L (stdFrame n k i) :=
          (funext fun i => by rw [hr₂]).trans (hflip hk.le)
        exact (congrArg (B.fixedOrientation.Positive (stereo n 0)) h5).mpr h3
  · have h₁' := (FixedOrientation.positive_flipFrame_iff (o := B.orientation) rfl hf₁).2 h₁
    by_cases h₂ : B.fixedOrientation.Positive (stereo n 0) fun i => L (stdFrame n k i)
    · refine ⟨_, isEquivalence_linear hk0 hk hB hL hs₂ (fun x => linSph_comm _ x)
        ((h₁'.iff_sameSide _).2 (sameSide_reflect_last L)) ?_⟩
      have h5 : (fun i => L (r₂ (stdFrame n k i))) = fun i => L (stdFrame n k i) :=
        funext fun i => by rw [hr₂]
      exact (congrArg (B.fixedOrientation.Positive (stereo n 0)) h5).mpr h₂
    · refine ⟨_, isEquivalence_linear hk0 hk hB hL stereo_reflectFirst (fun x => ?_) ?_ ?_⟩
      · change linSph n 0 (linSph n 1 (linSph n k x)) = _
        rw [linSph_comm (k := k) 1, linSph_comm (k := k) 0]
        rfl
      · exact (congrArg (B.orientation.Positive (stereo n 0)) (hflip le_rfl)).mpr h₁'
      · have h3 := (FixedOrientation.positive_flipFrame_iff (o := B.fixedOrientation) hx hf₂).2 h₂
        exact (congrArg (B.fixedOrientation.Positive (stereo n 0)) (hflip hk.le)).mpr h3

/-- **Objects `L`-equivalent to the linear one bound** a smooth involution of the disc, up to `≈`.
-/
theorem LEquivalent.exists_extendsOverDisc {hk0 : k ≠ 0} {hk : k ≤ n} {A : SphereInvolution n k}
    (h : A.LEquivalent (linear hk0 hk)) : ∃ B, A.Equivalent B ∧ B.ExtendsOverDisc := by
  obtain ⟨L', B', ⟨g, hg⟩, hA, ⟨K'⟩⟩ := h.symm.cylEquivalent
  have hg' := hg.symm
  let B := B'.conj g.symm
  let K : Cylinder (linear hk0 hk) B := K'.transport hg' (isEquivalence_conj B' g.symm) 0
  refine ⟨B, hA.trans ⟨_, isEquivalence_conj B' g.symm⟩, ?_⟩
  have hlo : ∀ x, ∀ t ≤ K.lo, K (x, t) = (linS n (k + 1) x, t) := K.eq_lo
  have hS := contMDiff_polarExt hlo K.contMDiff
  have hSi := involutive_polarExt hlo K.involutive
  set R := Real.exp K.hi with hR
  have hR0 : 0 < R := Real.exp_pos _
  -- The ball of radius `R` is invariant.
  have hK : ∀ z : USph n × ℝ, z.2 ≤ K.hi → (K z).2 ≤ K.hi := fun z hz => not_lt.1 fun h => by
    have h1 := congrArg Prod.snd ((K.involutive z).symm.trans (K.eq_hi (K z).1 (K z).2 h.le))
    exact h.not_ge (h1 ▸ hz)
  have hball : ∀ y : Euc (n + 1), ‖y‖ ≤ R → ‖polarExt (k + 1) K y‖ ≤ R := fun y hy => by
    by_cases h0 : y = 0
    · rw [h0, polarExt_of_lt hlo (by rw [norm_zero]; exact Real.exp_pos _), map_zero, norm_zero]
      exact hR0.le
    · have h1 := Real.exp_log (norm_pos_iff.2 h0)
      rw [← expPolar_sphNormalize h0, polarExt_polar, norm_expPolar]
      exact Real.exp_le_exp.2 (hK _ (Real.exp_le_exp.1 (h1.trans_le hy)))
  have hb : ∀ {y : Euc (n + 1)}, y ∈ closedBall 0 1 → ‖R • y‖ ≤ R := fun {y} hy => by
    rw [norm_smul, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_right hR0.le (mem_closedBall_zero_iff.1 hy)
  refine ⟨fun y => R⁻¹ • polarExt (k + 1) K (R • y), ?_, fun y hy => ?_, fun y _ => ?_, fun x => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun y => polarExt (k + 1) K (R • y) :=
      hS.contDiff.comp (contDiff_const_smul R)
    exact ((contDiff_const_smul R⁻¹).comp h1).contDiffOn
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact (mul_le_mul_of_nonneg_left (hball _ (hb hy)) (inv_nonneg.2 hR0.le)).trans_eq
      (inv_mul_cancel₀ hR0.ne')
  · change R⁻¹ • polarExt (k + 1) K (R • (R⁻¹ • polarExt (k + 1) K (R • y))) = y
    rw [smul_inv_smul₀ hR0.ne', hSi, inv_smul_smul₀ hR0.ne']
  · have h1 : R • (x : Euc (n + 1)) = expPolar n (x, K.hi) := rfl
    change R⁻¹ • polarExt (k + 1) K (R • (x : Euc (n + 1))) = _
    rw [h1, polarExt_polar, K.eq_hi x _ le_rfl]
    exact inv_smul_smul₀ hR0.ne' _

end SphereInvolution

end TopComb
