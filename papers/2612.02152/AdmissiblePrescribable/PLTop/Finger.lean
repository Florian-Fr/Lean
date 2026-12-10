module

public import AdmissiblePrescribable.PLTop.FingerHom
public import AdmissiblePrescribable.PLTop.Generic
public import AdmissiblePrescribable.PLTop.Crossing
public import AdmissiblePrescribable.PLTop.CrossMatrix
public import AdmissiblePrescribable.PLTop.FingerMove

@[expose] public section

/-!
# The finger construction

The proof of `FingerConstructionInput` (`PLTop/FingerMove.lean`) from `PLApproxInput` (proved:
`plApproxInput`). This finger-crossing proof replaces [paper, Lemma 5.1, Steps 1–2] (spheres and
pipes) and the count at an extension cell in Step 3 by a homotopy with a single crossing on
`I × μ`; see `docs/routes.tex`. Its steps, as numbered in the files below:
1. *margin* (`PLTop/Margin.lean`): `f` keeps the coincidence tuples of the cells of dimension
   `< (r-1)d` apart by some `m > 0`;
2. *design* (`PLTop/Design.lean`): linear maps `Bₖ` and functionals `γₖ` with `∑ₖ γₖ = 0`,
   `γₖ ∘ Bₖ = 0` on the tangent space of `μₖ`, and robust transversality;
3. *target point* (`PLTop/Generic.lean`): a generic `z*` such that the rays from the points
   `f yₖ` towards `z*` miss `f(|K|)`;
4. *homotopy* (`PLTop/Bump.lean`, `PLTop/FingerHom.lean`): the tips move towards `z*`, and the
   tip `k₀` crosses it;
5. *localization* (`PLTop/Margin.lean`, `PLTop/FingerHom.lean`): no coincidence on the cells of
   dimension `< (r-1)d` off the orbit of `μ`;
6. *counting on `μ`* (`PLTop/FingerHom.lean`, `PLTop/CrossMatrix.lean`): applying `∑ₖ γₖ` to
   the equations of a coincidence leaves exactly one crossing, and it is transverse;
7. *sign* (`PLTop/Design.lean`, `PLTop/CrossMatrix.lean`): negating one edge vector of the
   design flips the sign of the crossing.

Given a general-position map `f` and a cell `μ` of dimension `(r-1)d - 1`, the homotopy
`FingerData.H` (`PLTop/FingerHom.lean`) moves the tips `yₖ = bary μₖ` of the faces `μₖ` towards a
generic target point `z*`. The tip `k₀` crosses `z*` once, at `t = 5/8`, and then a straight line
joins the end of the finger move to a general-position approximation `g`.
* The homotopy has no coincidence on a cell of dimension `< (r-1)d` off the orbit of `μ`
  (margin and localization, `PLTop/Margin.lean`).
* On `μ` its only coincidence is the tip point `y` at `t = 5/8` (`FingerData.eq_of_mem_interPts`).
* Near the crossing the homotopy is affine, and its crossing matrix has explicit columns
  (`PLTop/CrossMatrix.lean`), so the crossing is transverse.
* Negating one edge vector of the design flips the crossing sign, so both signs occur.

This file: the endpoints and continuity of the homotopy, its affine form at the crossing, the
crossing columns (`FingerData.crossVec_eq_exVec`, `FingerData.isTransverseCrossing`), the
parameter conditions `FingerData.Good` with the coincidence counts that follow from them, and the
choice of parameters in `fingerConstruction`. `fingerMove_of_dc_pl` is [paper, Lemma 5.1] from
`DifferenceCochainInput` and `PLApproxInput`, both proved (`differenceCochainInput`,
`plApproxInput`); the final form is `fingerMove_unconditional`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

theorem minV_mem {s : Finset (Fin (N + 1))} (hs : s.Nonempty) : minV s ∈ s := by
  unfold minV
  simp only [hs, ↓reduceDIte]
  exact min'_mem s hs

namespace FingerData

variable {μ : Fin r → Finset (Fin (N + 1))} (F : FingerData r N d μ)
  (f g : (Fin (N + 1) → ℝ) → Fin d → ℝ)

/-! ### Phases and endpoints -/

theorem H₀_eq_H₀_one {t : ℝ} (ht : 3 / 4 ≤ t) : F.H₀ f t = F.H₀ f 1 := by
  have h1 : clamp01 (4 * t) = clamp01 (4 * 1) := by
    rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by norm_num)]
  have h2 : clamp01 (4 * t - 1) = clamp01 (4 * 1 - 1) := by
    rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by norm_num)]
  have h3 : clamp01 (4 * t - 2) = clamp01 (4 * 1 - 2) := by
    rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by norm_num)]
  funext p
  simp only [H₀, w, h1, h2, h3]

theorem H_eq_H₀ {t : ℝ} (ht : t ≤ 3 / 4) (p : Fin (N + 1) → ℝ) :
    F.H f g t p = F.H₀ f t p := by
  simp [H, clamp01_of_nonpos (show 4 * t - 3 ≤ 0 by linarith)]

theorem H_eq_line {t : ℝ} (ht : 3 / 4 ≤ t) (p : Fin (N + 1) → ℝ) :
    F.H f g t p = F.H₀ f 1 p + clamp01 (4 * t - 3) • (g p - F.H₀ f 1 p) := by
  rw [H, F.H₀_eq_H₀_one f ht]

theorem w_zero (k : Fin r) : F.w f k 0 = 0 := by
  unfold w
  rw [show (4 : ℝ) * 0 - 1 = -1 by norm_num, show (4 : ℝ) * 0 - 2 = -2 by norm_num,
    clamp01_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), clamp01_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
  simp

theorem H₀_zero (p : Fin (N + 1) → ℝ) : F.H₀ f 0 p = f p := by
  unfold H₀
  rw [show (4 : ℝ) * 0 = 0 by norm_num, clamp01_of_nonpos le_rfl]
  simp [w_zero]

theorem H_zero (p : Fin (N + 1) → ℝ) : F.H f g 0 p = f p := by
  rw [H, show (4 : ℝ) * 0 - 3 = -3 by norm_num, clamp01_of_nonpos (by norm_num), zero_smul,
    add_zero, H₀_zero]

theorem H_one (p : Fin (N + 1) → ℝ) : F.H f g 1 p = g p := by
  rw [H, show (4 : ℝ) * 1 - 3 = 1 by norm_num, clamp01_of_one_le le_rfl, one_smul,
    add_sub_cancel]

/-! ### Continuity -/

theorem continuous_clamp01_sub (c : ℝ) : Continuous fun t : ℝ => clamp01 (4 * t - c) :=
  continuous_clamp01.comp ((continuous_const.mul continuous_id).sub continuous_const)

theorem continuous_w (k : Fin r) : Continuous fun t => F.w f k t := by
  unfold w
  by_cases hk : k = F.k₀
  · simp only [hk, ↓reduceIte]
    exact ((continuous_clamp01_sub 1).smul continuous_const).add
      ((((continuous_const.mul (continuous_clamp01_sub 2)).sub (continuous_clamp01_sub 1)).mul
        continuous_const).smul continuous_const)
  · simp only [hk, ↓reduceIte, add_zero]
    exact (continuous_clamp01_sub 1).smul continuous_const

theorem continuousOn_H₀ {K : Cx N} (hf : ContinuousOn f K.space) :
    ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => F.H₀ f q.1 q.2) (Set.univ ×ˢ K.space) := by
  have hfs : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => f q.2) (Set.univ ×ˢ K.space) :=
    hf.comp continuous_snd.continuousOn fun q hq => hq.2
  unfold H₀
  refine (hfs.add (continuousOn_finsetSum _ fun k _ => ?_)).add
    (continuousOn_finsetSum _ fun k _ => ?_)
  · have h1 : Continuous fun q : ℝ × (Fin (N + 1) → ℝ) => clamp01 (4 * q.1) * F.outer k q.2 :=
      (continuous_clamp01.comp (continuous_const.mul continuous_fst)).mul
        ((continuous_tent _ _).comp continuous_snd)
    have h2 : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => F.L f k q.2)
        (Set.univ ×ˢ K.space) :=
      (continuous_const.add ((F.D.bmap k).continuous.comp
        (continuous_snd.sub continuous_const))).continuousOn
    exact h1.continuousOn.smul (h2.sub hfs)
  · have h3 : Continuous fun q : ℝ × (Fin (N + 1) → ℝ) => F.inner k q.2 • F.w f k q.1 :=
      ((continuous_tent _ _).comp continuous_snd).smul ((F.continuous_w f k).comp continuous_fst)
    exact h3.continuousOn

theorem continuousOn_H {K : Cx N} (hf : ContinuousOn f K.space) (hg : ContinuousOn g K.space) :
    ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => F.H f g q.1 q.2)
      (Set.Icc 0 1 ×ˢ K.space) := by
  have hH₀ := (F.continuousOn_H₀ f hf).mono fun q (hq : q ∈ Set.Icc 0 1 ×ˢ K.space) =>
    (⟨trivial, hq.2⟩ : q ∈ Set.univ ×ˢ K.space)
  have hH₁ : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => F.H₀ f 1 q.2)
      (Set.Icc 0 1 ×ˢ K.space) :=
    (F.continuousOn_H₀ f hf).comp (continuous_const.prodMk continuous_snd).continuousOn
      fun q hq => ⟨trivial, hq.2⟩
  have hgs : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => g q.2) (Set.Icc 0 1 ×ˢ K.space) :=
    hg.comp continuous_snd.continuousOn fun q hq => hq.2
  exact hH₀.add ((((continuous_clamp01_sub 3).comp continuous_fst).continuousOn).smul
    (hgs.sub hH₁))

/-! ### The affine form at the crossing -/

/-- The affine map that agrees with the homotopy near the crossing, on the tip `j`. -/
def tipAff (j : Fin r) : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  (((F.D.bmap j : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)).comp
      (LinearMap.snd ℝ ℝ (Fin (N + 1) → ℝ)) +
    (if j = F.k₀ then (LinearMap.fst ℝ ℝ (Fin (N + 1) → ℝ)).smulRight ((8 * F.s₀) • F.v₀)
      else 0)).toAffineMap) +
  AffineMap.const ℝ _ (f (bary (μ j)) - F.D.bmap j (bary (μ j)) + F.Q f j -
    (if j = F.k₀ then (5 * F.s₀) • F.v₀ else 0))

theorem tipAff_apply (j : Fin r) (t : ℝ) (p : Fin (N + 1) → ℝ) :
    F.tipAff f j (t, p) = f (bary (μ j)) + F.D.bmap j (p - bary (μ j)) + F.Q f j +
      (if j = F.k₀ then ((8 * t - 5) * F.s₀) • F.v₀ else 0) := by
  simp only [tipAff]
  split_ifs
  · simp [LinearMap.smulRight_apply, map_sub]
    module
  · simp [map_sub]
    abel

/-- The spatial part of `tipAff` at the crossing time. -/
def tipAffSpace (j : Fin r) : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  (F.D.bmap j : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)).toAffineMap +
    AffineMap.const ℝ _ (f (bary (μ j)) - F.D.bmap j (bary (μ j)) + F.Q f j)

theorem tipAffSpace_apply (j : Fin r) (p : Fin (N + 1) → ℝ) :
    F.tipAffSpace f j p = f (bary (μ j)) + F.D.bmap j (p - bary (μ j)) + F.Q f j := by
  simp [tipAffSpace, map_sub]
  abel

theorem tipAffSpace_linear (j : Fin r) :
    (F.tipAffSpace f j).linear = (F.D.bmap j : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := by
  simp [tipAffSpace]

variable (hμ : ∀ k, (μ k).Nonempty) (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l))
  (hρ : 0 < F.ρ) (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹)
include hμ hdisj hρ hρle

/-- Near the crossing, the homotopy is `tipAff` on the tip `j`. -/
theorem H_eq_tipAff (j : Fin r) {t : ℝ} (ht : |t - 5 / 8| < 1 / 8) {p : Fin (N + 1) → ℝ}
    (hp : dist p (bary (μ j)) < F.ρ / 4) : F.H f g t p = F.tipAff f j (t, p) := by
  have ht' : t ≤ 3 / 4 := by rw [abs_lt] at ht; linarith
  rw [F.H_eq_H₀ f g ht', F.H₀_eq_affine f hμ hdisj hρ hρle j ht hp, F.tipAff_apply]

/-- At the crossing time, the homotopy is `tipAffSpace` near the tip `j`. -/
theorem H_eq_tipAffSpace (j : Fin r) {p : Fin (N + 1) → ℝ}
    (hp : dist p (bary (μ j)) < F.ρ / 4) : F.H f g (5 / 8) p = F.tipAffSpace f j p := by
  rw [F.H_eq_tipAff f g hμ hdisj hρ hρle j (by norm_num) hp, F.tipAff_apply,
    F.tipAffSpace_apply]
  norm_num

/-- The tip point is a coincidence of the homotopy at the crossing time. -/
theorem H_bary (j : Fin r) : F.H f g (5 / 8) (bary (μ j)) = F.target := by
  rw [F.H_eq_H₀ f g (by norm_num), F.H₀_bary f hμ hdisj hρ hρle j]

/-- The time column of the crossing matrix. -/
theorem deriv_H_bary (j : Fin r) (a : Fin d) :
    deriv (fun t => F.H f g t (bary (μ j)) a) (5 / 8) =
      if j = F.k₀ then 8 * F.s₀ * F.v₀ a else 0 := by
  have hev : (fun t => F.H f g t (bary (μ j)) a) =ᶠ[nhds (5 / 8)] fun t =>
      (f (bary (μ j)) + F.Q f j) a + (if j = F.k₀ then (8 * t - 5) * F.s₀ * F.v₀ a else 0) := by
    filter_upwards [Metric.ball_mem_nhds (5 / 8 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [F.H_eq_tipAff f g hμ hdisj hρ hρle j ht (by rw [dist_self]; positivity),
      F.tipAff_apply]
    split_ifs <;> simp [smul_eq_mul]
  rw [hev.deriv_eq]
  split_ifs
  · have h1 : HasDerivAt (fun t : ℝ => (f (bary (μ j)) + F.Q f j) a +
        (8 * t - 5) * F.s₀ * F.v₀ a) (8 * F.s₀ * F.v₀ a) (5 / 8) := by
      have h := ((((hasDerivAt_id (5 / 8 : ℝ)).const_mul 8).sub_const 5).mul_const F.s₀).mul_const
        (F.v₀ a) |>.const_add ((f (bary (μ j)) + F.Q f j) a)
      convert h using 1
      · rfl
      · ring
    exact h1.deriv
  · simp

/-- The edge columns of the crossing matrix. -/
theorem lineDeriv_H_bary (j : Fin r) {v : Fin (N + 1)} (hv : v ∈ μ j) :
    lineDeriv ℝ (F.H f g (5 / 8)) (bary (μ j)) (vertVec (v : ℕ) - vertVec (minV (μ j) : ℕ)) =
      F.D.bmap j (vertVec (v : ℕ) - vertVec (minV (μ j) : ℕ)) := by
  have h := lineDeriv_eq_of_isAffineNear (f := F.H f g (5 / 8)) (bary_mem_openFace (hμ j))
    (ε := F.ρ / 4) (by positivity) (g := F.tipAffSpace f j)
    (fun z _ hz => F.H_eq_tipAffSpace f g hμ hdisj hρ hρle j hz) (minV_mem (hμ j)) hv
  rw [h, F.tipAffSpace_linear]
  rfl



/-- The columns of the crossing matrix at the crossing `(5/8, y)` are the explicit ones. -/
theorem crossVec_eq_exVec {c : ColIdx r} (hc : c ∈ crossColSet d μ) :
    crossVec (F.H f g) μ (5 / 8, fun k => bary (μ k)) c =
      exVec F.D F.k₀ ((8 * F.s₀) • F.v₀) c := by
  funext a
  rcases mem_crossColSet.1 hc with rfl | ⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩
  · simp only [crossVec, ite_true, exVec_time]
    rw [F.deriv_H_bary f g hμ hdisj hρ hρle a.1 a.2]
    simp only [Pi.smul_apply, smul_eq_mul]
  · have hj : toLex ((j : WithTop (Fin r)), (v : ℕ)) ≠ timeIdx r d := by simp [timeIdx]
    rw [exVec_edge _ _ _ hv]
    by_cases ha : a.1 = j
    · simp only [crossVec, hj, ite_false, colVec, ofLex_toLex, WithTop.coe_ne_top, ha,
        ite_true]
      rw [F.lineDeriv_H_bary f g hμ hdisj hρ hρle j (mem_of_mem_erase hv), F.D.bmap_edge _ hv]
    · have ha' : (j : WithTop (Fin r)) ≠ (a.1 : WithTop (Fin r)) := by
        rw [Ne, WithTop.coe_inj]; exact Ne.symm ha
      simp only [crossVec, hj, ite_false, colVec, ofLex_toLex, WithTop.coe_ne_top, ha', ha]
  · have hk : toLex ((⊤ : WithTop (Fin r)), (k : ℕ)) ≠ timeIdx r d := by
      simp only [timeIdx, ne_eq, toLex_inj, Prod.mk.injEq, true_and]
      exact Nat.ne_of_lt k.isLt
    rw [exVec_top]
    simp only [crossVec, hk, ite_false, colVec, ofLex_toLex, ite_true, Fin.val_inj]

/-- The crossing sign of the finger homotopy is the sign of `det (exMatrix D k₀ v₀)`. -/
theorem crossSign_eq (hs : 0 < F.s₀) (h : #(crossColSet d μ) = r * d) :
    crossSign (F.H f g) μ (5 / 8, fun k => bary (μ k)) =
      ((SignType.sign (exMatrix F.D F.k₀ F.v₀ h).det : SignType) : ℤ) := by
  rw [crossSign_eq_of_crossVec F.D F.k₀ ((8 * F.s₀) • F.v₀) h
    (fun c hc => F.crossVec_eq_exVec f g hμ hdisj hρ hρle hc), det_exMatrix_smul, sign_mul,
    sign_pos (by positivity : (0 : ℝ) < 8 * F.s₀), one_mul]

/-- `(5/8, y)` is a transverse crossing of the finger homotopy. -/
theorem isTransverseCrossing (hs : 0 < F.s₀) (hγ : F.D.γ F.k₀ F.v₀ ≠ 0)
    (h : #(crossColSet d μ) = r * d) :
    IsTransverseCrossing (F.H f g) μ (5 / 8, fun k => bary (μ k)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun i => bary_mem_openFace (hμ i), fun i => ?_, ?_⟩
  · refine ⟨min (1 / 8) (F.ρ / 4), by positivity, F.tipAff f i, fun t z ht _ hz => ?_⟩
    exact F.H_eq_tipAff f g hμ hdisj hρ hρle i (lt_of_lt_of_le ht (min_le_left _ _))
      (lt_of_lt_of_le hz (min_le_right _ _))
  · rw [F.crossSign_eq f g hμ hdisj hρ hρle hs h]
    have := det_exMatrix_ne_zero F.D F.k₀ F.v₀ hγ h
    rcases lt_or_gt_of_ne this with hlt | hlt
    · rw [sign_neg hlt]; decide
    · rw [sign_pos hlt]; decide

omit hμ hdisj hρ hρle

/-- On the straight-line phase, the homotopy stays within `‖g - H₀ 1‖` of `H₀ 1`. -/
theorem dist_H_le {t : ℝ} (ht : 3 / 4 ≤ t) (p : Fin (N + 1) → ℝ) :
    dist (F.H f g t p) (F.H₀ f 1 p) ≤ ‖g p - F.H₀ f 1 p‖ := by
  rw [F.H_eq_line f g ht, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (clamp01_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (clamp01_le_one _)

/-! ### The conditions on the parameters -/

/-- The conditions on the parameters used in steps 5 and 6: margin `m`, distance `η` of the far
rays from `f(|K|)`, continuity scale `β`, bound `Qmax` on `‖Qₖ‖`, lower bound `g` on `γₖ(Qₖ)`,
and robustness constant `C`. -/
structure Good (K : Cx N) (m η β Qmax g C : ℝ) : Prop where
  hμ : ∀ k, (μ k).Nonempty
  hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)
  hμK : ∀ k, μ k ∈ K.faces
  hρ : 0 < F.ρ
  hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹
  hnear : ∀ k, ∀ p ∈ K.space, dist p (bary (μ k)) < F.ρ →
    ‖f p - f (bary (μ k))‖ < β / 2 ∧ ‖F.D.bmap k (p - bary (μ k))‖ < β / 2
  hm : 0 < m
  hη : 0 < η
  hβm : β ≤ m / 4
  hβη : β ≤ η / 2
  hs : 0 < F.s₀
  hsm : F.s₀ * ‖F.v₀‖ ≤ m / 4
  hsη : F.s₀ * ‖F.v₀‖ ≤ η / 4
  hQ : ∀ k, ‖F.Q f k‖ ≤ Qmax
  hQpos : 0 < Qmax
  hseg : ∀ k, ∀ c ∈ Set.Icc (m / (2 * Qmax)) 1, ∀ q ∈ f '' K.space,
    η ≤ dist (f (bary (μ k)) + c • (F.target - f (bary (μ k)))) q
  hγv : F.D.γ F.k₀ F.v₀ = 1
  hg : 0 < g
  hγQ : ∀ k, g ≤ F.D.γ k (F.Q f k)
  hC : ∀ (u : Fin r → Fin (N + 1) → ℝ) (ζ : Fin d → ℝ) (δ : ℝ),
    (∀ k, ∀ v ∉ μ k, u k v = 0) → (∀ k, ∑ v, u k v = 0) →
    (∀ k, ‖F.D.bmap k (u k) - ζ‖ ≤ δ) → ∀ k, ‖u k‖ ≤ C * δ
  hsC : C * (F.s₀ * (Qmax / g + ‖F.v₀‖)) < F.ρ / 4

variable {F f}

/-- Off the orbit of `μ`, the finger move `H₀` has no coincidences on the cells of dimension
`< (r-1)d` (step 5). -/
theorem Good.interPts_H₀_eq_empty_of_notMem_orbit {K : Cx N} {dd : Fin r → ℕ}
    {m η β Qmax g C : ℝ} (hG : F.Good f K m η β Qmax g C)
    (hμc : IsCell K dd ((r - 1) * d - 1) μ)
    (hmarg : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)))
    {τ : Fin r → Finset (Fin (N + 1))} (hτ : IsPiCell K dd τ) (hdim : prodDim τ + 1 ≤ (r - 1) * d)
    (horb : ∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ τ) (t : ℝ) :
    interPts (F.H₀ f t) τ = ∅ :=
  interPts_eq_empty_of_margin hμc hτ hdim horb (hmarg τ hτ (by omega))
    (U := farSet f K η)
    (fun _ hp hfar => F.H₀_mem_farSet f hG.hμ hG.hdisj hG.hρ hG.hρle hG.hnear hG.hm hG.hβm
      hG.hβη hG.hs.le hG.hsm hG.hsη hG.hQ hG.hQpos hG.hseg t hp hfar)
    (fun _ hp hU => F.exists_mem_upCone f hG.hη hG.hρ hG.hρle t hp hU)

/-- Away from the crossing time, the finger move has no coincidences on the cells of dimension
`< (r-1)d` (steps 5 and 6). -/
theorem Good.interPts_H₀_eq_empty {K : Cx N} {dd : Fin r → ℕ} {m η β Qmax g C : ℝ}
    (hG : F.Good f K m η β Qmax g C) (hμc : IsCell K dd ((r - 1) * d - 1) μ)
    (hmarg : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)))
    {τ : Fin r → Finset (Fin (N + 1))} (hτ : IsPiCell K dd τ) (hdim : prodDim τ + 1 ≤ (r - 1) * d)
    {t : ℝ} (ht : t ≠ 5 / 8) : interPts (F.H₀ f t) τ = ∅ := by
  by_cases horb : ∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ τ
  · exact hG.interPts_H₀_eq_empty_of_notMem_orbit hμc hmarg hτ hdim horb t
  push Not at horb
  obtain ⟨π, rfl⟩ := horb
  rw [interPts_tupAct, Set.image_eq_empty]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hlow : prodDim μ < (r - 1) * d := by rw [prodDim_tupAct] at hdim; omega
  exact ht (F.eq_of_mem_interPts f hG.hμ hG.hdisj hG.hμK hG.hρ hG.hρle hG.hnear hG.hm hG.hη
    hG.hβm hG.hβη hG.hs hG.hsm hG.hsη hG.hQ hG.hQpos hG.hseg (hmarg μ hμc.1 hlow) hG.hγv hG.hg
    hG.hγQ hG.hC hG.hsC hx).1


/-- If `g` is within the margin of `H₀ 1`, the homotopy `F.H f g` misses the diagonal on the cells
of dimension `< (r-1)d` off the orbit of `μ`. -/
theorem Good.homInterPts_eq_empty {K : Cx N} {dd : Fin r → ℕ} {m η β Qmax gm C m' : ℝ}
    (hG : F.Good f K m η β Qmax gm C) (hμc : IsCell K dd ((r - 1) * d - 1) μ)
    (hmarg : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)))
    (hmarg' : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m' ≤ dist z (F.H₀ f 1 (x k)))
    {g : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hg : ∀ p ∈ K.space, ‖g p - F.H₀ f 1 p‖ < m')
    {τ : Fin r → Finset (Fin (N + 1))} (hτ : IsPiCell K dd τ) (hdim : prodDim τ + 1 ≤ (r - 1) * d)
    (horb : ∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ τ) : homInterPts (F.H f g) τ = ∅ := by
  ext ⟨t, x⟩
  simp only [homInterPts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hx
  rcases le_total t (3 / 4) with ht | ht
  · have : F.H f g t = F.H₀ f t := funext (F.H_eq_H₀ f g ht)
    rw [this, hG.interPts_H₀_eq_empty_of_notMem_orbit hμc hmarg hτ hdim horb t] at hx
    simp at hx
  · rw [interPts_eq_empty_of_dist_lt hτ.1 (hmarg' τ hτ (by omega))
      (fun p hp => lt_of_le_of_lt (F.dist_H_le f g ht p) (hg p hp))] at hx
    simp at hx

/-- If `g` is within the margin of `H₀ 1`, the homotopy `F.H f g` meets the diagonal on `I × μ`
only at the crossing `(5/8, y)`. -/
theorem Good.homInterPts_eq_singleton {K : Cx N} {dd : Fin r → ℕ} {m η β Qmax gm C m' : ℝ}
    (hG : F.Good f K m η β Qmax gm C) (hμc : IsCell K dd ((r - 1) * d - 1) μ)
    (hlow : prodDim μ < (r - 1) * d)
    (hmarg : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)))
    (hmarg' : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m' ≤ dist z (F.H₀ f 1 (x k)))
    {g : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hg : ∀ p ∈ K.space, ‖g p - F.H₀ f 1 p‖ < m') :
    homInterPts (F.H f g) μ = {(5 / 8, fun k => bary (μ k))} := by
  ext ⟨t, x⟩
  simp only [homInterPts, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hx⟩
    rcases le_total t (3 / 4) with ht | ht
    · have : F.H f g t = F.H₀ f t := funext (F.H_eq_H₀ f g ht)
      rw [this] at hx
      exact F.eq_of_mem_interPts f hG.hμ hG.hdisj hG.hμK hG.hρ hG.hρle hG.hnear hG.hm hG.hη
        hG.hβm hG.hβη hG.hs hG.hsm hG.hsη hG.hQ hG.hQpos hG.hseg (hmarg μ hμc.1 hlow) hG.hγv
        hG.hg hG.hγQ hG.hC hG.hsC hx
    · rw [interPts_eq_empty_of_dist_lt hμc.1.1 (hmarg' μ hμc.1 hlow)
        (fun p hp => lt_of_le_of_lt (F.dist_H_le f g ht p) (hg p hp))] at hx
      simp at hx
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨by norm_num, by norm_num⟩, fun i => bary_mem_face (hG.hμ i), fun i j => ?_⟩
    rw [F.H_bary f g hG.hμ hG.hdisj hG.hρ hG.hρle, F.H_bary f g hG.hμ hG.hdisj hG.hρ hG.hρle]

end FingerData


/-! ### The finger construction -/

/-- A continuous function vanishing at `0` is eventually below any positive bound, as `s ↓ 0`. -/
theorem eventually_nhdsGT_lt {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) (h0 : φ 0 = 0) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), φ s < c :=
  nhdsWithin_le_nhds (hφ.eventually_lt continuousAt_const (by rw [h0]; exact hc))

/-- Flipping one edge vector of the design if necessary, the crossing sign is the prescribed
`s = ±1`. -/
theorem exists_design_sign {μ : Fin r → Finset (Fin (N + 1))} (D1 : Design r N d μ) (k₀ : Fin r)
    (v₀ : Fin d → ℝ) (hγ : D1.γ k₀ v₀ ≠ 0) (h : #(crossColSet d μ) = r * d) {k₁ : Fin r}
    {v₁ : Fin (N + 1)} (hv : v₁ ∈ edges (μ k₁)) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ D : Design r N d μ, D.γ = D1.γ ∧
      ((SignType.sign (exMatrix D k₀ v₀ h).det : SignType) : ℤ) = s := by
  have hne := det_exMatrix_ne_zero D1 k₀ v₀ hγ h
  have hflip := det_exMatrix_flip D1 k₀ v₀ h hv
  rcases hs with rfl | rfl <;> rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨D1.flip k₁ v₁, rfl, by rw [hflip, sign_pos (neg_pos.2 hlt)]; rfl⟩
  · exact ⟨D1, rfl, by rw [sign_pos hlt]; rfl⟩
  · exact ⟨D1, rfl, by rw [sign_neg hlt]; rfl⟩
  · exact ⟨D1.flip k₁ v₁, rfl, by rw [hflip, sign_neg (neg_neg_of_pos hlt)]; rfl⟩

/-- **The finger construction**, from PL general-position approximation (`PLApproxInput`,
proved: `plApproxInput`). -/
theorem fingerConstruction (pl : PLApproxInput r d) : FingerConstructionInput r d := by
  intro dd hr hup hsum N K hK f hf μ hμc s hs
  have hr0 : 0 < r := by omega
  have hd2 : 2 ≤ d := by have := hup ⟨0, hr0⟩; omega
  have hdd : ∀ i, dd i ≤ d := fun i => by have := hup i; omega
  have hrd : 2 ≤ (r - 1) * d := by
    have : 1 ≤ r - 1 := by omega
    calc 2 = 1 * 2 := by norm_num
      _ ≤ (r - 1) * d := Nat.mul_le_mul this hd2
  have hlow : prodDim μ < (r - 1) * d := by rw [hμc.2]; omega
  have hμ : ∀ k, (μ k).Nonempty := hμc.1.nonempty
  have hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l) := hμc.1.2.1
  have hμK : ∀ k, μ k ∈ K.faces := hμc.1.1
  have hKd : ∀ σ ∈ K.faces, #σ + 1 ≤ d := fun σ hσ => by
    obtain ⟨i, hi⟩ := hK σ hσ
    have := hup i
    omega
  have hyK : ∀ k, bary (μ k) ∈ K.space := fun k => by
    rw [K.space_eq_biUnion_face]
    exact Set.mem_biUnion (hμK k) (bary_mem_face (hμ k))
  -- The margin of `f` on the cells of dimension `< (r-1)d`.
  obtain ⟨m, hm, hmarg⟩ := hf.exists_margin
  -- The tip images are not all equal, since `f` has no coincidences on `μ`.
  have hne : ∃ k l, f (bary (μ k)) ≠ f (bary (μ l)) := by
    by_contra hcon
    push Not at hcon
    have hx : (fun k => bary (μ k)) ∈ interPts f μ := ⟨fun k => bary_mem_face (hμ k), hcon⟩
    rw [hf.2.2.1 μ hμc.1 hlow] at hx
    simp at hx
  -- The linear design, with the prescribed crossing sign.
  have hle : ∀ k, #(μ k) ≤ d := by
    obtain ⟨π, hπ⟩ := hμc.1.2.2
    intro k
    have h1 : #(μ k) ≤ dd (π k) + 1 := hπ k
    have := hup (π k)
    omega
  have hsumμ : ∑ k, (#(μ k) - 1) + 1 = (r - 1) * d := by
    have h2 : ∑ k, (#(μ k) - 1) = (r - 1) * d - 1 := hμc.2
    omega
  obtain ⟨D0⟩ := exists_design hr hle hsumμ
  obtain ⟨D1, hD1⟩ := D0.exists_sum_neg hr (fun k => f (bary (μ k))) hne
  let k₀ : Fin r := ⟨0, hr0⟩
  obtain ⟨v₀, hv₀⟩ := D1.exists_γ_eq_one hr k₀
  have hcard : #(crossColSet d μ) = r * d := by
    rw [card_crossColSet, hμc.2]
    have h1 : (r - 1) * d + d = r * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨k₁, v₁, hv₁⟩ : ∃ k₁ v₁, v₁ ∈ edges (μ k₁) := by
    by_contra hcon
    push Not at hcon
    have h0 : prodDim μ = 0 := by
      have : prodDim μ = ∑ k, #(edges (μ k)) := by simp only [prodDim, dims, card_edges]
      rw [this]
      exact Finset.sum_eq_zero fun k _ =>
        Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem (hcon k))
    have h2 := hμc.2
    rw [h0] at h2
    omega
  obtain ⟨D, hDγ, hDs⟩ :=
    exists_design_sign D1 k₀ v₀ (by rw [hv₀]; exact one_ne_zero) hcard hv₁ hs
  have hγv : D.γ k₀ v₀ = 1 := by rw [hDγ]; exact hv₀
  have hS : ∑ k, D.γ k (f (bary (μ k))) < 0 := by rw [hDγ]; exact hD1
  -- The target point.
  have hOopen : IsOpen {z : Fin d → ℝ | ∀ k, 0 < D.γ k (z - f (bary (μ k)))} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
      ((D.γ k).continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨zs, hzO, hzoff⟩ :=
    exists_target_off_image hf.1 hKd (fun k => f (bary (μ k))) hOopen (D.exists_pos _ hS)
  -- The constants.
  set Qmax : ℝ := ∑ k, ‖zs - f (bary (μ k))‖ + 1 with hQmax
  have hQpos : 0 < Qmax := by positivity
  have hQ : ∀ k, ‖zs - f (bary (μ k))‖ ≤ Qmax := fun k => by
    have := Finset.single_le_sum (f := fun k => ‖zs - f (bary (μ k))‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ k)
    linarith
  obtain ⟨kmin, -, hkmin⟩ := Finset.exists_min_image Finset.univ
    (fun k => D.γ k (zs - f (bary (μ k)))) ⟨k₀, Finset.mem_univ _⟩
  have hgpos : 0 < D.γ kmin (zs - f (bary (μ kmin))) := hzO kmin
  have hγQ : ∀ k, D.γ kmin (zs - f (bary (μ kmin))) ≤ D.γ k (zs - f (bary (μ k))) :=
    fun k => hkmin k (Finset.mem_univ k)
  have hSc : IsClosed (f '' K.space) :=
    (K.isCompact_space.image_of_continuousOn hf.2.1).isClosed
  obtain ⟨η, hη, hseg⟩ := exists_pos_dist_segment hSc (fun k => f (bary (μ k))) zs hzoff
    (a := m / (2 * Qmax)) (by positivity)
  obtain ⟨C, hC, hrob⟩ := D.exists_robust
  set β : ℝ := min (m / 4) (η / 2) with hβ
  have hβpos : 0 < β := lt_min (by positivity) (by positivity)
  -- The radius `ρ` of the tents.
  have hnear : ∀ k, ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p ∈ K.space,
      dist p (bary (μ k)) < ρ →
        ‖f p - f (bary (μ k))‖ < β / 2 ∧ ‖D.bmap k (p - bary (μ k))‖ < β / 2 := by
    intro k
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousOn_iff.1 hf.2.1 _ (hyK k) (β / 2) (by positivity)
    have hδ' : 0 < min δ (β / 2 / (‖D.bmap k‖ + 1)) := lt_min hδ (by positivity)
    filter_upwards [Ioc_mem_nhdsGT hδ'] with ρ hρ p hp hpd
    have hpd' := lt_of_lt_of_le hpd hρ.2
    refine ⟨?_, ?_⟩
    · rw [← dist_eq_norm]
      exact hδf p hp (lt_of_lt_of_le hpd' (min_le_left _ _))
    · calc ‖D.bmap k (p - bary (μ k))‖ ≤ ‖D.bmap k‖ * ‖p - bary (μ k)‖ := (D.bmap k).le_opNorm _
        _ ≤ ‖D.bmap k‖ * (β / 2 / (‖D.bmap k‖ + 1)) := by
          gcongr
          rw [← dist_eq_norm]
          exact (lt_of_lt_of_le hpd' (min_le_right _ _)).le
        _ < β / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (D.bmap k)]
  have hρev : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 * ρ < ((N : ℝ) + 1)⁻¹ :=
    eventually_nhdsGT_lt (φ := fun ρ => 2 * ρ) (by fun_prop) (by norm_num) (by positivity)
  obtain ⟨ρ, ⟨hρnear, hρle⟩, hρpos⟩ :=
    (((Filter.eventually_all.2 hnear).and hρev).and eventually_mem_nhdsWithin).exists
  -- The amplitude `s₀` of the crossing.
  have hs1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s * ‖v₀‖ < m / 4 :=
    eventually_nhdsGT_lt (φ := fun s => s * ‖v₀‖) (by fun_prop) (by simp) (by positivity)
  have hs2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s * ‖v₀‖ < η / 4 :=
    eventually_nhdsGT_lt (φ := fun s => s * ‖v₀‖) (by fun_prop) (by simp) (by positivity)
  have hs3 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      C * (s * (Qmax / D.γ kmin (zs - f (bary (μ kmin))) + ‖v₀‖)) < ρ / 4 :=
    eventually_nhdsGT_lt
      (φ := fun s => C * (s * (Qmax / D.γ kmin (zs - f (bary (μ kmin))) + ‖v₀‖)))
      (by fun_prop) (by simp) (by have : (0 : ℝ) < ρ := hρpos; positivity)
  obtain ⟨s₀, ⟨⟨hsm, hsη⟩, hsC⟩, hs₀⟩ :=
    (((hs1.and hs2).and hs3).and eventually_mem_nhdsWithin).exists
  -- The finger move.
  let F : FingerData r N d μ := ⟨D, zs, k₀, v₀, s₀, ρ⟩
  have hG : F.Good f K m η β Qmax (D.γ kmin (zs - f (bary (μ kmin)))) C :=
    { hμ := hμ, hdisj := hdisj, hμK := hμK, hρ := hρpos, hρle := hρle.le, hnear := hρnear,
      hm := hm, hη := hη, hβm := min_le_left _ _, hβη := min_le_right _ _, hs := hs₀,
      hsm := hsm.le, hsη := hsη.le, hQ := hQ, hQpos := hQpos, hseg := hseg, hγv := hγv,
      hg := hgpos, hγQ := hγQ, hC := hrob, hsC := hsC }
  -- The margin of `h = H₀ 1`, and the general-position approximation `g` of `h`.
  have hh : ContinuousOn (F.H₀ f 1) K.space :=
    (F.continuousOn_H₀ f hf.2.1).comp (continuous_const.prodMk continuous_id).continuousOn
      fun p hp => ⟨Set.mem_univ _, hp⟩
  obtain ⟨m', hm', hmarg'⟩ := exists_margin_of_continuousOn hh
    {τ | IsPiCell K dd τ ∧ prodDim τ < (r - 1) * d}
    (fun τ hτ => ⟨hτ.1.1, hG.interPts_H₀_eq_empty hμc hmarg hτ.1 (by have := hτ.2; omega)
      (by norm_num)⟩)
  have hmarg'' : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m' ≤ dist z (F.H₀ f 1 (x k)) :=
    fun τ h1 h2 => hmarg' τ ⟨h1, h2⟩
  obtain ⟨g, hgGP, hgS, hgclose⟩ := pl dd hr hdd N K (F.H₀ f 1) hh m' hm'
  refine ⟨g, F.H f g, hgGP, hgS,
    ⟨F.continuousOn_H f g hf.2.1 hgGP.2.1, fun p _ => F.H_zero f g p, fun p _ => F.H_one f g p⟩,
    fun τ hτ hdim horb => hG.homInterPts_eq_empty hμc hmarg hmarg'' hgclose hτ hdim horb,
    (5 / 8, fun k => bary (μ k)), hG.homInterPts_eq_singleton hμc hlow hmarg hmarg'' hgclose,
    F.isTransverseCrossing f g hμ hdisj hρpos hρle.le hs₀ (by rw [hγv]; exact one_ne_zero)
      hcard, ?_⟩
  rw [F.crossSign_eq f g hμ hdisj hρpos hρle.le hs₀ hcard]
  exact hDs


/-- **Lemma 5.1** [paper] (`FingerMove`, without `⌊d/2⌋ ≤ d₁`) from tom Dieck's difference
cochains (`DifferenceCochainInput`) and PL general-position approximation (`PLApproxInput`). The
final form is `fingerMove_unconditional`. -/
theorem fingerMove_of_dc_pl (hDC : DifferenceCochainInput r d) (pl : PLApproxInput r d) :
    FingerMove r d :=
  fingerMove_of_inputs hDC (fingerConstruction pl)

end AdmissiblePrescribable

end
