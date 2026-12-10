module

public import AdmissiblePrescribable.PLTop.Surgery.Par.S9Input
public import AdmissiblePrescribable.PLTop.Surgery.SAsmHyp
public import AdmissiblePrescribable.PLTop.Surgery.SPrePL
public import AdmissiblePrescribable.PLTop.Surgery.SPreBd
public import AdmissiblePrescribable.PLTop.Surgery.SPreAvoid

@[expose] public section

/-!
# Clause 3♭ on `P` for the instantiation: `late_gp` (C1♭)

Clause 3♭ on `P` for `Pre.setup`, via `gpRel_P_of_input`:
* `S9Cells` from the PL facts of `W`, the taper and `dep` (`exists_cells`);
* the chart `Ξ((w, a), y) = G w + εc • S.disp (π w) (cons a y)` as convex injective pieces
  (`exists_chart`, from `hchart` on finitely many balls along the path);
* injectivity of the shifted extended base for small `(v, λ - 1)` (`base_injOn`);
* the remaining `S9Input` fields from `Pre`.
-/

noncomputable section

open Set Filter Topology Metric Module Matrix

namespace AdmissiblePrescribable

namespace SBox

/-! ### Generic constructions -/

/-- `S9Cells` from PL data on a convex domain where the base is injective. -/
theorem exists_cells_of_isPL {k q : ℕ} {Dom : Set (ℝ × (Fin k → ℝ))} (hDom : Convex ℝ Dom)
    {W₀ : ℝ × (Fin k → ℝ) → (Fin q → ℝ) × ℝ} {β : ℝ × (Fin k → ℝ) → ℝ}
    (hW : TauCeti.IsPiecewiseAffineOn W₀ Dom) (hβ : TauCeti.IsPiecewiseAffineOn β Dom)
    (hinj : InjOn W₀ Dom) :
    ∃ c : S9Cells k q, c.Dom = Dom ∧ c.W₀ = W₀ ∧ c.β = β := by
  obtain ⟨m, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hW
  obtain ⟨m', C', B, hC', hcov', heq'⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hβ
  let cl : Fin (m * m') → Set (ℝ × (Fin k → ℝ)) := fun ij =>
    Dom ∩ C (finProdFinEquiv.symm ij).1 ∩ C' (finProdFinEquiv.symm ij).2
  refine ⟨S9Cells.mk Dom W₀ β (m * m') cl
    (fun ij => (A (finProdFinEquiv.symm ij).1).toAffineMap)
    (fun ij => (B (finProdFinEquiv.symm ij).2).toAffineMap)
    (fun ij => (hDom.inter (hC _).convex).inter (hC' _).convex)
    (fun y hy => ?_)
    (fun ij y hy => heq _ ⟨hy.1, hy.2.1.2⟩)
    (fun ij y hy => heq' _ ⟨hy.1, hy.2.2⟩)
    (fun ij y hy y' hy' h => hinj hy.1.1 hy'.1.1 (by
      rw [heq _ ⟨hy.1.1, hy.1.2⟩, heq _ ⟨hy'.1.1, hy'.1.2⟩]; exact h)), rfl, rfl, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov' hy)
  refine mem_iUnion.2 ⟨finProdFinEquiv (i, j), ?_⟩
  simp only [cl, Equiv.symm_apply_apply]
  exact ⟨⟨hy, hi⟩, hj⟩

/-- A chart from a map PL and injective on `K`, and a domain covered by finitely many convex
subsets of `K`. -/
theorem exists_chart_of_isPL {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {Ξ : E × N → Fin d → ℝ}
    {K Dm : Set (E × N)} (hΞ : TauCeti.IsPiecewiseAffineOn Ξ K) (hinj : InjOn Ξ K) {nb : ℕ}
    (Bb : Fin nb → Set (E × N)) (hBc : ∀ j, Convex ℝ (Bb j)) (hBK : ∀ j, Bb j ⊆ K)
    (hcov : Dm ⊆ ⋃ j, Bb j) :
    ∃ c : Clause3.Chart E N d, c.Ξ = Ξ ∧ c.dom = Dm := by
  obtain ⟨m, C, A, hC, hcovK, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hΞ
  let Bp : Fin (nb * m) → Set (E × N) := fun ji =>
    Bb (finProdFinEquiv.symm ji).1 ∩ C (finProdFinEquiv.symm ji).2
  refine ⟨Clause3.Chart.mk Ξ Dm (nb * m) Bp
    (fun ji => (A (finProdFinEquiv.symm ji).2).toAffineMap)
    (fun ji => (hBc _).inter (hC _).convex)
    (fun ji x hx y hy h => hinj (hBK _ hx.1) (hBK _ hy.1) (by
      rw [heq _ ⟨hBK _ hx.1, hx.2⟩, heq _ ⟨hBK _ hy.1, hy.2⟩]; exact h))
    (fun x hx => ?_)
    (fun ji x hx => heq _ ⟨hBK _ hx.2.1, hx.2.2⟩), rfl, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcovK (hBK j hj))
  refine mem_iUnion.2 ⟨finProdFinEquiv (j, i), ?_⟩
  simp only [Bp, Equiv.symm_apply_apply]
  exact ⟨hj, hi⟩

/-- An affine map injective on a convex set with nonempty interior is antilipschitz. -/
theorem exists_antilip_of_injOn {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V →ᵃ[ℝ] E)
    {K : Set V} (hK : Convex ℝ K) (hint : (interior K).Nonempty) (hf : InjOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖x - y‖ ≤ C * ‖f x - f y‖ := by
  have hspan : vectorSpan ℝ K = ⊤ := by
    rw [← direction_affineSpan, (hK.interior_nonempty_iff_affineSpan_eq_top).1 hint,
      AffineSubspace.direction_top]
  have hinj : Function.Injective f.linear := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Clause3.linear_eq_zero_of_injOn hK f hf (hspan ▸ Submodule.mem_top) hv
  obtain ⟨C, -, hC⟩ := (LinearMap.injective_iff_antilipschitz f.linear).1 hinj
  refine ⟨C, C.2, fun x y => ?_⟩
  have h := hC.le_mul_dist x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at h
  have e : f x - f y = f.linear (x - y) := by
    rw [← vsub_eq_sub, ← vsub_eq_sub, f.linear_apply_vsub]
  rw [e]; exact h

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

/-- The `G`-domain base in path coordinates `(s, m)`: `W ε₁ t m = gP ε₁ (sP t, m)`. -/
def gP (ε₁ : ℝ) (y : ℝ × (Fin k → ℝ)) : Fin q → ℝ :=
  P.ΨG ε₁ (Shear.ι P.hnG y.1 (ε₁ • catV P.hkrG y.2 0))

theorem gP_injective {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) : Function.Injective (P.gP ε₁) := by
  rintro ⟨s, m⟩ ⟨s', m'⟩ h
  have h1 := P.hΨGinj ε₁ hε h
  have hs : s = s' := by
    have := congrFun h1 (Shear.i₀ P.hnG)
    rwa [Shear.ι_i₀, Shear.ι_i₀] at this
  have hz : ε₁ • catV P.hkrG m 0 = ε₁ • catV P.hkrG m' 0 := by
    ext j
    have := congrFun h1 ((blkEquiv P.hnG).symm (Sum.inl j))
    rwa [Shear.ι_inl, Shear.ι_inl] at this
  have hm := (catV_injective P.hkrG (smul_right_injective _ hε.1.ne' hz)).1
  rw [hs, hm]

theorem continuous_gP {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) : Continuous (P.gP ε₁) := by
  have hΨ : Continuous (P.ΨG ε₁) := by
    rw [← continuousOn_univ]; exact (P.hΨGpl ε₁ hε).continuousOn
  refine hΨ.comp ?_
  refine continuous_pi fun i => ?_
  simp only [Shear.ι, catV, Function.comp_apply]
  cases h : (blkEquiv P.hnG) i with
  | inl j =>
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    cases h' : (blkEquiv P.hkrG) j with
    | inl a =>
      simp only [Sum.elim_inl]
      exact continuous_const.mul ((continuous_apply a).comp continuous_snd)
    | inr a =>
      simp only [Sum.elim_inr, Pi.zero_apply, mul_zero]
      exact continuous_const
  | inr j => simpa using continuous_fst

/-- The box of path coordinates `[a, b] × {‖m‖ ≤ 1}`. -/
def pbox (a b : ℝ) : Set (ℝ × (Fin k → ℝ)) := Icc a b ×ˢ closedBall 0 1

theorem convex_pbox (a b : ℝ) : Convex ℝ (pbox (k := k) a b) :=
  (convex_Icc a b).prod (convex_closedBall 0 1)

theorem interior_pbox_nonempty {a b : ℝ} (hab : a < b) : (interior (pbox (k := k) a b)).Nonempty := by
  rw [pbox, interior_prod_eq, interior_Icc, interior_closedBall _ one_ne_zero]
  exact ⟨((a + b) / 2, 0), ⟨by linarith, by linarith⟩, mem_ball_self one_pos⟩

/-- The two-coordinate affine map `(s, m) ↦ a₀ + s • u + ε₁ • B m`. -/
def affSM (a₀ u : Fin q → ℝ) (ε₁ : ℝ) (B : Matrix (Fin q) (Fin k) ℝ) :
    ℝ × (Fin k → ℝ) →ᵃ[ℝ] (Fin q → ℝ) :=
  (((LinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight u) +
    ε₁ • ((Matrix.mulVecLin B).comp (LinearMap.snd ℝ ℝ (Fin k → ℝ)))).toAffineMap +
    AffineMap.const ℝ _ a₀

theorem affSM_apply (a₀ u : Fin q → ℝ) (ε₁ : ℝ) (B : Matrix (Fin q) (Fin k) ℝ)
    (y : ℝ × (Fin k → ℝ)) : affSM a₀ u ε₁ B y = y.1 • u + ε₁ • (B *ᵥ y.2) + a₀ := rfl

variable {P}

theorem gP_lo {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {y : ℝ × (Fin k → ℝ)} (hy : y ∈ pbox 0 (1 / 4)) :
    P.gP ε₁ y = affSM P.vX ((2 : ℝ) • (P.cg - P.vX)) ε₁ P.βX y := by
  have hm : ‖y.2‖ ≤ 1 := by simpa using hy.2
  rw [gP, P.hΨGlo ε₁ hε y.1 _ hy.1.2 (smul_catV0_norm hε.1 hm), catC_smul_catV0, affSM_apply,
    apexPath, ite_eq_left_of_eq_true _ _ (eq_true (by linarith [hy.1.2] : y.1 ≤ 1 / 2)), AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    smul_smul, mul_comm]
  abel

theorem gP_hi {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {y : ℝ × (Fin k → ℝ)} (hy : y ∈ pbox (3 / 4) 1) :
    P.gP ε₁ y = affSM (P.cg - (P.vY - P.cg)) ((2 : ℝ) • (P.vY - P.cg)) ε₁ P.βY y := by
  have hm : ‖y.2‖ ≤ 1 := by simpa using hy.2
  rw [gP, P.hΨGhi ε₁ hε y.1 _ hy.1.1 (smul_catV0_norm hε.1 hm), catC_smul_catV0, affSM_apply,
    apexPath, ite_eq_right_of_eq_false _ _ (eq_false (by linarith [hy.1.1] : ¬ y.1 ≤ 1 / 2)), AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    smul_smul, sub_smul, mul_comm, one_smul]
  abel

/-- **Antilipschitz near the ends of the path.** -/
theorem exists_antilip_ends {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ pbox (k := k) 0 1, ∀ y' ∈ pbox (k := k) 0 1,
      ((y.1 ≤ 1 / 4 ∧ y'.1 ≤ 1 / 4) ∨ (3 / 4 ≤ y.1 ∧ 3 / 4 ≤ y'.1)) →
      ‖y - y'‖ ≤ C * ‖P.gP ε₁ y - P.gP ε₁ y'‖ := by
  have hlo : InjOn (affSM P.vX ((2 : ℝ) • (P.cg - P.vX)) ε₁ P.βX) (pbox 0 (1 / 4)) :=
    fun y hy y' hy' h => (P.gP_injective hε) (by rw [gP_lo hε hy, gP_lo hε hy']; exact h)
  have hhi : InjOn (affSM (P.cg - (P.vY - P.cg)) ((2 : ℝ) • (P.vY - P.cg)) ε₁ P.βY)
      (pbox (3 / 4) 1) :=
    fun y hy y' hy' h => (P.gP_injective hε) (by rw [gP_hi hε hy, gP_hi hε hy']; exact h)
  obtain ⟨C₀, hC₀, h₀⟩ := exists_antilip_of_injOn _ (convex_pbox 0 (1 / 4))
    (interior_pbox_nonempty (by norm_num)) hlo
  obtain ⟨C₁, hC₁, h₁⟩ := exists_antilip_of_injOn _ (convex_pbox (3 / 4) 1)
    (interior_pbox_nonempty (by norm_num)) hhi
  refine ⟨max C₀ C₁, le_max_of_le_left hC₀, fun y hy y' hy' hc => ?_⟩
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hy0 : y ∈ pbox (k := k) 0 (1 / 4) := ⟨⟨hy.1.1, h1⟩, hy.2⟩
    have hy0' : y' ∈ pbox (k := k) 0 (1 / 4) := ⟨⟨hy'.1.1, h2⟩, hy'.2⟩
    rw [gP_lo hε hy0, gP_lo hε hy0']
    exact (h₀ y y').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hy1 : y ∈ pbox (k := k) (3 / 4) 1 := ⟨⟨h1, hy.1.2⟩, hy.2⟩
    have hy1' : y' ∈ pbox (k := k) (3 / 4) 1 := ⟨⟨h2, hy'.1.2⟩, hy'.2⟩
    rw [gP_hi hε hy1, gP_hi hε hy1']
    exact (h₁ y y').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Far pairs** (`|s - s'| ≥ 1/8`) have images at a positive distance. -/
theorem exists_far {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) :
    ∃ c₀ > 0, ∀ y ∈ pbox (k := k) 0 1, ∀ y' ∈ pbox (k := k) 0 1, 1 / 8 ≤ |y.1 - y'.1| →
      c₀ ≤ ‖P.gP ε₁ y - P.gP ε₁ y'‖ := by
  obtain ⟨c, hc, hfar⟩ := exists_pos_le_dist_image ((isCompact_Icc).prod (isCompact_closedBall 0 1))
    (P.continuous_gP hε).continuousOn ((P.gP_injective hε).injOn) (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨c, hc, fun y hy y' hy' h => ?_⟩
  have := hfar y hy y' hy' (h.trans (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _))
  rwa [dist_eq_norm] at this

theorem abs_max0_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

theorem abs_min_sub_le (a b c e : ℝ) : |min a b - min c e| ≤ |a - c| + |b - e| :=
  (abs_min_sub_min_le_max a b c e).trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

variable (P) in
/-- **The taper is Lipschitz**: slope `≤ 1/2` in `t`, `≤ T / rτ` in `m`. -/
theorem abs_taper_sub_le (A : Params k q d) (hr : 0 < A.rτ) (y y' : ℝ × (Fin k → ℝ)) :
    |P.taper A y - P.taper A y'| ≤ 1 / 2 * |y.1 - y'.1| + P.T / A.rτ * ‖y.2 - y'.2‖ := by
  have hT := P.hT
  have hc : 0 ≤ P.T / A.rτ := div_nonneg hT.le hr.le
  have hτ : |P.τP A y.2 - P.τP A y'.2| ≤ P.T / A.rτ * ‖y.2 - y'.2‖ := by
    simp only [τP, τfun]
    refine (abs_min_sub_le _ _ _ _).trans ?_
    rw [sub_self, abs_zero, zero_add, ← mul_sub, abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ((abs_max0_sub_le _ _).trans ?_) hc
    rw [show A.rτ - ‖y.2 - Pi.single P.i₀ (1 / 4)‖ - (A.rτ - ‖y'.2 - Pi.single P.i₀ (1 / 4)‖) =
      ‖y'.2 - Pi.single P.i₀ (1 / 4)‖ - ‖y.2 - Pi.single P.i₀ (1 / 4)‖ by ring]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [show y'.2 - Pi.single P.i₀ (1 / 4) - (y.2 - Pi.single P.i₀ (1 / 4)) = y'.2 - y.2 by abel,
      norm_sub_rev]
  have hr1 : |1 / 2 * max 0 (y.1 + 2 * (P.T / 2)) - 1 / 2 * max 0 (y'.1 + 2 * (P.T / 2))| ≤
      1 / 2 * |y.1 - y'.1| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((abs_max0_sub_le _ _).trans (le_of_eq ?_)) (by norm_num)
    congr 1; ring
  have hr2 : |1 / 2 * max 0 (1 + 2 * (P.T / 2) - y.1) - 1 / 2 * max 0 (1 + 2 * (P.T / 2) - y'.1)|
      ≤ 1 / 2 * |y.1 - y'.1| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((abs_max0_sub_le _ _).trans (le_of_eq ?_)) (by norm_num)
    rw [show 1 + 2 * (P.T / 2) - y.1 - (1 + 2 * (P.T / 2) - y'.1) = -(y.1 - y'.1) by ring, abs_neg]
  simp only [taper]
  refine (abs_max0_sub_le _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
  · linarith [abs_nonneg (y.1 - y'.1)]
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · linarith [mul_nonneg hc (norm_nonneg (y.2 - y'.2))]
    · linarith [mul_nonneg hc (norm_nonneg (y.2 - y'.2))]

variable (P) in
theorem taper_nonneg (A : Params k q d) (y : ℝ × (Fin k → ℝ)) : 0 ≤ P.taper A y := le_max_left _ _

variable (P) in
theorem taper_le (A : Params k q d) (y : ℝ × (Fin k → ℝ)) : P.taper A y ≤ P.T / 2 := by
  have hτ : P.τP A y.2 ≤ P.T / 2 := τfun_le _
  exact max_le (by linarith [P.hT]) ((min_le_left _ _).trans hτ)

/-- The collar depth `dep t = min t (min μ (1 - t))`. -/
def dep (t : ℝ) : ℝ := min t (min P.μ (1 - t))

variable (P) in
theorem t_eq_lo {t : ℝ} (ht : t ≤ 1 - P.μ) : t = P.dep t + (1 - 2 * P.μ) * P.sP t := by
  have h12 := P.one_sub_two_μ_pos
  have hμ := P.μ_lt
  rcases le_or_gt t P.μ with h | h
  · rw [sP_of_le h, dep, min_eq_left (le_min h (by linarith))]; ring
  · have hs : P.sP t = (t - P.μ) / (1 - 2 * P.μ) := by
      rw [sP, min_eq_right (by rw [div_le_one h12]; linarith),
        max_eq_right (div_nonneg (by linarith) h12.le)]
    have hd : min t (min P.μ (1 - t)) = P.μ := by
      rw [min_eq_left (by linarith : P.μ ≤ 1 - t), min_eq_right h.le]
    rw [hs, dep, hd, mul_div_cancel₀ _ h12.ne']
    ring

variable (P) in
theorem t_eq_hi {t : ℝ} (ht : P.μ ≤ t) : t = 2 * P.μ - P.dep t + (1 - 2 * P.μ) * P.sP t := by
  have h12 := P.one_sub_two_μ_pos
  have hμ := P.μ_lt
  rcases le_or_gt (1 - P.μ) t with h | h
  · rw [sP_of_ge h, dep, min_eq_right (min_le_of_right_le (by linarith)),
      min_eq_right (by linarith)]; ring
  · have hs : P.sP t = (t - P.μ) / (1 - 2 * P.μ) := by
      rw [sP, min_eq_right (by rw [div_le_one h12]; linarith),
        max_eq_right (div_nonneg (by linarith) h12.le)]
    have hd : min t (min P.μ (1 - t)) = P.μ := by
      rw [min_eq_left (by linarith : P.μ ≤ 1 - t), min_eq_right ht]
    rw [hs, dep, hd, mul_div_cancel₀ _ h12.ne']
    ring

variable (P) in
theorem sP_mem' (t : ℝ) : P.sP t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **The shifted extended base is injective** for small shifts `(v, σ)` (`λ = 1 + εc σ`). -/
theorem base_injOn {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {R : Matrix (Fin k) (Fin k) ℝ}
    (hRdet : R.det ≠ 0) (hR : ∀ m, ‖R *ᵥ m‖ ≤ ‖m‖) (A₀ : Params k q d) (hr : 0 < A₀.rτ) :
    ∃ s > 0, ∀ (v : Fin q → ℝ) (σ : ℝ), ‖v‖ < s → |P.εc * σ| < s →
      InjOn (fun y : ℝ × (Fin k → ℝ) => ((P.W ε₁ y.1 (R *ᵥ y.2) + P.taper A₀ y • v,
        (P.taper A₀ y - P.dep y.1) / P.εc + P.taper A₀ y * σ) : (Fin q → ℝ) × ℝ))
        {y | y.1 ∈ Icc (-P.T) (1 + P.T) ∧ ‖y.2‖ ≤ 1} := by
  obtain ⟨C, hC0, hC⟩ := exists_antilip_ends (k := k) hε
  obtain ⟨c₀, hc₀, hfar⟩ := exists_far (k := k) hε
  have hRinj : Function.Injective (Matrix.mulVecLin R) := fun m m' h => by
    have h' : R *ᵥ m = R *ᵥ m' := h
    have := congrArg (fun x => R⁻¹ *ᵥ x) h'
    simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hRdet)] using this
  obtain ⟨KR, -, hKR⟩ := (LinearMap.injective_iff_antilipschitz (Matrix.mulVecLin R)).1 hRinj
  have hKRm : ∀ m m' : Fin k → ℝ, ‖m - m'‖ ≤ KR * ‖R *ᵥ m - R *ᵥ m'‖ := fun m m' => by
    have h := hKR.le_mul_dist m m'
    rwa [dist_eq_norm, dist_eq_norm] at h
  have hT := P.hT
  have hT1 := P.hT1
  have hεc := P.hεc
  have hμ := P.μ_lt
  have h12 := P.one_sub_two_μ_pos
  set L := P.T / A₀.rτ with hL
  have hL0 : 0 ≤ L := div_nonneg hT.le hr.le
  set M := (1 / 2 + L * KR) * C with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) hC0
  refine ⟨min (1 / 4) (min c₀ (1 / (4 * (M + 1)))), by positivity, fun v σ hv hσ => ?_⟩
  have hv1 : ‖v‖ < c₀ := hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv2 : ‖v‖ < 1 / (4 * (M + 1)) := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hσ1 : |P.εc * σ| < 1 / 4 := hσ.trans_le (min_le_left _ _)
  have hMv : M * ‖v‖ ≤ 1 / 4 := by
    have : M * ‖v‖ ≤ M * (1 / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hv2.le hM0
    refine this.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  rintro ⟨t, m⟩ ⟨ht, hm⟩ ⟨t', m'⟩ ⟨ht', hm'⟩ heq
  simp only at ht hm ht' hm'
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  simp only at h1 h2
  set β := P.taper A₀ (t, m) with hβ
  set β' := P.taper A₀ (t', m') with hβ'
  set lm := 1 + P.εc * σ with hlm
  have hl1 : 3 / 4 < lm := by have := neg_abs_le (P.εc * σ); linarith
  have hl2 : lm < 5 / 4 := by have := le_abs_self (P.εc * σ); linarith
  have hE2 : lm * (β - β') = P.dep t - P.dep t' := by
    have h2' := congrArg (fun x => P.εc * x) h2
    simp only [mul_add, mul_div_cancel₀ _ hεc.ne'] at h2'
    rw [hlm]
    linarith
  -- the path coordinates
  set yg : ℝ × (Fin k → ℝ) := (P.sP t, R *ᵥ m) with hyg
  set yg' : ℝ × (Fin k → ℝ) := (P.sP t', R *ᵥ m') with hyg'
  have hyb : yg ∈ pbox (k := k) 0 1 := ⟨P.sP_mem' t, by simpa using (hR m).trans hm⟩
  have hyb' : yg' ∈ pbox (k := k) 0 1 := ⟨P.sP_mem' t', by simpa using (hR m').trans hm'⟩
  have hE1 : P.gP ε₁ yg - P.gP ε₁ yg' = (β' - β) • v := by
    have : P.W ε₁ t (R *ᵥ m) - P.W ε₁ t' (R *ᵥ m') = (β' - β) • v := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, h1, add_comm]
    exact this
  have hnorm : ‖P.gP ε₁ yg - P.gP ε₁ yg'‖ = |β - β'| * ‖v‖ := by
    rw [hE1, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have hΔT : |β - β'| ≤ P.T / 2 := by
    rw [abs_le]
    constructor <;> linarith [P.taper_nonneg A₀ (t, m), P.taper_le A₀ (t, m),
      P.taper_nonneg A₀ (t', m'), P.taper_le A₀ (t', m')]
  have hs_le : |P.sP t - P.sP t'| ≤ ‖yg - yg'‖ := by
    have := norm_fst_le (yg - yg')
    rwa [Prod.fst_sub, Real.norm_eq_abs] at this
  have hm_le : ‖m - m'‖ ≤ KR * ‖yg - yg'‖ := by
    refine (hKRm m m').trans (mul_le_mul_of_nonneg_left ?_ KR.2)
    have := norm_snd_le (yg - yg')
    rwa [Prod.snd_sub] at this
  -- `Δ = 0`
  have hΔ : β - β' = 0 := by
    by_cases hmid : t ∈ Icc P.μ (1 - P.μ) ∧ t' ∈ Icc P.μ (1 - P.μ)
    · have hd : P.dep t = P.dep t' := by
        have e : ∀ u ∈ Icc P.μ (1 - P.μ), P.dep u = P.μ := fun u hu => by
          rw [dep, min_eq_left (by linarith [hu.2] : P.μ ≤ 1 - u), min_eq_right hu.1]
        rw [e t hmid.1, e t' hmid.2]
      rw [hd, sub_self] at hE2
      exact (mul_eq_zero.1 hE2).resolve_left (by linarith)
    by_cases hf : 1 / 8 ≤ |P.sP t - P.sP t'|
    · exfalso
      have := hfar yg hyb yg' hyb' hf
      rw [hnorm] at this
      have : |β - β'| * ‖v‖ ≤ P.T / 2 * ‖v‖ := mul_le_mul_of_nonneg_right hΔT (norm_nonneg _)
      nlinarith [norm_nonneg v]
    push Not at hf
    -- the ends: both near `s = 0` or both near `s = 1`
    have hends : (P.sP t ≤ 1 / 4 ∧ P.sP t' ≤ 1 / 4 ∧ t ≤ 1 - P.μ ∧ t' ≤ 1 - P.μ) ∨
        (3 / 4 ≤ P.sP t ∧ 3 / 4 ≤ P.sP t' ∧ P.μ ≤ t ∧ P.μ ≤ t') := by
      have hab := abs_lt.1 hf
      have key : ∀ u, u < P.μ ∨ 1 - P.μ < u → P.sP u = 0 ∨ P.sP u = 1 := fun u hu => by
        rcases hu with hu | hu
        · exact Or.inl (sP_of_le hu.le)
        · exact Or.inr (sP_of_ge hu.le)
      have nz : ∀ u, 1 - P.μ ≤ u → P.sP u = 1 := fun u hu => sP_of_ge hu
      have nz' : ∀ u, u ≤ P.μ → P.sP u = 0 := fun u hu => sP_of_le hu
      push Not at hmid
      rcases (show t < P.μ ∨ 1 - P.μ < t ∨ t' < P.μ ∨ 1 - P.μ < t' by
        by_contra hc; push Not at hc
        exact absurd (hmid ⟨hc.1, hc.2.1⟩) (not_not.2 ⟨hc.2.2.1, hc.2.2.2⟩)) with h | h | h | h
      · have h0 := nz' t h.le
        refine Or.inl ⟨by linarith, by linarith, by linarith, ?_⟩
        by_contra hc; push Not at hc; have := nz t' hc.le; linarith
      · have h0 := nz t h.le
        refine Or.inr ⟨by linarith, by linarith, by linarith, ?_⟩
        by_contra hc; push Not at hc; have := nz' t' hc.le; linarith
      · have h0 := nz' t' h.le
        refine Or.inl ⟨by linarith, by linarith, ?_, by linarith⟩
        by_contra hc; push Not at hc; have := nz t hc.le; linarith
      · have h0 := nz t' h.le
        refine Or.inr ⟨by linarith, by linarith, ?_, by linarith⟩
        by_contra hc; push Not at hc; have := nz' t hc.le; linarith
    have hsc : |(1 - 2 * P.μ) * (P.sP t - P.sP t')| ≤ |P.sP t - P.sP t'| := by
      rw [abs_mul, abs_of_pos h12]
      have hμ0 : 0 < P.μ := by show 0 < P.T / 4; linarith
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have htt : |t - t'| ≤ |P.dep t - P.dep t'| + |P.sP t - P.sP t'| := by
      rcases hends with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
      · have e1 := P.t_eq_lo h3; have e2 := P.t_eq_lo h4
        have : t - t' = (P.dep t - P.dep t') + (1 - 2 * P.μ) * (P.sP t - P.sP t') := by
          linear_combination e1 - e2
        rw [this]
        exact (abs_add_le _ _).trans (by linarith [hsc])
      · have e1 := P.t_eq_hi h3; have e2 := P.t_eq_hi h4
        have : t - t' = -(P.dep t - P.dep t') + (1 - 2 * P.μ) * (P.sP t - P.sP t') := by
          linear_combination e1 - e2
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        linarith [hsc]
    have hant : ‖yg - yg'‖ ≤ C * (|β - β'| * ‖v‖) := by
      rw [← hnorm]
      refine hC yg hyb yg' hyb' ?_
      rcases hends with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    have hlip := P.abs_taper_sub_le A₀ hr (t, m) (t', m')
    simp only at hlip
    rw [← hL] at hlip
    have hdd : |P.dep t - P.dep t'| = lm * |β - β'| := by
      rw [← hE2, abs_mul, abs_of_pos (by linarith)]
    -- the contraction
    have key : |β - β'| ≤ 7 / 8 * |β - β'| := by
      have e1 : |β - β'| ≤ 1 / 2 * (lm * |β - β'| + ‖yg - yg'‖) + L * (KR * ‖yg - yg'‖) := by
        refine hlip.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hm_le hL0))
        refine mul_le_mul_of_nonneg_left (htt.trans ?_) (by norm_num)
        rw [hdd]; linarith
      have e2 : (1 / 2 + L * KR) * ‖yg - yg'‖ ≤ M * ‖v‖ * |β - β'| := by
        rw [hM]
        calc (1 / 2 + L * KR) * ‖yg - yg'‖ ≤ (1 / 2 + L * KR) * (C * (|β - β'| * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hant (by positivity)
          _ = (1 / 2 + L * KR) * C * ‖v‖ * |β - β'| := by ring
      have e3 : M * ‖v‖ * |β - β'| ≤ 1 / 4 * |β - β'| :=
        mul_le_mul_of_nonneg_right hMv (abs_nonneg _)
      have hprod : lm * |β - β'| ≤ 5 / 4 * |β - β'| :=
        mul_le_mul_of_nonneg_right hl2.le (abs_nonneg _)
      linarith [abs_nonneg (β - β')]
    have : |β - β'| = 0 := by linarith [abs_nonneg (β - β')]
    exact abs_eq_zero.1 this
  -- conclusion
  have hg : P.gP ε₁ yg = P.gP ε₁ yg' := by
    rw [← sub_eq_zero, hE1, show β' - β = -(β - β') by ring, hΔ, neg_zero, zero_smul]
  have hyy := P.gP_injective hε hg
  obtain ⟨hs, hRm⟩ := Prod.mk.inj hyy
  have hmm : m = m' := hRinj hRm
  have hd : P.dep t = P.dep t' := by rw [hΔ, mul_zero] at hE2; linarith
  have htt : t = t' := by
    by_cases hlo : t ≤ 1 - P.μ ∧ t' ≤ 1 - P.μ
    · rw [P.t_eq_lo hlo.1, P.t_eq_lo hlo.2, hd, hs]
    by_cases hhi : P.μ ≤ t ∧ P.μ ≤ t'
    · rw [P.t_eq_hi hhi.1, P.t_eq_hi hhi.2, hd, hs]
    exfalso
    push Not at hlo hhi
    by_cases h1 : t ≤ 1 - P.μ
    · have h2 := hlo h1
      have ht0 : t < P.μ := by by_contra hc; push Not at hc; linarith [hhi hc]
      rw [sP_of_le ht0.le, sP_of_ge h2.le] at hs
      norm_num at hs
    · push Not at h1
      have ht0 : t' < P.μ := by
        by_contra hc; push Not at hc
        exact absurd (hhi (by linarith)) (not_lt.2 hc)
      rw [sP_of_ge h1.le, sP_of_le ht0.le] at hs
      norm_num at hs
  rw [htt, hmm]

/-! ### PL facts and the cells -/

theorem pl_fst' : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => y.1) univ :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).toContinuousAffineMap univ

theorem pl_snd' : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => y.2) univ :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).toContinuousAffineMap univ

variable (P) in
theorem isPL_taper (A : Params k q d) : TauCeti.IsPiecewiseAffineOn (P.taper A) univ := by
  have hτ : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => P.τP A y.2) univ :=
    (isPL_τfun _ _ _ _).comp pl_snd' (mapsTo_univ _ _)
  have hr1 : TauCeti.IsPiecewiseAffineOn
      (fun y : ℝ × (Fin k → ℝ) => 1 / 2 * max 0 (y.1 + 2 * (P.T / 2))) univ :=
    Box.pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
      (pl_fst'.add (TauCeti.isPiecewiseAffineOn_const _ _))) (1 / 2)
  have hr2 : TauCeti.IsPiecewiseAffineOn
      (fun y : ℝ × (Fin k → ℝ) => 1 / 2 * max 0 (1 + 2 * (P.T / 2) - y.1)) univ :=
    Box.pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
      ((TauCeti.isPiecewiseAffineOn_const _ _).sub pl_fst')) (1 / 2)
  exact ((TauCeti.isPiecewiseAffineOn_const 0 _).max (hτ.min (hr1.min hr2))).congr fun y _ => rfl

variable (P) in
theorem isPL_dep : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => P.dep y.1) univ :=
  (pl_fst'.min ((TauCeti.isPiecewiseAffineOn_const P.μ _).min
    ((TauCeti.isPiecewiseAffineOn_const 1 _).sub pl_fst'))).congr fun _ _ => rfl

/-- The extended base at zero shift: `(W, (taper - dep) / εc)`. -/
def W₀ (ε₁ : ℝ) (R : Matrix (Fin k) (Fin k) ℝ) (A₀ : Params k q d) (y : ℝ × (Fin k → ℝ)) :
    (Fin q → ℝ) × ℝ :=
  (P.W ε₁ y.1 (R *ᵥ y.2), (P.taper A₀ y - P.dep y.1) / P.εc)

theorem isPL_W₀ {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) (R : Matrix (Fin k) (Fin k) ℝ)
    (A₀ : Params k q d) : TauCeti.IsPiecewiseAffineOn (P.W₀ ε₁ R A₀) univ := by
  have hRm : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => R *ᵥ y.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((LinearMap.toContinuousLinearMap (mulVecLin R)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))).toContinuousAffineMap univ
  have hW : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => P.W ε₁ y.1 (R *ᵥ y.2))
      univ := (P.isPL_W hε).comp (pl_fst'.prodMk hRm) (mapsTo_univ _ _)
  have ha : TauCeti.IsPiecewiseAffineOn
      (fun y : ℝ × (Fin k → ℝ) => (P.taper A₀ y - P.dep y.1) / P.εc) univ :=
    (Box.pl_const_mul ((P.isPL_taper A₀).sub (P.isPL_dep)) (1 / P.εc)).congr fun y _ => by
      simp only; ring
  exact hW.prodMk ha

/-- The domain of the base: `[-T, 1 + T] × {‖m‖ ≤ 1}`. -/
def bDom : Set (ℝ × (Fin k → ℝ)) := {y | y.1 ∈ Icc (-P.T) (1 + P.T) ∧ ‖y.2‖ ≤ 1}

theorem convex_bDom : Convex ℝ (P.bDom (k := k)) := by
  have : P.bDom (k := k) = Icc (-P.T) (1 + P.T) ×ˢ closedBall 0 1 := by
    ext y; simp [bDom, mem_closedBall, dist_zero_right]
  rw [this]; exact (convex_Icc _ _).prod (convex_closedBall 0 1)

/-! ### The chart -/

local notation "Ech" => ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ)

/-- The chart `Ξ((w, a), y) = G w + εc • S.disp (π w) (cons a y)`. -/
def Ξc (z : ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ)) : Fin d → ℝ :=
  P.G z.1.1 + P.εc • P.S.disp (P.π z.1.1) (Fin.cons z.1.2 z.2)

/-- The chart domain: base within `r` of the path, fibre in the unit box. -/
def tubeK (r : ℝ) : Set (((Fin q → ℝ) × ℝ) × (Fin nN → ℝ)) :=
  {z | (∃ s ∈ Icc (0 : ℝ) 1, dist z.1.1 (apexPath P.vX P.cg P.vY s) ≤ r) ∧ |z.1.2| ≤ 1 ∧
    ‖z.2‖ ≤ 1}

theorem abs_cons_le {a : ℝ} {y : Fin nN → ℝ} (ha : |a| ≤ 1) (hy : ‖y‖ ≤ 1)
    (i : Fin (nN + 1)) : |(Fin.cons a y : Fin (nN + 1) → ℝ) i| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simp only [Fin.cons_succ]
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm y j).trans hy

theorem isPL_Ξc : TauCeti.IsPiecewiseAffineOn P.Ξc (P.tubeK (nN := nN) P.rT) := by
  have h11 : TauCeti.IsPiecewiseAffineOn
      (fun z : ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ) => z.1.1) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.fst ℝ (Fin q → ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((Fin q → ℝ) × ℝ) (Fin nN → ℝ))).toContinuousAffineMap univ
  have hG : TauCeti.IsPiecewiseAffineOn (fun z : ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ) => P.G z.1.1)
      (P.tubeK P.rT) :=
    P.hGpl.comp (h11.mono (subset_univ _)) fun z hz => (P.htube _ hz.1).1
  have hcons : TauCeti.IsPiecewiseAffineOn
      (fun z : ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ) => (Fin.cons z.1.2 z.2 : Fin (nN + 1) → ℝ))
      univ :=
    SChart.isPL_of_linear _ (fun x y => by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp) (fun a x => by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp) univ
  have hin : TauCeti.IsPiecewiseAffineOn
      (fun z : ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ) =>
        ((P.π z.1.1, Fin.cons z.1.2 z.2) : ℝ × (Fin (nN + 1) → ℝ))) univ :=
    ((isPL_pathParam _ _ _).comp h11 (mapsTo_univ _ _)).prodMk hcons
  have hd : TauCeti.IsPiecewiseAffineOn
      (fun z : ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ) =>
        P.εc • P.S.disp (P.π z.1.1) (Fin.cons z.1.2 z.2)) univ :=
    ((P.S.isPL.comp hin (mapsTo_univ _ _)).clm_comp
      (P.εc • ContinuousLinearMap.id ℝ (Fin d → ℝ))).congr fun z _ => by simp
  exact (hG.vadd (hd.mono (subset_univ _))).congr fun z _ => rfl

theorem injOn_Ξc : InjOn P.Ξc (P.tubeK (nN := nN) P.rT) := by
  rintro ⟨⟨w, a⟩, y⟩ ⟨hw, ha, hy⟩ ⟨⟨w', a'⟩, y'⟩ ⟨hw', ha', hy'⟩ h
  obtain ⟨hb, hz⟩ := P.hchart w w' hw hw' _ _ (abs_cons_le ha hy) (abs_cons_le ha' hy') h
  have h0 : a = a' := by simpa using congrFun hz 0
  have h1 : y = y' := by
    have := congrArg Fin.tail hz
    simpa only [Fin.tail_cons] using this
  rw [hb, h0, h1]

/-- **The chart as convex injective pieces**, on the domain within `rT - ε₀/2` of the path. -/
theorem exists_chart : ∃ c : Clause3.Chart ((Fin q → ℝ) × ℝ) (Fin nN → ℝ) d,
    c.Ξ = P.Ξc ∧ c.dom = P.tubeK (P.rT - P.ε₀ / 2) := by
  set γ := apexPath P.vX P.cg P.vY
  have hγ : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image (continuous_apexPath _ _ _)
  have hε2 : 0 < P.ε₀ / 2 := by linarith [P.hε₀]
  obtain ⟨t, ht⟩ := hγ.elim_finite_subcover (fun s : Icc (0 : ℝ) 1 => ball (γ s) (P.ε₀ / 2))
    (fun _ => isOpen_ball) (fun x ⟨s, hs, hx⟩ => mem_iUnion.2 ⟨⟨s, hs⟩, by
      rw [← hx]; exact mem_ball_self hε2⟩)
  let e := t.equivFin
  let sj : Fin t.card → Icc (0 : ℝ) 1 := fun j => (e.symm j : Icc (0 : ℝ) 1)
  let Bb : Fin t.card → Set (((Fin q → ℝ) × ℝ) × (Fin nN → ℝ)) := fun j =>
    (closedBall (γ (sj j)) P.rT ×ˢ Icc (-1) 1) ×ˢ closedBall 0 1
  refine exists_chart_of_isPL P.isPL_Ξc P.injOn_Ξc Bb
    (fun j => ((convex_closedBall _ _).prod (convex_Icc _ _)).prod (convex_closedBall _ _))
    (fun j z hz => ⟨⟨sj j, (sj j).2, hz.1.1⟩, abs_le.2 hz.1.2, by simpa using hz.2⟩) ?_
  rintro z ⟨⟨s, hs, hz⟩, ha, hy⟩
  obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 (ht ⟨s, hs, rfl⟩)
  refine mem_iUnion.2 ⟨e ⟨j, hjt⟩, ⟨⟨?_, abs_le.1 ha⟩, by simpa using hy⟩⟩
  have hsj : sj (e ⟨j, hjt⟩) = j := by simp [sj]
  rw [mem_closedBall, hsj]
  have := dist_triangle z.1.1 (γ s) (γ j)
  have h2 : dist (γ s) (γ j) < P.ε₀ / 2 := mem_ball.1 (by simpa using hj)
  linarith

/-! ### Clause 3♭ on `P`: `late_gp` -/

variable (P) in
theorem taper_congr {A A' : Params k q d} (h : A.rτ = A'.rτ) : P.taper A = P.taper A' := by
  funext y; simp only [taper, τP, h]

end Pre

namespace Pre

variable {d p q k nN : ℕ}

set_option linter.unusedVariables false in
/-- **Clause 3♭ on `P`** (`S9Cells` and `S9Input` from `Pre`, then `gpRel_P_of_input`). -/
theorem late_gp {H : ConeHyp d p q k} {P : Pre k nN q d p} (hP : P.Fits H)
    {c' : Fin d → ℝ} {δ : ℝ} (hc : P.ApexOK H c' δ) :
    P.LateRes c' (fun A hA =>
      GPRel ((P.setup A hA).Pset (1 / 8)) (P.setup A hA).F' H.C H.n H.Z H.W) := by
  intro ε₁ hε R rτ hRT
  obtain ⟨hr, hdet, hRn⟩ := hRT
  set A₀ : Params k q d := ⟨c', ε₁, 0, 1, R, rτ⟩ with hA₀
  obtain ⟨s₀, hs₀, hinj⟩ := P.base_injOn hε hdet.ne' hRn A₀ hr.1
  have hW₀inj : InjOn (P.W₀ ε₁ R A₀) P.bDom := by
    have h := hinj 0 0 (by simpa using hs₀) (by simpa using hs₀)
    refine h.congr fun y _ => ?_
    simp [W₀]
  obtain ⟨cells, hcD, hcW, hcβ⟩ := exists_cells_of_isPL (q := q) P.convex_bDom
    ((P.isPL_W₀ hε R A₀).mono (subset_univ _)) ((P.isPL_taper A₀).mono (subset_univ _)) hW₀inj
  obtain ⟨Ξ, hΞ, hΞdom⟩ := P.exists_chart (nN := nN)
  have := H.hι
  have hkq : k < q := by have := H.hpd; have := P.hp; have := P.hd; omega
  have hdp : (d : ℤ) - p = q - k := by have := P.hp; have := P.hd; omega
  have hε₀ := P.hε₀
  refine ⟨min s₀ (P.ε₀ / 2), lt_min hs₀ (by linarith), ?_⟩
  filter_upwards [gpRel_P_of_input cells Ξ hkq hdp H.h H.F H.hF H.C H.n H.Z H.W H.hC H.hZ H.hGP
    H.hrel] with v' hv'
  intro A hA hAc hAε hAR hAr hAv hAl hvs hls
  have hτ : P.taper A = P.taper A₀ := P.taper_congr (by rw [hAr])
  have hbase : ∀ y, cells.base v' y = (P.W ε₁ y.1 (R *ᵥ y.2) + P.taper A₀ y • v'.1,
      (P.taper A₀ y - P.dep y.1) / P.εc + P.taper A₀ y * v'.2) := fun y => by
    simp only [S9Cells.base, hcW, hcβ, W₀]
    rfl
  have hlam : A.lam = 1 + P.εc * v'.2 := hAl
  have hT := P.hT
  have hεc := P.hεc
  -- the push is the taper near the core
  have hpush : ∀ x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ), ‖x.2.2‖ ≤ 1 / 8 →
      P.push A x.1 x.2.1 ‖x.2.2‖ = P.taper A₀ (x.1, x.2.1) := fun x hx => by
    rw [P.push_of_le A hx, hτ]
  refine hv' (P.setup A hA) (1 / 8) (show P.h = H.h from hP.h) (show P.F = H.F from hP.F) ?_
  refine ⟨by norm_num, hA.hε.1, fun x hx => by rw [hcD]; exact ⟨hx.1, hx.2.1⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- hbase
    intro x hx hz
    rw [hbase]
    refine ⟨?_, ?_⟩
    · show P.W ε₁ x.1 (R *ᵥ x.2.1) + P.taper A₀ (x.1, x.2.1) • v'.1 =
        P.W A.ε₁ x.1 (A.R *ᵥ x.2.1) +
          (((P.data A).z0 x.1 x.2.1 ‖x.2.2‖ + (P.data A).dep x.1) / (P.data A).lam) • A.v
      rw [P.push_div hA, hpush x hz, hAε, hAR, hAv]
    · have h := P.push_eq (A := A) x.1 x.2.1 ‖x.2.2‖
      rw [hpush x hz, hlam] at h
      show _ = (P.data A).z0 x.1 x.2.1 ‖x.2.2‖ / P.εc
      have hz0 : (P.data A).z0 x.1 x.2.1 ‖x.2.2‖ =
          (1 + P.εc * v'.2) * P.taper A₀ (x.1, x.2.1) - P.dep x.1 := by
        have : (P.data A).dep x.1 = P.dep x.1 := rfl
        linarith
      rw [hz0]
      field_simp
      ring
  · -- hpush0
    intro x hx hz h0
    rw [hcβ] at h0
    have h := P.push_eq (A := A) x.1 x.2.1 ‖x.2.2‖
    rw [hpush x hz, h0, mul_zero] at h
    show (P.data A).z0 x.1 x.2.1 ‖x.2.2‖ = -(P.data A).dep x.1
    linarith
  · -- hsat
    intro x hx
    obtain ⟨hxb, ht, hz, hτx⟩ := hx
    have hμ0 : 0 < P.μ := by show 0 < P.T / 4; linarith
    have hμ := P.μ_lt
    refine ⟨?_, P.τD hA _ (by
      have h' : P.μ / 2 ≤ (P.data A).τ x.2.1 := hτx
      linarith)⟩
    rw [hcβ, ← congrFun hτ]
    have h1 : 0 < P.τP A x.2.1 := by
      have : (P.setup A hA).D.μ / 2 ≤ (P.setup A hA).D.τ x.2.1 := hτx
      change P.μ / 2 ≤ P.τP A x.2.1 at this
      linarith
    have h2 : 0 < 1 / 2 * max 0 (x.1 + 2 * (P.T / 2)) := by
      have : 0 < x.1 + 2 * (P.T / 2) := by
        have : P.μ ≤ x.1 := ht.1; linarith
      positivity
    have h3 : 0 < 1 / 2 * max 0 (1 + 2 * (P.T / 2) - x.1) := by
      have : 0 < 1 + 2 * (P.T / 2) - x.1 := by
        have : x.1 ≤ 1 - P.μ := ht.2; linarith
      positivity
    simp only [taper]
    exact (lt_max_of_lt_right (lt_min h1 (lt_min h2 h3))).ne'
  · -- hz0
    intro x hx _
    exact P.abs_z0_le hA hx.1 _
  · -- hinj
    have h := hinj v'.1 v'.2 (by rw [← hAv]; exact hvs.trans_le (min_le_left _ _))
      (by rw [← sub_eq_iff_eq_add'.2 hlam]; exact hls.trans_le (min_le_left _ _))
    exact h.congr fun y _ => (hbase y).symm
  · -- hΞ
    intro x hx hz w hw
    rw [hΞ, hΞdom, hbase]
    have hb1 : P.W ε₁ x.1 (R *ᵥ x.2.1) + P.taper A₀ (x.1, x.2.1) • v'.1 =
        P.Ws A x.1 x.2.1 ‖x.2.2‖ := by
      rw [Ws, hpush x hz, hAε, hAR, hAv]
    have hb2 : (P.taper A₀ (x.1, x.2.1) - P.dep x.1) / P.εc + P.taper A₀ (x.1, x.2.1) * v'.2 =
        (P.data A).z0 x.1 x.2.1 ‖x.2.2‖ / P.εc := by
      have h := P.push_eq (A := A) x.1 x.2.1 ‖x.2.2‖
      rw [hpush x hz, hlam] at h
      have : (P.data A).dep x.1 = P.dep x.1 := rfl
      rw [show (P.data A).z0 x.1 x.2.1 ‖x.2.2‖ =
        (1 + P.εc * v'.2) * P.taper A₀ (x.1, x.2.1) - P.dep x.1 by linarith]
      field_simp
      ring
    simp only at hb1 hb2 ⊢
    rw [hb1, hb2]
    refine ⟨⟨?_, ?_, hw⟩, rfl⟩
    · -- within `rT - ε₀/2` of the path
      have hRm : ‖A.R *ᵥ x.2.1‖ ≤ 1 := (hA.hR _).trans hx.2.1
      refine ⟨P.sP x.1, sP_mem x.1, ?_⟩
      have h1 := P.hΨGdist A.ε₁ hA.hε (P.sP x.1) _ (smul_catV0_norm hA.hε.1 hRm)
      change dist (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1)) _ ≤ _ at h1
      have hp0 := push_nonneg P A x.1 x.2.1 ‖x.2.2‖
      have hp1 := push_le P A x.1 x.2.1 ‖x.2.2‖
      have hT1 := P.hT1
      have hvv : ‖A.v‖ < P.ε₀ / 2 := hvs.trans_le (min_le_right _ _)
      have hpv : ‖P.push A x.1 x.2.1 ‖x.2.2‖ • A.v‖ ≤ P.ε₀ / 8 := by
        rw [norm_smul, Real.norm_of_nonneg hp0]
        nlinarith [norm_nonneg A.v]
      have h2 : dist (P.Ws A x.1 x.2.1 ‖x.2.2‖) (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1)) ≤ P.ε₀ / 8 := by
        rw [Ws, dist_eq_norm, add_sub_cancel_left]; exact hpv
      have h3 := dist_triangle (P.Ws A x.1 x.2.1 ‖x.2.2‖) (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1))
        (apexPath P.vX P.cg P.vY (P.sP x.1))
      have := P.hKG
      nlinarith [mul_le_mul_of_nonneg_left hA.hε.2 P.hKG0]
    · rw [abs_div, abs_of_pos hεc, div_le_one hεc]
      exact P.abs_z0_le hA hx.1 _
  · -- hbd: outside the box, or on a face
    intro x hx
    by_cases hb : x ∈ Data.box (k := k) (nN := nN) (-P.T) (1 + P.T)
    · show (P.data A).Q (clX (-P.T) (1 + P.T) x).1 (clX (-P.T) (1 + P.T) x).2.1
          (clX (-P.T) (1 + P.T) x).2.2 = P.F (P.ΨR A (clX (-P.T) (1 + P.T) x))
      rw [clX_of_mem hb]
      refine P.Q_face hA hb ?_
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
      by_contra hc
      push Not at hc
      exact hx ⟨⟨lt_of_le_of_ne h1 (Ne.symm hc.1), lt_of_le_of_ne h2 hc.2.1⟩,
        lt_of_le_of_ne h3 hc.2.2.1, lt_of_le_of_ne h4 hc.2.2.2⟩
    · exact P.hbd hA x hb

end Pre

end SBox

end AdmissiblePrescribable
