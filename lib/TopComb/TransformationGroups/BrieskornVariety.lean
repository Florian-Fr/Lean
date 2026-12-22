module

public import TopComb.TransformationGroups.BrieskornRoundSphere
public import TopComb.TransformationGroups.BrieskornTransfer
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Brieskorn varieties

Section V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 279–280. For positive integers `a = (aᵢ)` the space `W_a ⊆ ℂ^ι` is the intersection of
the unit sphere `‖z‖ = 1` with the variety `∑ zᵢ^{aᵢ} = 0` (`TopComb.Brieskorn a`).

* `TopComb.wscale w t z = (t^{wⱼ} zⱼ)`, the weighted scaling by `t > 0` with positive weights
  `w`; `‖wscale w t z‖` increases strictly with `t ≥ 0` for `z ≠ 0`, so a unique
  `t = TopComb.normTime w z > 0` brings `z` to the unit sphere, and `TopComb.normTime w` is
  continuous on `z ≠ 0`.
* `TopComb.Brieskorn.weight a i = ∏_{j ≠ i} aⱼ`, so that `aᵢ · weight a i = ∏ aⱼ` (the book's
  `a/aᵢ`).
* `TopComb.Brieskorn.CoordRoots a k`, the group `ℤ_{a_k}` of `a_k`-th roots of unity, acting on
  `W_a` by `ω (z) = (…, ω z_k, …)`; and the action of the circle `S¹` by
  `c (z) = (c^{weight a j} zⱼ)`.
* `TopComb.Brieskorn.orbitFun a k : W_a → S`, `S` the unit sphere of `ℂ^{ι - k}`: the point
  `(t^{weight a j} zⱼ)_{j ≠ k}` of norm `1`. It identifies `W_a/ℤ_{a_k}` with `S`
  (`TopComb.Brieskorn.orbitHomeomorph`).
* `TopComb.Brieskorn.homotopic_smul`: if `a_k` is prime to every other `aⱼ`, each element of
  `ℤ_{a_k}` acts by a map homotopic to the identity (through the circle action).
* `TopComb.Brieskorn.smul_eq_zero` (Theorem V.9.4) and
  `TopComb.Brieskorn.isIntCohomologySphere` (Corollary V.9.5).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Metric Module

namespace TopComb

/-! ### Weighted scaling -/

section WeightedScaling

variable {κ : Type} [Fintype κ] (w : κ → ℕ)

/-- **Weighted scaling** `z ↦ (t^{wⱼ} zⱼ)` of `ℂ^κ`. -/
def wscale (t : ℝ) (z : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun j => (t : ℂ) ^ w j * z j

omit [Fintype κ] in
@[simp]
theorem wscale_apply (t : ℝ) (z : EuclideanSpace ℂ κ) (j : κ) :
    wscale w t z j = (t : ℂ) ^ w j * z j :=
  rfl

omit [Fintype κ] in
theorem wscale_wscale (s t : ℝ) (z : EuclideanSpace ℂ κ) :
    wscale w s (wscale w t z) = wscale w (s * t) z := by
  ext j
  simp only [wscale_apply, Complex.ofReal_mul, mul_pow, mul_assoc]

omit [Fintype κ] in
theorem wscale_one (z : EuclideanSpace ℂ κ) : wscale w 1 z = z := by
  ext j
  simp

omit [Fintype κ] in
theorem wscale_zero (t : ℝ) : wscale w t (0 : EuclideanSpace ℂ κ) = 0 := by
  ext j
  simp

omit [Fintype κ] in
theorem wscale_zero_left (hw : ∀ j, w j ≠ 0) (z : EuclideanSpace ℂ κ) : wscale w 0 z = 0 := by
  ext j
  simp [hw j]

theorem norm_sq_wscale (t : ℝ) (z : EuclideanSpace ℂ κ) :
    ‖wscale w t z‖ ^ 2 = ∑ j, (t ^ w j) ^ 2 * ‖z j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wscale_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← abs_pow,
    sq_abs]

omit [Fintype κ] in
theorem continuous_wscale :
    Continuous fun p : ℝ × EuclideanSpace ℂ κ => wscale w p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    ((Complex.continuous_ofReal.comp continuous_fst).pow _).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

omit [Fintype κ] in
theorem continuous_wscale_right (t : ℝ) : Continuous (wscale w t : EuclideanSpace ℂ κ → _) :=
  (continuous_wscale w).comp (continuous_const.prodMk continuous_id)

omit [Fintype κ] in
theorem continuous_wscale_left (z : EuclideanSpace ℂ κ) : Continuous fun t : ℝ => wscale w t z :=
  (continuous_wscale w).comp (continuous_id.prodMk continuous_const)

theorem exists_ne_zero_apply {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) : ∃ j, z j ≠ 0 := by
  by_contra! h
  exact hz (by ext j; simp [h j])

variable {w}

/-- **The norm of `wscale w t z` increases strictly with `t ≥ 0`** for `z ≠ 0`. -/
theorem norm_wscale_lt (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) : ‖wscale w s z‖ < ‖wscale w t z‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_wscale, norm_sq_wscale]
  obtain ⟨j, hj⟩ := exists_ne_zero_apply hz
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hs _)
      (pow_le_pow_left₀ hs hst.le _) 2) (sq_nonneg _)
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (pow_lt_pow_left₀ hst hs (hw j))
      (pow_nonneg hs _) two_ne_zero) (pow_pos (norm_pos_iff.2 hj) 2)

theorem norm_wscale_le (hw : ∀ j, w j ≠ 0) (z : EuclideanSpace ℂ κ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : ‖wscale w s z‖ ≤ ‖wscale w t z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [wscale_zero]
  rcases hst.lt_or_eq with h | rfl
  · exact (norm_wscale_lt hw hz hs h).le
  · exact le_rfl

/-- **Some `t > 0` brings `z ≠ 0` to the unit sphere.** -/
theorem exists_norm_wscale_eq_one (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) :
    ∃ t, 0 < t ∧ ‖wscale w t z‖ = 1 := by
  obtain ⟨j, hj⟩ := exists_ne_zero_apply hz
  have hzj : 0 < ‖z j‖ := norm_pos_iff.2 hj
  set T := max 1 ‖z j‖⁻¹
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT : 1 ≤ ‖wscale w T z‖ := by
    calc (1 : ℝ) = ‖z j‖⁻¹ * ‖z j‖ := (inv_mul_cancel₀ hzj.ne').symm
      _ ≤ T * ‖z j‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hzj.le
      _ ≤ T ^ w j * ‖z j‖ := mul_le_mul_of_nonneg_right (le_self_pow₀ hT1 (hw j)) hzj.le
      _ = ‖wscale w T z j‖ := by
        rw [wscale_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (zero_le_one.trans hT1)]
      _ ≤ ‖wscale w T z‖ := PiLp.norm_apply_le _ j
  have h0 : ‖wscale w 0 z‖ = 0 := by rw [wscale_zero_left w hw, norm_zero]
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := intermediate_value_Icc (zero_le_one.trans hT1)
    ((continuous_norm.comp (continuous_wscale_left w z)).continuousOn)
    (⟨by rw [h0]; exact zero_le_one, hT⟩ : (1 : ℝ) ∈ Icc ‖wscale w 0 z‖ ‖wscale w T z‖)
  refine ⟨t, ht0.lt_of_ne ?_, ht⟩
  rintro rfl
  simp only [Function.comp_apply] at ht
  rw [h0] at ht
  exact zero_ne_one ht

variable (w)

open Classical in
/-- **The time `t > 0` at which `wscale w t z` has norm `1`** (for `z ≠ 0`; `1` otherwise). -/
def normTime (z : EuclideanSpace ℂ κ) : ℝ :=
  if h : ∃ t, 0 < t ∧ ‖wscale w t z‖ = 1 then h.choose else 1

variable {w}

theorem normTime_spec (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) :
    0 < normTime w z ∧ ‖wscale w (normTime w z) z‖ = 1 := by
  have h := exists_norm_wscale_eq_one hw hz
  unfold normTime
  split_ifs
  exact h.choose_spec

theorem normTime_pos (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) :
    0 < normTime w z :=
  (normTime_spec hw hz).1

/-- **Uniqueness of the time.** -/
theorem normTime_eq (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) {t : ℝ}
    (ht : 0 < t) (h1 : ‖wscale w t z‖ = 1) : normTime w z = t := by
  obtain ⟨hp, hn⟩ := normTime_spec hw hz
  rcases lt_trichotomy (normTime w z) t with h | h | h
  · exact absurd (norm_wscale_lt hw hz hp.le h) (by rw [hn, h1]; exact lt_irrefl 1)
  · exact h
  · exact absurd (norm_wscale_lt hw hz ht.le h) (by rw [hn, h1]; exact lt_irrefl 1)

theorem normTime_wscale (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) {s : ℝ}
    (hs : 0 < s) : normTime w (wscale w s z) = normTime w z / s := by
  have hsz : wscale w s z ≠ 0 := fun h => by
    have := congrArg (wscale w s⁻¹) h
    rw [wscale_wscale, inv_mul_cancel₀ hs.ne', wscale_one, wscale_zero] at this
    exact hz this
  obtain ⟨hp, hn⟩ := normTime_spec hw hz
  refine normTime_eq hw hsz (div_pos hp hs) ?_
  rw [wscale_wscale, div_mul_cancel₀ _ hs.ne', hn]

theorem normTime_of_norm_eq_one (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : ‖z‖ = 1) :
    normTime w z = 1 :=
  normTime_eq hw (by rintro rfl; simp at hz) one_pos (by rw [wscale_one, hz])

/-- **`normTime w` is continuous at every `z ≠ 0`.** -/
theorem continuousAt_normTime (hw : ∀ j, w j ≠ 0) {z : EuclideanSpace ℂ κ} (hz : z ≠ 0) :
    ContinuousAt (normTime w) z := by
  obtain ⟨hp, hn⟩ := normTime_spec hw hz
  have hne : ∀ᶠ z' in 𝓝 z, z' ≠ 0 := isOpen_ne.mem_nhds hz
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · exact hne.mono fun z' hz' => ha0.trans_lt (normTime_pos hw hz')
    · have h1 : ‖wscale w a z‖ < 1 := hn ▸ norm_wscale_lt hw hz ha0.le ha
      have hev : ∀ᶠ z' in 𝓝 z, ‖wscale w a z'‖ < 1 :=
        (continuous_norm.comp (continuous_wscale_right w a)).continuousAt.eventually
          (gt_mem_nhds h1)
      filter_upwards [hne, hev] with z' hz' h'
      by_contra! hle
      have := norm_wscale_le hw z' (normTime_pos hw hz').le hle
      rw [(normTime_spec hw hz').2] at this
      exact absurd (this.trans_lt h') (lt_irrefl 1)
  · have h1 : 1 < ‖wscale w b z‖ := hn ▸ norm_wscale_lt hw hz hp.le hb
    have hev : ∀ᶠ z' in 𝓝 z, 1 < ‖wscale w b z'‖ :=
      (continuous_norm.comp (continuous_wscale_right w b)).continuousAt.eventually
        (lt_mem_nhds h1)
    filter_upwards [hne, hev] with z' hz' h'
    by_contra! hle
    have := norm_wscale_le hw z' (hp.trans hb).le hle
    rw [(normTime_spec hw hz').2] at this
    exact absurd (h'.trans_le this) (lt_irrefl 1)

end WeightedScaling

/-! ### The Brieskorn variety -/

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)

/-- **The weights** `weight a i = ∏_{j ≠ i} aⱼ` (the book's `a/aᵢ`, `a = ∏ aⱼ`). -/
def weight (i : ι) : ℕ := ∏ j ∈ Finset.univ.erase i, a j

theorem mul_weight (i : ι) : a i * weight a i = ∏ j, a j :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

theorem weight_ne_zero (ha : ∀ i, 0 < a i) (i : ι) : weight a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => (ha j).ne'

theorem dvd_weight {i k : ι} (hik : i ≠ k) : a k ∣ weight a i :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩)

theorem coprime_weight {k : ι} (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j)) :
    Nat.Coprime (a k) (weight a k) :=
  Nat.Coprime.prod_right fun j hj => hk j (Finset.ne_of_mem_erase hj)

/-- **The Brieskorn variety** `W_a ⊆ ℂ^ι` (Bredon, p. 279): the points `z` with `‖z‖ = 1` and
`∑ zᵢ^{aᵢ} = 0`. -/
def brieskornSet : Set (EuclideanSpace ℂ ι) := {z | ‖z‖ = 1 ∧ ∑ i, z i ^ a i = 0}

end Brieskorn

/-- **The Brieskorn variety `W_a`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 279), as a subspace of `ℂ^ι`. -/
abbrev Brieskorn {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) : Type :=
  ↥(Brieskorn.brieskornSet a)

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

theorem norm_eq_one (z : Brieskorn a) : ‖(z : EuclideanSpace ℂ ι)‖ = 1 := z.2.1

theorem sum_pow_eq_zero (z : Brieskorn a) : ∑ i, (z : EuclideanSpace ℂ ι) i ^ a i = 0 := z.2.2

omit [DecidableEq ι] in
variable (a) in
theorem isClosed_brieskornSet : IsClosed (brieskornSet a) := by
  refine (isClosed_eq continuous_norm continuous_const).inter (isClosed_eq ?_ continuous_const)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).pow _

instance : CompactSpace (Brieskorn a) :=
  isCompact_iff_compactSpace.1 ((isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).of_isClosed_subset
    (isClosed_brieskornSet a) fun _ hz => mem_sphere_zero_iff_norm.2 hz.1)

/-! ### The action of `ℤ_{a_k}` on the coordinate `z_k` -/

variable (a) in
/-- **The group `ℤ_{a_k}`** of `a_k`-th roots of unity, acting on the coordinate `z_k`. -/
def CoordRoots (_k : ι) : Type := rootsOfUnity (a _k) ℂ

instance (k : ι) : CommGroup (CoordRoots a k) :=
  inferInstanceAs (CommGroup (rootsOfUnity (a k) ℂ))

instance (k : ι) [NeZero (a k)] : Fintype (CoordRoots a k) :=
  haveI : Finite (CoordRoots a k) := inferInstanceAs (Finite (rootsOfUnity (a k) ℂ))
  Fintype.ofFinite _

/-- The complex number of a root of unity. -/
def CoordRoots.val {k : ι} (ω : CoordRoots a k) : ℂ :=
  (Subtype.val (show ↥(rootsOfUnity (a k) ℂ) from ω) : ℂˣ)

omit [Fintype ι] [DecidableEq ι] in
theorem CoordRoots.val_pow {k : ι} (ω : CoordRoots a k) : ω.val ^ a k = 1 := by
  have h : (Subtype.val (show ↥(rootsOfUnity (a k) ℂ) from ω)) ^ a k = 1 :=
    (mem_rootsOfUnity _ _).1 (show ↥(rootsOfUnity (a k) ℂ) from ω).2
  simpa [CoordRoots.val] using congrArg Units.val h

omit [Fintype ι] [DecidableEq ι] in
theorem CoordRoots.val_mul {k : ι} (ω ω' : CoordRoots a k) :
    (ω * ω').val = ω.val * ω'.val :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem CoordRoots.val_one {k : ι} : (1 : CoordRoots a k).val = 1 :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem CoordRoots.norm_val {k : ι} (ha : 0 < a k) (ω : CoordRoots a k) : ‖ω.val‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one ω.val_pow ha.ne'

/-- Multiplication of the coordinate `z_k` by `c`. -/
def coordMul (k : ι) (c : ℂ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => if i = k then c * z i else z i

omit [Fintype ι] in
theorem coordMul_apply (k : ι) (c : ℂ) (z : EuclideanSpace ℂ ι) (i : ι) :
    coordMul k c z i = if i = k then c * z i else z i :=
  rfl

omit [Fintype ι] in
theorem continuous_coordMul (k : ι) (c : ℂ) : Continuous (coordMul (ι := ι) k c) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    split_ifs
    · exact continuous_const.mul ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
    · exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

theorem coordMul_mem {k : ι} {c : ℂ} (hc : ‖c‖ = 1) (hck : c ^ a k = 1) {z : EuclideanSpace ℂ ι}
    (hz : z ∈ brieskornSet a) : coordMul k c z ∈ brieskornSet a := by
  refine ⟨?_, ?_⟩
  · rw [← hz.1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordMul_apply]
    split_ifs <;> simp [hc]
  · rw [← hz.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordMul_apply]
    split_ifs with h
    · subst h
      rw [mul_pow, hck, one_mul]
    · rfl

instance (k : ι) [NeZero (a k)] : MulAction (CoordRoots a k) (Brieskorn a) where
  smul ω z := ⟨coordMul k ω.val z,
    coordMul_mem (ω.norm_val (Nat.pos_of_ne_zero (NeZero.ne _))) ω.val_pow z.2⟩
  one_smul z := by
    ext i
    change coordMul k 1 _ i = _
    rw [coordMul_apply]
    split_ifs <;> simp
  mul_smul ω ω' z := by
    ext i
    change coordMul k _ _ i = coordMul k _ (coordMul k _ _) i
    rw [coordMul_apply, coordMul_apply, coordMul_apply, CoordRoots.val_mul]
    split_ifs <;> simp [mul_assoc]

theorem coordRoots_smul_coe_apply {k : ι} [NeZero (a k)] (ω : CoordRoots a k) (z : Brieskorn a)
    (i : ι) : ((ω • z : Brieskorn a) : EuclideanSpace ℂ ι) i =
      if i = k then ω.val * (z : EuclideanSpace ℂ ι) i else (z : EuclideanSpace ℂ ι) i :=
  rfl

instance (k : ι) [NeZero (a k)] : ContinuousConstSMul (CoordRoots a k) (Brieskorn a) :=
  ⟨fun ω => ((continuous_coordMul k ω.val).comp continuous_subtype_val).subtype_mk _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem CoordRoots.val_npow {k : ι} (ω : CoordRoots a k) (n : ℕ) : (ω ^ n).val = ω.val ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, CoordRoots.val_mul, ih, pow_succ]

/-! ### The action of the circle -/

variable (a) in
/-- The circle action `c (z) = (c^{weight a j} zⱼ)` on `ℂ^ι`. -/
def circleMul (c : ℂ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j => c ^ weight a j * z j

theorem circleMul_apply (c : ℂ) (z : EuclideanSpace ℂ ι) (j : ι) :
    circleMul a c z j = c ^ weight a j * z j :=
  rfl

theorem circleMul_mem {c : ℂ} (hc : ‖c‖ = 1) {z : EuclideanSpace ℂ ι} (hz : z ∈ brieskornSet a) :
    circleMul a c z ∈ brieskornSet a := by
  refine ⟨?_, ?_⟩
  · rw [← hz.1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [circleMul_apply, norm_mul, norm_pow, hc, one_pow, one_mul]
  · have h : ∀ j, circleMul a c z j ^ a j = c ^ (∏ i, a i) * z j ^ a j := fun j => by
      rw [circleMul_apply, mul_pow, ← pow_mul, mul_comm (weight a j), mul_weight]
    simp_rw [h, ← Finset.mul_sum, hz.2, mul_zero]

/-- **The circle action on `W_a`** (Bredon, p. 279): `c (z) = (c^{a/aⱼ} zⱼ)`. -/
instance : MulAction Circle (Brieskorn a) where
  smul c z := ⟨circleMul a c z, circleMul_mem (Circle.norm_coe c) z.2⟩
  one_smul z := by
    ext j
    change circleMul a ((1 : Circle) : ℂ) _ j = _
    rw [circleMul_apply, Circle.coe_one, one_pow, one_mul]
  mul_smul c c' z := by
    ext j
    change circleMul a ((c * c' : Circle) : ℂ) _ j = circleMul a c (circleMul a c' _) j
    rw [circleMul_apply, circleMul_apply, circleMul_apply, Circle.coe_mul, mul_pow, mul_assoc]

theorem circle_smul_coe_apply (c : Circle) (z : Brieskorn a) (j : ι) :
    ((c • z : Brieskorn a) : EuclideanSpace ℂ ι) j =
      (c : ℂ) ^ weight a j * (z : EuclideanSpace ℂ ι) j :=
  rfl

instance : ContinuousSMul Circle (Brieskorn a) := by
  refine ⟨continuous_induced_rng.2 ?_⟩
  change Continuous fun p : Circle × Brieskorn a =>
    circleMul a (p.1 : ℂ) (p.2 : EuclideanSpace ℂ ι)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    ((continuous_subtype_val.comp continuous_fst).pow _).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_snd))))

/-- **The circle action contains the action of `ℤ_{a_k}`**: the root of unity `ζ`, as an element
of the circle, acts as `ζ^{weight a k}` of `ℤ_{a_k}`, since `a_k` divides `weight a j` for
`j ≠ k`. -/
theorem circle_smul_eq {k : ι} [NeZero (a k)] (ζ : CoordRoots a k) {c : Circle}
    (hc : (c : ℂ) = ζ.val) (z : Brieskorn a) : c • z = (ζ ^ weight a k) • z := by
  ext j
  rw [circle_smul_coe_apply, coordRoots_smul_coe_apply, CoordRoots.val_npow, hc]
  split_ifs with hjk
  · rw [hjk]
  · obtain ⟨m, hm⟩ := dvd_weight a hjk
    rw [hm, pow_mul, ζ.val_pow, one_pow, one_mul]

/-- **Each element of `ℤ_{a_k}` acts by a map homotopic to the identity** when `a_k` is prime to
every other `aⱼ` (Bredon, the proof of Theorem V.9.4, p. 279): `g = ζ^{weight a k}` for a root of
unity `ζ`, since `weight a k` is prime to `a_k`, and `ζ` lies on the circle, which is connected. -/
theorem homotopic_smul {k : ι} [NeZero (a k)] (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j))
    (g : CoordRoots a k) :
    ContinuousMap.Homotopic (ContinuousMap.id (Brieskorn a))
      ⟨fun z => g • z, continuous_const_smul g⟩ := by
  have hcard : Nat.card (CoordRoots a k) = a k :=
    show Nat.card (rootsOfUnity (a k) ℂ) = a k from Complex.card_rootsOfUnity _
  have hcop : Nat.Coprime (Nat.card (CoordRoots a k)) (weight a k) :=
    hcard ▸ coprime_weight a hk
  set ζ := (powCoprime hcop).symm g
  have hζ : ζ ^ weight a k = g := (powCoprime hcop).apply_symm_apply g
  set θ := Complex.arg ζ.val
  have hθ : (Circle.exp θ : ℂ) = ζ.val := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ.val
    rwa [ζ.norm_val (Nat.pos_of_ne_zero (NeZero.ne _)), Complex.ofReal_one, one_mul] at h
  refine ⟨{ toFun := fun p => Circle.exp ((p.1 : ℝ) * θ) • p.2
            continuous_toFun := continuous_smul.comp ((Circle.exp.continuous.comp
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
                continuous_snd)
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · change Circle.exp (((0 : unitInterval) : ℝ) * θ) • z = z
    rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, one_smul]
  · change Circle.exp (((1 : unitInterval) : ℝ) * θ) • z = g • z
    rw [Set.Icc.coe_one, one_mul, circle_smul_eq ζ hθ, hζ]

/-! ### The orbit map of `ℤ_{a_k}` -/

variable (a) in
/-- The weights of the coordinates `j ≠ k`. -/
def projWeight (k : ι) : {j // j ≠ k} → ℕ := fun j => weight a j.1

/-- The coordinates `j ≠ k` of `z`. -/
def proj (k : ι) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ {j // j ≠ k} :=
  WithLp.toLp 2 fun j => z j.1

omit [Fintype ι] [DecidableEq ι] in
theorem proj_apply (k : ι) (z : EuclideanSpace ℂ ι) (j : {j // j ≠ k}) : proj k z j = z j.1 :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_proj (k : ι) : Continuous (proj (ι := ι) k) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (continuous_apply j.1).comp (PiLp.continuous_ofLp 2 _))

theorem sum_split (k : ι) (z : EuclideanSpace ℂ ι) :
    ∑ i, z i ^ a i = z k ^ a k + ∑ j : {j // j ≠ k}, proj k z j ^ a j.1 :=
  Fintype.sum_eq_add_sum_subtype_ne _ k

theorem proj_ne_zero (ha : ∀ i, 0 < a i) (k : ι) (z : Brieskorn a) :
    proj k (z : EuclideanSpace ℂ ι) ≠ 0 := by
  intro h
  have hj : ∀ j : {j // j ≠ k}, proj k (z : EuclideanSpace ℂ ι) j = 0 := fun j => by
    rw [h]
    rfl
  have hs := sum_pow_eq_zero z
  rw [sum_split k, Finset.sum_eq_zero fun j _ => by rw [hj j, zero_pow (ha j.1).ne'],
    add_zero] at hs
  have hk : (z : EuclideanSpace ℂ ι) k = 0 := pow_eq_zero_iff (ha k).ne' |>.1 hs
  have hz : (z : EuclideanSpace ℂ ι) = 0 := by
    ext i
    by_cases hik : i = k
    · rw [hik, hk]
      rfl
    · exact hj ⟨i, hik⟩
  have := norm_eq_one z
  rw [hz, norm_zero] at this
  exact zero_ne_one this

theorem projWeight_ne_zero (ha : ∀ i, 0 < a i) (k : ι) (j : {j // j ≠ k}) :
    projWeight a k j ≠ 0 :=
  weight_ne_zero a ha j.1

variable (a) in
/-- **The orbit map of `ℤ_{a_k}`** (Bredon, p. 279): `z ↦ (t^{weight a j} zⱼ)_{j ≠ k}` with `t > 0`
such that this point has norm `1`. -/
def orbitFun (k : ι) (z : Brieskorn a) : EuclideanSpace ℂ {j // j ≠ k} :=
  wscale (projWeight a k) (normTime (projWeight a k) (proj k (z : EuclideanSpace ℂ ι)))
    (proj k (z : EuclideanSpace ℂ ι))

theorem norm_orbitFun (ha : ∀ i, 0 < a i) (k : ι) (z : Brieskorn a) : ‖orbitFun a k z‖ = 1 :=
  (normTime_spec (projWeight_ne_zero ha k) (proj_ne_zero ha k z)).2

theorem continuous_orbitFun (ha : ∀ i, 0 < a i) (k : ι) : Continuous (orbitFun a k) := by
  have hp : Continuous fun z : Brieskorn a => proj k (z : EuclideanSpace ℂ ι) :=
    (continuous_proj k).comp continuous_subtype_val
  have ht : Continuous fun z : Brieskorn a =>
      normTime (projWeight a k) (proj k (z : EuclideanSpace ℂ ι)) :=
    continuous_iff_continuousAt.2 fun z =>
      (continuousAt_normTime (projWeight_ne_zero ha k) (proj_ne_zero ha k z)).comp
        (f := fun z : Brieskorn a => proj k (z : EuclideanSpace ℂ ι)) hp.continuousAt
  exact (continuous_wscale _).comp (ht.prodMk hp)

theorem orbitFun_smul {k : ι} [NeZero (a k)] (g : CoordRoots a k) (z : Brieskorn a) :
    orbitFun a k (g • z) = orbitFun a k z := by
  have : proj k ((g • z : Brieskorn a) : EuclideanSpace ℂ ι) = proj k (z : EuclideanSpace ℂ ι) := by
    ext j
    rw [proj_apply, proj_apply, coordRoots_smul_coe_apply]
    simp only [j.2, ↓reduceIte]
  rw [orbitFun, orbitFun, this]

/-! ### The orbit space of `ℤ_{a_k}` is a sphere -/

variable (a) in
/-- **Weighted scaling preserves the equation of `W_a`**:
`∑ (t^{weight a i} zᵢ)^{aᵢ} = t^{∏ aⱼ} ∑ zᵢ^{aᵢ}`. -/
theorem sum_pow_wscale (t : ℝ) (z : EuclideanSpace ℂ ι) :
    ∑ i, wscale (weight a) t z i ^ a i = (t : ℂ) ^ (∏ j, a j) * ∑ i, z i ^ a i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wscale_apply, mul_pow, ← pow_mul, mul_comm (weight a i), mul_weight]

theorem proj_wscale (k : ι) (t : ℝ) (z : EuclideanSpace ℂ ι) :
    proj k (wscale (weight a) t z) = wscale (projWeight a k) t (proj k z) :=
  rfl

/-- **The orbit map is onto the unit sphere.** -/
theorem exists_orbitFun_eq (ha : ∀ i, 0 < a i) (k : ι) {u : EuclideanSpace ℂ {j // j ≠ k}}
    (hu : ‖u‖ = 1) : ∃ z : Brieskorn a, orbitFun a k z = u := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-∑ j : {j // j ≠ k}, u j ^ a j.1) (ha k)
  let U : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => if h : i = k then c else u ⟨i, h⟩
  have hU : proj k U = u := by
    ext j
    simp only [proj_apply, U, j.2, ↓reduceDIte]
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hw : ∀ i, weight a i ≠ 0 := weight_ne_zero a ha
  have hU0 : U ≠ 0 := fun h => hu0 (by rw [← hU, h]; rfl)
  have hUs : ∑ i, U i ^ a i = 0 := by
    rw [sum_split k, hU]
    simp only [U, ↓reduceDIte, hc, neg_add_cancel]
  obtain ⟨hτ, hτ1⟩ := normTime_spec hw hU0
  set τ := normTime (weight a) U
  refine ⟨⟨wscale (weight a) τ U, hτ1, by rw [sum_pow_wscale, hUs, mul_zero]⟩, ?_⟩
  have hpw : ∀ j, projWeight a k j ≠ 0 := projWeight_ne_zero ha k
  change wscale (projWeight a k) (normTime (projWeight a k) (proj k (wscale (weight a) τ U)))
    (proj k (wscale (weight a) τ U)) = u
  rw [proj_wscale, hU, normTime_wscale hpw hu0 hτ, normTime_of_norm_eq_one hpw hu, wscale_wscale,
    one_div, inv_mul_cancel₀ hτ.ne', wscale_one]

/-- **The fibres of the orbit map are the orbits of `ℤ_{a_k}`.** -/
theorem exists_smul_eq_of_orbitFun_eq (ha : ∀ i, 0 < a i) (k : ι) [NeZero (a k)]
    {z v : Brieskorn a} (h : orbitFun a k z = orbitFun a k v) :
    ∃ g : CoordRoots a k, g • z = v := by
  have hw : ∀ i, weight a i ≠ 0 := weight_ne_zero a ha
  have hpw : ∀ j, projWeight a k j ≠ 0 := projWeight_ne_zero ha k
  set Z := (z : EuclideanSpace ℂ ι)
  set V := (v : EuclideanSpace ℂ ι)
  obtain ⟨hz, -⟩ := normTime_spec hpw (proj_ne_zero ha k z)
  obtain ⟨hv, -⟩ := normTime_spec hpw (proj_ne_zero ha k v)
  set tz := normTime (projWeight a k) (proj k Z)
  set tv := normTime (projWeight a k) (proj k V)
  set r := tz / tv with hr
  have hr0 : 0 < r := div_pos hz hv
  -- the coordinates `j ≠ k` of `wscale r z` are those of `v`
  have hp : proj k (wscale (weight a) r Z) = proj k V := by
    have h' : wscale (projWeight a k) tz (proj k Z) = wscale (projWeight a k) tv (proj k V) := h
    have := congrArg (wscale (projWeight a k) tv⁻¹) h'
    rw [wscale_wscale, wscale_wscale, inv_mul_cancel₀ hv.ne', wscale_one] at this
    rw [proj_wscale, ← this, hr, div_eq_inv_mul]
  have hpj : ∀ j : {j // j ≠ k}, wscale (weight a) r Z j.1 = V j.1 := fun j =>
    congrArg (fun x : EuclideanSpace ℂ {j // j ≠ k} => x j) hp
  -- and the `k`-th coordinates have the same `a_k`-th power
  have hk : wscale (weight a) r Z k ^ a k = V k ^ a k := by
    have h1 := sum_pow_wscale a r Z
    rw [sum_pow_eq_zero z, mul_zero, sum_split k, hp] at h1
    have h2 := sum_pow_eq_zero v
    rw [sum_split k] at h2
    exact (add_right_cancel (h1.trans h2.symm))
  have hnk : ‖wscale (weight a) r Z k‖ = ‖V k‖ := by
    have := congrArg norm hk
    rw [norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (ha k).ne').1 this
  have hn : ‖wscale (weight a) r Z‖ = ‖wscale (weight a) 1 Z‖ := by
    rw [wscale_one, norm_eq_one z, ← norm_eq_one v, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · rw [hik, hnk]
    · rw [hpj ⟨i, hik⟩]
  have hZ0 : Z ≠ 0 := fun h0 => by
    have := norm_eq_one z
    change ‖Z‖ = 1 at this
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hr1 : r = 1 := by
    rcases lt_trichotomy r 1 with h' | h' | h'
    · exact absurd hn (norm_wscale_lt hw hZ0 hr0.le h').ne
    · exact h'
    · exact absurd hn (norm_wscale_lt hw hZ0 zero_le_one h').ne'
  rw [hr1, wscale_one] at hpj hk
  by_cases hzk : Z k = 0
  · refine ⟨1, ?_⟩
    rw [one_smul]
    have hvk : V k = 0 := by
      rw [hzk, zero_pow (ha k).ne'] at hk
      exact pow_eq_zero_iff (ha k).ne' |>.1 hk.symm
    ext i
    by_cases hik : i = k
    · change Z i = V i
      rw [hik, hzk, hvk]
    · exact hpj ⟨i, hik⟩
  · have hω : (V k / Z k) ^ a k = 1 := by
      rw [div_pow, ← hk, div_self (pow_ne_zero _ hzk)]
    let g : CoordRoots a k := rootsOfUnity.mkOfPowEq _ hω
    have hval : g.val = V k / Z k := rootsOfUnity.coe_mkOfPowEq hω
    refine ⟨g, ?_⟩
    ext i
    rw [coordRoots_smul_coe_apply]
    split_ifs with hik
    · rw [hval, hik, div_mul_cancel₀ _ hzk]
    · exact hpj ⟨i, hik⟩

/-- **The orbit space `W_a/ℤ_{a_k}` is the unit sphere of `ℂ^{ι - k}`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 279). -/
def orbitHomeomorph (ha : ∀ i, 0 < a i) (k : ι) [NeZero (a k)] :
    orbitRel.Quotient (CoordRoots a k) (Brieskorn a) ≃ₜ
      sphere (0 : EuclideanSpace ℂ {j // j ≠ k}) 1 := by
  let f : orbitRel.Quotient (CoordRoots a k) (Brieskorn a) →
      sphere (0 : EuclideanSpace ℂ {j // j ≠ k}) 1 :=
    Quotient.lift (fun z => ⟨orbitFun a k z, mem_sphere_zero_iff_norm.2 (norm_orbitFun ha k z)⟩)
      fun z v hzv => by
        obtain ⟨g, rfl⟩ := hzv
        exact Subtype.ext (orbitFun_smul g v)
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun u => ?_⟩
    · induction x using Quotient.inductionOn with | h z => ?_
      induction y using Quotient.inductionOn with | h v => ?_
      obtain ⟨g, hg⟩ := exists_smul_eq_of_orbitFun_eq ha k (congrArg Subtype.val hxy).symm
      exact Quotient.sound ⟨g, hg⟩
    · obtain ⟨z, hz⟩ := exists_orbitFun_eq ha k (mem_sphere_zero_iff_norm.1 u.2)
      exact ⟨Quotient.mk _ z, Subtype.ext hz⟩
  exact (Continuous.quotient_lift ((continuous_orbitFun ha k).subtype_mk _) _ :
    Continuous f).homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)

theorem orbitHomeomorph_mk (ha : ∀ i, 0 < a i) (k : ι) [NeZero (a k)] (z : Brieskorn a) :
    (orbitHomeomorph ha k (Quotient.mk _ z) : EuclideanSpace ℂ {j // j ≠ k}) = orbitFun a k z :=
  rfl

/-- **`ℂ^κ` has real dimension `2 |κ|`.** -/
theorem finrank_euclideanSpace_complex (κ : Type) [Fintype κ] :
    finrank ℝ (EuclideanSpace ℂ κ) = 2 * Fintype.card κ := by
  rw [(WithLp.linearEquiv 2 ℝ (κ → ℂ)).finrank_eq, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- **`W_a/ℤ_{a_k}` is an integral Čech cohomology `(2n - 1)`-sphere**, `n + 1` the number of
coordinates, `n ≥ 1`. -/
theorem isIntCohomologySphere_quotient (ha : ∀ i, 0 < a i) (k : ι) [NeZero (a k)]
    (hι : 2 ≤ Fintype.card ι) :
    Cech.IsIntCohomologySphere (orbitRel.Quotient (CoordRoots a k) (Brieskorn a))
      (2 * (Fintype.card ι - 1) - 1) := by
  refine (Cech.isIntCohomologySphere_sphere (by omega) ?_).of_homeomorph
    (orbitHomeomorph ha k).symm
  rw [finrank_euclideanSpace_complex, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- **`ℤ_{a_k}` has `a_k` elements.** -/
theorem card_coordRoots (k : ι) [NeZero (a k)] : Fintype.card (CoordRoots a k) = a k := by
  rw [Fintype.card_eq_nat_card]
  exact Complex.card_rootsOfUnity _

/-- **Theorem V.9.4** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.9.4,
p. 279), in Čech cohomology: let `n + 1 ≥ 2` be the number of coordinates and let `a_k` be prime
to every other `aⱼ`. Then `a_k` kills `Ȟⁱ(W_a; ℤ)` for `0 < i < 2n - 1`. -/
theorem smul_eq_zero (ha : ∀ i, 0 < a i) {k : ι} (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j))
    (hι : 2 ≤ Fintype.card ι) {i : ℕ} (hi0 : 0 < i) (hi : i < 2 * (Fintype.card ι - 1) - 1)
    (β : Cech.cohomology PUnit.{1} (Brieskorn a) ∅ Cech.intCoeff.{0} i) : a k • β = 0 := by
  have : NeZero (a k) := ⟨(ha k).ne'⟩
  have hS := isIntCohomologySphere_quotient ha k hι i
  have hQ : Subsingleton (Cech.cohomology PUnit.{1}
      (orbitRel.Quotient (CoordRoots a k) (Brieskorn a)) ∅ Cech.intCoeff.{0} i) := by
    have : Subsingleton (Fin ((if i = 0 then 1 else 0) +
        (if i = 2 * (Fintype.card ι - 1) - 1 then 1 else 0)) → ℤ) := by
      simp only [hi0.ne', hi.ne, ↓reduceIte, add_zero]
      infer_instance
    exact hS.some.toEquiv.subsingleton
  rw [← card_coordRoots (a := a) k]
  exact Cech.card_smul_eq_zero_of_subsingleton (homotopic_smul hk) hQ β

/-- **Corollary V.9.5** (Bredon, *Introduction to Compact Transformation Groups*, Corollary
V.9.5, p. 280), in Čech form: let `n + 1 ≥ 2` be the number of coordinates and let two of the
`aⱼ`, `a_k` and `a_l`, each be prime to all the others. Then `W_a` is an integral Čech
cohomology `(2n - 1)`-sphere. -/
theorem isIntCohomologySphere (ha : ∀ i, 0 < a i) {k l : ι} (hkl : k ≠ l)
    (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j)) (hl : ∀ j, j ≠ l → Nat.Coprime (a l) (a j))
    (hι : 2 ≤ Fintype.card ι) :
    Cech.IsIntCohomologySphere (Brieskorn a) (2 * (Fintype.card ι - 1) - 1) := by
  have : NeZero (a k) := ⟨(ha k).ne'⟩
  have : NeZero (a l) := ⟨(ha l).ne'⟩
  refine Cech.isIntCohomologySphere_of_coprime (G₁ := CoordRoots a k) (G₂ := CoordRoots a l)
    (by omega) ?_ (homotopic_smul hk) (homotopic_smul hl) (isIntCohomologySphere_quotient ha k hι)
    (isIntCohomologySphere_quotient ha l hι)
  rw [card_coordRoots, card_coordRoots]
  exact hk l (Ne.symm hkl)

end Brieskorn

end TopComb
