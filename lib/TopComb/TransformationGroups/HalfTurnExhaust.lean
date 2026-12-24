module

public import TopComb.TransformationGroups.HalfTurnGlue
public import TopComb.TransformationGroups.SecondClassificationTheoremContractible

/-!
# Every `O(n)`-space over `D²` with orbit types `O(n - 1)`, `O(n - 2)` is some `Σ_k`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(pp. 263–265). The `O(n)`-space over a half of `D²` is unique up to equivalence, so that every
`O(n)`-space over `D²` with orbit types `O(n - 1)` over the boundary circle and `O(n - 2)` over the
interior is some `W(φ)`, and the `Σ_k^{2n-1}` exhaust them.

* `TopComb.isPreconnected_fixedPointsNormalizer_orthogonal`: for `H = O(n - 2) ⊆ K = O(n - 1)`,
  `(O(n)/K)^H` is connected (the circle of rotations in the plane of `e₀`, `e₁`), so that every
  such space over a square is proper (Bredon, p. 254).
* `TopComb.squareHomeomorph hε`: the closed half disks of `D²` as images of the square `I × I`,
  `(t, b) ↦ (1 - t/2) cos πb ± (1 - t) sin πb · i`, the edge `0 × I` going to the half circle.
* `TopComb.spaceOverSquare_equivalent`: two Hausdorff `O(n)`-spaces over `I × I` with orbit type
  `O(n - 1)` over `0 × I` and `O(n - 2)` elsewhere are equivalent over `I × I`: both are
  `M_π ×_S Q` by the Tube Theorem, with `Q` trivial over the contractible base `I` (the case of
  Corollary V.6.2 used in the book).
* `TopComb.exists_equivariantHomeomorph_part`: the part of such a space over either half of `D²`
  is `S^{n-1} × Dⁿ`.
* `TopComb.exists_sigmaSpaceOver_equivalent_of_spaceOver`: every Hausdorff `O(n)`-space over `D²`
  with these orbit types is equivalent over `D²` to `Σ_k^{2n-1}` for some `k ≥ 0`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval TauCeti

open scoped RealInnerProductSpace TopComb.SecondClassification

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The subgroups `O(n - 2) ⊆ O(n - 1)` -/

include hn in
theorem isClosed_orthogonalStabilizer_one :
    IsClosed (orthogonalStabilizer n 1 : Set (orthogonalGroup (Fin n) ℝ)) := by
  have : (orthogonalStabilizer n 1 : Set (orthogonalGroup (Fin n) ℝ)) =
      {A | A • sigmaE0 hn = sigmaE0 hn} := by
    ext A
    exact mem_orthogonalStabilizer_one_iff hn
  rw [this]
  exact isClosed_eq (continuous_id.smul continuous_const) continuous_const

include hn in
theorem isClosed_orthogonalStabilizer_two :
    IsClosed (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ)) := by
  have : (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ)) =
      {A | A • sigmaE0 hn = sigmaE0 hn} ∩ {A | A • sigmaE1 hn = sigmaE1 hn} := by
    ext A
    exact mem_orthogonalStabilizer_two_iff hn
  rw [this]
  exact (isClosed_eq (continuous_id.smul continuous_const) continuous_const).inter
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const)

omit hn in
theorem orthogonalGroup_coe_apply (A : orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    (A : Matrix (Fin n) (Fin n) ℝ) i j = (A • EuclideanSpace.single j (1 : ℝ)) i := by
  change _ = (A • EuclideanSpace.single j (1 : ℝ)).ofLp i
  rw [ofLp_orthogonalGroup_smul]
  simp [Matrix.mulVec, dotProduct]

theorem continuous_planeRotation : Continuous (planeRotation hn) := by
  have hfun : ∀ i j, (fun α => (planeRotation hn α : Matrix (Fin n) (Fin n) ℝ) i j) =
      fun α => (planeRotFun hn α (EuclideanSpace.single j (1 : ℝ))) i :=
    fun i j => funext fun α => by rw [orthogonalGroup_coe_apply, planeRotation_smul]
  have h : ∀ v : EuclideanSpace ℝ (Fin n), Continuous fun α : ℝ => planeRotFun hn α v :=
    fun v => by unfold planeRotFun; fun_prop
  have hm : Continuous fun α => (planeRotation hn α : Matrix (Fin n) (Fin n) ℝ) :=
    continuous_matrix fun i j => by
      rw [hfun i j]
      exact (PiLp.continuous_apply 2 _ i).comp (h _)
  exact hm.subtype_mk _

include hn in
/-- **`(O(n)/O(n - 1))^{O(n - 2)}` is connected**: it is the set of cosets `R(α) O(n - 1)` of the
rotations in the plane of `e₀`, `e₁` (Bredon, *Introduction to Compact Transformation Groups*,
p. 254). -/
theorem isPreconnected_fixedPointsNormalizer_orthogonal :
    IsPreconnected (fixedPointsNormalizer (orthogonalStabilizer n 2) (orthogonalStabilizer n 1) :
      Set (orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 1)) := by
  have hrange : (fixedPointsNormalizer (orthogonalStabilizer n 2) (orthogonalStabilizer n 1) :
      Set (orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 1)) =
      range fun α : ℝ => ((planeRotation hn α : orthogonalGroup (Fin n) ℝ) :
        orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 1) := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · intro hg
      rw [SetLike.mem_coe, mem_fixedPointsNormalizer_mk_iff] at hg
      have hfix : ∀ A ∈ orthogonalStabilizer n 2, A • (g • sigmaE0 hn) = g • sigmaE0 hn :=
        fun A hA => by
          have := (mem_orthogonalStabilizer_one_iff hn).1 (hg A hA)
          rw [mul_smul, mul_smul] at this
          have h2 := congrArg (g • ·) this
          simpa only [smul_inv_smul] using h2
      have hv := eq_of_forall_orthogonalStabilizer_two hn hfix
      set a := ⟪sigmaE0 hn, g • sigmaE0 hn⟫
      set b := ⟪sigmaE1 hn, g • sigmaE0 hn⟫
      have hab : a ^ 2 + b ^ 2 = 1 := by
        rw [← norm_sq_sigmaE hn, ← hv, norm_orthogonalGroup_smul, norm_sigmaE0, one_pow]
      have hz : (⟨a, b⟩ : ℂ) ≠ 0 := fun h => by
        have h1 : a = 0 := congrArg Complex.re h
        have h2 : b = 0 := congrArg Complex.im h
        rw [h1, h2] at hab
        norm_num at hab
      have hnorm : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hab, Real.sqrt_one]
      have hR : planeRotation hn (Complex.arg ⟨a, b⟩) • sigmaE0 hn = g • sigmaE0 hn := by
        rw [planeRotation_smul_sigmaE0, Complex.cos_arg hz, Complex.sin_arg, hnorm, div_one,
          div_one, hv]
      refine ⟨Complex.arg ⟨a, b⟩, QuotientGroup.eq.2 ?_⟩
      rw [mem_orthogonalStabilizer_one_iff hn, mul_smul, ← hR, inv_smul_smul]
    · rintro ⟨α, hα⟩
      change ((planeRotation hn α : orthogonalGroup (Fin n) ℝ) :
        orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 1) = g at hα
      rw [← hα, SetLike.mem_coe, mem_fixedPointsNormalizer_mk_iff]
      intro A hA
      obtain ⟨h0, h1⟩ := (mem_orthogonalStabilizer_two_iff hn).1 hA
      rw [mem_orthogonalStabilizer_one_iff hn, mul_smul, mul_smul, planeRotation_smul_sigmaE0,
        smul_add, smul_comm A (Real.cos α), smul_comm A (Real.sin α), h0, h1,
        ← planeRotation_smul_sigmaE0, inv_smul_smul]
  rw [hrange]
  exact isPreconnected_range ((continuous_quotient_mk').comp (continuous_planeRotation hn))

/-! ### The half disks as squares -/

/-- The point `(1 - t/2) cos πb + ε (1 - t) sin πb · i` of the half ellipse of level `t`. -/
def squareChartFun (ε : ℝ) (q : I × I) : ℂ :=
  ⟨(1 - (q.1 : ℝ) / 2) * Real.cos (Real.pi * q.2),
    ε * ((1 - (q.1 : ℝ)) * Real.sin (Real.pi * q.2))⟩

/-- The half of `D²` on the side `ε` of the real axis. -/
def halfDiskSide (ε : ℝ) : Set (closedBall (0 : ℂ) 1) := {x | 0 ≤ ε * (x : ℂ).im}

variable {ε : ℝ}

theorem continuous_squareChartFun : Continuous (squareChartFun ε) := by
  unfold squareChartFun
  refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun q : I × I =>
    ((1 - (q.1 : ℝ) / 2) * Real.cos (Real.pi * q.2),
      ε * ((1 - (q.1 : ℝ)) * Real.sin (Real.pi * q.2)))) ?_
  fun_prop

theorem sq_norm_squareChartFun (hε : ε * ε = 1) (q : I × I) :
    ‖squareChartFun ε q‖ ^ 2 = (1 - (q.1 : ℝ) / 2) ^ 2 * Real.cos (Real.pi * q.2) ^ 2 +
      (1 - (q.1 : ℝ)) ^ 2 * Real.sin (Real.pi * q.2) ^ 2 := by
  rw [Complex.sq_norm, squareChartFun, Complex.normSq_mk]
  linear_combination ((1 - (q.1 : ℝ)) * Real.sin (Real.pi * q.2)) ^ 2 * hε

theorem sq_norm_squareChartFun_le (hε : ε * ε = 1) (q : I × I) :
    ‖squareChartFun ε q‖ ^ 2 ≤ (1 - (q.1 : ℝ) / 2) ^ 2 := by
  rw [sq_norm_squareChartFun hε]
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * q.2)
  have ht := q.1.2
  have hca : (1 - (q.1 : ℝ)) ^ 2 ≤ (1 - (q.1 : ℝ) / 2) ^ 2 := by nlinarith [ht.1, ht.2]
  have := mul_le_mul_of_nonneg_right hca (sq_nonneg (Real.sin (Real.pi * q.2)))
  nlinarith

theorem norm_squareChartFun_le (hε : ε * ε = 1) (q : I × I) : ‖squareChartFun ε q‖ ≤ 1 := by
  have h := sq_norm_squareChartFun_le hε q
  have ht := q.1.2
  have : (1 - (q.1 : ℝ) / 2) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith [norm_nonneg (squareChartFun ε q)]

theorem norm_squareChartFun_eq_one_iff (hε : ε * ε = 1) (q : I × I) :
    ‖squareChartFun ε q‖ = 1 ↔ (q.1 : ℝ) = 0 := by
  have ht := q.1.2
  constructor
  · intro hq
    have h := sq_norm_squareChartFun_le hε q
    rw [hq, one_pow] at h
    by_contra h0
    have hpos : 0 < (q.1 : ℝ) := lt_of_le_of_ne ht.1 (Ne.symm h0)
    nlinarith [ht.2]
  · intro h0
    have h := sq_norm_squareChartFun hε q
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * q.2)
    rw [h0] at h
    have : ‖squareChartFun ε q‖ ^ 2 = 1 := by rw [h]; linarith
    nlinarith [norm_nonneg (squareChartFun ε q)]

/-- The chart `I × I → D²` of the half disk on the side `ε`. -/
def squareChart (hε : ε * ε = 1) : C(I × I, closedBall (0 : ℂ) 1) :=
  ⟨fun q => ⟨squareChartFun ε q, mem_closedBall_zero_iff.2 (norm_squareChartFun_le hε q)⟩,
    continuous_squareChartFun.subtype_mk _⟩

theorem squareChart_injective_aux {t t' θ θ' : ℝ} (_ht : 0 ≤ t) (htt : t < t') (ht' : t' ≤ 1)
    (hx : (1 - t / 2) * Real.cos θ = (1 - t' / 2) * Real.cos θ')
    (hy : (1 - t) * Real.sin θ = (1 - t') * Real.sin θ') : False := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq θ'
  have e1 : ((1 - t / 2) * Real.cos θ) ^ 2 * (1 - t) ^ 2 +
      ((1 - t) * Real.sin θ) ^ 2 * (1 - t / 2) ^ 2 = (1 - t / 2) ^ 2 * (1 - t) ^ 2 := by
    linear_combination (1 - t / 2) ^ 2 * (1 - t) ^ 2 * h1
  rw [hx, hy] at e1
  have k1 : 0 < ((1 - t / 2) ^ 2 - (1 - t' / 2) ^ 2) * (1 - t) ^ 2 :=
    mul_pos (by nlinarith) (by nlinarith)
  have k2 : 0 < ((1 - t) ^ 2 - (1 - t') ^ 2) * (1 - t / 2) ^ 2 :=
    mul_pos (by nlinarith) (by nlinarith)
  have key : ((1 - t / 2) ^ 2 - (1 - t' / 2) ^ 2) * (1 - t) ^ 2 * Real.cos θ' ^ 2 +
      ((1 - t) ^ 2 - (1 - t') ^ 2) * (1 - t / 2) ^ 2 * Real.sin θ' ^ 2 = 0 := by
    linear_combination (1 - t / 2) ^ 2 * (1 - t) ^ 2 * h2 - e1
  rcases (sq_nonneg (Real.cos θ')).lt_or_eq with hc | hc
  · nlinarith [mul_pos k1 hc, mul_nonneg k2.le (sq_nonneg (Real.sin θ'))]
  · have hs : 0 < Real.sin θ' ^ 2 := by nlinarith
    nlinarith [mul_pos k2 hs, mul_nonneg k1.le (sq_nonneg (Real.cos θ'))]

theorem squareChartFun_injective (hε : ε * ε = 1) : Function.Injective (squareChartFun ε) := by
  rintro ⟨t, b⟩ ⟨t', b'⟩ h
  have hε0 : ε ≠ 0 := fun h0 => by rw [h0, zero_mul] at hε; exact zero_ne_one hε
  have hx := congrArg Complex.re h
  have hy := mul_left_cancel₀ hε0 (congrArg Complex.im h)
  simp only [squareChartFun] at hx hy
  have htt : (t : ℝ) = t' := by
    rcases lt_trichotomy (t : ℝ) t' with h' | h' | h'
    · exact (squareChart_injective_aux t.2.1 h' t'.2.2 hx hy).elim
    · exact h'
    · exact (squareChart_injective_aux t'.2.1 h' t.2.2 hx.symm hy.symm).elim
  rw [htt] at hx
  have ha : (1 - (t' : ℝ) / 2) ≠ 0 := by linarith [t'.2.2]
  have hc := mul_left_cancel₀ ha hx
  have hb := Real.injOn_cos ⟨mul_nonneg Real.pi_pos.le b.2.1, by nlinarith [Real.pi_pos, b.2.2]⟩
    ⟨mul_nonneg Real.pi_pos.le b'.2.1, by nlinarith [Real.pi_pos, b'.2.2]⟩ hc
  have hb' : (b : ℝ) = b' := mul_left_cancel₀ Real.pi_ne_zero hb
  exact Prod.ext (Subtype.ext htt) (Subtype.ext hb')

theorem exists_squareChartFun_eq (hε : ε * ε = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) (hzε : 0 ≤ ε * z.im) :
    ∃ q, squareChartFun ε q = z := by
  set X := z.re
  set Y := ε * z.im
  have hYim : ε * Y = z.im := by
    simp only [Y]
    rw [← mul_assoc, hε, one_mul]
  have hXY : X ^ 2 + Y ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have : Y ^ 2 = z.im ^ 2 := by
      simp only [Y]
      linear_combination z.im ^ 2 * hε
    nlinarith [norm_nonneg z]
  let g : ℝ → ℝ := fun t => (1 - t / 2) ^ 2 * (1 - t) ^ 2 - X ^ 2 * (1 - t) ^ 2 -
    Y ^ 2 * (1 - t / 2) ^ 2
  have hg : ContinuousOn g (Icc 0 1) := by fun_prop
  obtain ⟨t, ht, hgt⟩ : ∃ t ∈ Icc (0 : ℝ) 1, g t = 0 :=
    intermediate_value_Icc' zero_le_one hg
      ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩
  rcases ht.2.lt_or_eq with ht1 | ht1
  · -- On a half ellipse.
    have ha : 0 < 1 - t / 2 := by linarith
    have hc : 0 < 1 - t := by linarith
    set u := X / (1 - t / 2)
    have hu : u ^ 2 + (Y / (1 - t)) ^ 2 = 1 := by
      simp only [g] at hgt
      simp only [u, div_pow]
      rw [div_add_div _ _ (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hc.ne'),
        div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hc.ne'))]
      linear_combination (-1 : ℝ) * hgt
    have hu1 : -1 ≤ u ∧ u ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (Y / (1 - t))]
    have hYc : 0 ≤ Y / (1 - t) := div_nonneg hzε hc.le
    refine ⟨(⟨t, ht⟩, ⟨Real.arccos u / Real.pi, div_nonneg (Real.arccos_nonneg u)
      Real.pi_pos.le, div_le_one_of_le₀ (Real.arccos_le_pi u) Real.pi_pos.le⟩), ?_⟩
    have hpi : Real.pi * (Real.arccos u / Real.pi) = Real.arccos u := by
      field_simp
    apply Complex.ext
    · simp only [squareChartFun, hpi, Real.cos_arccos hu1.1 hu1.2, u]
      field_simp
      exact mul_div_cancel_left₀ X (by linarith : (2 : ℝ) - t ≠ 0)
    · simp only [squareChartFun, hpi, Real.sin_arccos]
      have hs : √(1 - u ^ 2) = Y / (1 - t) := by
        rw [show 1 - u ^ 2 = (Y / (1 - t)) ^ 2 by linarith, Real.sqrt_sq hYc]
      rw [hs, mul_div_cancel₀ _ hc.ne', hYim]
  · -- On the diameter.
    subst ht1
    have hY : Y = 0 := by
      simp only [g] at hgt
      nlinarith [sq_nonneg Y]
    have him : z.im = 0 := by rw [← hYim, hY, mul_zero]
    have hX1 : -1 ≤ X ∧ X ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg Y]
    by_cases hX : |X| ≤ 1 / 2
    · obtain ⟨hl, hr⟩ := abs_le.1 hX
      refine ⟨(1, ⟨Real.arccos (2 * X) / Real.pi, div_nonneg (Real.arccos_nonneg _)
        Real.pi_pos.le, div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩), ?_⟩
      have hpi : Real.pi * (Real.arccos (2 * X) / Real.pi) = Real.arccos (2 * X) := by
        field_simp
      apply Complex.ext
      · simp only [squareChartFun, Icc.coe_one, hpi]
        rw [Real.cos_arccos (by linarith) (by linarith)]
        simp only [X]
        ring
      · simp only [squareChartFun, Icc.coe_one, sub_self, zero_mul, mul_zero, him]
    · rcases lt_or_gt_of_ne (show X ≠ 0 by intro h0; rw [h0] at hX; norm_num at hX) with hneg | hpos
      · have hXl : X < -1 / 2 := by
          rw [abs_of_neg hneg] at hX
          linarith
        refine ⟨(⟨2 * (1 + X), by constructor <;> linarith⟩, 1), ?_⟩
        apply Complex.ext
        · simp only [squareChartFun, Icc.coe_one, mul_one, Real.cos_pi]
          simp only [X]
          ring
        · simp only [squareChartFun, Icc.coe_one, mul_one, Real.sin_pi, mul_zero, him]
      · have hXr : 1 / 2 < X := by
          rw [abs_of_pos hpos] at hX
          linarith
        refine ⟨(⟨2 * (1 - X), by constructor <;> linarith⟩, 0), ?_⟩
        apply Complex.ext
        · simp only [squareChartFun, Icc.coe_zero, mul_zero, Real.cos_zero]
          simp only [X]
          ring
        · simp only [squareChartFun, Icc.coe_zero, mul_zero, Real.sin_zero, him]

theorem range_squareChart (hε : ε * ε = 1) : range (squareChart hε) = halfDiskSide ε := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    change 0 ≤ ε * (ε * ((1 - (q.1 : ℝ)) * Real.sin (Real.pi * q.2)))
    rw [← mul_assoc, hε, one_mul]
    exact mul_nonneg (by linarith [q.1.2.2]) (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le q.2.2.1) (by nlinarith [Real.pi_pos, q.2.2.2]))
  · intro hx
    obtain ⟨q, hq⟩ := exists_squareChartFun_eq hε (mem_closedBall_zero_iff.1 x.2) hx
    exact ⟨q, Subtype.ext hq⟩

theorem isClosedEmbedding_squareChart (hε : ε * ε = 1) :
    Topology.IsClosedEmbedding (squareChart hε) :=
  (squareChart hε).continuous.isClosedEmbedding fun _ _ h =>
    squareChartFun_injective hε (congrArg Subtype.val h)

/-- **The square `I × I` as the half disk on the side `ε`**, the edge `0 × I` going to the half
circle. -/
def squareHomeomorph (hε : ε * ε = 1) : I × I ≃ₜ halfDiskSide ε :=
  (isClosedEmbedding_squareChart hε).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_squareChart hε))

theorem coe_squareHomeomorph (hε : ε * ε = 1) (q : I × I) :
    ((squareHomeomorph hε q : closedBall (0 : ℂ) 1) : ℂ) = squareChartFun ε q :=
  rfl

/-! ### `O(n)`-spaces over a square -/

section Square

variable {κ : I × I → OrbitType (orthogonalGroup (Fin n) ℝ)}
  (hKκ : ∀ u, κ (0, u) = OrbitType.mk (orthogonalStabilizer n 1))
  (hHκ : ∀ z : I × I, z.1 ≠ 0 → κ z = OrbitType.mk (orthogonalStabilizer n 2))
  {W₁ W₂ : Type*} [TopologicalSpace W₁] [MulAction (orthogonalGroup (Fin n) ℝ) W₁]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W₁] [T2Space W₁] [TopologicalSpace W₂]
  [MulAction (orthogonalGroup (Fin n) ℝ) W₂] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W₂]
  [T2Space W₂]

include hn hKκ hHκ in
/-- **Two `O(n)`-spaces over the square are equivalent** (the case `X = I × I`, `B = I` of
Bredon, *Introduction to Compact Transformation Groups*, Corollary V.6.2 (p. 257)). Let `W₁`, `W₂`
be Hausdorff `O(n)`-spaces over `I × I` with orbit type `O(n - 1)` over `0 × I` and `O(n - 2)`
elsewhere. Since `(O(n)/O(n - 1))^{O(n - 2)}` is connected, both are proper: `Wᵢ ≅ M_π ×_S Qᵢ`
over `I × I` for principal `S`-bundles `Qᵢ → I`; these are trivial over the contractible `I`, so
`Q₁ ≅ Q₂` over `I`, and `W₁ ≅ W₂` over `I × I`. -/
theorem spaceOverSquare_equivalent (s₁ : SpaceOver κ W₁) (s₂ : SpaceOver κ W₂) :
    s₁.Equivalent s₂ := by
  have hHK := orthogonalStabilizer_two_le_one hn
  have hG := isFiniteDimRealLieGroup_orthogonalGroup n
  have hBp : HereditarilyParacompact (I × I) := HereditarilyParacompact.of_metrizableSpace
  have hH := isClosed_orthogonalStabilizer_two hn
  have hK := isClosed_orthogonalStabilizer_one hn
  have hc := isPreconnected_fixedPointsNormalizer_orthogonal hn
  have : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Q₁, _, _, _, p₁, hQ₁, e₁, he₁, hep₁⟩ :=
    isProperTube_of_isPreconnected hHK s₁ hG hBp hH hK hc hKκ hHκ
  obtain ⟨Q₂, _, _, _, p₂, hQ₂, e₂, he₂, hep₂⟩ :=
    isProperTube_of_isPreconnected hHK s₂ hG hBp hH hK hc hKκ hHκ
  obtain ⟨τ₁, hτ₁, hτp₁⟩ := hQ₁.exists_trivialization_of_contractibleSpace
  obtain ⟨τ₂, hτ₂, hτp₂⟩ := hQ₂.exists_trivialization_of_contractibleSpace
  let f : Q₁ → Q₂ := fun q => τ₂ (τ₁.symm q)
  have hf : ∀ (k : normalizerInfQuotient hHK) q, f (k • q) = k • f q := fun k q => by
    have h1 : k • q = τ₁ (k * (τ₁.symm q).1, (τ₁.symm q).2) := by
      rw [hτ₁, Prod.mk.eta, τ₁.apply_symm_apply]
    simp only [f]
    rw [h1, τ₁.symm_apply_apply, hτ₂, Prod.mk.eta]
  have hfp : ∀ q, p₂ (f q) = p₁ q := fun q => by
    obtain ⟨⟨k, b⟩, rfl⟩ := τ₁.surjective q
    simp only [f, τ₁.symm_apply_apply]
    rw [hτp₁, hτp₂]
  let F : W₁ → W₂ := fun w => e₂ (BalancedProduct.mapRight f hf (e₁.symm w))
  have hFc : Continuous F := e₂.continuous.comp ((BalancedProduct.continuous_mapRight f hf
    (τ₂.continuous.comp τ₁.symm.continuous)).comp e₁.symm.continuous)
  have hFmk : ∀ m q, F (e₁ (BalancedProduct.mk _ m q)) = e₂ (BalancedProduct.mk _ m (f q)) :=
    fun m q => by simp only [F, e₁.symm_apply_apply, BalancedProduct.mapRight_mk]
  have hFs : ∀ (g : orthogonalGroup (Fin n) ℝ) w, F (g • w) = g • F w := fun g w => by
    obtain ⟨z, rfl⟩ := e₁.surjective w
    obtain ⟨⟨m, q⟩, rfl⟩ := Quotient.mk''_surjective z
    change F (g • e₁ (BalancedProduct.mk _ m q)) = g • F (e₁ (BalancedProduct.mk _ m q))
    rw [← he₁, hFmk, hFmk, he₂]
  have hFp : ∀ w, s₂.proj (F w) = s₁.proj w := fun w => by
    obtain ⟨z, rfl⟩ := e₁.surjective w
    obtain ⟨⟨m, q⟩, rfl⟩ := Quotient.mk''_surjective z
    change s₂.proj (F (e₁ (BalancedProduct.mk _ m q))) = s₁.proj (e₁ (BalancedProduct.mk _ m q))
    rw [hFmk, hep₂, hep₁, hfp]
  exact SpaceOver.equivalent_of_map s₁ s₂ ⟨⟨F, hFc⟩, hFs⟩ hFp

end Square

/-! ### The two half disks of `D²` -/

theorem halfDiskSide_one : halfDiskSide 1 = upperHalfDisk := by
  ext x
  simp [halfDiskSide, upperHalfDisk]

theorem halfDiskSide_neg_one : halfDiskSide (-1) = lowerHalfDisk := by
  ext x
  simp [halfDiskSide, lowerHalfDisk]

theorem halfDiskOfDisk_halfDiskUpper {z : ℂ} (hz : z ∈ halfDisk) :
    halfDiskOfDisk (halfDiskUpper z) = z := by
  refine Complex.ext rfl ?_
  change √(1 - ‖halfDiskUpper z‖ ^ 2) = z.im
  rw [Complex.sq_norm, normSq_halfDiskUpper hz.1, sub_sub_cancel, Real.sqrt_sq hz.2]

theorem halfDiskOfDisk_halfDiskLower {z : ℂ} (hz : z ∈ halfDisk) :
    halfDiskOfDisk (halfDiskLower z) = z := by
  refine Complex.ext rfl ?_
  change √(1 - ‖halfDiskLower z‖ ^ 2) = z.im
  rw [Complex.sq_norm, normSq_halfDiskLower hz.1, sub_sub_cancel, Real.sqrt_sq hz.2]

theorem continuous_halfDiskOfDisk : Continuous halfDiskOfDisk :=
  continuous_halfDiskUpper

/-- `D²₊ ≅` the upper half of `D²`, `z ↦ Re z + √(1 - |z|²) i`, the diameter going to the
half circle. -/
def upperHalfDiskHomeomorph : halfDisk ≃ₜ upperHalfDisk where
  toFun z := ⟨⟨halfDiskUpper z, mem_closedBall_zero_iff.2 (norm_halfDiskUpper_le z.2.1)⟩,
    Real.sqrt_nonneg _⟩
  invFun x := ⟨halfDiskOfDisk x, halfDiskOfDisk_mem (mem_closedBall_zero_iff.1 x.1.2)⟩
  left_inv z := Subtype.ext (halfDiskOfDisk_halfDiskUpper z.2)
  right_inv x := Subtype.ext (Subtype.ext
    (halfDiskUpper_halfDiskOfDisk (mem_closedBall_zero_iff.1 x.1.2) x.2))
  continuous_toFun :=
    ((continuous_halfDiskUpper.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_halfDiskOfDisk.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- `D²₊ ≅` the lower half of `D²`, `z ↦ Re z - √(1 - |z|²) i`, the diameter going to the
half circle. -/
def lowerHalfDiskHomeomorph : halfDisk ≃ₜ lowerHalfDisk where
  toFun z := ⟨⟨halfDiskLower z, mem_closedBall_zero_iff.2 (norm_halfDiskLower_le z.2.1)⟩,
    neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  invFun x := ⟨halfDiskOfDisk x, halfDiskOfDisk_mem (mem_closedBall_zero_iff.1 x.1.2)⟩
  left_inv z := Subtype.ext (halfDiskOfDisk_halfDiskLower z.2)
  right_inv x := Subtype.ext (Subtype.ext
    (halfDiskLower_halfDiskOfDisk (mem_closedBall_zero_iff.1 x.1.2) x.2))
  continuous_toFun :=
    ((continuous_halfDiskLower.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_halfDiskOfDisk.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem diskOrbitStructure_upperHalfDiskHomeomorph (z : halfDisk) :
    diskOrbitStructure n (upperHalfDiskHomeomorph z : closedBall (0 : ℂ) 1) =
      halfDiskOrbitStructure n z := by
  change (if ‖halfDiskUpper (z : ℂ)‖ = 1 then _ else _) = _
  simp only [norm_halfDiskUpper_eq_one_iff z.2.1, halfDiskOrbitStructure]

theorem diskOrbitStructure_lowerHalfDiskHomeomorph (z : halfDisk) :
    diskOrbitStructure n (lowerHalfDiskHomeomorph z : closedBall (0 : ℂ) 1) =
      halfDiskOrbitStructure n z := by
  change (if ‖halfDiskLower (z : ℂ)‖ = 1 then _ else _) = _
  simp only [norm_halfDiskLower_eq_one_iff z.2.1, halfDiskOrbitStructure]

/-! ### Exhaustion -/

section Exhaust

variable {W : Type*} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]

include hn in
/-- **The part of an `O(n)`-space over a half of `D²` is `S^{n-1} × Dⁿ`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.7.4 (p. 265)). For a Hausdorff
`O(n)`-space `W` over `D²` with orbit type `O(n - 1)` over the boundary circle and `O(n - 2)` over
the interior, and a half `A` of `D²` with a homeomorphism `f : D²₊ ≅ A` sending the diameter to
the half circle, the part of `W` over `A` is equivariantly homeomorphic to `S^{n-1} × Dⁿ` over
`f`. -/
theorem exists_equivariantHomeomorph_part (hε : ε * ε = 1) {A : Set (closedBall (0 : ℂ) 1)}
    (hA : halfDiskSide ε = A) (f : halfDisk ≃ₜ A)
    (hf : ∀ z, diskOrbitStructure n (f z : closedBall (0 : ℂ) 1) = halfDiskOrbitStructure n z)
    (s : SpaceOver (diskOrbitStructure n) W) :
    ∃ e : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaPiece n) (s.part A),
      ∀ p, s.proj (e p : W) = f ((sigmaPieceSpaceOver hn).proj p) := by
  let h : I × I ≃ₜ A := (squareHomeomorph hε).trans (Homeomorph.setCongr hA)
  let κ : I × I → OrbitType (orthogonalGroup (Fin n) ℝ) := fun q =>
    diskOrbitStructure n (h q : closedBall (0 : ℂ) 1)
  have hκ : ∀ q, ‖((h q : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ↔ (q.1 : ℝ) = 0 :=
    norm_squareChartFun_eq_one_iff hε
  have hKκ : ∀ u, κ (0, u) = OrbitType.mk (orthogonalStabilizer n 1) := fun u => by
    simp only [κ, diskOrbitStructure, (hκ (0, u)).2 Icc.coe_zero, ↓reduceIte]
  have hHκ : ∀ z : I × I, z.1 ≠ 0 → κ z = OrbitType.mk (orthogonalStabilizer n 2) :=
    fun z hz => by
      have : ¬ ‖((h z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := fun h1 =>
        hz (Subtype.ext ((hκ z).1 h1))
      simp only [κ, diskOrbitStructure, this, ↓reduceIte]
  let s₁ : SpaceOver κ (SigmaPiece n) := (sigmaPieceSpaceOver hn).transfer (f.trans h.symm)
    fun z => by
      simp only [κ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      exact hf z
  let s₂ : SpaceOver κ (s.part A) := (s.restrict A).transfer h.symm fun x => by
    simp only [κ, Homeomorph.apply_symm_apply]
  obtain ⟨θ, hθ⟩ := spaceOverSquare_equivalent hn hKκ hHκ s₁ s₂
  refine ⟨θ, fun p => ?_⟩
  have h1 := h.symm.injective (hθ p)
  exact congrArg Subtype.val h1

include hn in
/-- **Every `O(n)`-space over `D²` of the type of `Σ_k^{2n-1}` is some `Σ_k^{2n-1}`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.7.4 (p. 265)). Every Hausdorff
`O(n)`-space over `D²` with orbit type `O(n - 1)` over the boundary circle and `O(n - 2)` over the
interior is equivalent over `D²` to `Σ_k^{2n-1}` for some `k ≥ 0`. -/
theorem exists_sigmaSpaceOver_equivalent_of_spaceOver
    (s : SpaceOver (diskOrbitStructure n) W) :
    ∃ k : ℕ, (sigmaSpaceOver hn k).Equivalent s := by
  obtain ⟨eu, heu⟩ := exists_equivariantHomeomorph_part hn (ε := 1) (by norm_num)
    halfDiskSide_one upperHalfDiskHomeomorph diskOrbitStructure_upperHalfDiskHomeomorph s
  obtain ⟨el, hel⟩ := exists_equivariantHomeomorph_part hn (ε := -1) (by norm_num)
    halfDiskSide_neg_one lowerHalfDiskHomeomorph diskOrbitStructure_lowerHalfDiskHomeomorph s
  exact exists_sigmaSpaceOver_equivalent eu (fun p => congrArg Subtype.val (heu p)) el
    (fun p => congrArg Subtype.val (hel p)) hn

end Exhaust

end TopComb
