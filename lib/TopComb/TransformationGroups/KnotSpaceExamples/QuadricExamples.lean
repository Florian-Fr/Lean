module

public import TopComb.TransformationGroups.KnotSpaceExamples.HalfBallQuadricsSmooth
public import TopComb.TransformationGroups.KnotSpaceExamples.PlaneRegions
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Explicit locally smooth `O(n)`-spaces over the half ball

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 286:
examples of the locally smooth `O(n)`-spaces over `(D³₊, B², A)` with `k` points in `A` and boundary
`Σ_δ^{2n-1}`.

* `TopComb.exists_spaceOver_powSubOne`: for `k ≥ 1` the space
  `{z₀^k + z₁² + ⋯ + zₙ² = 1, |z₀|² + ⋯ + |zₙ|² ≤ 2}` is the example with `δ = k`;
* `TopComb.exists_spaceOver_conjPoly`: for disjoint finite subsets `P`, `Q` of the open unit disk
  let `f(z) = ∏_{a ∈ P} (z - a) ∏_{c ∈ Q} conj(z - c)`. The space
  `{f(z₀) + z₁² + ⋯ + zₙ² = 0, |z₀|² + ⋯ + |zₙ|² ≤ 1 + |f(z₀)|}` is the example with
  `k = |P| + |Q|` and `δ = ±(|P| - |Q|)`;
* `TopComb.isHalfBallBoundary_sigmaSpace_iff`, `TopComb.nonempty_sigmaSpace_iff_isLeast`:
  `Σ_δ^{2n-1}` bounds a locally smooth space over `(D³₊, B², A)` with `|A| = k` exactly for `k ≥ δ`,
  `k - δ` even, so that `δ` is the least such number `k`, and this characterizes `Σ_δ^{2n-1}`
  among the `O(n)`-spaces over `D²`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Metric MulAction Matrix ComplexConjugate unitInterval

namespace TopComb

open HalfBall

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The equation `z₀^k + ∑ zⱼ² = 1` -/

/-- The function `z^k - 1`. -/
def powSubOne (k : ℕ) : C(ℂ, ℂ) := ⟨fun z => z ^ k - 1, by fun_prop⟩

/-- The function `r - |z|²`. -/
def subNormSq (r : ℝ) : C(ℂ, ℝ) := ⟨fun z => r - ‖z‖ ^ 2, by fun_prop⟩

/-- **The region `{|z^k - 1| + |z|² ≤ 2}` is star-shaped**. -/
theorem norm_pow_sub_one_add_lt {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : ‖z ^ k - 1‖ + ‖z‖ ^ 2 ≤ 2)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) : ‖(s * z) ^ k - 1‖ + ‖(s * z : ℂ)‖ ^ 2 < 2 := by
  rcases eq_or_ne ((s : ℂ) * z) 0 with h₀ | h₀
  · rw [h₀, zero_pow hk]
    norm_num
  have hs₀ : 0 < s := lt_of_le_of_ne hs fun h => h₀ (by rw [← h, Complex.ofReal_zero, zero_mul])
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.2 (right_ne_zero_of_mul h₀)
  have hw : ‖(s * z : ℂ)‖ = s * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  have hW : ((s : ℂ) * z) ^ k = ((s ^ k : ℝ) : ℂ) * z ^ k := by
    rw [mul_pow, Complex.ofReal_pow]
  have hμ : 0 < s ^ k := pow_pos hs₀ k
  have hμ₁ : s ^ k < 1 := pow_lt_one₀ hs hs₁ hk
  have hsq (u : ℂ) : ‖u - 1‖ ^ 2 = ‖u‖ ^ 2 - 2 * u.re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  by_cases h : ‖((s : ℂ) * z) ^ k‖ ^ 2 < (((s : ℂ) * z) ^ k).re
  · have h₁ : ‖((s : ℂ) * z) ^ k‖ < 1 := by
      have := h.trans_le (Complex.re_le_norm _)
      nlinarith [norm_nonneg (((s : ℂ) * z) ^ k)]
    have h₂ : ‖(s * z : ℂ)‖ < 1 := by
      rw [norm_pow] at h₁
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hk).1 h₁
    have h₃ : ‖((s : ℂ) * z) ^ k - 1‖ < 1 := by
      refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [hsq]
      linarith [sq_nonneg ‖((s : ℂ) * z) ^ k‖]
    have h₄ : ‖(s * z : ℂ)‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h₂ two_ne_zero
    linarith
  · have h₁ : ‖((s : ℂ) * z) ^ k - 1‖ ≤ ‖z ^ k - 1‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [hsq, hsq]
      rw [hW, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ.le, Complex.re_ofReal_mul] at h ⊢
      set μ := s ^ k
      have h₂ : (z ^ k).re ≤ μ * ‖z ^ k‖ ^ 2 := by
        refine le_of_mul_le_mul_left ?_ hμ
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hμ₁.le) (sub_nonneg.2 h₂),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hμ₁.le) (sub_nonneg.2 hμ₁.le)) (sq_nonneg ‖z ^ k‖)]
    have h₂ : ‖(s * z : ℂ)‖ ^ 2 < ‖z‖ ^ 2 := by
      rw [hw]
      exact pow_lt_pow_left₀ (mul_lt_of_lt_one_left hz₀ hs₁) (by positivity) two_ne_zero
    linarith

/-- On the boundary of the region, `z^k` is not one of the numbers `t ∈ [0, 1]`. -/
theorem pow_sub_ofReal_ne_zero {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : ‖z ^ k - 1‖ + ‖z‖ ^ 2 = 2)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : z ^ k - t ≠ 0 := by
  intro h
  have h₂ : z ^ k = t := sub_eq_zero.1 h
  have h₃ : ‖z‖ ^ k = t := by
    rw [← norm_pow, h₂, Complex.norm_real, Real.norm_of_nonneg h₀]
  have h₄ : ‖z ^ k - 1‖ = 1 - t := by
    rw [h₂, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos
      (by linarith)]
    ring
  have h₅ : ‖z‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hk).1 (h₃.trans_le h₁)
  have h₆ : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₅
  have h₇ : t = 0 := by linarith
  have h₈ : ‖z‖ = 0 := (pow_eq_zero_iff hk).1 (h₃.trans h₇)
  rw [h₈] at hz
  rw [h₄] at hz
  linarith

/-- The zeros of `z^k - 1` in the region are the `k`-th roots of unity. -/
theorem ncard_zeros_powSubOne {k : ℕ} (hk : k ≠ 0) :
    {z | powSubOne k z = 0 ∧ 0 ≤ subNormSq 2 z}.Finite ∧
      {z | powSubOne k z = 0 ∧ 0 ≤ subNormSq 2 z}.ncard = k := by
  have h : {z | powSubOne k z = 0 ∧ 0 ≤ subNormSq 2 z} = Polynomial.nthRootsFinset k (1 : ℂ) := by
    ext z
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hk)]
    change z ^ k - 1 = 0 ∧ 0 ≤ 2 - ‖z‖ ^ 2 ↔ _
    rw [sub_eq_zero, and_iff_left_iff_imp]
    intro h
    rw [Complex.norm_eq_one_of_pow_eq_one h hk]
    norm_num
  rw [h, ncard_coe_finset]
  exact ⟨Finset.finite_toSet _, (Complex.isPrimitiveRoot_exp k hk).card_nthRootsFinset⟩

/-- **The example `{z₀^k + z₁² + ⋯ + zₙ² = 1, |z₀|² + ⋯ + |zₙ|² ≤ 2}`**, `k ≥ 1`: a locally smooth
`O(n)`-space over the half ball with `k` fixed points and boundary `Σ_k^{2n-1}`. -/
theorem exists_spaceOver_powSubOne {n k : ℕ} (hn : 2 ≤ n) (hk : k ≠ 0) :
    ∃ (A : Set HalfBall) (s : SpaceOver (knotStructure n cap A)
        (QuadricSpace n (powSubOne k) (subNormSq 2))),
      A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = k ∧
      s.proj ⁻¹' flat = {w | ‖w.1.2‖ ^ 2 = subNormSq 2 w.1.1} ∧
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ)
        (QuadricSpace n (powSubOne k) (subNormSq 2)) (s.proj ⁻¹' flat) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n k)) := by
  let N : C(ℂ, ℝ) := ⟨fun z => ‖z ^ k - 1‖ + ‖z‖ ^ 2, by fun_prop⟩
  obtain ⟨ψ, hψi, hψr, hψb, hψc⟩ := exists_radial_parametrization N 2 (B := 2)
    (fun z hz => by
      have h : ‖z ^ k - 1‖ + ‖z‖ ^ 2 ≤ 2 := hz
      nlinarith [norm_nonneg z, norm_nonneg (z ^ k - 1)])
    (by change ‖(0 : ℂ) ^ k - 1‖ + ‖(0 : ℂ)‖ ^ 2 < 2; rw [zero_pow hk]; norm_num)
    fun z hz s h₀ h₁ => norm_pow_sub_one_add_lt hk hz h₀ h₁
  have h : IsDiskRegion (powSubOne k) (subNormSq 2) ψ := by
    refine ⟨hψi, hψr.trans (Set.ext fun z => ?_), fun y => ?_, fun y hy h₀ => ?_⟩
    · exact le_sub_iff_add_le.symm
    · rw [← hψb y]
      exact eq_sub_iff_add_eq
    · refine pow_sub_ofReal_ne_zero hk ((hψb y).2 hy) zero_le_one le_rfl ?_
      rw [Complex.ofReal_one]
      exact h₀
  obtain ⟨hfin, hcard⟩ := ncard_zeros_powSubOne hk
  have hz (z : Circle) : powSubOne k (ψ ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩) ≠ 0 :=
    h.ne_zero _ z.norm_coe
  let j : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩, by fun_prop⟩
  let ω : C(Circle, Circle) := ⟨fun z => direction (powSubOne k (ψ (j z))),
    continuousOn_direction.comp_continuous (by fun_prop) hz⟩
  have hω : ω.circleDegree = k := by
    refine Eq.trans (circleDegree_eq_of_homotopy (ω' := ContinuousMap.id Circle ^ (k : ℤ))
      ⟨fun p => ψ (j p.2) ^ k - ((1 - p.1 : ℝ) : ℂ), by fun_prop⟩ (fun p => ?_)
      (fun z => ?_) fun z => ?_) (ContinuousMap.circleDegree_zpow _)
    · exact pow_sub_ofReal_ne_zero hk ((hψb _).2 p.2.norm_coe) (sub_nonneg.2 p.1.2.2)
        (sub_le_self _ p.1.2.1)
    · refine ⟨_, norm_pos_iff.2 (hz z), ?_⟩
      refine Eq.trans ?_ (norm_mul_direction _).symm
      simp [powSubOne, j]
    · obtain ⟨r, hr, h₁⟩ := hψc z
      refine ⟨r ^ k, pow_pos hr k, ?_⟩
      change ψ (j z) ^ k - ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) = _
      rw [show ψ (j z) = r * z from h₁]
      simp [mul_pow]
  have hinj (z) (hz : powSubOne k z = 0) : ∃ U ∈ 𝓝 z, InjOn (powSubOne k) U := by
    have hz₀ : z ≠ 0 := by
      rintro rfl
      have : (0 : ℂ) ^ k - 1 = 0 := hz
      rw [zero_pow hk] at this
      norm_num at this
    refine exists_injOn_of_strictDeriv (w := k * z ^ (k - 1))
      (mul_ne_zero (Nat.cast_ne_zero.2 hk) (pow_ne_zero _ hz₀))
      (((hasStrictDerivAt_pow k z).hasStrictFDerivAt.sub_const 1).restrictScalars ℝ) fun w => ?_
    simp [mul_comm]
  obtain ⟨A, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.exists_spaceOver hn hinj hfin (ω := ω)
    fun z => ⟨_, norm_pos_iff.2 (hz z), (norm_mul_direction _).symm⟩
  rw [hω, Int.natAbs_natCast] at h₇
  exact ⟨A, s, h₁, h₂, h₃, h₄.trans hcard, h₅, h₆, h₇⟩

/-! ### Products of linear and conjugate linear factors -/

/-- The function `∏_{a ∈ P} (z - a) ∏_{c ∈ Q} conj(z - c)`. -/
def conjPoly (P Q : Finset ℂ) : C(ℂ, ℂ) :=
  ⟨fun z => (∏ a ∈ P, (z - a)) * ∏ c ∈ Q, conj (z - c), by fun_prop⟩

/-- The function `1 + |f(z)| - |z|²`, `f = conjPoly P Q`. -/
def conjPolyBound (P Q : Finset ℂ) : C(ℂ, ℝ) :=
  ⟨fun z => 1 + ‖conjPoly P Q z‖ - ‖z‖ ^ 2, by fun_prop⟩

theorem conjPoly_eq_zero_iff {P Q : Finset ℂ} {z : ℂ} : conjPoly P Q z = 0 ↔ z ∈ P ∪ Q := by
  change (∏ a ∈ P, (z - a)) * ∏ c ∈ Q, conj (z - c) = 0 ↔ _
  rw [mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff, Finset.mem_union]
  simp only [map_eq_zero, sub_eq_zero, exists_eq_right']

theorem contDiff_conjPoly (P Q : Finset ℂ) : ContDiff ℝ 1 (conjPoly P Q) := by
  refine ContDiff.mul (contDiff_prod fun a _ => contDiff_id.sub contDiff_const)
    (contDiff_prod fun c _ => ?_)
  exact Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)

/-- **The function is injective near its zeros** if they are simple. -/
theorem exists_injOn_conjPoly {P Q : Finset ℂ} (hPQ : Disjoint P Q) {z : ℂ}
    (hz : conjPoly P Q z = 0) : ∃ U ∈ 𝓝 z, InjOn (conjPoly P Q) U := by
  rcases Finset.mem_union.1 (conjPoly_eq_zero_iff.1 hz) with h | h
  · have h₁ : (conjPoly P Q : ℂ → ℂ) = fun w => (w - z) * conjPoly (P.erase z) Q w := by
      funext w
      change (∏ a ∈ P, (w - a)) * _ = (w - z) * ((∏ a ∈ P.erase z, (w - a)) * _)
      rw [← Finset.mul_prod_erase P _ h, mul_assoc]
    rw [h₁]
    refine exists_injOn_sub_mul (contDiff_conjPoly _ _) fun h₂ => ?_
    rcases Finset.mem_union.1 (conjPoly_eq_zero_iff.1 h₂) with h₃ | h₃
    · exact Finset.notMem_erase _ _ h₃
    · exact Finset.disjoint_left.1 hPQ h h₃
  · have h₁ : (conjPoly P Q : ℂ → ℂ) = fun w => conj (w - z) * conjPoly P (Q.erase z) w := by
      funext w
      change _ * (∏ c ∈ Q, conj (w - c)) = _ * (_ * (∏ c ∈ Q.erase z, conj (w - c)))
      rw [← Finset.mul_prod_erase Q _ h]
      ring
    rw [h₁]
    refine exists_injOn_conj_sub_mul (contDiff_conjPoly _ _) fun h₂ => ?_
    rcases Finset.mem_union.1 (conjPoly_eq_zero_iff.1 h₂) with h₃ | h₃
    · exact Finset.disjoint_left.1 hPQ h₃ h
    · exact Finset.notMem_erase _ _ h₃

/-- **The example with `|P| + |Q|` fixed points and boundary `Σ_δ^{2n-1}`, `δ = ||P| - |Q||`**: the
space `{f(z₀) + z₁² + ⋯ + zₙ² = 0, |z₀|² + ⋯ + |zₙ|² ≤ 1 + |f(z₀)|}`, where
`f(z) = ∏_{a ∈ P} (z - a) ∏_{c ∈ Q} conj(z - c)` for disjoint finite subsets `P`, `Q` of the open
unit disk. -/
theorem exists_spaceOver_conjPoly {n : ℕ} (hn : 2 ≤ n) {P Q : Finset ℂ} (hPQ : Disjoint P Q)
    (hP : ∀ a ∈ P, ‖a‖ < 1) (hQ : ∀ c ∈ Q, ‖c‖ < 1) :
    ∃ (A : Set HalfBall) (s : SpaceOver (knotStructure n cap A)
        (QuadricSpace n (conjPoly P Q) (conjPolyBound P Q))),
      A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = P.card + Q.card ∧
      s.proj ⁻¹' flat = {w | ‖w.1.2‖ ^ 2 = conjPolyBound P Q w.1.1} ∧
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ)
        (QuadricSpace n (conjPoly P Q) (conjPolyBound P Q)) (s.proj ⁻¹' flat) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n ((P.card : ℤ) - Q.card).natAbs)) := by
  let ψ : C(closedBall (0 : ℂ) 1, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hPQ₁ (z) (hz : z ∈ P ∪ Q) : ‖z‖ < 1 := (Finset.mem_union.1 hz).elim (hP z) (hQ z)
  have hb (z) : conjPolyBound P Q z = 1 + ‖conjPoly P Q z‖ - ‖z‖ ^ 2 := rfl
  have h : IsDiskRegion (conjPoly P Q) (conjPolyBound P Q) ψ := by
    refine ⟨Subtype.val_injective, ?_, fun y => ?_, fun y hy h₀ => ?_⟩
    · ext z
      change z ∈ range (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ↔ _ ≤ conjPolyBound P Q z
      rw [Subtype.range_coe, mem_closedBall_zero_iff, hb,
        ← pow_le_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
      constructor <;> intro h <;> linarith
    · rw [hb, ← pow_eq_one_iff_of_nonneg (norm_nonneg (y : ℂ)) two_ne_zero]
      change _ = 1 + ‖conjPoly P Q y‖ - ‖(y : ℂ)‖ ^ 2 ↔ _
      constructor
      · intro h
        have : ‖conjPoly P Q (ψ y)‖ = ‖conjPoly P Q y‖ := rfl
        linarith
      · intro h
        rw [h]
        change ‖conjPoly P Q y‖ = _
        ring
    · exact (hPQ₁ _ (conjPoly_eq_zero_iff.1 h₀)).ne hy
  have hset : {z | conjPoly P Q z = 0 ∧ 0 ≤ conjPolyBound P Q z} = ↑(P ∪ Q) := by
    ext z
    rw [mem_ofPred_eq, conjPoly_eq_zero_iff, Finset.mem_coe, and_iff_left_iff_imp]
    intro hz
    rw [hb]
    linarith [norm_nonneg (conjPoly P Q z), pow_lt_one₀ (norm_nonneg z) (hPQ₁ z hz) two_ne_zero]
  have hz (z : Circle) : conjPoly P Q z ≠ 0 := fun h₀ =>
    (hPQ₁ _ (conjPoly_eq_zero_iff.1 h₀)).ne z.norm_coe
  let ω : C(Circle, Circle) := ⟨fun z => direction (conjPoly P Q z),
    continuousOn_direction.comp_continuous (by fun_prop) hz⟩
  have hω : ω.circleDegree = (P.card : ℤ) - Q.card := by
    refine Eq.trans (circleDegree_eq_of_homotopy
      (ω' := ContinuousMap.id Circle ^ ((P.card : ℤ) - Q.card))
      ⟨fun p => (∏ a ∈ P, ((p.2 : ℂ) - ((1 - p.1 : ℝ) : ℂ) * a)) *
        ∏ c ∈ Q, conj ((p.2 : ℂ) - ((1 - p.1 : ℝ) : ℂ) * c), by fun_prop⟩ (fun p => ?_)
      (fun z => ?_) fun z => ?_) (ContinuousMap.circleDegree_zpow _)
    · have h₁ (a : ℂ) (ha : ‖a‖ < 1) : (p.2 : ℂ) - ((1 - p.1 : ℝ) : ℂ) * a ≠ 0 := fun h₂ => by
        have h₃ := congrArg norm (sub_eq_zero.1 h₂)
        rw [Circle.norm_coe, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)] at h₃
        have h₄ : (1 - (p.1 : ℝ)) * ‖a‖ ≤ ‖a‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ p.1.2.1)
        linarith
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a ha => h₁ a (hP a ha))
        (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero _).2 (h₁ c (hQ c hc)))
    · refine ⟨_, norm_pos_iff.2 (hz z), ?_⟩
      refine Eq.trans ?_ (norm_mul_direction _).symm
      simp [conjPoly]
    · refine ⟨1, one_pos, ?_⟩
      simp [_root_.zpow_sub, ← Circle.coe_inv_eq_conj, Finset.prod_const]
  obtain ⟨A, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.exists_spaceOver hn
    (fun z hz => exists_injOn_conjPoly hPQ hz) (hset ▸ Finset.finite_toSet _) (ω := ω)
    fun z => ⟨_, norm_pos_iff.2 (hz z), (norm_mul_direction _).symm⟩
  rw [hω] at h₇
  refine ⟨A, s, h₁, h₂, h₃, h₄.trans ?_, h₅, h₆, h₇⟩
  rw [hset, ncard_coe_finset, Finset.card_union_of_disjoint hPQ]

/-- There are disjoint finite subsets of the open unit disk with any numbers of elements. -/
theorem exists_disjoint_finset_disk (p q : ℕ) : ∃ P Q : Finset ℂ, Disjoint P Q ∧
    (∀ a ∈ P, ‖a‖ < 1) ∧ (∀ c ∈ Q, ‖c‖ < 1) ∧ P.card = p ∧ Q.card = q := by
  let x (j : ℕ) : ℂ := ((j : ℂ) + 2)⁻¹
  have hx : Injective x := fun i j h => by simpa [x] using h
  have hx₁ (j) : ‖x j‖ < 1 := by
    have h : ‖(j : ℂ) + 2‖ = j + 2 := by exact_mod_cast Complex.norm_natCast (j + 2)
    rw [norm_inv, h]
    exact inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  refine ⟨(Finset.range p).image x, (Finset.Ico p (p + q)).image x, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_image hx, Finset.disjoint_left]
    intro j hj hj'
    exact (Finset.mem_Ico.1 hj').1.not_gt (Finset.mem_range.1 hj)
  · simp [hx₁]
  · simp only [Finset.mem_image]
    rintro _ ⟨j, -, rfl⟩
    exact hx₁ j
  · rw [Finset.card_image_of_injective _ hx, Finset.card_range]
  · rw [Finset.card_image_of_injective _ hx, Nat.card_Ico, Nat.add_sub_cancel_left]

/-! ### The least number of fixed points -/

/-- **`Y` bounds a locally smooth `O(n)`-space over the half ball with `k` fixed points**: there are
a set `A` of `k` points in the interior of `B²` and a locally smooth `O(n)`-space over
`(D³₊, B², A)` whose part over `D²` is equivalent to `Y`. -/
def IsHalfBallBoundary (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [MulAction (orthogonalGroup (Fin n) ℝ) Y] (k : ℕ) : Prop :=
  ∃ (A : Set HalfBall) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : MulAction (orthogonalGroup (Fin n) ℝ) M)
    (_ : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M) (s : SpaceOver (knotStructure n cap A) M),
    A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = k ∧
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat) Y)

/-- The property depends only on the `O(n)`-space `Y`. -/
theorem IsHalfBallBoundary.congr {n k : ℕ} {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    [MulAction (orthogonalGroup (Fin n) ℝ) Y] [MulAction (orthogonalGroup (Fin n) ℝ) Y']
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) Y Y') (h : IsHalfBallBoundary n Y k) :
    IsHalfBallBoundary n Y' k := by
  obtain ⟨A, M, _, _, _, _, s, h₁, h₂, h₃, h₄, h₅, ⟨φ⟩⟩ := h
  exact ⟨A, M, _, inferInstance, _, inferInstance, s, h₁, h₂, h₃, h₄, h₅, ⟨φ.trans θ⟩⟩

/-- **`Σ_δ^{2n-1}` bounds a locally smooth space with `k` fixed points** exactly when `k ≥ δ` and
`k - δ` is even. -/
theorem isHalfBallBoundary_sigmaSpace_iff {n : ℕ} (hn : 2 ≤ n) (δ k : ℕ) :
    IsHalfBallBoundary n (SigmaSpace n δ) k ↔ δ ≤ k ∧ Even (k - δ) := by
  constructor
  · rintro ⟨A, M, _, _, _, _, s, h₁, h₂, h₃, rfl, h₅, h₆⟩
    exact le_and_even_of_locallySmooth hn h₂ h₃ h₁ s h₅ h₆
  · rintro ⟨hδ, m, hm⟩
    obtain ⟨P, Q, hPQ, hP, hQ, hp, hq⟩ := exists_disjoint_finset_disk (δ + m) m
    obtain ⟨A, s, h₁, h₂, h₃, h₄, -, h₆, h₇⟩ := exists_spaceOver_conjPoly hn hPQ hP hQ
    rw [show ((P.card : ℤ) - Q.card).natAbs = δ by omega] at h₇
    exact ⟨A, _, _, inferInstance, _, inferInstance, s, h₁, h₂, h₃, by omega, h₆, h₇⟩

/-- **Characterization of `Σ_δ^{2n-1}` among the `O(n)`-spaces over `D²`**: `δ` is the least number
of fixed points of a locally smooth `O(n)`-space over the half ball with the given boundary. -/
theorem nonempty_sigmaSpace_iff_isLeast {n : ℕ} (hn : 2 ≤ n) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [MulAction (orthogonalGroup (Fin n) ℝ) Y]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) Y] (s : SpaceOver (diskOrbitStructure n) Y)
    (δ : ℕ) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) Y (SigmaSpace n δ)) ↔
      IsLeast {k | IsHalfBallBoundary n Y k} δ := by
  have key (m : ℕ) (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) Y (SigmaSpace n m)) :
      IsLeast {k | IsHalfBallBoundary n Y k} m := by
    refine ⟨.congr θ.symm ((isHalfBallBoundary_sigmaSpace_iff hn m m).2 ⟨le_rfl, by simp⟩),
      fun k hk => ((isHalfBallBoundary_sigmaSpace_iff hn m k).1 (.congr θ hk)).1⟩
  refine ⟨fun ⟨θ⟩ => key δ θ, fun h => ?_⟩
  obtain ⟨m, ⟨θ, -⟩, -⟩ := existsUnique_sigmaSpaceOver_equivalent hn s
  obtain rfl := (key m θ.symm).unique h
  exact ⟨θ.symm⟩

/-- **The exponent zero.** With `z₀⁰ = 1` the equation is `z₁² + ⋯ + zₙ² = 0`, and `O(n)` has
infinitely many fixed points on `{z₀⁰ + z₁² + ⋯ + zₙ² = 1, |z₀|² + ⋯ + |zₙ|² ≤ 2}`: the points
`(z₀, 0)` with `|z₀|² ≤ 2`. -/
theorem infinite_fixedPoints_powSubOne_zero (n : ℕ) :
    (fixedPoints (orthogonalGroup (Fin n) ℝ)
      (QuadricSpace n (powSubOne 0) (subNormSq 2))).Infinite := by
  let g (j : ℕ) : QuadricSpace n (powSubOne 0) (subNormSq 2) :=
    ⟨((((j : ℝ) + 1)⁻¹ : ℝ), 0), by
      change (((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) ^ 0 - 1) + _ = 0
      simp, by
      change ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2 ≤ 2 - ‖((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ ^ 2
      have h₁ : ((j : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
      have h₂ : 0 ≤ ((j : ℝ) + 1)⁻¹ := by positivity
      rw [norm_zero, Complex.norm_real, Real.norm_of_nonneg h₂]
      nlinarith⟩
  refine Set.infinite_of_injective_forall_mem (f := g) (fun i j h => ?_) fun j A => ?_
  · have h₁ := Complex.ofReal_injective (congrArg (fun w => w.1.1) h)
    simpa using h₁
  · refine Subtype.ext (Prod.ext rfl ?_)
    change orthSmul A 0 = 0
    rw [← norm_eq_zero, norm_orthSmul, norm_zero]

end TopComb
