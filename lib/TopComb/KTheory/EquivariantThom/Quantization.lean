module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Quantizations of a compact space

A **quantization** of a compact space `P` with a probability measure over a space `S`
(`TopComb.Quantization`) consists of a map `P → S` and of finite families of functions `mₖ` and
`dₖ` on `P`, for each degree `n`, such that `∫ dⱼ mₖ = δⱼₖ`, and such that the kernels
`Kₙ(s, t) = ∑ₖ mₖ(s) dₖ(t)` are uniformly bounded in `L¹` and concentrated near the pairs `(s, t)`
with the same image in `S`. The kernels define projections onto the span of the functions `mₖ`.

The example is the unit sphere `P` of a hermitian space over the projective space `S`, with the
homogeneous polynomials of degree `n`.

If a group `G` acts on `P` and `S`, preserves the measure and the kernels, and if the map `P → S` is
equivariant, then `G` acts linearly on the span of the functions `mₖ`
(`TopComb.Quantization.repMat`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace TopComb

/-- A compact metrizable space with a Borel probability measure. -/
class CompactProbabilitySpace (P : Type*) [TopologicalSpace P] [MeasureSpace P] : Prop extends
  CompactSpace P, T2Space P, BorelSpace P, SecondCountableTopology P,
  IsProbabilityMeasure (volume : Measure P)

/-- A **quantization** of the compact probability space `P` over the space `S`: finite dual families
of functions on `P` whose kernels are uniformly bounded and concentrated on the pairs of points with
the same image in `S`. -/
class Quantization (P : Type) (S : outParam Type) [TopologicalSpace P] [MeasureSpace P]
    [TopologicalSpace S] where
  /-- The index set of the functions of degree `n`. -/
  Idx : ℕ → Type
  [fintypeIdx : ∀ n, Fintype (Idx n)]
  /-- The functions `mₖ`. -/
  mon : ∀ n, Idx n → P → ℂ
  /-- The dual functions `dₖ`. -/
  dual : ∀ n, Idx n → P → ℂ
  continuous_mon : ∀ n k, Continuous (mon n k)
  continuous_dual : ∀ n k, Continuous (dual n k)
  integral_dual_mul_mon : ∀ n j k, ∫ s, dual n j s * mon n k s = if j = k then 1 else 0
  /-- The map to `S`. -/
  proj : P → S
  continuous_proj : Continuous proj
  /-- A function which is less than one on the pairs of points with different images in `S`. -/
  gap : P → P → ℝ
  continuous_gap : Continuous fun p : P × P ↦ gap p.1 p.2
  gap_le_one : ∀ s t, gap s t ≤ 1
  proj_eq_of_gap : ∀ s t, gap s t = 1 → proj s = proj t
  /-- A bound of the `L¹`-norms of the kernels. -/
  bound : ℝ
  integral_norm_sum_le : ∀ n s, ∫ t, ‖∑ k, mon n k s * dual n k t‖ ≤ bound
  eventually_norm_sum_le : ∀ ρ < 1, ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ s t, gap s t ≤ ρ →
    ‖∑ k, mon n k s * dual n k t‖ ≤ ε

attribute [instance_reducible, instance] Quantization.fintypeIdx

namespace Quantization

variable {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S]
  [Quantization P S]

/-- The kernel `Kₙ(s, t) = ∑ₖ mₖ(s) dₖ(t)`. -/
def kernel (n : ℕ) (s t : P) : ℂ := ∑ k, mon n k s * dual n k t

theorem continuous_kernel (n : ℕ) : Continuous fun p : P × P ↦ kernel n p.1 p.2 :=
  continuous_finsetSum _ fun k _ ↦ ((continuous_mon n k).comp continuous_fst).mul
    ((continuous_dual n k).comp continuous_snd)

theorem continuous_kernel_right (n : ℕ) (s : P) : Continuous (kernel n s) :=
  (continuous_kernel n).comp (Continuous.prodMk_right s)

theorem integral_norm_kernel_le (n : ℕ) (s : P) : ∫ t, ‖kernel n s t‖ ≤ bound P :=
  integral_norm_sum_le n s

theorem integrable_of_continuous [CompactProbabilitySpace P] {E : Type*} [NormedAddCommGroup E]
    {f : P → E} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable [CompactProbabilitySpace P]

/-- The kernel is the kernel of a projection onto the span of the functions `mₖ`. -/
theorem integral_kernel_mul_mon (n : ℕ) (k : Idx P n) (s : P) :
    ∫ t, kernel n s t * mon n k t = mon n k s := by
  simp only [kernel, sum_mul, mul_assoc]
  rw [integral_finsetSum (f := fun j t ↦ mon n j s * (dual n j t * mon n k t)) _ fun j _ ↦
    integrable_of_continuous (continuous_const.mul
      ((continuous_dual n j).mul (continuous_mon n k)))]
  simp only [integral_const_mul, integral_dual_mul_mon]
  simp

theorem integral_dual_mul_kernel (n : ℕ) (k : Idx P n) (t : P) :
    ∫ s, dual n k s * kernel n s t = dual n k t := by
  have h (s : P) : dual n k s * kernel n s t =
      ∑ j, dual n j t * (dual n k s * mon n j s) := by
    rw [kernel, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [h]
  rw [integral_finsetSum (f := fun j s ↦ dual n j t * (dual n k s * mon n j s)) _ fun j _ ↦
    integrable_of_continuous (continuous_const.mul
      ((continuous_dual n k).mul (continuous_mon n j)))]
  simp only [integral_const_mul, integral_dual_mul_mon]
  simp

/-- **Concentration of the kernels.** Let `F` be a continuous function on `X × P × P`, `X` compact,
with `F(x, s, t) = 0` if `s` and `t` have the same image in `S`. Then `∫ |Kₙ(s, t)| F(x, s, t) dt`
tends to zero, uniformly in `x` and `s`. -/
theorem eventually_integral_kernel_mul_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → P → P → ℝ} (hF : Continuous fun p : X × P × P ↦ F p.1 p.2.1 p.2.2)
    (h0 : ∀ x s t, 0 ≤ F x s t) (h : ∀ x (s t : P), proj s = proj t → F x s t = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x s, ∫ t, ‖kernel n s t‖ * F x s t ≤ ε := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).bddAbove
  replace hC (x s t) : F x s t ≤ max C 1 := (hC ⟨(x, s, t), rfl⟩).trans (le_max_left _ _)
  have hC0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  let B := |bound P| + 1
  have hB : 0 < B := by positivity
  -- the pairs with `F ≥ ε / (2 B)` have a positive distance from the pairs with the same image
  obtain ⟨ρ, h2, h3⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ x (s t : P), ε / (2 * B) ≤ F x s t → gap s t ≤ ρ := by
    let A : Set (X × P × P) := {p | ε / (2 * B) ≤ F p.1 p.2.1 p.2.2}
    have hA : IsCompact A := (isClosed_le continuous_const hF).isCompact
    have hp : Continuous fun p : X × P × P ↦ gap p.2.1 p.2.2 := continuous_gap.comp continuous_snd
    rcases A.eq_empty_or_nonempty with hA' | hA'
    · refine ⟨0, one_pos, fun x s t hx ↦ ?_⟩
      exact absurd (show (x, s, t) ∈ A from hx) (hA' ▸ Set.notMem_empty _)
    · obtain ⟨p, hp1, hp2⟩ := hA.exists_isMaxOn hA' hp.continuousOn
      refine ⟨_, lt_of_le_of_ne (gap_le_one _ _) fun hp3 ↦ ?_,
        fun x s t hx ↦ hp2 (show (x, s, t) ∈ A from hx)⟩
      have h4 : ε / (2 * B) ≤ F p.1 p.2.1 p.2.2 := hp1
      rw [h _ _ _ (proj_eq_of_gap _ _ hp3)] at h4
      have : 0 < ε / (2 * B) := by positivity
      linarith
  filter_upwards [eventually_norm_sum_le (P := P) ρ h2 (ε / (2 * max C 1)) (by positivity)]
    with n hn x s
  have hc : Continuous fun t ↦ ‖kernel n s t‖ := (continuous_kernel_right n s).norm
  have hc' : Continuous fun t ↦ F x s t :=
    hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have key (t : P) : ‖kernel n s t‖ * F x s t ≤ ‖kernel n s t‖ * (ε / (2 * B)) + ε / 2 := by
    rcases le_or_gt (ε / (2 * B)) (F x s t) with h5 | h5
    · have h6 : ‖kernel n s t‖ * F x s t ≤ ε / (2 * max C 1) * max C 1 :=
        mul_le_mul (hn s t (h3 x s t h5)) (hC x s t) (h0 x s t) (by positivity)
      have h7 : ε / (2 * max C 1) * max C 1 = ε / 2 := by field_simp
      have : 0 ≤ ‖kernel n s t‖ * (ε / (2 * B)) := by positivity
      linarith
    · have : ‖kernel n s t‖ * F x s t ≤ ‖kernel n s t‖ * (ε / (2 * B)) := by gcongr
      linarith
  calc ∫ t, ‖kernel n s t‖ * F x s t ≤ ∫ t, (‖kernel n s t‖ * (ε / (2 * B)) + ε / 2) :=
        integral_mono (integrable_of_continuous (hc.mul hc'))
          (integrable_of_continuous ((hc.mul continuous_const).add continuous_const)) key
    _ = (∫ t, ‖kernel n s t‖) * (ε / (2 * B)) + ε / 2 := by
        rw [integral_add (f := fun t ↦ ‖kernel n s t‖ * (ε / (2 * B))) (g := fun _ ↦ ε / 2)
          (integrable_of_continuous (hc.mul continuous_const))
          (integrable_of_continuous continuous_const), integral_mul_const, integral_const,
          probReal_univ, one_smul]
    _ ≤ B * (ε / (2 * B)) + ε / 2 := by
        gcongr
        exact (integral_norm_kernel_le n s).trans ((le_abs_self _).trans (by linarith))
    _ = ε := by field_simp; ring

/-! ### Group actions -/

/-- A quantization which is invariant under the actions of a group on `P` and on `S`. -/
class Invariant (G : Type*) (P : Type) {S : Type} [TopologicalSpace P] [MeasureSpace P]
    [TopologicalSpace S] [Quantization P S] [Group G] [MulAction G P] [MulAction G S] : Prop
    extends ContinuousConstSMul G P where
  proj_smul : ∀ (g : G) (s : P), proj (g • s) = g • proj s
  kernel_smul : ∀ (n : ℕ) (g : G) (s t : P), kernel n (g • s) (g • t) = kernel n s t
  measurePreserving_smul : ∀ g : G, MeasurePreserving (fun s : P ↦ g • s)

section Action

variable {G : Type*} [Group G] [MulAction G P] [MulAction G S]

theorem integral_smul_action [Invariant G P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : G) (f : P → E) : ∫ s, f (g • s) = ∫ s, f s :=
  (Invariant.measurePreserving_smul (S := S) g).integral_comp
    (Homeomorph.smul g).measurableEmbedding f

omit [CompactProbabilitySpace P] in
theorem kernel_inv_smul [Invariant G P] (n : ℕ) (g : G) (s t : P) :
    kernel n (g⁻¹ • s) t = kernel n s (g • t) := by
  rw [← Invariant.kernel_smul n g, smul_inv_smul]

omit [MulAction G S] [CompactProbabilitySpace P] in
variable (P) in
/-- The matrix of the translation by `g` on the span of the functions `mₖ`. -/
def repMat (n : ℕ) (g : G) (j k : Idx P n) : ℂ := ∫ s : P, dual n j s * mon n k (g⁻¹ • s)

theorem mon_inv_smul [Invariant G P] (n : ℕ) (g : G) (k : Idx P n) (s : P) :
    mon n k (g⁻¹ • s) = ∑ j, repMat P n g j k * mon n j s := by
  have h1 := integral_smul_action g fun t ↦ kernel n s t * mon n k (g⁻¹ • t)
  simp only [inv_smul_smul, ← kernel_inv_smul n g, integral_kernel_mul_mon] at h1
  rw [h1]
  have hc : Continuous fun t : P ↦ mon n k (g⁻¹ • t) :=
    (continuous_mon n k).comp (continuous_const_smul _)
  simp only [kernel, sum_mul, mul_assoc]
  rw [integral_finsetSum (f := fun j t ↦ mon n j s * (dual n j t * mon n k (g⁻¹ • t))) _ fun j _ ↦
    integrable_of_continuous (continuous_const.mul ((continuous_dual n j).mul hc))]
  simp only [integral_const_mul]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

theorem dual_smul [Invariant G P] (n : ℕ) (g : G) (j : Idx P n) (s : P) :
    dual n j (g • s) = ∑ k, repMat P n g j k * dual n k s := by
  have h1 := integral_dual_mul_kernel n j (g • s)
  simp only [← kernel_inv_smul n g] at h1
  rw [← h1]
  have hc (k : Idx P n) : Continuous fun t : P ↦ mon n k (g⁻¹ • t) :=
    (continuous_mon n k).comp (continuous_const_smul _)
  have h2 (t : P) : dual n j t * kernel n (g⁻¹ • t) s =
      ∑ k, dual n k s * (dual n j t * mon n k (g⁻¹ • t)) := by
    rw [kernel, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp only [h2]
  rw [integral_finsetSum (f := fun k t ↦ dual n k s * (dual n j t * mon n k (g⁻¹ • t))) _ fun k _ ↦
    integrable_of_continuous (continuous_const.mul ((continuous_dual n j).mul (hc k)))]
  simp only [integral_const_mul]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

theorem repMat_mul [Invariant G P] (n : ℕ) (g h : G) (j k : Idx P n) :
    repMat P n (g * h) j k = ∑ i, repMat P n g j i * repMat P n h i k := by
  have h1 (s : P) : dual n j s * mon n k ((g * h)⁻¹ • s) =
      ∑ i, repMat P n h i k * (dual n j s * mon n i (g⁻¹ • s)) := by
    rw [mul_inv_rev, mul_smul, mon_inv_smul, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have hc (k : Idx P n) : Continuous fun t : P ↦ mon n k (g⁻¹ • t) :=
    (continuous_mon n k).comp (continuous_const_smul _)
  rw [repMat]
  simp only [h1]
  rw [integral_finsetSum (f := fun i s ↦ repMat P n h i k * (dual n j s * mon n i (g⁻¹ • s))) _
    fun i _ ↦ integrable_of_continuous (continuous_const.mul ((continuous_dual n j).mul (hc i)))]
  simp only [integral_const_mul]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

omit [CompactProbabilitySpace P] [MulAction G S] in
theorem repMat_one (n : ℕ) (j k : Idx P n) :
    repMat P n (1 : G) j k = if j = k then 1 else 0 := by
  rw [repMat]
  simp only [inv_one, one_smul]
  exact integral_dual_mul_mon n j k

theorem sum_mon_smul_repMat [Invariant G P] (n : ℕ) (g : G) (k : Idx P n) (s : P) :
    ∑ j, mon n j (g • s) * repMat P n g j k = mon n k s := by
  have h := mon_inv_smul n g k (g • s)
  rw [inv_smul_smul] at h
  rw [h]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

omit [MulAction G S] in
/-- The trace of the translation by `g` on the span of the functions `mₖ`. -/
theorem sum_repMat_self [ContinuousConstSMul G P] (n : ℕ) (g : G) :
    ∑ k, repMat P n g k k = ∫ s : P, kernel n (g⁻¹ • s) s := by
  simp only [repMat, kernel]
  rw [integral_finsetSum (f := fun k s ↦ mon n k (g⁻¹ • s) * dual n k s) _ fun k _ ↦
    integrable_of_continuous (((continuous_mon n k).comp (continuous_const_smul _)).mul
      (continuous_dual n k))]
  exact sum_congr rfl fun k _ ↦ by simp only [mul_comm]

end Action

end Quantization

end TopComb
