module

public import TopComb.PhaseRetrieval.ComplexGeneric
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public noncomputable section

/-!
# Reconstruction of generic vectors from the absolute values of `M ≥ 2N` complex coefficients

For `M ≥ 2N` and almost every family of `M` vectors of `ℂᴺ`, the vectors `x` that are determined up
to a factor of absolute value one by the absolute values of their coefficients contain an open dense
set (`ae_exists_open_dense_reconstruction_complex`).

Let `x` and `y` have coefficients of equal absolute value. After multiplication of `y` by a phase
the first coordinates satisfy `y₀ conj x₀ ≥ 0`. With `a = x + y` and `b = (x - y) / ‖x - y‖` the
conditions `Re (⟪f, a⟫ conj ⟪f, b⟫) = 0` of `TopComb.PhaseRetrieval.ComplexGeneric` hold, and the
pairs (family, `x`) of this kind depend on fewer real parameters than all pairs. For fixed families
that span, the set of these `x`, together with the limits `y → x`, is closed.

Reference: R. Balan, P. Casazza and D. Edidin, *On signal reconstruction without phase*, Appl.
Comput. Harmon. Anal. 20 (2006), 345–356, arXiv:math/0412411, Theorem 3.4.
-/

open Module Matrix ComplexConjugate MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace TopComb.PhaseRetrieval

variable {M n : ℕ}

local notation "𝔼" => EuclideanSpace ℂ (Fin (n + 1))

/-- The vectors `x` that have the same absolute values of coefficients as some `y` in normalized
position, or are limits of such vectors with `x - y → 0`; `b` is the direction of `x - y`. -/
def ambiguousSet (f : Fin M → EuclideanSpace ℂ (Fin (n + 1))) :
    Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  {x | ∃ y b : EuclideanSpace ℂ (Fin (n + 1)), ‖b‖ = 1 ∧ x - y = (‖x - y‖ : ℂ) • b ∧
    (b 0 * conj (x 0)).im = 0 ∧ 0 ≤ (y 0 * conj (x 0)).re ∧
    (∀ k, ‖⟪f k, x⟫_ℂ‖ = ‖⟪f k, y⟫_ℂ‖) ∧
    ∀ k, (⟪f k, x + y⟫_ℂ * conj ⟪f k, b⟫_ℂ).re = 0}

/-- A vector outside `ambiguousSet f` with nonzero first coordinate is determined by the absolute
values of its coefficients. -/
theorem exists_smul_eq_of_notMem_ambiguousSet {f : Fin M → EuclideanSpace ℂ (Fin (n + 1))}
    {x y : EuclideanSpace ℂ (Fin (n + 1))} (hx : x ∉ ambiguousSet f)
    (hxy : ∀ k, ‖⟪f k, x⟫_ℂ‖ = ‖⟪f k, y⟫_ℂ‖) : ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x := by
  obtain ⟨c, hc, r, hr0, hr⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧
      c * y 0 * conj (x 0) = (r : ℂ) := by
    refine ⟨Complex.exp (-Complex.arg (y 0 * conj (x 0)) * Complex.I), ?_, ‖y 0 * conj (x 0)‖,
      norm_nonneg _, ?_⟩
    · rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    · rw [mul_assoc]
      generalize y 0 * conj (x 0) = w
      have h1 := Complex.norm_mul_exp_arg_mul_I w
      have h2 : Complex.exp (-Complex.arg w * Complex.I) * Complex.exp (Complex.arg w * Complex.I) =
          1 := by
        rw [← Complex.exp_add, ← add_mul, neg_add_cancel, zero_mul, Complex.exp_zero]
      calc Complex.exp (-Complex.arg w * Complex.I) * w =
          Complex.exp (-Complex.arg w * Complex.I) *
            (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) := by rw [h1]
        _ = ‖w‖ := by rw [mul_left_comm, h2, mul_one]
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  by_cases h0 : x = c • y
  · exact ⟨c⁻¹, by rw [norm_inv, hc, inv_one], by rw [h0, inv_smul_smul₀ hc0]⟩
  have ht : ‖x - c • y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h0)
  have ht' : (‖x - c • y‖ : ℂ) ≠ 0 := by exact_mod_cast ht
  have hmod : ∀ k, ‖⟪f k, x⟫_ℂ‖ = ‖⟪f k, c • y⟫_ℂ‖ := fun k => by
    rw [inner_smul_right, norm_mul, hc, one_mul, hxy k]
  refine absurd ⟨c • y, ((‖x - c • y‖⁻¹ : ℝ) : ℂ) • (x - c • y), ?_, ?_, ?_, ?_, hmod, ?_⟩ hx
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ ht]
  · rw [Complex.ofReal_inv, smul_inv_smul₀ ht']
  · have : (((‖x - c • y‖⁻¹ : ℝ) : ℂ) • (x - c • y)) 0 * conj (x 0) =
        ((‖x - c • y‖⁻¹ * (Complex.normSq (x 0) - r) : ℝ) : ℂ) := by
      push_cast
      rw [← hr, ← Complex.mul_conj]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [this, Complex.ofReal_im]
  · rw [PiLp.smul_apply, smul_eq_mul, hr, Complex.ofReal_re]
    exact hr0
  · intro k
    rw [inner_smul_right, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul,
      inner_add_right, inner_sub_right, norm_eq_norm_iff_re_mul_conj.1 (hmod k), mul_zero]

/-- For a spanning family `f` the set `ambiguousSet f` is closed. -/
theorem isClosed_ambiguousSet {f : Fin M → EuclideanSpace ℂ (Fin (n + 1))}
    (hf : ∀ a, (∀ k, ⟪f k, a⟫_ℂ = 0) → a = 0) : IsClosed (ambiguousSet f) := by
  let L : 𝔼 →ₗ[ℂ] (Fin M → ℂ) := LinearMap.pi fun k => (innerSL ℂ (f k)).toLinearMap
  have hL : ∀ x k, L x k = ⟪f k, x⟫_ℂ := fun _ _ => rfl
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun a ha =>
    hf a fun k => congrFun ha k)
  have hbound : ∀ x y : 𝔼, (∀ k, ‖⟪f k, x⟫_ℂ‖ = ‖⟪f k, y⟫_ℂ‖) → ‖y‖ ≤ K * ‖L x‖ := by
    intro x y hxy
    have h1 : ‖y‖ ≤ K * ‖L y‖ := by simpa using hK.le_mul_dist y 0
    have h2 : ‖L y‖ ≤ ‖L x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
      rw [hL, ← hxy k, ← hL]
      exact norm_le_pi_norm _ k
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  refine IsSeqClosed.isClosed fun x x₀ hx hx₀ => ?_
  choose y b hb hxy hbx hyx hmod hre using hx
  obtain ⟨C, hC⟩ := ((hLc.tendsto x₀).comp hx₀).norm.bddAbove_range
  have hbd : ∀ j, (y j, b j) ∈ Metric.closedBall (0 : 𝔼 × 𝔼) (max (K * C) 1) := fun j => by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le_max ((hbound _ _ (hmod j)).trans (mul_le_mul_of_nonneg_left ?_ K.2)) (hb j).le
    exact hC ⟨j, rfl⟩
  obtain ⟨⟨y₀, b₀⟩, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hbd
  have hy₀ : Tendsto (y ∘ φ) atTop (𝓝 y₀) := (continuous_fst.tendsto _).comp hlim
  have hb₀ : Tendsto (b ∘ φ) atTop (𝓝 b₀) := (continuous_snd.tendsto _).comp hlim
  have hx₁ : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hx₀.comp hφ.tendsto_atTop
  let Z : Set (𝔼 × 𝔼 × 𝔼) := {p | ‖p.2.2‖ = 1 ∧ p.1 - p.2.1 = (‖p.1 - p.2.1‖ : ℂ) • p.2.2 ∧
    (p.2.2 0 * conj (p.1 0)).im = 0 ∧ 0 ≤ (p.2.1 0 * conj (p.1 0)).re ∧
    (∀ k, ‖⟪f k, p.1⟫_ℂ‖ = ‖⟪f k, p.2.1⟫_ℂ‖) ∧
    ∀ k, (⟪f k, p.1 + p.2.1⟫_ℂ * conj ⟪f k, p.2.2⟫_ℂ).re = 0}
  have hconj : Continuous (conj : ℂ → ℂ) := Complex.continuous_conj
  have h0 : Continuous fun v : 𝔼 => v 0 := by fun_prop
  have hin : ∀ k, Continuous fun v : 𝔼 => ⟪f k, v⟫_ℂ := fun k => by fun_prop
  have hp1 : Continuous fun p : 𝔼 × 𝔼 × 𝔼 => p.1 := continuous_fst
  have hp2 : Continuous fun p : 𝔼 × 𝔼 × 𝔼 => p.2.1 := continuous_fst.comp continuous_snd
  have hp3 : Continuous fun p : 𝔼 × 𝔼 × 𝔼 => p.2.2 := continuous_snd.comp continuous_snd
  have hZ : IsClosed Z := by
    have c₁ : IsClosed {p : 𝔼 × 𝔼 × 𝔼 | ‖p.2.2‖ = 1} := isClosed_eq hp3.norm continuous_const
    have c₂ : IsClosed {p : 𝔼 × 𝔼 × 𝔼 | p.1 - p.2.1 = (‖p.1 - p.2.1‖ : ℂ) • p.2.2} :=
      isClosed_eq (hp1.sub hp2) ((Complex.continuous_ofReal.comp (hp1.sub hp2).norm).smul hp3)
    have c₃ : IsClosed {p : 𝔼 × 𝔼 × 𝔼 | (p.2.2 0 * conj (p.1 0)).im = 0} := isClosed_eq
      (Complex.continuous_im.comp ((h0.comp hp3).mul (hconj.comp (h0.comp hp1)))) continuous_const
    have c₄ : IsClosed {p : 𝔼 × 𝔼 × 𝔼 | 0 ≤ (p.2.1 0 * conj (p.1 0)).re} := isClosed_le
      continuous_const (Complex.continuous_re.comp ((h0.comp hp2).mul (hconj.comp (h0.comp hp1))))
    have c₅ : IsClosed {p : 𝔼 × 𝔼 × 𝔼 | ∀ k, ‖⟪f k, p.1⟫_ℂ‖ = ‖⟪f k, p.2.1⟫_ℂ‖} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_eq ((hin k).comp hp1).norm ((hin k).comp hp2).norm
    have c₆ : IsClosed {p : 𝔼 × 𝔼 × 𝔼 |
        ∀ k, (⟪f k, p.1 + p.2.1⟫_ℂ * conj ⟪f k, p.2.2⟫_ℂ).re = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_eq (Complex.continuous_re.comp
        (((hin k).comp (hp1.add hp2)).mul (hconj.comp ((hin k).comp hp3)))) continuous_const
    exact c₁.inter (c₂.inter (c₃.inter (c₄.inter (c₅.inter c₆))))
  have hmem : (x₀, y₀, b₀) ∈ Z := hZ.mem_of_tendsto (hx₁.prodMk_nhds (hy₀.prodMk_nhds hb₀))
    (Eventually.of_forall fun j => ⟨hb _, hxy _, hbx _, hyx _, hmod _, hre _⟩)
  exact ⟨y₀, b₀, hmem⟩

/-- The normalized form of an ambiguous vector: `x = z (a + σ b)`, `(a, b)` a normalized pair. -/
theorem exists_param_of_mem_ambiguousSet {f : Fin M → EuclideanSpace ℂ (Fin (n + 1))}
    (hf : ∀ a, (∀ k, ⟪f k, a⟫_ℂ = 0) → a = 0) {x : EuclideanSpace ℂ (Fin (n + 1))} (hx0 : x 0 ≠ 0)
    (hx : x ∈ ambiguousSet f) : ∃ (j : Fin n) (P : PairParam n) (σ : Bool) (z : ℂ),
      pairMinor j P ≠ 0 ∧
      (∀ k, (⟪f k, pairFst 0 P⟫_ℂ * conj ⟪f k, pairSnd 0 P⟫_ℂ).re = 0) ∧
      x = z • (pairFst 0 P + (if σ then 1 else 0 : ℝ) • pairSnd 0 P) := by
  obtain ⟨y, b, hb, hxy, hbx, hyx, -, hre⟩ := hx
  have hx0' : conj (x 0) ≠ 0 := (map_ne_zero _).2 hx0
  let t : ℝ := ‖x - y‖
  let β : ℝ := (b 0 * conj (x 0)).re
  let α : ℝ := 2 * Complex.normSq (x 0) - t * β
  have hβ : b 0 * conj (x 0) = β := Complex.ext rfl (by rw [hbx, Complex.ofReal_im])
  have hxy0 : x 0 - y 0 = t * b 0 := congrArg (fun v : 𝔼 => v 0) hxy
  have hα : (x 0 + y 0) * conj (x 0) = α := by
    simp only [α]
    push_cast
    rw [← hβ, ← Complex.mul_conj]
    linear_combination -conj (x 0) * hxy0
  have hα0 : α ≠ 0 := by
    have h1 := congrArg Complex.re hα
    rw [add_mul, Complex.add_re, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re] at h1
    have h2 : 0 < Complex.normSq (x 0) := Complex.normSq_pos.2 hx0
    rw [← h1]
    linarith
  have hα0' : (α : ℂ) ≠ 0 := by exact_mod_cast hα0
  let z : ℂ := x 0 + y 0
  have hz : z ≠ 0 := fun h => hα0' (by rw [← hα]; simp only [z] at h; rw [h, zero_mul])
  have hreal : ((β / α : ℝ) : ℂ) = z⁻¹ * b 0 := by
    rw [Complex.ofReal_div, ← hα, ← hβ, mul_div_mul_right _ _ hx0', div_eq_inv_mul]
  let P : PairParam n :=
    (fun l => z⁻¹ * (x + y) (Fin.succAbove 0 l), β / α, fun l => z⁻¹ * b (Fin.succAbove 0 l))
  have h1 : x + y = z • pairFst 0 P := by
    ext k
    rcases Fin.eq_self_or_eq_succAbove 0 k with rfl | ⟨k, rfl⟩
    · simp [pairFst, z]
    · simp only [pairFst, P, PiLp.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hz]
  have h2 : b = z • pairSnd 0 P := by
    ext k
    rcases Fin.eq_self_or_eq_succAbove 0 k with rfl | ⟨k, rfl⟩
    · simp only [pairSnd, P, PiLp.smul_apply, Fin.insertNth_apply_same, smul_eq_mul]
      rw [hreal, mul_inv_cancel_left₀ hz]
    · simp only [pairSnd, P, PiLp.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hz]
  have h3 : ∀ k, (⟪f k, pairFst 0 P⟫_ℂ * conj ⟪f k, pairSnd 0 P⟫_ℂ).re = 0 := fun k =>
    re_inner_normalize hz 0 (by simpa [← h1, ← h2] using hre k)
  have hxsum : x = (2⁻¹ : ℂ) • (x + y) + (2⁻¹ : ℂ) • (t : ℂ) • b := by
    rw [← hxy]
    module
  obtain ⟨j, hj⟩ : ∃ j, pairMinor j P ≠ 0 := by
    by_contra! hj
    have h5 := pairSnd_eq_smul (i := 0) hj
    have hr : P.2.1 ≠ 0 := fun hr => by
      rw [h2, h5, hr] at hb
      simp at hb
    have h6 := hf (pairFst 0 P) fun k => by
      have h4 := h3 k
      rw [h5, inner_smul_right, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re] at h4
      exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hr)
    rw [h6, smul_zero] at h1
    exact hz (congrArg (fun v : 𝔼 => v 0) h1)
  by_cases ht : t = 0
  · refine ⟨j, P, false, 2⁻¹ * z, hj, h3, ?_⟩
    rw [ht, Complex.ofReal_zero, zero_smul, smul_zero, add_zero, h1] at hxsum
    simp only [Bool.false_eq_true, ite_false, zero_smul, add_zero]
    rw [mul_smul]
    exact hxsum
  · let P' : PairParam n := (P.1, t * P.2.1, fun l => t * P.2.2 l)
    have h7 : pairSnd 0 P' = (t : ℂ) • pairSnd 0 P := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove 0 k with rfl | ⟨k, rfl⟩
      · simp [pairSnd, P']
      · simp [pairSnd, P']
    refine ⟨j, P', true, 2⁻¹ * z, ?_, fun k => ?_, ?_⟩
    · have : pairMinor j P' = t * pairMinor j P := by
        simp only [pairMinor, P']
        push_cast
        ring
      rw [this]
      exact mul_ne_zero (by exact_mod_cast ht) hj
    · rw [h7, inner_smul_right, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
      exact mul_eq_zero_of_right _ (h3 k)
    · simp only [ite_true, one_smul]
      have h8 : pairFst 0 P' = pairFst 0 P := rfl
      rw [h7, h8, smul_add, mul_smul, mul_smul, ← h1, smul_comm z, ← h2]
      exact hxsum

/-- The pairs of a spanning family and an ambiguous vector with nonzero first coordinate have
Hausdorff dimension less than the dimension of the space of all pairs, if `M ≥ 2N`. -/
theorem dimH_ambiguous_lt (hM : 2 * (n + 1) ≤ M) :
    dimH {p : (Fin M → 𝔼) × 𝔼 | (∀ a, (∀ k, ⟪p.1 k, a⟫_ℂ = 0) → a = 0) ∧ p.2 0 ≠ 0 ∧
      p.2 ∈ ambiguousSet p.1} < finrank ℝ ((Fin M → 𝔼) × 𝔼) := by
  have htot : finrank ℝ ((Fin M → 𝔼) × 𝔼) = M * (2 * (n + 1)) + 2 * (n + 1) := by
    rw [Module.finrank_prod, finrank_family, ← finrank_pi_complex (n + 1)]
    exact congrArg _ (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℂ)).finrank_eq
  obtain _ | m := n
  · refine lt_of_eq_of_lt (b := 0) ?_ (by rw [htot]; exact_mod_cast (by omega))
    refine (congrArg dimH (Set.eq_empty_of_forall_notMem fun p hp => ?_)).trans dimH_empty
    obtain ⟨j, -⟩ := exists_param_of_mem_ambiguousSet hp.1 hp.2.1 hp.2.2
    exact j.elim0
  let Ψ : Fin (m + 1) × Bool → ℂ × (PairParam (m + 1) × (Fin M → VectorParam m)) →
      (Fin M → EuclideanSpace ℂ (Fin (m + 2))) × EuclideanSpace ℂ (Fin (m + 2)) := fun q x =>
    (fun k => vectorOfParam 0 q.1 x.2.1 (x.2.2 k),
      x.1 • (pairFst 0 x.2.1 + (if q.2 then 1 else 0 : ℝ) • pairSnd 0 x.2.1))
  let D : Fin (m + 1) × Bool → Set (ℂ × (PairParam (m + 1) × (Fin M → VectorParam m))) :=
    fun q => {x | pairMinor q.1 x.2.1 ≠ 0}
  have hfst : Differentiable ℝ fun x : ℂ × (PairParam (m + 1) × (Fin M → VectorParam m)) =>
      pairFst (0 : Fin (m + 2)) x.2.1 := by
    rw [differentiable_piLp]
    intro k
    rcases Fin.eq_self_or_eq_succAbove 0 k with rfl | ⟨k, rfl⟩
    · simp only [pairFst, Fin.insertNth_apply_same]
      fun_prop
    · simp only [pairFst, Fin.insertNth_apply_succAbove]
      fun_prop
  have hsnd : Differentiable ℝ fun x : ℂ × (PairParam (m + 1) × (Fin M → VectorParam m)) =>
      pairSnd (0 : Fin (m + 2)) x.2.1 := by
    rw [differentiable_piLp]
    intro k
    rcases Fin.eq_self_or_eq_succAbove 0 k with rfl | ⟨k, rfl⟩
    · simp only [pairSnd, Fin.insertNth_apply_same]
      exact Complex.ofRealCLM.differentiable.comp (by fun_prop)
    · simp only [pairSnd, Fin.insertNth_apply_succAbove]
      fun_prop
  have hΨ : ∀ q, DifferentiableOn ℝ (Ψ q) (D q) := by
    intro q x hx
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.prodMk
      (differentiableAt_pi.2 fun k => ?_) ?_)
    · exact differentiableAt_vectorOfParam 0 q.1
        (P := fun x : ℂ × (PairParam (m + 1) × (Fin M → VectorParam m)) => x.2.1)
        (Q := fun x => x.2.2 k) (by fun_prop) (by fun_prop) hx
    · exact (differentiable_fst.smul (hfst.add (hsnd.const_smul (if q.2 then 1 else 0 : ℝ)))) x
  have hsub : {p : (Fin M → EuclideanSpace ℂ (Fin (m + 1 + 1))) ×
      EuclideanSpace ℂ (Fin (m + 1 + 1)) | (∀ a, (∀ k, ⟪p.1 k, a⟫_ℂ = 0) → a = 0) ∧ p.2 0 ≠ 0 ∧
      p.2 ∈ ambiguousSet p.1} ⊆ ⋃ q, Ψ q '' D q := by
    rintro ⟨f, x⟩ ⟨hf, hx0, hx⟩
    obtain ⟨j, P, σ, z, hj, h3, hxz⟩ := exists_param_of_mem_ambiguousSet hf hx0 hx
    choose Q hQ using fun k => exists_vectorOfParam_eq 0 j hj (h3 k)
    exact Set.mem_iUnion.2 ⟨(j, σ), (z, P, Q), hj, Prod.ext (funext hQ) hxz.symm⟩
  refine (dimH_mono hsub).trans_lt ?_
  rw [dimH_iUnion]
  obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q => dimH (Ψ q '' D q))
  rw [← hq]
  refine ((hΨ q).dimH_image_le.trans (dimH_mono (Set.subset_univ _))).trans_lt ?_
  rw [Real.dimH_univ_eq_finrank, htot, Module.finrank_prod, Module.finrank_prod,
    finrank_pairParam, finrank_vectorParam, Complex.finrank_real_complex]
  exact_mod_cast (by linarith : 2 + (4 * (m + 1) + 1 + M * (2 * m + 3)) <
    M * (2 * (m + 1 + 1)) + 2 * (m + 1 + 1))

/-- A set of Hausdorff dimension less than the dimension of the space is a null set. -/
theorem measure_zero_of_dimH_lt_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} (hs : dimH s < finrank ℝ E) : μ s = 0 := by
  refine measure_zero_of_dimH_lt (d := finrank ℝ E) ?_ hs
  rw [NNReal.coe_natCast]
  exact Measure.absolutelyContinuous_isAddHaarMeasure μ _

/-- **Theorem 3.4** of R. Balan, P. Casazza and D. Edidin, arXiv:math/0412411: for `M ≥ 2N` and
almost every family of `M` vectors of `ℂᴺ` (for Lebesgue measure `μ`), there is an open dense set of
vectors that are determined up to a factor of absolute value one by the absolute values of their
coefficients. -/
theorem ae_exists_open_dense_reconstruction_complex {M N : ℕ} (hM : 2 * N ≤ M)
    (μ : Measure (Fin M → EuclideanSpace ℂ (Fin N))) [μ.IsAddHaarMeasure] :
    ∀ᵐ f ∂μ,
      ∃ V : Set (EuclideanSpace ℂ (Fin N)), IsOpen V ∧ Dense V ∧ ∀ x ∈ V, ∀ y,
        (∀ k, ‖⟪f k, x⟫_ℂ‖ = ‖⟪f k, y⟫_ℂ‖) → ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x := by
  obtain _ | n := N
  · refine Eventually.of_forall fun f => ⟨Set.univ, isOpen_univ, dense_univ, fun x _ y _ => ?_⟩
    exact ⟨1, by simp, Subsingleton.elim _ _⟩
  have hspan : ∀ᵐ f ∂μ,
      ∀ a, (∀ k, ⟪f k, a⟫_ℂ = 0) → a = 0 := by
    have h1 : ∀ᵐ f ∂μ, ∀ i : Fin (n + 1),
        ¬ ∃ P : PairParam n, ∀ k, ⟪f k, pairFst i P⟫_ℂ = 0 := by
      rw [ae_all_iff]
      intro i
      have h2 := measure_zero_of_dimH_lt_finrank μ
        (dimH_orthogonal_family_lt (M := M) (n := n) (by omega) i)
      rw [ae_iff]
      simpa only [not_not] using h2
    filter_upwards [h1] with f hf a ha
    by_contra ha0
    obtain ⟨i, P, z, -, hz, haz, -⟩ := exists_pairParam (b := a) ha0 fun r hr => by
      have h3 : (1 - r * Complex.I : ℂ) • a = 0 := by
        rw [sub_smul, one_smul, ← hr, sub_self]
      have h5 := congrArg Complex.re ((smul_eq_zero.1 h3).resolve_right ha0)
      simp at h5
    refine hf i ⟨P, fun k => ?_⟩
    have h4 := ha k
    rw [haz, inner_smul_right] at h4
    exact (mul_eq_zero.1 h4).resolve_left hz
  let ν : Measure (EuclideanSpace ℂ (Fin (n + 1))) := Measure.addHaar
  have hnull := measure_zero_of_dimH_lt_finrank (μ.prod ν) (dimH_ambiguous_lt hM)
  have hae := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hnull)
  have h0 : ∀ᵐ x ∂ν, x 0 ≠ 0 := by
    let S : Submodule ℝ (EuclideanSpace ℂ (Fin (n + 1))) :=
      (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 1))).toLinearMap).restrictScalars ℝ
    have hS : S ≠ ⊤ := fun h => by
      have h1 : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) ∈ S := h ▸ Submodule.mem_top
      have h2 : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) 0 = 0 := h1
      simp at h2
    exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule ν S hS)
  filter_upwards [hspan, hae] with f hf hfx
  have hcl := isClosed_ambiguousSet hf
  refine ⟨{x | x 0 ≠ 0} ∩ (ambiguousSet f)ᶜ, (isOpen_ne_fun (by fun_prop)
    continuous_const).inter hcl.isOpen_compl, ?_, fun x hx y hxy =>
      exists_smul_eq_of_notMem_ambiguousSet hx.2 hxy⟩
  refine Measure.dense_of_ae (μ := ν) ?_
  filter_upwards [h0, hfx] with x hx0 hx
  exact ⟨hx0, fun h => hx ⟨hf, hx0, h⟩⟩

end TopComb.PhaseRetrieval
