module

public import TopComb.PhaseRetrieval.Frames
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public noncomputable section

/-!
# Generic complex frames retrieve phase

For `M ≥ 4N - 2` the families of `M` vectors of `ℂᴺ` that retrieve phase form an open dense set
(`isOpen_retrievesPhase_complex`, `dense_retrievesPhase_complex`).

If `x` and `y` have coefficients of equal absolute value, then `a = x + y` and `b = x - y` satisfy
`Re (⟪f, a⟫ conj ⟪f, b⟫) = 0` for all members `f` of the family. The pair `(a, b)` can be multiplied
by a complex number, and a real multiple of `i a` can be added to `b`. Openness follows since the
normalized pairs form a compact set. For density, the normalized pairs depend on `4N - 3` real
parameters and the vectors `f` with `Re (⟪f, a⟫ conj ⟪f, b⟫) = 0` on `2N - 1` parameters, so that
the families that do not retrieve phase are contained in finitely many differentiable images of
spaces of dimension `4N - 3 + M (2N - 1) < 2NM`.

Reference: R. Balan, P. Casazza and D. Edidin, *On signal reconstruction without phase*, Appl.
Comput. Harmon. Anal. 20 (2006), 345–356, arXiv:math/0412411, Theorem 3.3.
-/

open Module Matrix ComplexConjugate
open scoped InnerProductSpace

namespace TopComb.PhaseRetrieval

section Pairs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Polarization: the coefficients of `x` and `y` have the same absolute value if and only if those
of `x + y` and `x - y` are orthogonal in the plane. -/
theorem norm_eq_norm_iff_re_mul_conj {s t : ℂ} :
    ‖s‖ = ‖t‖ ↔ ((s + t) * conj (s - t)).re = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, map_sub]
  constructor <;> intro h <;> linarith

/-- If a family does not retrieve phase, there are `a ≠ 0` and `b`, not a real multiple of `i a`,
with `Re (⟪f k, a⟫ conj ⟪f k, b⟫) = 0` for all `k`. -/
theorem exists_pair_of_not_retrievesPhase {f : ι → H} (h : ¬ RetrievesPhase ℂ f) :
    ∃ a b : H, a ≠ 0 ∧ (∀ r : ℝ, b ≠ (r * Complex.I : ℂ) • a) ∧
      ∀ k, (⟪f k, a⟫_ℂ * conj ⟪f k, b⟫_ℂ).re = 0 := by
  simp only [RetrievesPhase, not_forall, not_exists, not_and] at h
  obtain ⟨x, y, hxy, hc⟩ := h
  refine ⟨x + y, x - y, fun h0 => ?_, fun r hr => ?_, fun k => ?_⟩
  · exact hc (-1) (by simp) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0)
  · have h1 : (1 + r * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    refine hc ((1 + r * Complex.I)⁻¹ * (1 - r * Complex.I)) ?_ ?_
    · have h2 : (1 - r * Complex.I : ℂ) = conj (1 + r * Complex.I : ℂ) := by simp [sub_eq_add_neg]
      rw [norm_mul, norm_inv, h2, Complex.norm_conj, inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]
    · rw [mul_smul, eq_inv_smul_iff₀ h1]
      have : (1 + r * Complex.I : ℂ) • y - (1 - r * Complex.I : ℂ) • x =
          (r * Complex.I : ℂ) • (x + y) - (x - y) := by module
      rw [← hr, sub_self] at this
      exact sub_eq_zero.1 this
  · rw [inner_add_right, inner_sub_right]
    exact norm_eq_norm_iff_re_mul_conj.1 (hxy k)

/-- A phase retrieving family admits no pair as in `exists_pair_of_not_retrievesPhase`. -/
theorem RetrievesPhase.pair {f : ι → H} (h : RetrievesPhase ℂ f) {a b : H} (ha : a ≠ 0)
    (hab : ∀ k, (⟪f k, a⟫_ℂ * conj ⟪f k, b⟫_ℂ).re = 0) : ∃ r : ℝ, b = (r * Complex.I : ℂ) • a := by
  obtain ⟨c, hc1, hc⟩ := h ((2⁻¹ : ℂ) • (a + b)) ((2⁻¹ : ℂ) • (a - b)) fun k => by
    rw [norm_eq_norm_iff_re_mul_conj, ← inner_add_right, ← inner_sub_right]
    convert hab k using 5 <;> module
  have h1 : (1 + c) • b = (1 - c) • a := by
    have h2 : (2 : ℂ) • ((2⁻¹ : ℂ) • (a - b)) = (2 : ℂ) • c • (2⁻¹ : ℂ) • (a + b) := by rw [hc]
    rw [smul_inv_smul₀ two_ne_zero, smul_comm c, smul_inv_smul₀ two_ne_zero, ← sub_eq_zero] at h2
    rw [← sub_eq_zero, ← neg_eq_zero, ← h2]
    module
  have h1c : 1 + c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h1
    have h3 : (1 - c : ℂ) ≠ 0 := by
      rw [eq_neg_of_add_eq_zero_right h0]
      norm_num
    exact ha ((smul_eq_zero.1 h1.symm).resolve_left h3)
  refine ⟨((1 + c)⁻¹ * (1 - c)).im, ?_⟩
  have hre : ((1 + c)⁻¹ * (1 - c)).re = 0 := by
    have h2 : c.re * c.re + c.im * c.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hc1, one_pow]
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
    rw [div_eq_zero_iff]
    left
    linarith
  have h3 : ((((1 + c)⁻¹ * (1 - c)).im : ℂ) * Complex.I) = (1 + c)⁻¹ * (1 - c) := by
    apply Complex.ext <;> simp [hre]
  rw [h3, mul_smul, eq_inv_smul_iff₀ h1c]
  exact h1

/-- Failure of phase retrieval in terms of a compact set of normalized pairs. -/
theorem not_retrievesPhase_iff_exists_normalized {f : ι → H} :
    ¬ RetrievesPhase ℂ f ↔ ∃ a b : H, (‖a‖ = 1 ∧ ‖b‖ = 1 ∧ (⟪Complex.I • a, b⟫_ℂ).re = 0) ∧
      ∀ k, (⟪f k, a⟫_ℂ * conj ⟪f k, b⟫_ℂ).re = 0 := by
  have hself : ∀ a : H, (⟪Complex.I • a, Complex.I • a⟫_ℂ).re = ‖a‖ ^ 2 := fun a => by
    rw [inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_I, one_mul]
    norm_cast
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := exists_pair_of_not_retrievesPhase h
    have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    let s : ℝ := (⟪Complex.I • a, b⟫_ℂ).re / ‖a‖ ^ 2
    let b' : H := b - (s : ℂ) • Complex.I • a
    have hb' : ‖b'‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h0
      exact hb s (by rw [mul_smul]; exact sub_eq_zero.1 h0)
    have h1 : (⟪Complex.I • a, b'⟫_ℂ).re = 0 := by
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hself]
      simp only [s]
      field_simp
      ring
    refine ⟨((‖a‖⁻¹ : ℝ) : ℂ) • a, ((‖b'‖⁻¹ : ℝ) : ℂ) • b', ⟨?_, ?_, ?_⟩, fun k => ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ ha']
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hb']
    · rw [smul_comm, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, h1, mul_zero, mul_zero]
    · have h2 : (⟪f k, a⟫_ℂ * conj ⟪f k, b'⟫_ℂ).re = 0 := by
        have h3 := hab k
        simp only [b', inner_sub_right, inner_smul_right, map_sub, map_mul, Complex.conj_ofReal,
          Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          Complex.neg_im, Complex.I_re, Complex.I_im] at h3 ⊢
        linear_combination h3
      rw [inner_smul_right, inner_smul_right, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, h2, mul_zero]
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, hz⟩ h
    obtain ⟨r, hr⟩ := h.pair (a := a) (by rintro rfl; simp at ha) hz
    rw [hr, mul_smul, inner_smul_right, Complex.re_ofReal_mul, hself, ha, one_pow, mul_one] at hab
    rw [hr, hab] at hb
    simp at hb

/-- The families of vectors of a finite-dimensional complex space that retrieve phase form an open
set. -/
theorem isOpen_retrievesPhase_complex [FiniteDimensional ℂ H] :
    IsOpen {f : ι → H | RetrievesPhase ℂ f} := by
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  let K : Set (H × H) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ (⟪Complex.I • p.1, p.2⟫_ℂ).re = 0}
  have hKc : IsClosed K := by
    refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (Complex.continuous_re.comp ?_) continuous_const))
    exact (continuous_fst.const_smul Complex.I).inner continuous_snd
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : H × H) 1).of_isClosed_subset hKc fun p hp => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hp.1.le hp.2.1.le
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let C : Set ((ι → H) × K) :=
    {p | ∀ k, (⟪p.1 k, p.2.1.1⟫_ℂ * conj ⟪p.1 k, p.2.1.2⟫_ℂ).re = 0}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_eq (Complex.continuous_re.comp ?_) continuous_const
    have h1 : Continuous fun p : (ι → H) × K => p.1 k := (continuous_apply k).comp continuous_fst
    have h2 : Continuous fun p : (ι → H) × K => p.2.1 := continuous_subtype_val.comp continuous_snd
    exact (h1.inner (continuous_fst.comp h2)).mul
      (Complex.continuous_conj.comp (h1.inner (continuous_snd.comp h2)))
  have h := isClosedMap_fst_of_compactSpace C hC
  rw [← isClosed_compl_iff]
  convert h using 1
  ext f
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_retrievesPhase_iff_exists_normalized]
  constructor
  · rintro ⟨a, b, hab, hz⟩
    exact ⟨(f, ⟨(a, b), hab⟩), hz, rfl⟩
  · rintro ⟨⟨f', ⟨⟨a, b⟩, hab⟩⟩, hz, rfl⟩
    exact ⟨a, b, hab, hz⟩

end Pairs

/-! ### Parametrization of the vectors with orthogonal coefficients -/

/-- The planar numbers `s`, `t` with `Re (s conj t) = 0` have the form `p e^{iθ}`, `i q e^{iθ}`. -/
theorem exists_polar_of_re_mul_conj_eq_zero {s t : ℂ} (h : (s * conj t).re = 0) :
    ∃ p q θ : ℝ, s = p * Complex.exp (θ * Complex.I) ∧
      t = q * Complex.I * Complex.exp (θ * Complex.I) := by
  by_cases hs : s = 0
  · refine ⟨0, ‖-Complex.I * t‖, Complex.arg (-Complex.I * t), by simp [hs], ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I (-Complex.I * t)
    rw [mul_right_comm, this]
    linear_combination t * Complex.I_mul_I
  · have hn : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hs
    have he := Complex.norm_mul_exp_arg_mul_I s
    refine ⟨‖s‖, (t * conj s).im / ‖s‖, Complex.arg s, he.symm, ?_⟩
    have h1 : t * conj s = ((t * conj s).im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im] at h ⊢
        linarith
      · simp
    have h2 : conj s * s = (‖s‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
      push_cast
      rfl
    have h3 : Complex.exp (Complex.arg s * Complex.I) = s / ‖s‖ := by
      rw [eq_div_iff hn, mul_comm, he]
    rw [h3]
    push_cast
    field_simp
    rw [← h1, mul_assoc, h2]


/-- The parameters of a normalized pair `(a, b)` in `ℂᴺ`, `N = n + 1`: the coordinates of `a` other
than `a i = 1`, the real coordinate `b i`, and the other coordinates of `b`. -/
abbrev PairParam (n : ℕ) : Type := (Fin n → ℂ) × ℝ × (Fin n → ℂ)

/-- The parameters of a vector `f` with `Re (⟪f, a⟫ conj ⟪f, b⟫) = 0`: polar parameters of the two
coefficients and all coordinates of `f` except two. -/
abbrev VectorParam (m : ℕ) : Type := (ℝ × ℝ × ℝ) × (Fin m → ℂ)

/-- The first vector of the pair. -/
def pairFst {n : ℕ} (i : Fin (n + 1)) (P : PairParam n) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (i.insertNth 1 P.1)

/-- The second vector of the pair. -/
def pairSnd {n : ℕ} (i : Fin (n + 1)) (P : PairParam n) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (i.insertNth (P.2.1 : ℂ) P.2.2)

/-- The minor of `(a, b)` in the coordinates `i` and `i.succAbove j`. -/
def pairMinor {n : ℕ} (j : Fin n) (P : PairParam n) : ℂ := P.2.2 j - P.2.1 * P.1 j

/-- The right-hand side of the equation for the coefficient with respect to `a`. -/
def solveFst {m : ℕ} (j : Fin (m + 1)) (P : PairParam (m + 1)) (Q : VectorParam m) : ℂ :=
  Q.1.1 * Complex.exp (Q.1.2.2 * Complex.I) - ∑ l, P.1 (j.succAbove l) * Q.2 l

/-- The right-hand side of the equation for the coefficient with respect to `b`. -/
def solveSnd {m : ℕ} (j : Fin (m + 1)) (P : PairParam (m + 1)) (Q : VectorParam m) : ℂ :=
  Q.1.2.1 * Complex.I * Complex.exp (Q.1.2.2 * Complex.I) - ∑ l, P.2.2 (j.succAbove l) * Q.2 l

/-- The coordinate `i.succAbove j` of the vector with the given parameters. -/
def solveCoord {m : ℕ} (j : Fin (m + 1)) (P : PairParam (m + 1)) (Q : VectorParam m) : ℂ :=
  (solveSnd j P Q - P.2.1 * solveFst j P Q) * (pairMinor j P)⁻¹

/-- The vector with the given parameters. -/
def vectorOfParam {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) (P : PairParam (m + 1))
    (Q : VectorParam m) : EuclideanSpace ℂ (Fin (m + 2)) :=
  WithLp.toLp 2 fun k => conj ((i.insertNth (solveFst j P Q - P.1 j * solveCoord j P Q)
    (j.insertNth (solveCoord j P Q) Q.2) : Fin (m + 2) → ℂ) k)

theorem exists_vectorOfParam_eq {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) {P : PairParam (m + 1)}
    (hP : pairMinor j P ≠ 0) {f : EuclideanSpace ℂ (Fin (m + 2))}
    (hf : (⟪f, pairFst i P⟫_ℂ * conj ⟪f, pairSnd i P⟫_ℂ).re = 0) :
    ∃ Q : VectorParam m, vectorOfParam i j P Q = f := by
  obtain ⟨p, q, θ, hs, ht⟩ := exists_polar_of_re_mul_conj_eq_zero hf
  let g : Fin (m + 2) → ℂ := fun k => conj (f k)
  have hfst : ⟪f, pairFst i P⟫_ℂ = g i + (P.1 j * g (i.succAbove j) +
      ∑ l, P.1 (j.succAbove l) * g (i.succAbove (j.succAbove l))) := by
    simp [PiLp.inner_apply, pairFst, g, Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j]
  have hsnd : ⟪f, pairSnd i P⟫_ℂ = P.2.1 * g i + (P.2.2 j * g (i.succAbove j) +
      ∑ l, P.2.2 (j.succAbove l) * g (i.succAbove (j.succAbove l))) := by
    simp [PiLp.inner_apply, pairSnd, g, Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j]
  let Q : VectorParam m := ((p, q, θ), fun l => g (i.succAbove (j.succAbove l)))
  have h1 : solveFst j P Q = g i + P.1 j * g (i.succAbove j) := by
    simp only [solveFst, Q]
    rw [← hs, hfst]
    ring
  have h2 : solveSnd j P Q = P.2.1 * g i + P.2.2 j * g (i.succAbove j) := by
    simp only [solveSnd, Q]
    rw [← ht, hsnd]
    ring
  have h3 : solveCoord j P Q = g (i.succAbove j) := by
    rw [solveCoord, ← div_eq_mul_inv, div_eq_iff hP, h1, h2, pairMinor]
    ring
  refine ⟨Q, ?_⟩
  ext k
  simp only [vectorOfParam]
  have : (i.insertNth (solveFst j P Q - P.1 j * solveCoord j P Q)
      (j.insertNth (solveCoord j P Q) Q.2) : Fin (m + 2) → ℂ) k = g k := by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · rw [Fin.insertNth_apply_same, h1, h3]
      ring
    · rw [Fin.insertNth_apply_succAbove]
      rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨l, rfl⟩
      · rw [Fin.insertNth_apply_same, h3]
      · rw [Fin.insertNth_apply_succAbove]
  rw [this]
  simp [g]

/-- The parametrization is differentiable where the minor does not vanish. -/
theorem differentiableAt_vectorOfParam {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → PairParam (m + 1)}
    {Q : E → VectorParam m} {x : E} (hP : Differentiable ℝ P) (hQ : Differentiable ℝ Q)
    (hx : pairMinor j (P x) ≠ 0) :
    DifferentiableAt ℝ (fun x => vectorOfParam i j (P x) (Q x)) x := by
  have of : Differentiable ℝ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.differentiable
  have h11 : ∀ l, Differentiable ℝ fun x => (P x).1 l := fun l => by fun_prop
  have h12 : Differentiable ℝ fun x => ((P x).2.1 : ℂ) := of.comp (by fun_prop)
  have h13 : ∀ l, Differentiable ℝ fun x => (P x).2.2 l := fun l => by fun_prop
  have h21 : Differentiable ℝ fun x => ((Q x).1.1 : ℂ) := of.comp (by fun_prop)
  have h22 : Differentiable ℝ fun x => ((Q x).1.2.1 : ℂ) := of.comp (by fun_prop)
  have h23 : Differentiable ℝ fun x => ((Q x).1.2.2 : ℂ) := of.comp (by fun_prop)
  have h24 : ∀ l, Differentiable ℝ fun x => (Q x).2 l := fun l => by fun_prop
  have he : Differentiable ℝ fun x => Complex.exp ((Q x).1.2.2 * Complex.I) :=
    (h23.mul_const _).cexp
  have hs1 : Differentiable ℝ fun x => solveFst j (P x) (Q x) :=
    (h21.mul he).sub (Differentiable.fun_sum fun l _ => (h11 _).mul (h24 l))
  have hs2 : Differentiable ℝ fun x => solveSnd j (P x) (Q x) :=
    ((h22.mul_const _).mul he).sub (Differentiable.fun_sum fun l _ => (h13 _).mul (h24 l))
  have hc : DifferentiableAt ℝ (fun x => solveCoord j (P x) (Q x)) x :=
    ((hs2.sub (h12.mul hs1)) x).mul ((((h13 j).sub (h12.mul (h11 j))) x).inv hx)
  rw [differentiableAt_piLp]
  intro k
  refine (Complex.conjCLE.differentiable _).comp x ?_
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact (hs1 x).sub (((h11 j) x).mul hc)
  · simp only [Fin.insertNth_apply_succAbove]
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨l, rfl⟩
    · simp only [Fin.insertNth_apply_same]
      exact hc
    · simp only [Fin.insertNth_apply_succAbove]
      exact h24 l x

/-- The vector orthogonal to `a` with given coordinates other than the one with index `i`. -/
def orthOfParam {n : ℕ} (i : Fin (n + 1)) (a z : Fin n → ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k => conj ((i.insertNth (-∑ l, a l * z l) z : Fin (n + 1) → ℂ) k)

theorem exists_orthOfParam_eq {n : ℕ} (i : Fin (n + 1)) (P : PairParam n)
    {f : EuclideanSpace ℂ (Fin (n + 1))} (hf : ⟪f, pairFst i P⟫_ℂ = 0) :
    ∃ z, orthOfParam i P.1 z = f := by
  have hfst : conj (f i) + ∑ l, P.1 l * conj (f (i.succAbove l)) = 0 := by
    rw [← hf]
    simp [PiLp.inner_apply, pairFst, Fin.sum_univ_succAbove _ i]
  refine ⟨fun l => conj (f (i.succAbove l)), ?_⟩
  ext k
  simp only [orthOfParam]
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  · rw [Fin.insertNth_apply_same, ← eq_neg_of_add_eq_zero_left hfst, Complex.conj_conj]
  · rw [Fin.insertNth_apply_succAbove, Complex.conj_conj]

theorem differentiable_orthOfParam {n : ℕ} (i : Fin (n + 1)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a z : E → Fin n → ℂ} (ha : Differentiable ℝ a) (hz : Differentiable ℝ z) :
    Differentiable ℝ fun x => orthOfParam i (a x) (z x) := by
  have h1 : ∀ l, Differentiable ℝ fun x => a x l := fun l => by fun_prop
  have h2 : ∀ l, Differentiable ℝ fun x => z x l := fun l => by fun_prop
  rw [differentiable_piLp]
  intro k
  refine (Complex.conjCLE.differentiable).comp ?_
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  · simp only [Fin.insertNth_apply_same]
    exact (Differentiable.fun_sum fun l _ => (h1 l).mul (h2 l)).neg
  · simp only [Fin.insertNth_apply_succAbove]
    exact h2 k

/-- Every pair `(a, b)` with `a ≠ 0` and `b` not a real multiple of `i a` is, up to a common complex
factor and a real multiple of `i a`, a normalized pair. -/
theorem exists_pairParam {n : ℕ} {a b : EuclideanSpace ℂ (Fin (n + 1))} (ha : a ≠ 0)
    (hb : ∀ r : ℝ, b ≠ (r * Complex.I : ℂ) • a) :
    ∃ (i : Fin (n + 1)) (P : PairParam n) (z : ℂ) (r : ℝ), z ≠ 0 ∧ a = z • pairFst i P ∧
      b = z • (pairSnd i P + (r * Complex.I : ℂ) • pairFst i P) ∧ pairSnd i P ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (by ext i; exact h i)
  let r : ℝ := ((a i)⁻¹ * b i).im
  let P : PairParam n := (fun l => (a i)⁻¹ * a (i.succAbove l), ((a i)⁻¹ * b i).re,
    fun l => (a i)⁻¹ * b (i.succAbove l) - r * Complex.I * ((a i)⁻¹ * a (i.succAbove l)))
  have h1 : a = a i • pairFst i P := by
    ext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · simp [pairFst]
    · simp [pairFst, P, mul_inv_cancel_left₀ hi]
  have h2 : b = a i • (pairSnd i P + (r * Complex.I : ℂ) • pairFst i P) := by
    ext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · have h3 : (((a k)⁻¹ * b k).re : ℂ) + r * Complex.I = (a k)⁻¹ * b k := Complex.re_add_im _
      simp only [pairFst, pairSnd, P, PiLp.smul_apply, PiLp.add_apply, Fin.insertNth_apply_same,
        smul_eq_mul, mul_one]
      rw [h3, mul_inv_cancel_left₀ hi]
    · simp only [pairFst, pairSnd, P, PiLp.smul_apply, PiLp.add_apply,
        Fin.insertNth_apply_succAbove, smul_eq_mul, sub_add_cancel]
      rw [mul_inv_cancel_left₀ hi]
  refine ⟨i, P, a i, r, hi, h1, h2, fun h0 => hb r ?_⟩
  rw [h0, zero_add, smul_comm, ← h1] at h2
  exact h2

/-- The condition on a pair does not change under the normalization. -/
theorem re_inner_normalize {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f a b : H}
    {z : ℂ} (hz : z ≠ 0) (r : ℝ)
    (h : (⟪f, z • a⟫_ℂ * conj ⟪f, z • (b + (r * Complex.I : ℂ) • a)⟫_ℂ).re = 0) :
    (⟪f, a⟫_ℂ * conj ⟪f, b⟫_ℂ).re = 0 := by
  have h1 : ⟪f, z • a⟫_ℂ * conj ⟪f, z • (b + (r * Complex.I : ℂ) • a)⟫_ℂ =
      (Complex.normSq z : ℂ) * (⟪f, a⟫_ℂ * conj ⟪f, b⟫_ℂ -
        ((r * Complex.normSq ⟪f, a⟫_ℂ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    simp only [inner_smul_right, inner_add_right, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.mul_conj]
    ring
  rw [h1, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    sub_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (by simpa using hz)

/-- A normalized pair without a nonvanishing minor is linearly dependent. -/
theorem pairSnd_eq_smul {n : ℕ} {i : Fin (n + 1)} {P : PairParam n}
    (h : ∀ j, pairMinor j P = 0) : pairSnd i P = (P.2.1 : ℂ) • pairFst i P := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  · simp [pairFst, pairSnd]
  · simp only [pairFst, pairSnd, PiLp.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul]
    exact sub_eq_zero.1 (h k)

/-- The families that do not retrieve phase are parametrized by `vectorOfParam` and
`orthOfParam`. -/
theorem cases_of_not_retrievesPhase {n : ℕ} {ι : Type*} {f : ι → EuclideanSpace ℂ (Fin (n + 1))}
    (h : ¬ RetrievesPhase ℂ f) : ∃ (i : Fin (n + 1)) (P : PairParam n),
      (∃ j, pairMinor j P ≠ 0 ∧ ∀ k, (⟪f k, pairFst i P⟫_ℂ * conj ⟪f k, pairSnd i P⟫_ℂ).re = 0) ∨
      ∀ k, ⟪f k, pairFst i P⟫_ℂ = 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pair_of_not_retrievesPhase h
  obtain ⟨i, P, z, r, hz, h1, h2, h0⟩ := exists_pairParam ha hb
  have h3 : ∀ k, (⟪f k, pairFst i P⟫_ℂ * conj ⟪f k, pairSnd i P⟫_ℂ).re = 0 := fun k =>
    re_inner_normalize hz r (by rw [← h1, ← h2]; exact hab k)
  refine ⟨i, P, ?_⟩
  by_cases hj : ∃ j, pairMinor j P ≠ 0
  · obtain ⟨j, hj⟩ := hj
    exact Or.inl ⟨j, hj, h3⟩
  · push Not at hj
    refine Or.inr fun k => ?_
    have h4 := h3 k
    have h5 := pairSnd_eq_smul (i := i) hj
    have hr : P.2.1 ≠ 0 := fun hr => h0 (by rw [h5, hr]; simp)
    rw [h5, inner_smul_right, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re] at h4
    exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hr)

theorem finrank_pi_complex (n : ℕ) : finrank ℝ (Fin n → ℂ) = 2 * n := by
  simp [Module.finrank_pi_fintype, mul_comm]

theorem finrank_family (M N : ℕ) :
    finrank ℝ (Fin M → EuclideanSpace ℂ (Fin N)) = M * (2 * N) := by
  have : finrank ℝ (EuclideanSpace ℂ (Fin N)) = 2 * N := by
    rw [← finrank_pi_complex]
    exact (WithLp.linearEquiv 2 ℝ (Fin N → ℂ)).finrank_eq
  rw [Module.finrank_pi_fintype]
  simp [this]

theorem finrank_pairParam (n : ℕ) : finrank ℝ (PairParam n) = 4 * n + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_pi_complex, Module.finrank_self]
  ring

theorem finrank_vectorParam (M m : ℕ) :
    finrank ℝ (Fin M → VectorParam m) = M * (2 * m + 3) := by
  have : finrank ℝ (VectorParam m) = 2 * m + 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_pi_complex,
      Module.finrank_self]
    ring
  rw [Module.finrank_pi_fintype]
  simp [this]

/-- The families of `M ≥ N` vectors of `ℂᴺ`, `N = n + 1`, that are orthogonal to some normalized
vector have Hausdorff dimension less than the dimension of the space of families. -/
theorem dimH_orthogonal_family_lt {M n : ℕ} (hM : n < M) (i : Fin (n + 1)) :
    dimH {f : Fin M → EuclideanSpace ℂ (Fin (n + 1)) | ∃ P : PairParam n,
      ∀ k, ⟪f k, pairFst i P⟫_ℂ = 0} <
      finrank ℝ (Fin M → EuclideanSpace ℂ (Fin (n + 1))) := by
  let Φ : (Fin n → ℂ) × (Fin M → Fin n → ℂ) → Fin M → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun x k => orthOfParam i x.1 (x.2 k)
  have hΦ : Differentiable ℝ Φ := differentiable_pi.2 fun k =>
    differentiable_orthOfParam i (by fun_prop) (by fun_prop)
  have hB : {f : Fin M → EuclideanSpace ℂ (Fin (n + 1)) | ∃ P : PairParam n,
      ∀ k, ⟪f k, pairFst i P⟫_ℂ = 0} ⊆ Set.range Φ := by
    rintro f ⟨P, h⟩
    choose z hz using fun k => exists_orthOfParam_eq i P (h k)
    exact ⟨(P.1, z), funext hz⟩
  refine (dimH_mono hB).trans_lt (hΦ.dimH_range_le.trans_lt ?_)
  rw [finrank_family, Module.finrank_prod, finrank_pi_complex, Module.finrank_pi_fintype]
  simp only [finrank_pi_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  exact_mod_cast (by nlinarith : 2 * n + M * (2 * n) < M * (2 * (n + 1)))

/-- For `M ≥ 4N - 2` the phase retrieving families of `M` vectors of `ℂᴺ` are dense. -/
theorem dense_retrievesPhase_complex {M N : ℕ} (hM : 4 * N - 2 ≤ M) :
    Dense {f : Fin M → EuclideanSpace ℂ (Fin N) | RetrievesPhase ℂ f} := by
  classical
  obtain _ | n := N
  · have h0 : ∀ f : Fin M → EuclideanSpace ℂ (Fin 0), RetrievesPhase ℂ f := fun f x y _ =>
      ⟨1, by simp, Subsingleton.elim _ _⟩
    simp only [h0]
    exact dense_univ
  rw [← compl_compl {f : Fin M → EuclideanSpace ℂ (Fin (n + 1)) | RetrievesPhase ℂ f}]
  apply dense_compl_of_dimH_lt_finrank
  let B₁ : Fin (n + 1) × Fin n → Set (Fin M → EuclideanSpace ℂ (Fin (n + 1))) := fun q =>
    {f | ∃ P, pairMinor q.2 P ≠ 0 ∧
      ∀ k, (⟪f k, pairFst q.1 P⟫_ℂ * conj ⟪f k, pairSnd q.1 P⟫_ℂ).re = 0}
  let B₂ : Fin (n + 1) → Set (Fin M → EuclideanSpace ℂ (Fin (n + 1))) := fun i =>
    {f | ∃ P, ∀ k, ⟪f k, pairFst i P⟫_ℂ = 0}
  have hsub : {f : Fin M → EuclideanSpace ℂ (Fin (n + 1)) | RetrievesPhase ℂ f}ᶜ ⊆
      (⋃ q, B₁ q) ∪ ⋃ i, B₂ i := by
    intro f hf
    obtain ⟨i, P, ⟨j, hj, h⟩ | h⟩ := cases_of_not_retrievesPhase hf
    · exact Or.inl (Set.mem_iUnion.2 ⟨(i, j), P, hj, h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, P, h⟩)
  have hd₁ : ∀ q, dimH (B₁ q) < finrank ℝ (Fin M → EuclideanSpace ℂ (Fin (n + 1))) := by
    rintro ⟨i, j⟩
    obtain _ | m := n
    · exact j.elim0
    let Φ : PairParam (m + 1) × (Fin M → VectorParam m) → Fin M → EuclideanSpace ℂ (Fin (m + 2)) :=
      fun x k => vectorOfParam i j x.1 (x.2 k)
    have hΦ : DifferentiableOn ℝ Φ {x | pairMinor j x.1 ≠ 0} := by
      intro x hx
      refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun k => ?_)
      exact differentiableAt_vectorOfParam i j (P := fun x : PairParam (m + 1) ×
        (Fin M → VectorParam m) => x.1) (Q := fun x => x.2 k) (by fun_prop) (by fun_prop) hx
    have hB : B₁ (i, j) ⊆ Φ '' {x | pairMinor j x.1 ≠ 0} := by
      rintro f ⟨P, hP, h⟩
      choose Q hQ using fun k => exists_vectorOfParam_eq i j hP (h k)
      exact ⟨(P, Q), hP, funext hQ⟩
    refine ((dimH_mono hB).trans hΦ.dimH_image_le).trans_lt
      ((dimH_mono (Set.subset_univ _)).trans_lt ?_)
    rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, finrank_pairParam, finrank_vectorParam,
      finrank_family]
    have hM' : 4 * m + 6 ≤ M := by omega
    exact_mod_cast (by linarith :
      4 * (m + 1) + 1 + M * (2 * m + 3) < M * (2 * (m + 1 + 1)))
  have hd₂ : ∀ i, dimH (B₂ i) < finrank ℝ (Fin M → EuclideanSpace ℂ (Fin (n + 1))) := fun i =>
    dimH_orthogonal_family_lt (by omega) i
  have hsup : ∀ {κ : Type} [Fintype κ] [Nonempty κ]
      (B : κ → Set (Fin M → EuclideanSpace ℂ (Fin (n + 1)))),
      (∀ q, dimH (B q) < finrank ℝ (Fin M → EuclideanSpace ℂ (Fin (n + 1)))) →
      dimH (⋃ q, B q) < finrank ℝ (Fin M → EuclideanSpace ℂ (Fin (n + 1))) := by
    intro κ _ _ B hB
    rw [dimH_iUnion]
    obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q => dimH (B q))
    rw [← hq]
    exact hB q
  refine (dimH_mono hsub).trans_lt ?_
  rw [dimH_union]
  refine max_lt ?_ (hsup _ hd₂)
  rcases isEmpty_or_nonempty (Fin (n + 1) × Fin n) with he | hne
  · rw [Set.iUnion_of_empty, dimH_empty, finrank_family]
    exact_mod_cast (by nlinarith [show 1 ≤ M by omega] : 0 < M * (2 * (n + 1)))
  · exact hsup _ hd₁

/-- **Theorem 3.3** of R. Balan, P. Casazza and D. Edidin, arXiv:math/0412411: for `M ≥ 4N - 2` the
families of `M` vectors of `ℂᴺ` that retrieve phase form an open dense set. -/
theorem isOpen_dense_retrievesPhase_complex {M N : ℕ} (hM : 4 * N - 2 ≤ M) :
    IsOpen {f : Fin M → EuclideanSpace ℂ (Fin N) | RetrievesPhase ℂ f} ∧
      Dense {f : Fin M → EuclideanSpace ℂ (Fin N) | RetrievesPhase ℂ f} :=
  ⟨isOpen_retrievesPhase_complex, dense_retrievesPhase_complex hM⟩

end TopComb.PhaseRetrieval
