module

public import TopComb.TransformationGroups.OverHigherDisksGram
public import TopComb.TransformationGroups.Pullback
public import Mathlib.Analysis.Complex.Basic

/-!
# Pairs of vectors and their Gram matrices

The linear model of the `O(n)`-spaces of Section V.10 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972). The group `O(n)` acts diagonally on the pairs
`M = (u, v)` of vectors of `ℝⁿ` (`TopComb.FramePair n`). A pair is the linear map `ℂ → ℝⁿ`,
`x + iy ↦ x u + y v`, and its Gram matrix is recorded by

  `γ(M) = (r, w) ∈ ℝ × ℂ`, `r = |u|² + |v|²`, `w = |u|² - |v|² + 2i⟨u, v⟩`,

so that `|M z|² = (r|z|² + Re(w̄ z²))/2` (`TopComb.pairGram`). For `n ≥ 2` the image of `γ` is the
cone `|w| ≤ r` (`TopComb.gramCone`), and `γ` induces a homeomorphism of the orbit space onto the
cone (`TopComb.gramHomeomorph`). The orbit types are (`TopComb.orbitTypeOf_framePair`):

* `O(n)/O(n - 2)` for `|w| < r`, when `u` and `v` are independent;
* `O(n)/O(n - 1)` for `|w| = r > 0`;
* `O(n)/O(n)` for `r = 0`.

`TopComb.frameRight a b M` is the composite of `M` with the real linear map `z ↦ a z + b z̄`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Module Topology Complex ComplexConjugate

namespace TopComb

variable {n : ℕ}

/-- **The pairs of vectors of `ℝⁿ`**, with the diagonal action of `O(n)`. -/
abbrev FramePair (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- **The Gram matrix `(r, w)` of a pair** `(u, v)`: `r = |u|² + |v|²` and
`w = |u|² - |v|² + 2i⟨u, v⟩`. -/
def pairGram (M : FramePair n) : ℝ × ℂ :=
  (‖M.1‖ ^ 2 + ‖M.2‖ ^ 2, ⟨‖M.1‖ ^ 2 - ‖M.2‖ ^ 2, 2 * inner ℝ M.1 M.2⟩)

theorem continuous_pairGram : Continuous (pairGram : FramePair n → ℝ × ℂ) := by
  have h : (pairGram : FramePair n → ℝ × ℂ) = fun M => (‖M.1‖ ^ 2 + ‖M.2‖ ^ 2,
      ((‖M.1‖ ^ 2 - ‖M.2‖ ^ 2 : ℝ) : ℂ) + ((2 * inner ℝ M.1 M.2 : ℝ) : ℂ) * I) := by
    funext M
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
      rfl
    · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
      rfl
  rw [h]
  fun_prop

/-- The cone `{(r, w) | |w| ≤ r}`. -/
def gramCone : Set (ℝ × ℂ) :=
  {p | ‖p.2‖ ≤ p.1}

theorem isClosed_gramCone : IsClosed gramCone :=
  isClosed_le (by fun_prop) (by fun_prop)

theorem pairGram_mem (M : FramePair n) : pairGram M ∈ gramCone := by
  have h := real_inner_mul_inner_self_le M.1 M.2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h0 : 0 ≤ ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 := by positivity
  change ‖(⟨‖M.1‖ ^ 2 - ‖M.2‖ ^ 2, 2 * inner ℝ M.1 M.2⟩ : ℂ)‖ ≤ ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2
  refine (abs_le_of_sq_le_sq' ?_ h0).2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  linear_combination 4 * h

/-- The Gram matrix is invariant. -/
theorem pairGram_smul (g : orthogonalGroup (Fin n) ℝ) (M : FramePair n) :
    pairGram (g • M) = pairGram M := by
  have h : ∀ u : EuclideanSpace ℝ (Fin n), ‖g • u‖ = ‖u‖ := fun u => norm_orthogonalGroup_smul g u
  have h' : inner ℝ (g • M.1) (g • M.2) = inner ℝ M.1 M.2 := by
    have h₁ := norm_add_sq_real (g • M.1) (g • M.2)
    have h₂ := norm_add_sq_real M.1 M.2
    rw [← smul_add, h, h, h, h₂] at h₁
    linarith
  exact Prod.ext (by simp only [pairGram, Prod.smul_fst, Prod.smul_snd, h])
    (Complex.ext (by simp only [pairGram, Prod.smul_fst, Prod.smul_snd, h])
      (by simp only [pairGram, Prod.smul_fst, Prod.smul_snd, h']))

/-- **The orbits are the fibres of the Gram matrix.** -/
theorem exists_smul_eq_of_pairGram_eq {M M' : FramePair n} (h : pairGram M = pairGram M') :
    ∃ g : orthogonalGroup (Fin n) ℝ, g • M = M' := by
  have h₁ : ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 = ‖M'.1‖ ^ 2 + ‖M'.2‖ ^ 2 := congrArg Prod.fst h
  have h₂ : ‖M.1‖ ^ 2 - ‖M.2‖ ^ 2 = ‖M'.1‖ ^ 2 - ‖M'.2‖ ^ 2 :=
    congrArg (fun p => (p.2 : ℂ).re) h
  have h₃ : 2 * inner ℝ M.1 M.2 = 2 * inner ℝ M'.1 M'.2 := congrArg (fun p => (p.2 : ℂ).im) h
  let m : FramePair n → Matrix (Fin n) (Fin 2) ℝ := fun M => Matrix.of fun i => ![M.1 i, M.2 i]
  have hin : ∀ u v : EuclideanSpace ℝ (Fin n), ∑ i, u i * v i = inner ℝ u v := fun u v => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e₁ : inner ℝ M.1 M.1 = inner ℝ M'.1 M'.1 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith
  have e₂ : inner ℝ M.2 M.2 = inner ℝ M'.2 M'.2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith
  have e₃ : inner ℝ M.1 M.2 = inner ℝ M'.1 M'.2 := by linarith
  have e₄ : inner ℝ M.2 M.1 = inner ℝ M'.2 M'.1 := by
    rw [real_inner_comm, e₃, real_inner_comm]
  have hm : ∀ (N : FramePair n) (i j : Fin 2), ((m N)ᵀ * m N) i j =
      inner ℝ (![N.1, N.2] i) (![N.1, N.2] j) := fun N i j => by
    rw [← hin, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨g, hg⟩ := exists_orthogonalGroup_mul_eq (M := m M) (M' := m M') (by
    ext i j
    rw [hm, hm]
    fin_cases i <;> fin_cases j
    · exact e₁
    · exact e₃
    · exact e₄
    · exact e₂)
  refine ⟨g, Prod.ext ?_ ?_⟩
  · refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
    exact congrFun (congrFun hg i) 0
  · refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
    exact congrFun (congrFun hg i) 1

/-! ### Composition with real linear maps of `ℂ` -/

/-- **The composite of the pair `M : ℂ → ℝⁿ` with `z ↦ a z + b z̄`.** -/
def frameRight (a b : ℂ) (M : FramePair n) : FramePair n :=
  ((a.re + b.re) • M.1 + (a.im + b.im) • M.2, (b.im - a.im) • M.1 + (a.re - b.re) • M.2)

theorem frameRight_smul (a b : ℂ) (g : orthogonalGroup (Fin n) ℝ) (M : FramePair n) :
    frameRight a b (g • M) = g • frameRight a b M := by
  refine Prod.ext ?_ ?_ <;>
    simp only [frameRight, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm g]

theorem continuous_frameRight :
    Continuous fun p : (ℂ × ℂ) × FramePair n => frameRight p.1.1 p.1.2 p.2 := by
  unfold frameRight
  fun_prop

theorem frameRight_frameRight (a b a' b' : ℂ) (M : FramePair n) :
    frameRight a' b' (frameRight a b M) =
      frameRight (a * a' + b * conj b') (a * b' + b * conj a') M := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [frameRight, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, smul_add, smul_smul]
    module

theorem frameRight_one (M : FramePair n) : frameRight 1 0 M = M := by
  simp [frameRight]

/-- `z ↦ a z + b z̄` is invertible for `|a| ≠ |b|`. -/
theorem frameRight_inverse {a b : ℂ} (h : normSq a ≠ normSq b) (M : FramePair n) :
    frameRight (conj a / (normSq a - normSq b : ℝ)) (-b / (normSq a - normSq b : ℝ))
      (frameRight a b M) = M := by
  have h' : ((normSq a - normSq b : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.2 h
  rw [frameRight_frameRight]
  convert frameRight_one M using 2
  · rw [map_div₀, map_neg, Complex.conj_ofReal, mul_div_assoc', mul_div_assoc', ← add_div,
      div_eq_one_iff_eq h', mul_conj, mul_neg, mul_conj]
    push_cast
    ring
  · rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal, mul_div_assoc', mul_div_assoc',
      ← add_div]
    convert zero_div _ using 2
    ring

/-- **The Gram matrix of a composite.** -/
theorem pairGram_frameRight (a b : ℂ) (M : FramePair n) :
    pairGram (frameRight a b M) =
      ((pairGram M).1 * (normSq a + normSq b) + 2 * (conj (pairGram M).2 * a * b).re,
        2 * (pairGram M).1 * conj a * b + (pairGram M).2 * conj a ^ 2 +
          conj (pairGram M).2 * b ^ 2) := by
  obtain ⟨u, v⟩ := M
  have h₁ : ∀ s t : ℝ, ‖s • u + t • v‖ ^ 2 =
      s ^ 2 * ‖u‖ ^ 2 + 2 * (s * t * inner ℝ u v) + t ^ 2 * ‖v‖ ^ 2 := fun s t => by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h₂ : ∀ s t s' t' : ℝ, inner ℝ (s • u + t • v) (s' • u + t' • v) =
      s * s' * ‖u‖ ^ 2 + (s * t' + t * s') * inner ℝ u v + t * t' * ‖v‖ ^ 2 := fun s t s' t' => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [pairGram, frameRight, h₁, normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · simp only [pairGram, frameRight, h₁, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pow_two, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  · simp only [pairGram, frameRight, h₁, h₂, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pow_two, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- Composition with real linear maps enlarges isotropy groups. -/
theorem stabilizer_le_stabilizer_frameRight (a b : ℂ) (M : FramePair n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) M ≤
      stabilizer (orthogonalGroup (Fin n) ℝ) (frameRight a b M) := fun g hg => by
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← frameRight_smul, hg]

theorem stabilizer_frameRight {a b : ℂ} (h : normSq a ≠ normSq b) (M : FramePair n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (frameRight a b M) =
      stabilizer (orthogonalGroup (Fin n) ℝ) M := by
  refine le_antisymm ?_ (stabilizer_le_stabilizer_frameRight a b M)
  conv_rhs => rw [← frameRight_inverse h M]
  exact stabilizer_le_stabilizer_frameRight _ _ _

/-! ### The square root of a Gram matrix -/

/-- The coefficient `α` of the square root `z ↦ α z + β z̄` of a Gram matrix. -/
def rootA (p : ℝ × ℂ) : ℝ :=
  Real.sqrt (p.1 + Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2)) / 2

/-- The coefficient `β` of the square root `z ↦ α z + β z̄` of a Gram matrix. -/
def rootB (p : ℝ × ℂ) : ℂ :=
  p.2 / (4 * rootA p : ℝ)

theorem four_mul_rootA_sq {p : ℝ × ℂ} (hp : p ∈ gramCone) :
    4 * rootA p ^ 2 = p.1 + Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2) := by
  have h0 : 0 ≤ p.1 := (norm_nonneg _).trans hp
  rw [rootA, div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem rootA_pos {p : ℝ × ℂ} (hp : 0 < p.1) : 0 < rootA p :=
  div_pos (Real.sqrt_pos.2 (by positivity)) two_pos

theorem rootA_mul_rootB {p : ℝ × ℂ} (hp : 0 < p.1) : 4 * (rootA p : ℂ) * rootB p = p.2 := by
  have h : ((4 * rootA p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos four_pos (rootA_pos hp)).ne'
  rw [rootB, ← mul_div_assoc, div_eq_iff h]
  push_cast
  ring

/-- `|β|² = (r - √(r² - |w|²))/4`. -/
theorem four_mul_normSq_rootB {p : ℝ × ℂ} (hp : p ∈ gramCone) (h0 : 0 < p.1) :
    4 * normSq (rootB p) = p.1 - Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2) := by
  have h1 := four_mul_rootA_sq hp
  have h2 : 16 * rootA p ^ 2 * normSq (rootB p) = ‖p.2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← rootA_mul_rootB h0, map_mul, map_mul, normSq_ofReal]
    rw [show normSq 4 = 16 by simp; norm_num]
    ring
  have h3 : 0 ≤ p.1 ^ 2 - ‖p.2‖ ^ 2 := sub_nonneg.2
    (pow_le_pow_left₀ (norm_nonneg _) hp 2)
  have h4 := Real.sq_sqrt h3
  have h5 := rootA_pos h0
  have h6 : (4 * rootA p ^ 2) * (4 * normSq (rootB p) -
      (p.1 - Real.sqrt (p.1 ^ 2 - ‖p.2‖ ^ 2))) = 0 := by
    rw [mul_sub, h1]
    linear_combination h2 - 4 * normSq (rootB p) * h1 + h4
  have h7 : 4 * rootA p ^ 2 ≠ 0 := by positivity
  linarith [(mul_eq_zero.1 h6).resolve_left h7]

theorem continuous_rootA : Continuous rootA := by
  unfold rootA
  fun_prop

theorem continuousOn_rootB : ContinuousOn rootB {p : ℝ × ℂ | 0 < p.1} := by
  unfold rootB
  refine ContinuousOn.div (by fun_prop) ?_ fun p hp => ?_
  · exact (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_rootA)).continuousOn
  · exact_mod_cast (mul_pos four_pos (rootA_pos hp)).ne'

/-- The pair `(e₀, e₁)`. -/
def basePair (hn : 2 ≤ n) : FramePair n :=
  (EuclideanSpace.single ⟨0, by omega⟩ 1, EuclideanSpace.single ⟨1, by omega⟩ 1)

theorem pairGram_basePair (hn : 2 ≤ n) : pairGram (basePair hn) = (2, 0) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [pairGram, basePair]
    norm_num
  · simp [pairGram, basePair]
  · simp [pairGram, basePair, PiLp.inner_apply]

/-- **The pair `(e₀, e₁)` composed with the square root of a Gram matrix.** -/
def gramSection (hn : 2 ≤ n) (p : ℝ × ℂ) : FramePair n :=
  frameRight (rootA p) (rootB p) (basePair hn)

theorem pairGram_gramSection (hn : 2 ≤ n) {p : ℝ × ℂ} (hp : p ∈ gramCone) :
    pairGram (gramSection hn p) = p := by
  have h0 : 0 ≤ p.1 := (norm_nonneg _).trans hp
  rcases h0.eq_or_lt with h | h
  · have h2 : p.2 = 0 := norm_le_zero_iff.1 (h ▸ hp)
    have h3 : rootA p = 0 := by simp [rootA, ← h, h2]
    refine Prod.ext ?_ ?_ <;>
      simp [gramSection, pairGram_frameRight, pairGram_basePair, rootB, h2, h3, ← h]
  · rw [gramSection, pairGram_frameRight, pairGram_basePair]
    refine Prod.ext ?_ ?_
    · have h1 := four_mul_rootA_sq hp
      have h2 := four_mul_normSq_rootB hp h
      simp only [normSq_ofReal, map_zero, zero_mul, Complex.zero_re, mul_zero, add_zero]
      linarith
    · simp only [Complex.conj_ofReal, map_zero, zero_mul, add_zero]
      rw [← rootA_mul_rootB h]
      push_cast
      ring

theorem continuousOn_gramSection (hn : 2 ≤ n) :
    ContinuousOn (gramSection hn) {p : ℝ × ℂ | 0 < p.1} := by
  have h₁ : ContinuousOn (fun p : ℝ × ℂ => (rootA p : ℂ)) {p : ℝ × ℂ | 0 < p.1} :=
    (Complex.continuous_ofReal.comp continuous_rootA).continuousOn
  have h₂ : ContinuousOn (fun p : ℝ × ℂ => (((rootA p : ℂ), rootB p), basePair hn))
      {p : ℝ × ℂ | 0 < p.1} := (h₁.prodMk continuousOn_rootB).prodMk continuousOn_const
  exact (ContinuousOn.congr (Continuous.comp_continuousOn (s := {p : ℝ × ℂ | 0 < p.1})
    (g := fun p : (ℂ × ℂ) × FramePair n => frameRight p.1.1 p.1.2 p.2) continuous_frameRight h₂)
    fun p _ => rfl)

theorem range_pairGram (hn : 2 ≤ n) : range (pairGram : FramePair n → ℝ × ℂ) = gramCone :=
  Subset.antisymm (range_subset_iff.2 pairGram_mem)
    fun _ hp => ⟨_, pairGram_gramSection hn hp⟩

/-! ### The orbit types -/

theorem stabilizer_basePair (hn : 2 ≤ n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (basePair hn) = orthogonalStabilizer n 2 := by
  ext g
  rw [mem_stabilizer_iff, orthogonalStabilizer]
  simp only [Subgroup.mem_iInf, mem_stabilizer_iff]
  refine ⟨fun h i hi => ?_, fun h => Prod.ext (h _ zero_lt_two) (h _ one_lt_two)⟩
  obtain ⟨i, hin⟩ := i
  have hi' : i < 2 := hi
  interval_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- **The orbit types of pairs of vectors**: `O(n)/O(n - 2)` for `|w| < r`, `O(n)/O(n - 1)` for
`|w| = r > 0` and `O(n)/O(n)` for `r = 0`. -/
def coneStructure (n : ℕ) (p : ℝ × ℂ) : OrbitType (orthogonalGroup (Fin n) ℝ) :=
  open Classical in
  if p.1 = 0 then OrbitType.mk ⊤
  else if ‖p.2‖ = p.1 then OrbitType.mk (orthogonalStabilizer n 1)
  else OrbitType.mk (orthogonalStabilizer n 2)

theorem coneStructure_zero {p : ℝ × ℂ} (h : p.1 = 0) : coneStructure n p = OrbitType.mk ⊤ := by
  rw [coneStructure, ite_eq_left h]

theorem coneStructure_boundary {p : ℝ × ℂ} (h : 0 < p.1) (h' : ‖p.2‖ = p.1) :
    coneStructure n p = OrbitType.mk (orthogonalStabilizer n 1) := by
  rw [coneStructure, ite_eq_right h.ne', ite_eq_left h']

theorem coneStructure_interior {p : ℝ × ℂ} (h : ‖p.2‖ < p.1) :
    coneStructure n p = OrbitType.mk (orthogonalStabilizer n 2) := by
  rw [coneStructure, ite_eq_right ((norm_nonneg _).trans_lt h).ne', ite_eq_right h.ne]

/-- For `w = r z²`, `|z| = 1`, the pair `M` composed with `z` has the form `(y, 0)`. -/
theorem snd_frameRight_eq_zero {M : FramePair n} {z : ℂ} (hz : normSq z = 1)
    (h : (pairGram M).2 = (pairGram M).1 * z ^ 2) :
    (frameRight z 0 M).2 = 0 ∧ ‖(frameRight z 0 M).1‖ ^ 2 = (pairGram M).1 := by
  have h1 := pairGram_frameRight z 0 M
  rw [h] at h1
  have h2 : z ^ 2 * conj z ^ 2 = 1 := by
    rw [← mul_pow, mul_conj, hz]
    norm_num
  have h3 : pairGram (frameRight z 0 M) = ((pairGram M).1, ((pairGram M).1 : ℂ)) := by
    rw [h1, hz]
    refine Prod.ext (by simp) ?_
    simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [mul_assoc, h2, mul_one]
  have h4 : ‖(frameRight z 0 M).1‖ ^ 2 + ‖(frameRight z 0 M).2‖ ^ 2 = (pairGram M).1 :=
    congrArg Prod.fst h3
  have h5 : ‖(frameRight z 0 M).1‖ ^ 2 - ‖(frameRight z 0 M).2‖ ^ 2 = (pairGram M).1 :=
    (congrArg (fun p => (p.2 : ℂ).re) h3).trans (Complex.ofReal_re _)
  exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)), by linarith⟩

/-- Every complex number is `|w|` times the square of a unit. -/
theorem exists_eq_norm_mul_sq (w : ℂ) : ∃ z : ℂ, normSq z = 1 ∧ w = ‖w‖ * z ^ 2 := by
  refine ⟨Complex.exp ((arg w / 2 : ℝ) * I), ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  · rw [← Complex.exp_nat_mul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    congr 2
    push_cast
    ring

/-- The orbit type of a pair of vectors is determined by its Gram matrix. -/
theorem orbitTypeOf_framePair (hn : 2 ≤ n) (M : FramePair n) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) M = coneStructure n (pairGram M) := by
  have hmem := pairGram_mem M
  have h0 : 0 ≤ (pairGram M).1 := (norm_nonneg _).trans hmem
  rcases h0.eq_or_lt with h | h
  · rw [coneStructure_zero h.symm, orbitTypeOf]
    have h1 : ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 = 0 := h.symm
    have h3 : ‖M.1‖ ^ 2 = 0 := by linarith [sq_nonneg ‖M.1‖, sq_nonneg ‖M.2‖]
    have h4 : ‖M.2‖ ^ 2 = 0 := by linarith [sq_nonneg ‖M.1‖, sq_nonneg ‖M.2‖]
    have h2 : M = 0 := Prod.ext (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3))
      (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4))
    congr 1
    refine eq_top_iff.2 fun g _ => ?_
    rw [mem_stabilizer_iff, h2, smul_zero]
  rcases (show ‖(pairGram M).2‖ ≤ (pairGram M).1 from hmem).eq_or_lt with h' | h'
  · rw [coneStructure_boundary h h']
    obtain ⟨z, hz, hw⟩ := exists_eq_norm_mul_sq (pairGram M).2
    rw [h'] at hw
    obtain ⟨h1, h2⟩ := snd_frameRight_eq_zero hz hw
    set y := (frameRight z 0 M).1 with hy
    have hstab : stabilizer (orthogonalGroup (Fin n) ℝ) M =
        stabilizer (orthogonalGroup (Fin n) ℝ) y := by
      rw [← stabilizer_frameRight (a := z) (b := 0) (by simp [hz]) M]
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff]
      refine ⟨fun hg => congrArg Prod.fst hg, fun hg => Prod.ext hg ?_⟩
      rw [Prod.smul_snd, h1, smul_zero]
    have hy0 : 0 < ‖y‖ := by
      refine (norm_nonneg y).lt_of_ne fun h3 => ?_
      rw [← h3] at h2
      norm_num at h2
      linarith
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, ha⟩ := exists_orthogonalGroup_smul_eq_of_norm (m := k)
      (v := EuclideanSpace.single 0 1) (w := ‖y‖⁻¹ • y) (by simp) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'])
    have hs : stabilizer (orthogonalGroup (Fin (k + 1)) ℝ) y =
        stabilizer (orthogonalGroup (Fin (k + 1)) ℝ)
          (a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))) := by
      rw [ha]
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_comm]
      exact ⟨fun h => by rw [h], fun h => smul_right_injective _ (inv_ne_zero hy0.ne') h⟩
    have h1' : stabilizer (orthogonalGroup (Fin (k + 1)) ℝ)
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) =
          orthogonalStabilizer (k + 1) 1 := by
      ext g
      rw [orthogonalStabilizer]
      simp only [Subgroup.mem_iInf, mem_stabilizer_iff]
      refine ⟨fun h i hi => ?_, fun h => h 0 zero_lt_one⟩
      obtain rfl : i = 0 := Fin.ext (by simpa using hi)
      exact h
    rw [orbitTypeOf, hstab, hs, ← h1']
    exact orbitTypeOf_smul _ a _
  · rw [coneStructure_interior h', ← stabilizer_basePair hn]
    obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq
      (M := gramSection hn (pairGram M)) (M' := M) (pairGram_gramSection hn hmem)
    have hdet : normSq (rootA (pairGram M) : ℂ) ≠ normSq (rootB (pairGram M)) := fun he => by
      have h1 := four_mul_rootA_sq hmem
      have h2 := four_mul_normSq_rootB hmem h
      rw [normSq_ofReal, ← pow_two] at he
      have h3 : 0 < Real.sqrt ((pairGram M).1 ^ 2 - ‖(pairGram M).2‖ ^ 2) :=
        Real.sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ h' (norm_nonneg _) two_ne_zero))
      linarith
    rw [← hg, orbitTypeOf_smul, orbitTypeOf, gramSection, stabilizer_frameRight hdet]

/-! ### The orbit space -/

/-- The Gram matrix is a proper map: `|(u, v)|² ≤ r`. -/
theorem isProperMap_pairGram : IsProperMap (pairGram : FramePair n → ℝ × ℂ) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_pairGram, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : FramePair n) (1 + |R|)).of_isClosed_subset
    (hK.isClosed.preimage continuous_pairGram) fun M hM => ?_
  have h1 : ‖pairGram M‖ ≤ R := mem_closedBall_zero_iff.1 (hR hM)
  have h2 : ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 ≤ |R| :=
    (le_abs_self _).trans ((norm_fst_le (pairGram M)).trans (h1.trans (le_abs_self R)))
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_
  · nlinarith [sq_nonneg ‖M.2‖, sq_nonneg (‖M.1‖ - 1), norm_nonneg M.1, abs_nonneg R]
  · nlinarith [sq_nonneg ‖M.1‖, sq_nonneg (‖M.2‖ - 1), norm_nonneg M.2, abs_nonneg R]

/-- **The orbit space of the pairs of vectors is the cone** `{(r, w) | |w| ≤ r}`, for `n ≥ 2`. -/
def gramHomeomorph (hn : 2 ≤ n) :
    orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (FramePair n) ≃ₜ gramCone :=
  (Equiv.ofBijective (Quotient.lift (fun M : FramePair n => (⟨pairGram M, pairGram_mem M⟩ :
      gramCone)) fun M M' h => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
        exact Subtype.ext (pairGram_smul g M'))
    ⟨fun a b hab => by
        induction a using Quotient.inductionOn with
        | h M =>
        induction b using Quotient.inductionOn with
        | h M' =>
        obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (congrArg Subtype.val hab).symm
        exact Quotient.sound (orbitRel_apply.2 ⟨g, hg⟩),
      fun p => ⟨Quotient.mk _ (gramSection hn p), Subtype.ext (pairGram_gramSection hn p.2)⟩⟩
  ).toHomeomorphOfContinuousClosed
    ((continuous_pairGram.subtype_mk _).quotient_lift _) fun C hC => by
      have hcl : IsClosed (pairGram '' (Quotient.mk (orbitRel (orthogonalGroup (Fin n) ℝ)
          (FramePair n)) ⁻¹' C)) :=
        isProperMap_pairGram.isClosedMap _ (hC.preimage continuous_quotient_mk')
      convert hcl.preimage continuous_subtype_val using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨M, rfl⟩ := Quotient.mk_surjective q
        exact ⟨M, hq, rfl⟩
      · rintro ⟨M, hM, hMp⟩
        exact ⟨Quotient.mk _ M, hM, Subtype.ext hMp⟩

theorem coe_gramHomeomorph_mk (hn : 2 ≤ n) (M : FramePair n) :
    (gramHomeomorph hn (Quotient.mk _ M) : ℝ × ℂ) = pairGram M :=
  rfl

theorem orbitStructure_eq_coneStructure (hn : 2 ≤ n)
    (q : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (FramePair n)) :
    orbitStructure (orthogonalGroup (Fin n) ℝ) q = coneStructure n (gramHomeomorph hn q) := by
  induction q using Quotient.inductionOn with
  | h M => rw [orbitStructure_mk, orbitTypeOf_framePair hn, coe_gramHomeomorph_mk]

end TopComb
