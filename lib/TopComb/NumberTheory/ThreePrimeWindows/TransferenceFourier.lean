module

public import TopComb.NumberTheory.ThreePrimeWindows.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.MeanInequalities

/-!
# Fourier analysis on `ZMod p` for the transference principle

Tools for the transference argument of Matomäki–Maynard–Shao (arXiv:1610.02017, Section 4.3),
carried out in `ZMod p` with `p > 3 M` instead of on `ℤ` with integrals over `ℝ/ℤ`, so that all
Fourier sums are finite and sums of three elements of `[1, M]` do not wrap around.

* `rdft F γ = ∑ₓ F(x) e(-xγ/p)`: the Fourier coefficient of a real function on `ZMod p` (with the
  character `ZMod.stdAddChar`), with the inversion formula `sum_rdft_mul_stdAddChar`;
* `tripleConv a b c J = ∑_{x + y + z = J} a(x) b(y) c(z)` and its Fourier expansion
  `sum_rdft_mul_eq_tripleConv`;
* `norm_sum_mul_mul_mul_le`: the Hölder step for the error terms of the transference, in the form
  `‖∑ X Y Z w‖ ≤ D^(3-q) B` when `‖X‖ ≤ D`, `|w| ≤ 1` and the `q`-th power sums of `X, Y, Z` are at
  most `B` (`2 < q ≤ 3`), proved by the weighted AM–GM inequality;
* `embedIcc p M f`: the function on `ZMod p` that carries `f j` at the residue of `j ∈ [1, M]`, and
  `tripleConv_embedIcc`: for `3 M < p` the triple convolution of embedded functions at `J < p` is
  `conv3 f₁ f₂ f₃ M J`, the weighted number of `j₁ + j₂ + j₃ = J` with `j_i ∈ [1, M]`;
* `expSum_div_eq_sum_stdAddChar`, `sum_zmod_eq_sum_range`: the exponential sums `expSum f M (γ/p)`
  of `Basic.lean` at the frequencies `γ < p` are the Fourier coefficients on `ZMod p`.

## References

* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Section 4.3.
* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581.
-/

@[expose] public section

open Finset ZMod
open scoped ComplexConjugate

namespace TopComb.NumberTheory.ThreePrimeWindows

variable {p : ℕ} [NeZero p]

/-- The Fourier coefficient `∑ₓ F(x) e(-xγ/p)` of a real function `F` on `ZMod p`. -/
noncomputable def rdft (F : ZMod p → ℝ) (γ : ZMod p) : ℂ :=
  ∑ x, (F x : ℂ) * stdAddChar (-(x * γ))

/-- The standard additive character of `ZMod p` takes values on the unit circle. -/
theorem norm_stdAddChar_eq_one (x : ZMod p) : ‖(stdAddChar x : ℂ)‖ = 1 := by
  simp [stdAddChar_apply]

/-- `e(-x/p)` is the complex conjugate of `e(x/p)`. -/
theorem stdAddChar_neg_eq_conj (x : ZMod p) : stdAddChar (-x) = conj (stdAddChar x : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdAddChar_eq_one x)]

/-- Orthogonality of the additive characters of `ZMod p`. -/
theorem sum_stdAddChar_mul_eq_ite (t : ZMod p) :
    ∑ γ : ZMod p, stdAddChar (γ * t) = if t = 0 then (p : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift t (isPrimitive_stdAddChar p)]
  simp [ZMod.card]

/-- Fourier inversion on `ZMod p`. -/
theorem sum_rdft_mul_stdAddChar (F : ZMod p → ℝ) (y : ZMod p) :
    ∑ γ, rdft F γ * stdAddChar (y * γ) = (p : ℂ) * F y := by
  classical
  calc ∑ γ, rdft F γ * stdAddChar (y * γ)
      = ∑ x, (F x : ℂ) * ∑ γ, stdAddChar (γ * (y - x)) := by
        simp only [rdft, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun γ _ => ?_
        rw [mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2; ring
    _ = (p : ℂ) * F y := by
        simp [sum_stdAddChar_mul_eq_ite, sub_eq_zero, mul_comm]

/-- The weighted number `∑_{x + y + z = J} a(x) b(y) c(z)` of representations in `ZMod p`. -/
noncomputable def tripleConv (a b c : ZMod p → ℝ) (J : ZMod p) : ℝ :=
  ∑ x, ∑ y, a x * b y * c (J - x - y)

/-- Fourier expansion of the triple convolution. -/
theorem sum_rdft_mul_eq_tripleConv (a b c : ZMod p → ℝ) (J : ZMod p) :
    ∑ γ, rdft a γ * rdft b γ * rdft c γ * stdAddChar (J * γ) = (p : ℂ) * tripleConv a b c J := by
  classical
  let T : ZMod p → ZMod p → ZMod p → ℂ := fun x y z =>
    (a x : ℂ) * b y * c z * ∑ γ, stdAddChar (γ * (J - x - y - z))
  calc ∑ γ, rdft a γ * rdft b γ * rdft c γ * stdAddChar (J * γ)
      = ∑ z, ∑ y, ∑ x, T x y z := by
        simp only [T, rdft, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun γ _ => ?_
        have h : stdAddChar (γ * (J - x - y - z)) = stdAddChar (-(x * γ)) *
            stdAddChar (-(y * γ)) * stdAddChar (-(z * γ)) * stdAddChar (J * γ) := by
          simp only [← AddChar.map_add_eq_mul]
          congr 1; ring
        rw [h]; ring
    _ = ∑ y, ∑ z, ∑ x, T x y z := Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ z, T x y z := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ z, T x y z := Finset.sum_comm
    _ = (p : ℂ) * tripleConv a b c J := by
        simp only [T, sum_stdAddChar_mul_eq_ite, mul_ite, mul_zero, tripleConv]
        push_cast
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun y _ => ?_
        have : ∀ z : ZMod p, (J - x - y - z = 0) ↔ (J - x - y = z) := fun z => sub_eq_zero
        simp only [this, Finset.sum_ite_eq, mem_univ, ite_true]
        ring

/-- The pointwise inequality behind `norm_sum_mul_mul_mul_le`:
`x y z ≤ D^(3-q) ((q-2)/q x^q + y^q/q + z^q/q)` for `0 ≤ x ≤ D`. -/
theorem mul_mul_le_rpow_young {x y z D q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hxD : x ≤ D)
    (hq : 2 < q) (hq3 : q ≤ 3) :
    x * y * z ≤ D ^ (3 - q) * ((q - 2) / q * x ^ q + 1 / q * y ^ q + 1 / q * z ^ q) := by
  have hq0 : 0 < q := by linarith
  have hsplit : x = x ^ (3 - q) * x ^ (q - 2) := by
    rw [← Real.rpow_add' hx (by linarith), show 3 - q + (q - 2) = 1 by ring, Real.rpow_one]
  have hamgm : x ^ (q - 2) * y * z ≤ (q - 2) / q * x ^ q + 1 / q * y ^ q + 1 / q * z ^ q := by
    have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := (q - 2) / q) (w₂ := 1 / q)
      (w₃ := 1 / q) (p₁ := x ^ q) (p₂ := y ^ q) (p₃ := z ^ q) (div_nonneg (by linarith) hq0.le)
      (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by field_simp; ring)
    rwa [← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hz,
      show q * ((q - 2) / q) = q - 2 by field_simp, show q * (1 / q) = 1 by field_simp,
      Real.rpow_one, Real.rpow_one] at h
  calc x * y * z = x ^ (3 - q) * (x ^ (q - 2) * y * z) := by
        conv_lhs => rw [hsplit]
        ring
    _ ≤ D ^ (3 - q) * ((q - 2) / q * x ^ q + 1 / q * y ^ q + 1 / q * z ^ q) := by
        apply mul_le_mul (Real.rpow_le_rpow hx hxD (by linarith)) hamgm
          (by positivity) (Real.rpow_nonneg (hx.trans hxD) _)

/-- The Hölder bound for the error terms of the transference argument: if `‖X i‖ ≤ D`,
`‖w i‖ ≤ 1` and the `q`-th power sums of `X`, `Y`, `Z` are at most `B` (`2 < q ≤ 3`), then
`‖∑ X Y Z w‖ ≤ D^(3-q) B`. -/
theorem norm_sum_mul_mul_mul_le {ι : Type*} (s : Finset ι) (X Y Z w : ι → ℂ)
    {q D B : ℝ} (hq : 2 < q) (hq3 : q ≤ 3) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1)
    (hXD : ∀ i ∈ s, ‖X i‖ ≤ D) (hX : ∑ i ∈ s, ‖X i‖ ^ q ≤ B)
    (hY : ∑ i ∈ s, ‖Y i‖ ^ q ≤ B) (hZ : ∑ i ∈ s, ‖Z i‖ ^ q ≤ B) (hD : 0 ≤ D) :
    ‖∑ i ∈ s, X i * Y i * Z i * w i‖ ≤ D ^ (3 - q) * B := by
  have hq0 : 0 < q := by linarith
  calc ‖∑ i ∈ s, X i * Y i * Z i * w i‖ ≤ ∑ i ∈ s, ‖X i * Y i * Z i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, D ^ (3 - q) * ((q - 2) / q * ‖X i‖ ^ q + 1 / q * ‖Y i‖ ^ q +
          1 / q * ‖Z i‖ ^ q) := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖X i‖ * ‖Y i‖ * ‖Z i‖ * ‖w i‖ ≤ ‖X i‖ * ‖Y i‖ * ‖Z i‖ * 1 :=
              mul_le_mul_of_nonneg_left (hw i hi) (by positivity)
          _ ≤ _ := by
              rw [mul_one]
              exact mul_mul_le_rpow_young (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hXD i hi)
                hq hq3
    _ = D ^ (3 - q) * ((q - 2) / q * ∑ i ∈ s, ‖X i‖ ^ q + 1 / q * ∑ i ∈ s, ‖Y i‖ ^ q +
          1 / q * ∑ i ∈ s, ‖Z i‖ ^ q) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ D ^ (3 - q) * ((q - 2) / q * B + 1 / q * B + 1 / q * B) := by
        have : 0 ≤ (q - 2) / q := div_nonneg (by linarith) hq0.le
        gcongr
    _ = D ^ (3 - q) * B := by
        congr 1; field_simp; ring


section Embed

/-- The function on `ZMod p` that carries `f j` at the residue of every `j ∈ [1, M]` (the values
add up if two such `j` have the same residue, which does not happen for `M < p`). -/
noncomputable def embedIcc (p M : ℕ) (f : ℕ → ℝ) (x : ZMod p) : ℝ :=
  ∑ j ∈ Icc 1 M, if (j : ZMod p) = x then f j else 0

omit [NeZero p] in
theorem zmod_natCast_eq_iff_of_lt {i j : ℕ} (hi : i < p) (hj : j < p) :
    (i : ZMod p) = j ↔ i = j := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  · rintro rfl; rfl

/-- The Fourier coefficients of an embedded function are the exponential sums over `[1, M]`. -/
theorem rdft_embedIcc (M : ℕ) (f : ℕ → ℝ) (γ : ZMod p) :
    rdft (embedIcc p M f) γ = ∑ j ∈ Icc 1 M, (f j : ℂ) * stdAddChar (-((j : ZMod p) * γ)) := by
  classical
  simp only [rdft, embedIcc]
  push_cast
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, Finset.sum_mul, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp

omit [NeZero p] in
theorem embedIcc_natCast {M : ℕ} (hM : M < p) (f : ℕ → ℝ) {j : ℕ} (hj : j ∈ Icc 1 M) :
    embedIcc p M f j = f j := by
  classical
  have hjp : j < p := lt_of_le_of_lt (mem_Icc.1 hj).2 hM
  rw [embedIcc, Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    have hip : i < p := lt_of_le_of_lt (mem_Icc.1 hi).2 hM
    simp [zmod_natCast_eq_iff_of_lt hip hjp, hij]
  · intro h; exact absurd hj h

omit [NeZero p] in
theorem embedIcc_nonneg {M : ℕ} {f : ℕ → ℝ} (hf : ∀ j ∈ Icc 1 M, 0 ≤ f j) (x : ZMod p) :
    0 ≤ embedIcc p M f x :=
  sum_nonneg fun j hj => by split_ifs <;> simp [hf j hj]

omit [NeZero p] in
theorem embedIcc_mono {M : ℕ} {f g : ℕ → ℝ} (hfg : ∀ j ∈ Icc 1 M, f j ≤ g j) (x : ZMod p) :
    embedIcc p M f x ≤ embedIcc p M g x :=
  sum_le_sum fun j hj => by split_ifs <;> simp [hfg j hj]

omit [NeZero p] in
theorem embedIcc_comp_le {M : ℕ} (hM : M < p) {G : ZMod p → ℝ} (hG : ∀ x, 0 ≤ G x) (x : ZMod p) :
    embedIcc p M (fun j => G j) x ≤ G x := by
  classical
  by_cases h : ∃ j ∈ Icc 1 M, (j : ZMod p) = x
  · obtain ⟨j, hj, rfl⟩ := h
    rw [embedIcc_natCast hM _ hj]
  · push Not at h
    rw [embedIcc, Finset.sum_eq_zero fun j hj => by simp [h j hj]]
    exact hG x

omit [NeZero p] in
theorem natCast_eq_sub_sub_iff {M J j₁ j₂ j₃ : ℕ} (hp : 3 * M < p) (hJ : J < p)
    (h₁ : j₁ ∈ Icc 1 M) (h₂ : j₂ ∈ Icc 1 M) (h₃ : j₃ ∈ Icc 1 M) :
    (j₃ : ZMod p) = (J : ZMod p) - j₁ - j₂ ↔ j₁ + j₂ + j₃ = J := by
  rw [← zmod_natCast_eq_iff_of_lt (p := p) _ hJ]
  · constructor
    · intro h; push_cast; rw [h]; ring
    · intro h; rw [← h]; push_cast; ring
  · simp only [mem_Icc] at h₁ h₂ h₃
    omega

theorem sum_embedIcc_mul (M : ℕ) (f : ℕ → ℝ) (G : ZMod p → ℝ) :
    ∑ x, embedIcc p M f x * G x = ∑ j ∈ Icc 1 M, f j * G j := by
  classical
  simp only [embedIcc, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- For `3 M < p` and `J < p`, the triple convolution of embedded functions in `ZMod p` counts
the representations `j₁ + j₂ + j₃ = J` in `ℕ`. -/
theorem tripleConv_embedIcc {M J : ℕ} (hp : 3 * M < p) (hJ : J < p) (f₁ f₂ f₃ : ℕ → ℝ) :
    tripleConv (embedIcc p M f₁) (embedIcc p M f₂) (embedIcc p M f₃) J =
      conv3 f₁ f₂ f₃ M J := by
  classical
  calc tripleConv (embedIcc p M f₁) (embedIcc p M f₂) (embedIcc p M f₃) J
      = ∑ j₁ ∈ Icc 1 M, ∑ j₂ ∈ Icc 1 M,
          f₁ j₁ * (f₂ j₂ * embedIcc p M f₃ ((J : ZMod p) - j₁ - j₂)) := by
        simp only [tripleConv, mul_assoc, ← Finset.mul_sum]
        rw [sum_embedIcc_mul]
        refine sum_congr rfl fun j₁ _ => ?_
        rw [sum_embedIcc_mul]
    _ = conv3 f₁ f₂ f₃ M J := by
        unfold conv3
        refine sum_congr rfl fun j₁ h₁ => sum_congr rfl fun j₂ h₂ => ?_
        rw [embedIcc, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun j₃ h₃ => ?_
        simp only [natCast_eq_sub_sub_iff hp hJ h₁ h₂ h₃]
        split_ifs <;> ring

/-- The exponential sum `expSum f M (γ / p)` is the exponential sum over `[1, M]` with the
character of `ZMod p`. -/
theorem expSum_div_eq_sum_stdAddChar (f : ℕ → ℝ) (M γ : ℕ) :
    expSum f M ((γ : ℝ) / p) =
      ∑ j ∈ Icc 1 M, (f j : ℂ) * stdAddChar (-((j : ZMod p) * (γ : ZMod p))) := by
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have h : -((j : ZMod p) * (γ : ZMod p)) = ((-((j : ℤ) * γ) : ℤ) : ZMod p) := by push_cast; ring
  rw [h, stdAddChar_coe, ePhase]
  congr 1
  push_cast
  ring

/-- A sum over `ZMod p` is the sum over the residues `0 ≤ γ < p`. -/
theorem sum_zmod_eq_sum_range {E : Type*} [AddCommMonoid E] (φ : ZMod p → E) :
    ∑ γ : ZMod p, φ γ = ∑ γ ∈ range p, φ γ := by
  refine (Finset.sum_nbij' (fun γ : ℕ => (γ : ZMod p)) ZMod.val (fun _ _ => mem_univ _)
    (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun γ hγ => ZMod.val_natCast_of_lt (mem_range.1 hγ))
    (fun x _ => ZMod.natCast_zmod_val x) fun _ _ => rfl).symm

end Embed

end TopComb.NumberTheory.ThreePrimeWindows
