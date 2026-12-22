module

public import NerveArcs.BoundaryCover
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real Fourier coordinates on `ℤ/k`

The real vector space `{q : ℤ/k → ℝ | ∑ q = 0}` has dimension `k - 1`. Its Fourier coordinates
are the `⌊(k - 1)/2⌋` complex modes `q̂_j = ∑ q_l ζ^{-jl}`, `1 ≤ j < k/2` (`ζ = e^{2πi/k}`), and for
even `k` the real mode `∑ q_l (-1)^l`. `fourier` collects them in `(Fin nC → ℂ) × (Fin nS → ℝ)`,
`eq_zero_of_fourier_eq_zero` shows that they determine a vector of sum zero, and
`exists_fourier_eq` that every value is attained. The cyclic shift of `ℤ/k` multiplies the mode
`j` by `ζ^{-j}`; this is the rotation used for the boundary of `N(n, k)` (Remark 3.7 of
arXiv:1410.4336).
-/

@[expose] public section

noncomputable section

open Finset Complex ComplexConjugate Real

namespace NerveArcs.BdFourier

variable {k : ℕ} [NeZero k]

/-- The number of complex modes, `⌊(k - 1)/2⌋`. -/
def nC (k : ℕ) : ℕ := (k - 1) / 2

/-- The number of real modes: `1` for even `k`, `0` for odd `k`. -/
def nS (k : ℕ) : ℕ := (k + 1) % 2

/-- The character `l ↦ ζ^{-jl}` of `ℤ/k`. -/
def chr (k : ℕ) [NeZero k] (j : ℕ) (l : ZMod k) : ℂ := ZMod.stdAddChar (-(l * (j : ZMod k)))

/-- The complex mode `q̂_j = ∑ q_l ζ^{-jl}`. -/
def mode (q : ZMod k → ℝ) (j : ℕ) : ℂ := ∑ l, (q l : ℂ) * chr k j l

/-- The real mode `∑ q_l (-1)^l`. -/
def smode (q : ZMod k → ℝ) : ℝ := ∑ l, q l * (-1) ^ l.val

/-- The Fourier coordinates of `q`. -/
def fourier : (ZMod k → ℝ) →ₗ[ℝ] (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ) where
  toFun q := (fun j => mode q (j.val + 1), fun _ => smode q)
  map_add' q q' := by
    ext j
    · simp only [mode, Pi.add_apply, ofReal_add, add_mul, sum_add_distrib, Prod.fst_add]
    · simp only [smode, Pi.add_apply, add_mul, sum_add_distrib, Prod.snd_add]
  map_smul' c q := by
    ext j
    · simp only [mode, Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, Prod.smul_fst,
        Complex.real_smul, mul_sum, mul_assoc]
    · simp only [smode, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd, mul_sum,
        mul_assoc]

theorem fourier_apply (q : ZMod k → ℝ) :
    fourier q = (fun j => mode q (j.val + 1), fun _ => smode q) := rfl

theorem chr_sum_eq_zero {j : ℕ} (hj : (j : ZMod k) ≠ 0) : ∑ l, chr k j l = 0 := by
  have hψ : (ZMod.stdAddChar (N := k)).mulShift (-(j : ZMod k)) ≠ 1 :=
    (ZMod.isPrimitive_stdAddChar k) (a := -(j : ZMod k)) (neg_ne_zero.2 hj)
  have := AddChar.sum_eq_zero_of_ne_one hψ
  rw [← this]
  refine sum_congr rfl fun l _ => ?_
  rw [chr, AddChar.mulShift_apply]
  ring_nf

/-- The modes `1 ≤ j < k` of a constant vanish. -/
theorem mode_const {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (c : ℝ) :
    mode (fun _ : ZMod k => c) j = 0 := by
  have hj : (j : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [mode, ← mul_sum, chr_sum_eq_zero hj, mul_zero]

theorem chr_half {j : ℕ} (hj : 2 * j = k) (l : ZMod k) : chr k j l = (-1) ^ l.val := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [chr, show -(l * (j : ZMod k)) = (((-(l.val * j : ℕ) : ℤ)) : ZMod k) by
    push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
  have hk2 : (k : ℂ) = 2 * j := by exact_mod_cast hj.symm
  have hj0 : (j : ℂ) ≠ 0 := by
    intro h0
    apply hk
    rw [hk2, h0, mul_zero]
  rw [show (2 * π * I * ((-(l.val * j : ℕ) : ℤ) : ℂ) / k) = (l.val : ℂ) * (-(π * I)) by
    rw [hk2]; push_cast; field_simp]
  rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem smode_const (hk : Even k) (c : ℝ) : smode (fun _ : ZMod k => c) = 0 := by
  obtain ⟨j, hj⟩ := hk
  have hj1 : 1 ≤ j := by have := NeZero.ne k; omega
  have := mode_const (k := k) (j := j) hj1 (by omega) c
  rw [mode] at this
  simp only [chr_half (by omega : 2 * j = k)] at this
  rw [smode]
  have h2 : ((∑ l : ZMod k, c * (-1 : ℝ) ^ l.val : ℝ) : ℂ) = 0 := by
    rw [← this]; push_cast; rfl
  exact_mod_cast h2

theorem fourier_const (c : ℝ) : fourier (fun _ : ZMod k => c) = 0 := by
  rw [fourier_apply]
  ext j
  · exact mode_const (by omega) (by have := j.isLt; simp only [nC] at this; omega) c
  · have : Even k := by
      have := j.isLt
      simp only [nS] at this
      exact Nat.even_iff.2 (by omega)
    exact smode_const this c

theorem chr_conj {a b : ℕ} (hab : a + b = k) (l : ZMod k) : chr k a l = conj (chr k b l) := by
  have hb : (b : ZMod k) = -(a : ZMod k) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, hab, ZMod.natCast_self]
  rw [chr, chr, hb, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]
  ring_nf

/-- **The Fourier coordinates determine a vector of sum zero.** -/
theorem eq_zero_of_fourier_eq_zero (hk : 2 ≤ k) {q : ZMod k → ℝ} (hsum : ∑ l, q l = 0)
    (hq : fourier q = 0) : q = 0 := by
  set Q : ZMod k → ℂ := fun l => (q l : ℂ)
  have hdft : ∀ j : ZMod k, ZMod.dft Q j = mode q j.val := by
    intro j
    rw [ZMod.dft_apply, mode]
    refine sum_congr rfl fun l _ => ?_
    rw [chr, ZMod.natCast_zmod_val, smul_eq_mul, mul_comm]
  have hmode : ∀ a : ℕ, 1 ≤ a → 2 * a < k → mode q a = 0 := by
    intro a ha1 ha2
    have := congrArg (fun y => y.1 ⟨a - 1, by simp only [nC]; omega⟩) hq
    simpa [fourier_apply, Nat.sub_add_cancel ha1] using this
  have hzero : ZMod.dft Q = 0 := by
    funext j
    rw [hdft, Pi.zero_apply]
    set a := j.val with ha
    have hak : a < k := ZMod.val_lt j
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0, mode]
      simp only [chr, Nat.cast_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
      exact_mod_cast hsum
    rcases lt_trichotomy (2 * a) k with hlt | heq | hgt
    · exact hmode a hpos hlt
    · have hs : smode q = 0 := by
        have := congrArg (fun y => y.2 ⟨0, by simp only [nS]; omega⟩) hq
        simpa [fourier_apply] using this
      rw [mode]
      simp only [chr_half heq]
      rw [smode] at hs
      have : ((∑ l : ZMod k, q l * (-1 : ℝ) ^ l.val : ℝ) : ℂ) = 0 := by rw [hs]; simp
      rw [← this]
      push_cast
      rfl
    · have hb := hmode (k - a) (by omega) (by omega)
      rw [mode]
      simp only [chr_conj (show a + (k - a) = k by omega)]
      rw [mode] at hb
      have : conj (∑ l, (q l : ℂ) * chr k (k - a) l) = 0 := by rw [hb, map_zero]
      rw [← this, map_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [map_mul, conj_ofReal]
  have hQ : Q = 0 := (LinearEquiv.map_eq_zero_iff ZMod.dft).1 hzero
  funext l
  have := congrFun hQ l
  simpa [Q] using this

/-- The sum of the entries. -/
def sumL (k : ℕ) [NeZero k] : (ZMod k → ℝ) →ₗ[ℝ] ℝ where
  toFun q := ∑ l, q l
  map_add' q q' := by simp [sum_add_distrib]
  map_smul' c q := by simp [mul_sum]

/-- The vectors of sum zero. -/
def sumZero (k : ℕ) [NeZero k] : Submodule ℝ (ZMod k → ℝ) :=
  LinearMap.ker (sumL k)

theorem mem_sumZero {q : ZMod k → ℝ} : q ∈ sumZero k ↔ ∑ l, q l = 0 :=
  LinearMap.mem_ker

theorem finrank_sumZero : Module.finrank ℝ (sumZero k) = k - 1 := by
  have hsurj : Function.Surjective (sumL k) := by
    intro c
    refine ⟨fun l => if l = 0 then c else 0, ?_⟩
    simp [sumL]
  have := LinearMap.finrank_range_add_finrank_ker (sumL k)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, ZMod.card] at this
  rw [sumZero]
  omega

omit [NeZero k] in
theorem finrank_modes (hk : 1 ≤ k) :
    Module.finrank ℝ ((Fin (nC k) → ℂ) × (Fin (nS k) → ℝ)) = k - 1 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
  simp only [Complex.finrank_real_complex, sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  unfold nC nS
  omega

/-- **Every value of the Fourier coordinates is attained by a vector of sum zero.** -/
theorem exists_fourier_eq (hk : 2 ≤ k) (y : (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ)) :
    ∃ q : ZMod k → ℝ, ∑ l, q l = 0 ∧ fourier q = y := by
  set f := fourier.domRestrict (sumZero k)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rw [LinearMap.mem_ker] at hq
    exact Subtype.ext (eq_zero_of_fourier_eq_zero hk (mem_sumZero.1 q.2) hq)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_sumZero, finrank_modes (by omega)])).1 hinj
  obtain ⟨q, hq⟩ := hsurj y
  exact ⟨q.1, mem_sumZero.1 q.2, hq⟩

end NerveArcs.BdFourier
