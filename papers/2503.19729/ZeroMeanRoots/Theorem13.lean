module

public import ZeroMeanRoots.Defs
public import TopComb.Nerve.Circular.Shift
public import TopComb.Convex.LimitCombination
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# Sign changes on sets of small diameter (Theorem 1.3)

Theorem 1.3 of arXiv:2503.19729, for linear actions: if `γ : S¹ → ℝ^{2d}` is equivariant for the
rotation of `S¹` by `1/p` and a linear map `T` with `T^p = 1` whose only fixed vector is `0`,
then some finite set `A ⊆ S¹` of diameter at most `d/(2d+1)` has the origin in the convex hull of
`γ(A)` (`theorem_1_3_convexHull_rep`, for representations of `ℤ/p` on spaces of dimension at most
`2d + 1`), so every `⟨a, γ⟩` changes sign on `A` (`theorem_1_3`). The application to
trigonometric polynomials with frequencies in a set `S` of `d` positive integers is
`theorem_1_3_trigPoly`.

The proof samples the circle at `N = p(2d+1)M` evenly spaced points. For `k = dpM + 1` the clique
complex `N̄(N, k)` of sets of samples at pairwise cyclic distance at most `k` is homotopy
equivalent to `S^{2d+1}`, the shift by `N/p` acts on it, and the affine extension of the vertex
map `i ↦ γ(i/N)` is equivariant, so it has a zero by Volovikov's theorem
(`TopComb.Nerve.Circular.exists_mem_cliqueComplex_zero_mem_convexHull`). Its support has diameter
at most `k/N = d/(2d+1) + 1/N`, and compactness (`TopComb.exists_finset_diam_le_of_forall_lt`)
gives the bound `d/(2d+1)` as `M → ∞`.
-/

noncomputable section

open Module Real Set
open Fin.NatCast

namespace ZeroMeanRoots

/-! ### Evenly spaced points of the circle -/

/-- The point `i/N` of `S¹`. -/
def cliqueSamplePoint (N : ℕ) [NeZero N] (i : Fin N) : S1 := ZMod.toAddCircle ((i.val : ℕ) : ZMod N)

theorem cliqueSamplePoint_eq {N : ℕ} [NeZero N] (i : Fin N) :
    cliqueSamplePoint N i = (((i.val : ℝ) / N : ℝ) : S1) :=
  ZMod.toAddCircle_natCast _

theorem cliqueSamplePoint_add {N : ℕ} [NeZero N] (i j : Fin N) :
    cliqueSamplePoint N (i + j) = cliqueSamplePoint N i + cliqueSamplePoint N j := by
  rw [cliqueSamplePoint, cliqueSamplePoint, cliqueSamplePoint, ← map_add, Fin.val_add,
    ZMod.natCast_mod, Nat.cast_add]

/-- `dist (i/N) (j/N) ≤ (j − i mod N)/N` on the circle of circumference one. -/
theorem dist_cliqueSamplePoint_le {N : ℕ} [NeZero N] (i j : Fin N) :
    dist (cliqueSamplePoint N i) (cliqueSamplePoint N j) ≤ (j - i).val / N := by
  have hj : cliqueSamplePoint N j = cliqueSamplePoint N (j - i) + cliqueSamplePoint N i := by
    rw [← cliqueSamplePoint_add, sub_add_cancel]
  rw [dist_eq_norm, hj, sub_add_cancel_right, norm_neg, cliqueSamplePoint_eq]
  refine (QuotientAddGroup.norm_mk_le_norm).trans_eq ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-! ### Sign changes from the convex hull -/

/-- If the origin lies in the convex hull of `γ(A)`, every linear functional of `γ` changes sign
on `A`. -/
theorem changesSign_linear_of_zero_mem_convexHull {X E : Type*} [AddCommGroup E] [Module ℝ E]
    {γ : X → E} {A : Set X} (h : (0 : E) ∈ convexHull ℝ (γ '' A)) (ℓ : E →ₗ[ℝ] ℝ) :
    ChangesSign (fun x => ℓ (γ x)) A := by
  by_contra hc
  simp only [ChangesSign, not_exists, not_and, not_le] at hc
  by_cases hx : ∃ x ∈ A, 0 ≤ ℓ (γ x)
  · obtain ⟨x, hxA, hx0⟩ := hx
    have hsub : convexHull ℝ (γ '' A) ⊆ ℓ ⁻¹' Ioi 0 :=
      convexHull_min (by rintro _ ⟨y, hy, rfl⟩; exact hc x hxA y hy hx0)
        ((convex_Ioi 0).linear_preimage ℓ)
    simpa using hsub h
  · push Not at hx
    have hsub : convexHull ℝ (γ '' A) ⊆ ℓ ⁻¹' Iio 0 :=
      convexHull_min (by rintro _ ⟨y, hy, rfl⟩; exact hx y hy) ((convex_Iio 0).linear_preimage ℓ)
    simpa using hsub h

/-! ### The theorem for representations -/

theorem exists_cliqueSample_size (d p : ℕ) (hp : 2 ≤ p) {r : ℝ} (hr : (d : ℝ) / (2 * d + 1) < r) :
    ∃ M : ℕ, 2 * d + 3 < p * M ∧
      ((d * p * M + 1 : ℕ) : ℝ) / ((p * ((2 * d + 1) * M) : ℕ) : ℝ) ≤ r := by
  set r₀ : ℝ := (d : ℝ) / (2 * d + 1)
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / (r - r₀) + (2 * d + 3))
  have hrr : 0 < r - r₀ := sub_pos.2 hr
  have hM1 : (2 * d + 3 : ℝ) < M := by
    have : 0 < 1 / (r - r₀) := by positivity
    linarith
  have hM1' : 2 * d + 3 < M := by exact_mod_cast hM1
  refine ⟨M, by nlinarith, ?_⟩
  have hMpos : (0 : ℝ) < M := by linarith
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hN : (0 : ℝ) < p * ((2 * d + 1) * M) := by positivity
  have hkN : ((d * p * M + 1 : ℕ) : ℝ) / ((p * ((2 * d + 1) * M) : ℕ) : ℝ) =
      r₀ + 1 / (p * ((2 * d + 1) * M)) := by
    simp only [r₀]
    push_cast
    field_simp
  rw [hkN]
  have h1 : 1 / ((p : ℝ) * ((2 * d + 1) * M)) ≤ 1 / M :=
    one_div_le_one_div_of_le hMpos (by
      have h1 : (1 : ℝ) ≤ p * (2 * d + 1) := by nlinarith
      calc (M : ℝ) = 1 * M := (one_mul _).symm
        _ ≤ (p * (2 * d + 1)) * M := by gcongr
        _ = p * ((2 * d + 1) * M) := by ring)
  have h2 : 1 / (M : ℝ) ≤ r - r₀ := by
    rw [div_le_iff₀ hMpos]
    have : 1 / (r - r₀) ≤ M := by linarith
    rw [div_le_iff₀ hrr] at this
    linarith
  linarith

/-- **Theorem 1.3 of arXiv:2503.19729, convex hull form, for representations.** Let `p` be prime,
let `ρ` be a linear representation of `ℤ/p` on a real vector space `E` of dimension at most
`2d + 1` without nonzero fixed vectors, and let `γ : S¹ → E` be continuous with
`γ(t + 1/p) = ρ(1) γ(t)`. Then some finite set `A ⊆ S¹` of diameter at most `d/(2d+1)` has the
origin in the convex hull of `γ(A)`. -/
theorem theorem_1_3_convexHull_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p d : ℕ} [Fact p.Prime] (hE : finrank ℝ E ≤ 2 * d + 1)
    (ρ : Representation ℝ (Multiplicative (ZMod p)) E) (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (γ : C(S1, E)) (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = ρ (Multiplicative.ofAdd 1) (γ t)) :
    ∃ A : Finset S1, Metric.diam (A : Set S1) ≤ d / (2 * d + 1) ∧
      (0 : E) ∈ convexHull ℝ (γ '' A) := by
  have hp := (Fact.out : p.Prime)
  refine TopComb.exists_finset_diam_le_of_forall_lt γ.continuous (by positivity) fun r hr => ?_
  obtain ⟨M, hM, hkr⟩ := exists_cliqueSample_size d p hp.two_le hr
  set m := (2 * d + 1) * M with hm
  set k := d * p * M + 1 with hk
  have hM0 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  have : NeZero m := ⟨by positivity⟩
  have h : 2 * k < p * m := by
    have e1 : 2 * k = 2 * (d * p * M) + 2 := by rw [hk]; ring
    have e2 : p * m = 2 * (d * p * M) + p * M := by rw [hm]; ring
    rw [e1, e2]
    exact Nat.add_lt_add_left (by omega) _
  have h₁ : d * (p * m) < k * (2 * d + 1) := by
    have e1 : d * (p * m) = d * p * M * (2 * d + 1) := by rw [hm]; ring
    have e2 : k * (2 * d + 1) = d * p * M * (2 * d + 1) + (2 * d + 1) := by rw [hk]; ring
    rw [e1, e2]
    exact Nat.lt_add_of_pos_right (by omega)
  have h₂ : k * (2 * d + 3) < (d + 1) * (p * m) := by
    have e1 : k * (2 * d + 3) = d * p * M * (2 * d + 3) + (2 * d + 3) := by rw [hk]; ring
    have e2 : (d + 1) * (p * m) = d * p * M * (2 * d + 3) + p * M := by rw [hm]; ring
    rw [e1, e2]
    exact Nat.add_lt_add_left hM _
  have hmN : ((m : ℕ) : Fin (p * m)).val = m := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (NeZero.ne m)) hp.one_lt
  have hF : ∀ i : Fin (p * m), γ (cliqueSamplePoint (p * m) (i + m)) =
      ρ (Multiplicative.ofAdd 1) (γ (cliqueSamplePoint (p * m) i)) := by
    intro i
    rw [cliqueSamplePoint_add, ← hγ]
    congr 2
    rw [cliqueSamplePoint_eq, hmN]
    congr 1
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    push_cast
    field_simp
  obtain ⟨s, hs, h0⟩ := TopComb.Nerve.Circular.exists_mem_cliqueComplex_zero_mem_convexHull h
    h₁ h₂ (by omega) ρ hfix (fun i => γ (cliqueSamplePoint (p * m) i)) hF
  refine ⟨cliqueSamplePoint (p * m) '' s, ?_, by rwa [Set.image_image]⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have hkN : (k : ℝ) / ((p * m : ℕ) : ℝ) ≤ r := hkr
  have hNpos : (0 : ℝ) < ((p * m : ℕ) : ℝ) := by
    have := NeZero.ne (p * m)
    positivity
  rcases (TopComb.Nerve.Circular.mem_cliqueComplex.1 hs).2 i hi j hj with hij | hij
  · refine (dist_cliqueSamplePoint_le i j).trans (le_trans ?_ hkN)
    gcongr
  · rw [dist_comm]
    refine (dist_cliqueSamplePoint_le j i).trans (le_trans ?_ hkN)
    gcongr

/-! ### Linear maps of order `p` -/

/-- The representation `a ↦ T^a` of `ℤ/p` given by a linear map `T` with `T^p = 1`. -/
def cyclicPowRepresentation {p : ℕ} [NeZero p] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : T ^ p = 1) : Representation ℝ (Multiplicative (ZMod p)) E where
  toFun g := ((T ^ g.toAdd.val : E →L[ℝ] E) : E →ₗ[ℝ] E)
  map_one' := by simp
  map_mul' g h := by
    have hmod : ∀ n : ℕ, T ^ (n % p) = T ^ n := fun n => by
      conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hT, one_pow, mul_one]
    rw [← ContinuousLinearMap.toLinearMap_mul, ← pow_add, toAdd_mul, ZMod.val_add, hmod]

theorem cyclicPowRepresentation_apply {p : ℕ} [NeZero p] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : T ^ p = 1) (g : Multiplicative (ZMod p)) (v : E) :
    cyclicPowRepresentation T hT g v = (T ^ g.toAdd.val) v := rfl

/-- **Theorem 1.3 of arXiv:2503.19729, convex hull form**, for a linear map `T` of `ℝ^{2d}` with
`T^p = 1` whose only fixed vector is `0`, and `γ(t + 1/p) = T γ(t)`. -/
theorem theorem_1_3_convexHull {p d : ℕ} [Fact p.Prime] (T : V (2 * d) →L[ℝ] V (2 * d))
    (hT : T ^ p = 1) (hfix : ∀ v, T v = v → v = 0) (γ : C(S1, V (2 * d)))
    (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = T (γ t)) :
    ∃ A : Finset S1, Metric.diam (A : Set S1) ≤ d / (2 * d + 1) ∧
      (0 : V (2 * d)) ∈ convexHull ℝ (γ '' A) := by
  have hp := (Fact.out : p.Prime)
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : ∀ v, cyclicPowRepresentation T hT (Multiplicative.ofAdd 1) v = T v := fun v => by
    rw [cyclicPowRepresentation_apply, toAdd_ofAdd, ZMod.val_one, pow_one]
  refine theorem_1_3_convexHull_rep (by simp) (cyclicPowRepresentation T hT)
    (fun v hv => hfix v ((h1 v).symm.trans (hv _))) γ fun t => ?_
  rw [hγ, h1]

/-- **Theorem 1.3 of arXiv:2503.19729**, for linear actions. Let `γ : S¹ → ℝ^{2d}` be continuous
and equivariant for the rotation of `S¹` by `1/p` (`p` prime) and a linear map `T` with
`T^p = 1` whose only fixed vector is `0`. Then there is a finite set `A ⊆ S¹` of diameter at most
`d/(2d+1)` on which every `f_a = ⟨a, γ⟩` changes sign. -/
theorem theorem_1_3 {p d : ℕ} [Fact p.Prime] (T : V (2 * d) →L[ℝ] V (2 * d)) (hT : T ^ p = 1)
    (hfix : ∀ v, T v = v → v = 0) (γ : C(S1, V (2 * d)))
    (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = T (γ t)) :
    ∃ A : Set S1, A.Finite ∧ Metric.diam A ≤ d / (2 * d + 1) ∧
      ∀ a : V (2 * d), ChangesSign (fun t => inner ℝ a (γ t)) A := by
  obtain ⟨A, hA, h0⟩ := theorem_1_3_convexHull T hT hfix γ hγ
  exact ⟨A, A.finite_toSet, hA, fun a =>
    changesSign_linear_of_zero_mem_convexHull h0 (innerₛₗ ℝ a)⟩

/-! ### Trigonometric polynomials with frequencies in `S` -/

/-- The curve `t ↦ (e^{2πikt})_{k ∈ S}` in `ℂ^S`, whose real and imaginary parts are the
coordinates `(cos 2πkt, sin 2πkt)_{k ∈ S}`. -/
def spectrumCurve (S : Finset ℕ) : C(S1, S → ℂ) :=
  ⟨fun t k => fourier (k : ℤ) t, continuous_pi fun k => (fourier (k : ℤ)).continuous⟩

/-- The action of `ℤ/p` on `ℂ^S` by which `a` multiplies the `k`-th coordinate by
`e^{2πi k a/p}`, the rotation of the `k`-th plane by `2πka/p`. -/
def spectrumRepresentation (S : Finset ℕ) (p : ℕ) [NeZero p] :
    Representation ℝ (Multiplicative (ZMod p)) (S → ℂ) where
  toFun g :=
    { toFun := fun v k => ZMod.stdAddChar ((k : ℕ) * g.toAdd : ZMod p) * v k
      map_add' := fun v w => by ext k; simp [mul_add]
      map_smul' := fun c v => by ext k; simp [mul_left_comm] }
  map_one' := by ext v k; simp
  map_mul' g h := by
    ext v k
    simp [mul_add, AddChar.map_add_eq_mul, mul_assoc]

theorem spectrumCurve_add (S : Finset ℕ) (p : ℕ) [NeZero p] (t : S1) :
    spectrumCurve S (t + ((1 / p : ℝ) : S1)) =
      spectrumRepresentation S p (Multiplicative.ofAdd 1) (spectrumCurve S t) := by
  ext k
  change fourier (k : ℤ) (t + ((1 / p : ℝ) : S1)) =
    ZMod.stdAddChar ((k : ℕ) * 1 : ZMod p) * fourier (k : ℤ) t
  rw [fourier_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm,
    mul_one, ← fourier_apply, fourier_coe_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 2
  push_cast
  ring

theorem spectrumRepresentation_fix {S : Finset ℕ} {p : ℕ} [Fact p.Prime]
    (hS : ∀ k ∈ S, 0 < k ∧ k < p)
    (v : S → ℂ) (hv : ∀ g, spectrumRepresentation S p g v = v) : v = 0 := by
  have hp := (Fact.out : p.Prime)
  ext k
  have h := congrFun (hv (Multiplicative.ofAdd 1)) k
  change ZMod.stdAddChar ((k : ℕ) * 1 : ZMod p) * v k = v k at h
  by_contra hk
  have hone : ZMod.stdAddChar ((k : ℕ) : ZMod p) = 1 := by
    rw [mul_one] at h
    exact (mul_left_eq_self₀.1 h).resolve_right (by simpa using hk)
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hone
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).1 (ZMod.injective_stdAddChar hone)
  obtain ⟨hk0, hkp⟩ := hS k k.2
  exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le.2 hkp)

/-- **The application of Theorem 1.3 of arXiv:2503.19729 to trigonometric polynomials.** For a
set `S` of `d` positive integers there is a finite set `A ⊆ S¹` of diameter at most `d/(2d+1)` on
which every trigonometric polynomial with frequencies in `S` changes sign. -/
theorem theorem_1_3_trigPoly (S : Finset ℕ) (hS : 0 ∉ S) :
    ∃ A : Set S1, A.Finite ∧ Metric.diam A ≤ S.card / (2 * S.card + 1) ∧
      ∀ f : S1 → ℝ, IsTrigPoly S f → ChangesSign f A := by
  obtain ⟨p, hpS, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hS' : ∀ k ∈ S, 0 < k ∧ k < p := fun k hk =>
    ⟨Nat.pos_of_ne_zero fun h => hS (h ▸ hk),
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) hpS⟩
  have hdim : finrank ℝ (S → ℂ) ≤ 2 * S.card + 1 := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    omega
  obtain ⟨A, hA, h0⟩ := theorem_1_3_convexHull_rep hdim (spectrumRepresentation S p)
    (spectrumRepresentation_fix hS') (spectrumCurve S) (spectrumCurve_add S p)
  refine ⟨A, A.finite_toSet, hA, fun f ⟨a, b, hf⟩ => ?_⟩
  let ℓ : (S → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ k : S, (a k * (v k).im + b k * (v k).re)
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]; ring_nf
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hfℓ : f = fun t => ℓ (spectrumCurve S t) := by
    funext t
    induction t using QuotientAddGroup.induction_on with
    | H t =>
    rw [hf t]
    change _ = ∑ k : S, (a k * (fourier (k : ℤ) (t : S1)).im + b k * (fourier (k : ℤ) (t : S1)).re)
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he : fourier (k : ℤ) (t : S1) = Complex.exp (((2 * π * k * t : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hfℓ]
  exact changesSign_linear_of_zero_mem_convexHull h0 ℓ

end ZeroMeanRoots
