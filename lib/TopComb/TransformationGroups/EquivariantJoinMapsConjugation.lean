module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TopComb.KTheory.LensSpaceKernelAlgebra
public import TopComb.Smooth.IsotopyPolynomial

@[expose] public section

/-!
# Divisibility by `(1 - t)ⁿ` of elements which are invariant under conjugation

The complexification of a real representation is isomorphic to its conjugate, and conjugation is the
involution `t ↦ t⁻¹` of the representation rings `ℤ[t]/(1 - tᵖ)` and `ℤ[t, t⁻¹]` of the cyclic group
of order `p` and of the circle group. If an invariant element is divisible by `(1 - t)ⁿ` and `n` is
odd, then it is divisible by `(1 - t)^{n+1}`; for the cyclic group we assume that `p` is odd. This
is the algebraic part of the first halves of Corollary VI.11.4 and of Theorem VI.11.8 of G. E.
Bredon, *Introduction to Compact Transformation Groups* (pp. 362, 366).

* `TopComb.KTheory.CyclicRepRing.charEval z`: the evaluation `t ↦ z` for a complex number `z` with
  `zᵖ = 1`, and `TopComb.KTheory.CyclicRepRing.eq_zero_of_charEval`: an element with the value zero
  for all these `z` is zero;
* `TopComb.KTheory.CyclicRepRing.conj`: the involution `t ↦ t⁻¹`, and
  `TopComb.KTheory.CyclicRepRing.conj_eq_self`: the elements with real values are invariant;
* `TopComb.KTheory.CyclicRepRing.one_sub_pow_succ_dvd`,
  `TopComb.KTheory.one_sub_T_pow_succ_dvd`: divisibility by `(1 - t)^{n+1}` for odd `n`;
* `TopComb.KTheory.one_sub_T_pow_dvd_of_substPow`: a Laurent polynomial `f(t)` is divisible by
  `(1 - t)ᵏ` if `f(t^q)` is, Lemma VI.11.7 (p. 365) for Laurent polynomials.
-/

noncomputable section

namespace TopComb.KTheory

open Polynomial

/-! ### The ring `ℤ[t]/(1 - tᵖ)` -/

namespace CyclicRepRing

variable {p : ℕ}

/-- The ring homomorphism `ℤ[t]/(1 - tᵖ) → R` with `t ↦ z`, where `zᵖ = 1`. -/
def liftPow {R : Type*} [CommRing R] (z : R) (hz : z ^ p = 1) : CyclicRepRing p →+* R :=
  Ideal.Quotient.lift _ (eval₂RingHom (Int.castRingHom R) z) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, coe_eval₂RingHom, eval₂_sub, eval₂_one, eval₂_pow, eval₂_X, hz, sub_self,
      mul_zero]

theorem liftPow_mk {R : Type*} [CommRing R] (z : R) (hz : z ^ p = 1) (f : ℤ[X]) :
    liftPow z hz (Ideal.Quotient.mk _ f) = f.eval₂ (Int.castRingHom R) z :=
  rfl

theorem liftPow_gen {R : Type*} [CommRing R] (z : R) (hz : z ^ p = 1) :
    liftPow z hz (gen p) = z := by
  rw [gen, liftPow_mk, eval₂_X]

/-- Two ring homomorphisms on `ℤ[t]/(1 - tᵖ)` which agree on `t` are equal. -/
theorem ringHom_ext {R : Type*} [CommRing R] {f g : CyclicRepRing p →+* R}
    (h : f (gen p) = g (gen p)) : f = g :=
  Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun n => by simp) h)

/-- The value of an element of `ℤ[t]/(1 - tᵖ)` at a complex number `z` with `zᵖ = 1`. -/
abbrev charEval (z : ℂ) (hz : z ^ p = 1) : CyclicRepRing p →+* ℂ := liftPow z hz

/-- **An element of `ℤ[t]/(1 - tᵖ)` whose values at all `p`-th roots of unity are zero is zero.** -/
theorem eq_zero_of_charEval [NeZero p] {a : CyclicRepRing p}
    (h : ∀ z (hz : z ^ p = 1), charEval z hz a = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : p ≠ 0 := NeZero.ne p
  have hm := monic_X_pow_sub_C (1 : ℤ) hp
  have h1 : f %ₘ (X ^ p - C 1) = 0 := by
    refine (Polynomial.map_eq_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).1
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (nthRootsFinset p (1 : ℂ))
        (fun z hz => ?_) ?_)
    · have hz' : z ^ p = 1 := (mem_nthRootsFinset (NeZero.pos p) (1 : ℂ)).1 hz
      have h2 := h z hz'
      rw [charEval, liftPow_mk, ← modByMonic_add_div f (X ^ p - C 1), eval₂_add, eval₂_mul,
        eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hz', map_one, map_one, sub_self,
        zero_mul, add_zero] at h2
      rwa [eval_map]
    · rw [(Complex.isPrimitiveRoot_exp p hp).card_nthRootsFinset]
      refine natDegree_map_le.trans_lt ?_
      exact (natDegree_modByMonic_lt _ hm fun h4 => hp (by
        rw [← natDegree_X_pow_sub_C (n := p) (1 : ℤ), h4, natDegree_one])).trans_eq
          (natDegree_X_pow_sub_C _)
  obtain ⟨g, rfl⟩ := (modByMonic_eq_zero_iff_dvd hm).1 h1
  refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨-g, ?_⟩)
  rw [C_1]
  ring

theorem gen_pow_pred_pow : (gen p ^ (p - 1)) ^ p = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, gen_pow, one_pow]

/-- **Conjugation**: the endomorphism `t ↦ t⁻¹ = t^{p-1}` of `ℤ[t]/(1 - tᵖ)`. -/
def conj : CyclicRepRing p →+* CyclicRepRing p := liftPow (gen p ^ (p - 1)) gen_pow_pred_pow

theorem conj_gen : conj (gen p) = gen p ^ (p - 1) := liftPow_gen _ _

theorem augmentation_conj (a : CyclicRepRing p) :
    augmentation p (conj a) = augmentation p a := by
  have h : (augmentation p).comp conj = augmentation p := ringHom_ext (by
    rw [RingHom.comp_apply, conj_gen, map_pow, augmentation_gen, one_pow])
  exact DFunLike.congr_fun h a

theorem charEval_conj (hp : p ≠ 0) (z : ℂ) (hz : z ^ p = 1) (a : CyclicRepRing p) :
    charEval z hz (conj a) = star (charEval z hz a) := by
  have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hp
  have h : (charEval z hz).comp conj = (starRingEnd ℂ).comp (charEval z hz) := ringHom_ext (by
    rw [RingHom.comp_apply, RingHom.comp_apply, conj_gen, map_pow, charEval, liftPow_gen]
    have h2 : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj', h1, Complex.ofReal_one, one_pow]
    have h3 : z * z ^ (p - 1) = 1 := by rw [mul_pow_sub_one hp, hz]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h3.trans h2.symm))
  exact DFunLike.congr_fun h a

/-- **An element of `ℤ[t]/(1 - tᵖ)` with real values at the `p`-th roots of unity is invariant under
conjugation.** -/
theorem conj_eq_self [NeZero p] {a : CyclicRepRing p}
    (h : ∀ z (hz : z ^ p = 1), star (charEval z hz a) = charEval z hz a) : conj a = a :=
  sub_eq_zero.1 (eq_zero_of_charEval fun z hz => by
    rw [map_sub, charEval_conj (NeZero.ne p), h, sub_self])

theorem neg_mul_pow_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) (a b : R) :
    (-a * b) ^ n = -(a ^ n * b ^ n) := by
  rw [neg_mul, hn.neg_pow, mul_pow]

/-- `p (1 - t)` is divisible by `(1 - t)²`. -/
theorem one_sub_gen_sq_dvd : (1 - gen p) ^ 2 ∣ (p : CyclicRepRing p) * (1 - gen p) := by
  have h1 : (1 - gen p) ∣ (p : CyclicRepRing p) - ∑ i ∈ Finset.range p, gen p ^ i :=
    (one_sub_gen_dvd_iff _).2 (by simp)
  obtain ⟨b, hb⟩ := h1
  have h2 : (1 - gen p) * ∑ i ∈ Finset.range p, gen p ^ i = 0 := by
    rw [mul_neg_geom_sum, gen_pow, sub_self]
  exact ⟨b, by linear_combination (1 - gen p) * hb + h2⟩

/-- **Divisibility of invariant elements.** Let `p` and `n` be odd. If an element of `ℤ[t]/(1 - tᵖ)`
which is invariant under `t ↦ t⁻¹` is divisible by `(1 - t)ⁿ`, then it is divisible by
`(1 - t)^{n+1}` (cf. G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 365, for the
circle group). -/
theorem one_sub_pow_succ_dvd (hp : Odd p) {n : ℕ} (hn : Odd n) {a : CyclicRepRing p}
    (ha : conj a = a) (h : (1 - gen p) ^ n ∣ a) : (1 - gen p) ^ (n + 1) ∣ a := by
  obtain ⟨b, rfl⟩ := h
  let s := gen p ^ (p - 1)
  have hs : gen p * s = 1 := by rw [mul_pow_sub_one hp.pos.ne', gen_pow]
  have h1 : conj (1 - gen p) = -s * (1 - gen p) := by
    rw [map_sub, map_one, conj_gen]
    linear_combination -hs
  have h2 : (1 - gen p) ^ n * b = -(s ^ n * (1 - gen p) ^ n * conj b) := by
    conv_lhs => rw [← ha]
    rw [map_mul, map_pow, h1, neg_mul_pow_odd hn]
    exact neg_mul (s ^ n * (1 - gen p) ^ n) (conj b)
  -- twice the element is divisible by `(1 - t)^{n+1}`
  have h3 : (1 - gen p) ^ (n + 1) ∣ 2 * ((1 - gen p) ^ n * b) := by
    obtain ⟨c, hc⟩ : (1 - gen p) ∣ b - s ^ n * conj b := (one_sub_gen_dvd_iff _).2 (by
      rw [map_sub, map_mul, map_pow, map_pow, augmentation_gen, augmentation_conj]
      simp)
    exact ⟨c, by linear_combination h2 + (1 - gen p) ^ n * hc⟩
  -- the multiple by `p` is divisible by `(1 - t)^{n+1}`
  have h4 : (1 - gen p) ^ (n + 1) ∣ (p : CyclicRepRing p) * ((1 - gen p) ^ n * b) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn.pos
    obtain ⟨c, hc⟩ := one_sub_gen_sq_dvd (p := p)
    exact ⟨c * b, by linear_combination (1 - gen p) ^ m * b * hc⟩
  obtain ⟨m, hm⟩ := hp
  have h5 : (1 - gen p) ^ n * b = (p : CyclicRepRing p) * ((1 - gen p) ^ n * b) -
      m * (2 * ((1 - gen p) ^ n * b)) := by
    have h6 : (p : CyclicRepRing p) = 2 * m + 1 := by exact_mod_cast congrArg Nat.cast hm
    rw [h6]
    ring
  rw [h5]
  exact h4.sub (h3.mul_left _)

end CyclicRepRing

/-! ### Laurent polynomials -/

section Laurent

open LaurentPolynomial
open scoped LaurentPolynomial

/-- A Laurent polynomial is divisible by `1 - T` if its value at `1` is zero. -/
theorem one_sub_T_dvd_of_eval {f : ℤ[T;T⁻¹]}
    (h : LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1 f = 0) : (1 - T 1) ∣ f := by
  obtain ⟨N, g, hg⟩ := f.exists_T_pow
  have h1 : g.eval 1 = 0 := by
    have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1) hg
    rw [map_mul, h, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h2
    rwa [Units.val_one, show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _] at h2
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 h1
  have h3 : (T N * T (-N) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  refine ⟨-(toLaurent r * T (-N)), ?_⟩
  rw [map_mul, map_sub, toLaurent_X, toLaurent_C, map_one] at hg
  linear_combination (-f) * h3 - T (-N) * hg

theorem eval₂_one_invert (f : ℤ[T;T⁻¹]) : (invert f).eval₂ (Int.castRingHom ℤ) 1 =
    f.eval₂ (Int.castRingHom ℤ) 1 := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, LaurentPolynomial.eval₂_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, one_zpow, one_zpow]

/-- **Divisibility of invariant Laurent polynomials.** If a Laurent polynomial with `f(T⁻¹) = f(T)`
is divisible by `(1 - T)ⁿ` and `n` is odd, then it is divisible by `(1 - T)^{n+1}` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, p. 365). -/
theorem one_sub_T_pow_succ_dvd {n : ℕ} (hn : Odd n) {f : ℤ[T;T⁻¹]} (hf : invert f = f)
    (h : (1 - T 1) ^ n ∣ f) : (1 - T 1) ^ (n + 1) ∣ f := by
  obtain ⟨b, rfl⟩ := h
  have h1 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have h2 : invert (1 - T 1 : ℤ[T;T⁻¹]) = -T (-1) * (1 - T 1) := by
    rw [map_sub, map_one, invert_T]
    linear_combination -h1
  have h0 : (1 - T 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
    have h3 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1)) h
    rw [map_sub, map_one, LaurentPolynomial.eval₂_T, map_zero] at h3
    norm_num at h3
  have h3 : (-T (-1)) ^ n * invert b = b := by
    refine mul_left_cancel₀ (pow_ne_zero n h0) (Eq.trans ?_ hf)
    rw [map_mul, map_pow, h2, mul_pow]
    ring
  have h4 : b.eval₂ (Int.castRingHom ℤ) 1 = 0 := by
    have h5 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1) h3
    rw [map_mul, map_pow, map_neg, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one,
      hn.neg_one_pow, eval₂_one_invert] at h5
    linarith
  rw [pow_succ]
  exact mul_dvd_mul_left _ (one_sub_T_dvd_of_eval h4)

/-- The substitution `f(T) ↦ f(T^q)` of Laurent polynomials. -/
def substPow (q : ℕ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (Int.castRingHom _)
    ⟨T q, T (-q), by rw [← T_add, add_neg_cancel, T_zero], by
      rw [← T_add, neg_add_cancel, T_zero]⟩

theorem substPow_toLaurent (q : ℕ) (g : ℤ[X]) :
    substPow q (toLaurent g) = toLaurent (g.comp (X ^ q)) := by
  have h : (substPow q).comp (toLaurent (R := ℤ)) =
      (toLaurent (R := ℤ)).comp (compRingHom (X ^ q)) := Polynomial.ringHom_ext
    (fun n => by simp) (by simp [substPow])
  exact DFunLike.congr_fun h g

/-- A polynomial which is divisible by `(1 - T)ᵏ` as a Laurent polynomial is divisible by
`(1 - X)ᵏ`. -/
theorem one_sub_X_pow_dvd_of_toLaurent {k : ℕ} {g : ℤ[X]}
    (h : (1 - T 1) ^ k ∣ toLaurent g) : (1 - X) ^ k ∣ g := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨m, r, hr⟩ := u.exists_T_pow
  have h1 : g * X ^ m = (1 - X) ^ k * r := toLaurent_injective (by
    rw [map_mul, map_mul, toLaurent_X_pow, hr, map_pow, map_sub, toLaurent_X, map_one, hu]
    ring)
  have h2 : IsCoprime ((1 - X : ℤ[X]) ^ k) (X ^ m) :=
    IsCoprime.pow ⟨1, 1, by ring⟩
  exact h2.dvd_of_dvd_mul_right ⟨r, h1⟩

/-- **Lemma VI.11.7 for Laurent polynomials**: `f(T)` is divisible by `(1 - T)ᵏ` if `f(T^q)` is, for
`q ≥ 1` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.11.7 (p. 365)). -/
theorem one_sub_T_pow_dvd_of_substPow {k q : ℕ} (hq : 0 < q) {f : ℤ[T;T⁻¹]}
    (h : (1 - T 1) ^ k ∣ substPow q f) : (1 - T 1) ^ k ∣ f := by
  obtain ⟨m, g, hg⟩ := f.exists_T_pow
  have h1 : (1 - X) ^ k ∣ g := by
    refine (one_sub_X_pow_dvd_comp_X_pow_iff hq).2 (one_sub_X_pow_dvd_of_toLaurent ?_)
    rw [← substPow_toLaurent, hg, map_mul]
    exact h.mul_right _
  obtain ⟨r, rfl⟩ := h1
  have h2 : (T m * T (-m) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  refine ⟨toLaurent r * T (-m), ?_⟩
  rw [map_mul, map_pow, map_sub, toLaurent_X, map_one] at hg
  linear_combination (-f) * h2 - T (-m) * hg

end Laurent

end TopComb.KTheory
