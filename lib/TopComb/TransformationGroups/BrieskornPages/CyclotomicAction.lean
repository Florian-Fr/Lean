module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Irreducible operators from cyclotomic polynomials

Let `V` be a vector space over a field `K` and `h` an endomorphism with `P(h) = 0` for an
irreducible polynomial `P`, and let `dim V ≤ deg P`. Then `V` has no subspaces invariant under `h`
except `0` and `V` (`TopComb.eq_bot_or_eq_top_of_aeval_eq_zero`).

The two cases used for Brieskorn manifolds, over `ℚ`:

* `1 + h + h² = 0` and `dim V ≤ 2` (`TopComb.eq_bot_or_eq_top_of_three`);
* `h = s² t²` for commuting `s`, `t` with `1 + s + s² = 0`, `1 + t + t² + t³ + t⁴ = 0` and
  `dim V ≤ 8` (`TopComb.eq_bot_or_eq_top_of_three_five`): then `Φ₁₅(h) = 0`.
-/

@[expose] public section

open Polynomial Module

namespace TopComb

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **An endomorphism killed by an irreducible polynomial of degree at least `dim V`** has no
invariant subspaces except `0` and `V`. -/
theorem eq_bot_or_eq_top_of_aeval_eq_zero {h : End K V} {P : K[X]} (hP : Irreducible P)
    (hh : aeval h P = 0) (hd : finrank K V ≤ P.natDegree) (L : Submodule K V)
    (hL : ∀ x ∈ L, h x ∈ L) : L = ⊥ ∨ L = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨x, hx, hx0⟩ := L.ne_bot_iff.1 hne
  have hpow : ∀ p : K[X], aeval h p x ∈ L := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply]
      exact L.add_mem hp hq
    | monomial n c =>
      rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
      refine L.smul_mem c ?_
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hL _ ih
  let φ : degreeLT K P.natDegree →ₗ[K] L :=
    { toFun := fun p => ⟨aeval h p.1 x, hpow p.1⟩
      map_add' := fun p q => Subtype.ext (by simp)
      map_smul' := fun c p => Subtype.ext (by simp) }
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun p hp => ?_
    have hp' : aeval h p.1 x = 0 := congrArg Subtype.val hp
    by_contra hp0
    have hp0' : p.1 ≠ 0 := fun e => hp0 (Subtype.ext e)
    have hndvd : ¬ P ∣ p.1 := fun hdvd => by
      have h₁ := natDegree_le_of_dvd hdvd hp0'
      have h₂ := natDegree_lt_iff_degree_lt hp0' |>.2 (mem_degreeLT.1 p.2)
      omega
    obtain ⟨r, q, hrq⟩ := (hP.coprime_iff_not_dvd.2 hndvd)
    have h₁ := congrArg (fun p => aeval h p x) hrq
    simp only [map_add, map_mul, hh, mul_zero, zero_add, map_one, mul_apply_eq_comp, hp',
      map_zero, one_apply_eq_self] at h₁
    exact hx0 h₁.symm
  have h₁ := LinearMap.finrank_le_finrank_of_injective hφ
  rw [(degreeLTEquiv K P.natDegree).finrank_eq, finrank_fin_fun] at h₁
  exact Submodule.eq_top_of_finrank_eq (le_antisymm L.finrank_le (hd.trans h₁))

end Field

section Rational

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **`1 + h + h² = 0` on a rational vector space of dimension at most `2`**: `h` has no invariant
subspaces except `0` and `V`. -/
theorem eq_bot_or_eq_top_of_three [FiniteDimensional ℚ V] {h : End ℚ V} (hh : 1 + h + h ^ 2 = 0)
    (hd : finrank ℚ V ≤ 2) (L : Submodule ℚ V) (hL : ∀ x ∈ L, h x ∈ L) : L = ⊥ ∨ L = ⊤ := by
  refine eq_bot_or_eq_top_of_aeval_eq_zero (P := cyclotomic 3 ℚ)
    (cyclotomic.irreducible_rat (by norm_num)) ?_ ?_ L hL
  · rw [cyclotomic_three]
    simp only [map_add, map_pow, aeval_X, map_one]
    rw [← hh]
    abel
  · rwa [natDegree_cyclotomic, Nat.totient_prime Nat.prime_three]

/-- **`Φ₁₅(s² t²) = 0`** for commuting `s`, `t` with `Φ₃(s) = 0` and `Φ₅(t) = 0`. -/
theorem aeval_cyclotomic_fifteen {s t : End ℚ V} (hst : Commute s t) (hs : 1 + s + s ^ 2 = 0)
    (ht : 1 + t + t ^ 2 + t ^ 3 + t ^ 4 = 0) :
    aeval (s ^ 2 * t ^ 2) (cyclotomic 15 ℚ) = 0 ∧ (s ^ 2 * t ^ 2) ^ 15 = 1 := by
  have hs3 : s ^ 3 = 1 := by
    have : s ^ 3 - 1 = (s - 1) * (1 + s + s ^ 2) := by noncomm_ring
    rw [hs, mul_zero] at this
    exact sub_eq_zero.1 this
  have ht5 : t ^ 5 = 1 := by
    have : t ^ 5 - 1 = (t - 1) * (1 + t + t ^ 2 + t ^ 3 + t ^ 4) := by noncomm_ring
    rw [ht, mul_zero] at this
    exact sub_eq_zero.1 this
  have hc : ∀ n, (s ^ 2 * t ^ 2) ^ n = s ^ (2 * n) * t ^ (2 * n) := fun n => by
    rw [(hst.pow_pow 2 2).mul_pow, ← pow_mul, ← pow_mul]
  have h5 : (s ^ 2 * t ^ 2) ^ 5 = s := by
    rw [hc, show 2 * 5 = 3 * 3 + 1 from rfl, pow_succ, pow_mul, hs3, one_pow, one_mul,
      show 3 * 3 + 1 = 5 * 2 from rfl, pow_mul, ht5, one_pow, mul_one]
  have h3 : (s ^ 2 * t ^ 2) ^ 3 = t := by
    rw [hc, show 2 * 3 = 3 * 2 from rfl, pow_mul s, hs3, one_pow, one_mul,
      show 3 * 2 = 5 + 1 from rfl, pow_succ, ht5, one_mul]
  have h15 : (s ^ 2 * t ^ 2) ^ 15 = 1 := by
    rw [show 15 = 5 * 3 from rfl, pow_mul, h5, hs3]
  refine ⟨?_, h15⟩
  have e₁ : cyclotomic 3 ℚ * cyclotomic 15 ℚ = 1 + X ^ 5 + (X ^ 5) ^ 2 := by
    have := cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 3) Nat.prime_five (by norm_num) ℚ
    rw [show 3 * 5 = 15 from rfl, cyclotomic_three] at this
    rw [mul_comm, cyclotomic_three, ← this]
    simp only [map_add, map_pow, expand_X, map_one]
    ring
  have h : cyclotomic 5 ℚ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
    have := Fact.mk Nat.prime_five
    rw [cyclotomic_prime, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have e₂ : cyclotomic 5 ℚ * cyclotomic 15 ℚ =
      1 + X ^ 3 + (X ^ 3) ^ 2 + (X ^ 3) ^ 3 + (X ^ 3) ^ 4 := by
    have := cyclotomic_expand_eq_cyclotomic_mul (p := 3) (n := 5) Nat.prime_three (by norm_num) ℚ
    rw [show 5 * 3 = 15 from rfl] at this
    rw [mul_comm, ← this, h]
    simp only [map_add, map_pow, expand_X, map_one]
  have key : cyclotomic 15 ℚ = (1 + X ^ 3) * (cyclotomic 3 ℚ * cyclotomic 15 ℚ) -
      X * (cyclotomic 5 ℚ * cyclotomic 15 ℚ) := by
    rw [h, cyclotomic_three]
    ring
  rw [key, e₁, e₂]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_one, h5, h3, hs, ht, mul_zero,
    sub_zero]

/-- **`h = s² t²` for commuting `s`, `t` with `1 + s + s² = 0` and `1 + t + t² + t³ + t⁴ = 0`** on
a rational vector space of dimension at most `8` has no invariant subspaces except `0` and `V`:
`V` is a vector space of dimension at most `1` over `ℚ(ζ₁₅)`. -/
theorem eq_bot_or_eq_top_of_three_five [FiniteDimensional ℚ V] {s t : End ℚ V} (hst : Commute s t)
    (hs : 1 + s + s ^ 2 = 0) (ht : 1 + t + t ^ 2 + t ^ 3 + t ^ 4 = 0) (hd : finrank ℚ V ≤ 8)
    (L : Submodule ℚ V) (hL : ∀ x ∈ L, (s ^ 2 * t ^ 2) x ∈ L) : L = ⊥ ∨ L = ⊤ := by
  refine eq_bot_or_eq_top_of_aeval_eq_zero (P := cyclotomic 15 ℚ)
    (cyclotomic.irreducible_rat (by norm_num)) (aeval_cyclotomic_fifteen hst hs ht).1 ?_ L hL
  rwa [natDegree_cyclotomic, show Nat.totient 15 = 8 by decide +kernel]

end Rational

end TopComb
