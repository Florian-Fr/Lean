module

public import TopComb.AKS.Assembly
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-!
# `AKSStatement r` for every `r`

* `choose_pow_mul_modEq`: `C(p^a m, p^a) ≡ m (mod p)` (Lucas);
* `exists_binom_comb`: if `r ≥ 2` is not a prime power, then `1 + ∑_{k=1}^{r-1} c_k C(r, k) = 0`
  for some integers `c_k`;
* `exists_srMap_offDiag_of_not_isPrimePow`: `AKSStatement r` for every `r`.

The proof follows §3 of [AKS] (Avvakumov–Karasev–Skopenkov, arXiv:1908.08731). The identity of
`exists_binom_comb` gives an `𝔖_r`-equivariant self-map of `S(W_r ⊕ W_r)` of degree `0`
(`Push.lean`, `PushDegree.lean`, `SphereMap.lean`). By Hopf's theorem it is null-homotopic, and
[AKS, Lemma 3.1] (`Extension.lean`) then gives an equivariant map from every free complex
(`Assembly.lean`).
-/

noncomputable section

open Finset

namespace TopComb.AKS

/-- `C(p^a m, p^a) ≡ m (mod p)`. -/
theorem choose_pow_mul_modEq {p : ℕ} [hp : Fact p.Prime] (a m : ℕ) :
    Nat.choose (p ^ a * m) (p ^ a) ≡ m [MOD p] := by
  induction a with
  | zero => simp only [pow_zero, one_mul, Nat.choose_one_right]; rfl
  | succ a ih =>
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)).trans ?_
    have hp0 : 0 < p := hp.out.pos
    have hd : p ∣ p ^ (a + 1) := dvd_pow_self p (Nat.succ_ne_zero a)
    have h1 : p ^ (a + 1) * m % p = 0 := Nat.mod_eq_zero_of_dvd (hd.mul_right m)
    have h2 : p ^ (a + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have h3 : p ^ (a + 1) * m / p = p ^ a * m := by
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc, Nat.mul_div_cancel _ hp0]
    have h4 : p ^ (a + 1) / p = p ^ a := by rw [pow_succ, Nat.mul_div_cancel _ hp0]
    rw [h1, h2, h3, h4, Nat.choose_self, one_mul]
    exact ih

/-- **Lucas–Ram.** If `r ≥ 2` is not a prime power, then the binomial coefficients `C(r, k)`,
`0 < k < r`, generate the unit ideal of `ℤ`. -/
theorem exists_binom_comb {r : ℕ} (hr : 2 ≤ r) (hnp : ¬ IsPrimePow r) :
    ∃ c : Fin (r - 1) → ℤ, 1 + ∑ j, c j * (r.choose (j + 1) : ℤ) = 0 := by
  let f : Fin (r - 1) → ℤ := fun j => r.choose (j + 1)
  let I : Ideal ℤ := Ideal.span (Set.range f)
  suffices hI : I = ⊤ by
    have hm : (-1 : ℤ) ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hm
    exact ⟨c, by rw [hc]; ring⟩
  by_contra hI
  set n := Submodule.IsPrincipal.generator I with hn
  have hspan : Ideal.span {n} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hnu : ¬ IsUnit n := fun hu => hI (by rw [← hspan, Ideal.span_singleton_eq_top]; exact hu)
  have hn1 : n.natAbs ≠ 1 := fun h => hnu (Int.isUnit_iff_natAbs_eq.2 h)
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  have : Fact p.Prime := ⟨hp⟩
  -- `p` divides every `C(r, k)`, `0 < k < r`
  have hdvd : ∀ k, 0 < k → k < r → p ∣ r.choose k := by
    intro k hk0 hkr
    have hmem : f ⟨k - 1, by omega⟩ ∈ I := Ideal.subset_span ⟨_, rfl⟩
    rw [← hspan, Ideal.mem_span_singleton] at hmem
    have h := (Int.natCast_dvd.2 hpn).trans hmem
    simp only [f, Nat.sub_add_cancel hk0] at h
    exact Int.natCast_dvd_natCast.1 h
  have hpr : p ∣ r := by simpa using hdvd 1 one_pos (by omega)
  obtain ⟨a, m, hpm, hrm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : r ≠ 0) p hp.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; simp at hrm; omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hrm
    have ha : a ≠ 0 := by rintro rfl; simp at hrm; omega
    exact hnp ⟨p, a, hp.prime, Nat.pos_of_ne_zero ha, hrm.symm⟩
  have hlt : p ^ a < r := by
    rw [hrm]
    calc p ^ a = p ^ a * 1 := (mul_one _).symm
      _ < p ^ a * m := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos a)
  have h := hdvd (p ^ a) (pow_pos hp.pos a) hlt
  rw [hrm] at h
  have hmod := choose_pow_mul_modEq (p := p) a m
  exact hpm ((Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 h))))

/-- **(AKS_r)**, proved for every `r`. -/
theorem exists_srMap_offDiag_of_not_isPrimePow (r : ℕ) : AKSStatement r := by
  intro hr hnp U _ _ K h1 h2 h3 h4
  obtain ⟨c, hc⟩ := exists_binom_comb hr hnp
  -- steps: `|c j|` copies of size `j + 1`, twisted iff `c j > 0`
  let S := Σ j : Fin (r - 1), Fin (c j).natAbs
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let kk : S → ℕ := fun s => s.1 + 1
  let tw : S → Bool := fun s => decide (0 < c s.1)
  let θ : S → ℝ := fun s => Real.pi * ((e s : ℝ) + 1) / (Fintype.card S + 1)
  refine aks_of_steps hr kk θ tw ?_ ?_ ?_ ?_ U K h1 h2 h3 h4
  · intro s; simp only [kk]; omega
  · intro s
    have h0 : (0 : ℝ) ≤ (e s : ℝ) := Nat.cast_nonneg _
    have h2 : (e s : ℝ) + 1 ≤ Fintype.card S := by exact_mod_cast (e s).2
    have hN : (0 : ℝ) < Fintype.card S + 1 := by positivity
    constructor
    · exact div_pos (mul_pos Real.pi_pos (by linarith)) hN
    · rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos]
  · intro s t h
    have hN : (0 : ℝ) < Fintype.card S + 1 := by positivity
    have : ((e s : ℕ) : ℝ) = (e t : ℕ) := by
      simp only [θ] at h
      field_simp at h
      linarith
    exact e.injective (Fin.ext (by exact_mod_cast this))
  · rw [← hc, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kk, tw]
    by_cases hj : 0 < c j
    · simp [hj, abs_of_pos hj]
    · simp only [hj, decide_false, Bool.false_eq_true, ite_false]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [abs_of_nonpos (not_lt.1 hj)]
      ring

@[deprecated (since := "2026-12-13")] alias aksInput := exists_srMap_offDiag_of_not_isPrimePow

end TopComb.AKS
