module

public import TopComb.NumberTheory.ThreePrimeWindows.Sieve
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Counting lemmas for the Fourier coefficients of the enveloping sieve

The Fourier coefficient of `β_R` at a frequency `a/q` is a sum over pairs of reduced fractions
`a₁/l₁ + a₂/l₂ ≡ a/q` (`l_i ≤ R` squarefree and coprime to `W`) weighted by `h_W(l₁) h_W(l₂)`.
This file bounds that sum by `3^ω(q) h_W(q) G_W(R)` (Green–Tao, Proposition 7.1 and Lemma 7.6;
Ramaré–Ruzsa):

* `card_le_totient_gcd`: for fixed `(l₁, l₂)` at most `φ(gcd(l₁, l₂))` pairs `(a₁, a₂)` lie in
  one class modulo `1`;
* `den_dvd_lcm`, `dvd_of_dvd_lcm_of_not_dvd_den`: the denominator `q` divides `[l₁, l₂]`, and
  every prime of `[l₁, l₂]` not dividing `q` divides both `l₁` and `l₂`; so `[l₁, l₂] = q t`
  with `t ∣ gcd(l₁, l₂)` and `(q, t) = 1`;
* `sieveH_mul_sieveH_mul_totient_gcd`: then `h_W(l₁) h_W(l₂) φ(gcd(l₁, l₂)) = h_W(q) h_W(t)`;
* `card_pairs_lcm_le`: for fixed `t` at most `3^ω(q)` pairs `(l₁, l₂)` arise;
* `sum_sieveH_mul_sieveH_le`: the resulting bound `≤ 3^ω(q) h_W(q) G_W(R)`.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Appendix A (Lemmas 7.1–7.6, Proposition 7.1).
* O. Ramaré, I. Ruzsa, *Additive properties of dense subsets of sifted sequences*, J. Théor.
  Nombres Bordeaux 13 (2001).
-/

@[expose] public section

open Finset

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- For squarefree `l₁, l₂` coprime to `W`, the pairs of reduced residues `(a₁, a₂)` modulo
`(l₁, l₂)` whose values `W (a₁/l₁ + a₂/l₂)` agree modulo `1` number at most
`φ(gcd(l₁, l₂))`. -/
theorem card_le_totient_gcd {W l₁ l₂ : ℕ} (h₁ : Squarefree l₁) (hW₁ : l₁.Coprime W)
    (hW₂ : l₂.Coprime W) (S : Finset (ℕ × ℕ))
    (hS : ∀ x ∈ S, x.1 < l₁ ∧ x.2 < l₂ ∧ x.1.Coprime l₁)
    (hrel : ∀ x ∈ S, ∀ x' ∈ S, ((l₁ * l₂ : ℕ) : ℤ) ∣
      (W : ℤ) * ((l₂ * x.1 + l₁ * x.2 : ℕ) - (l₂ * x'.1 + l₁ * x'.2 : ℕ))) :
    S.card ≤ (Nat.gcd l₁ l₂).totient := by
  have hl₁ : 0 < l₁ := Nat.pos_of_ne_zero h₁.ne_zero
  set g := Nat.gcd l₁ l₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hl₁
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card_of_injOn (fun x => x.1 % g)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.mod_lt _ hg, ?_⟩
    have hc : x.1.Coprime g := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left l₁ l₂) (hS x hx).2.2
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hc.symm
  · intro x hx x' hx' hxx
    simp only at hxx
    have hW₁' : IsCoprime (l₁ : ℤ) W := Nat.isCoprime_iff_coprime.2 hW₁
    have hW₂' : IsCoprime (l₂ : ℤ) W := Nat.isCoprime_iff_coprime.2 hW₂
    obtain ⟨hx1, hx2, -⟩ := hS x hx
    obtain ⟨hx1', hx2', -⟩ := hS x' hx'
    have hr := hrel x hx x' hx'
    push_cast at hr
    -- `l₁ ∣ l₂ (a₁ - a₁')`
    have h1 : (l₁ : ℤ) ∣ l₂ * ((x.1 : ℤ) - x'.1) := by
      have : (l₁ : ℤ) ∣ W * (l₂ * ((x.1 : ℤ) - x'.1)) := by
        have h' : (l₁ : ℤ) ∣ W * ((l₂ * x.1 + l₁ * x.2) - (l₂ * x'.1 + l₁ * x'.2)) :=
          (Dvd.intro _ rfl).trans hr
        have h'' : (l₁ : ℤ) ∣ W * (l₁ * ((x.2 : ℤ) - x'.2)) :=
          Dvd.dvd.mul_left (Dvd.intro _ rfl) _
        have := dvd_sub h' h''
        rwa [show (W : ℤ) * ((l₂ * x.1 + l₁ * x.2) - (l₂ * x'.1 + l₁ * x'.2)) -
          W * (l₁ * ((x.2 : ℤ) - x'.2)) = W * (l₂ * ((x.1 : ℤ) - x'.1)) by ring] at this
      exact hW₁'.dvd_of_dvd_mul_left this
    -- `l₁/g ∣ a₁ - a₁'`
    have hl₁g : (l₁ : ℤ) = g * ((l₁ / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left l₁ l₂)).symm
    have hl₂g : (l₂ : ℤ) = g * ((l₂ / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right l₁ l₂)).symm
    have h2 : ((l₁ / g : ℕ) : ℤ) ∣ ((x.1 : ℤ) - x'.1) := by
      rw [hl₁g, hl₂g, mul_assoc] at h1
      have h1' := (mul_dvd_mul_iff_left (by exact_mod_cast hg.ne' : (g : ℤ) ≠ 0)).1 h1
      exact (Nat.isCoprime_iff_coprime.2 (Nat.coprime_div_gcd_div_gcd hg)).dvd_of_dvd_mul_left h1'
    -- `g ∣ a₁ - a₁'`
    have h3 : (g : ℤ) ∣ ((x.1 : ℤ) - x'.1) := by
      have := (Nat.modEq_iff_dvd (n := g) (a := x'.1) (b := x.1)).1 hxx.symm
      exact this
    -- hence `l₁ ∣ a₁ - a₁'` and `a₁ = a₁'`
    have hcop : IsCoprime (g : ℤ) ((l₁ / g : ℕ) : ℤ) := by
      apply Nat.isCoprime_iff_coprime.2
      apply Nat.coprime_of_squarefree_mul
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left l₁ l₂)]
    have h4 : (l₁ : ℤ) ∣ ((x.1 : ℤ) - x'.1) := by
      rw [hl₁g]; exact hcop.mul_dvd h3 h2
    have ha : x.1 = x'.1 := by
      have := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
      omega
    -- then `l₂ ∣ a₂ - a₂'` and `a₂ = a₂'`
    have h5 : (l₂ : ℤ) ∣ ((x.2 : ℤ) - x'.2) := by
      rw [ha] at hr
      have : (l₁ : ℤ) * l₂ ∣ l₁ * (W * ((x.2 : ℤ) - x'.2)) := by
        rwa [show (W : ℤ) * ((l₂ * x'.1 + l₁ * x.2) - (l₂ * x'.1 + l₁ * x'.2)) =
          l₁ * (W * ((x.2 : ℤ) - x'.2)) by ring] at hr
      have := (mul_dvd_mul_iff_left (by exact_mod_cast hl₁.ne' : (l₁ : ℤ) ≠ 0)).1 this
      exact hW₂'.dvd_of_dvd_mul_left this
    have hb : x.2 = x'.2 := by
      have hl₂ : 0 < l₂ := by omega
      have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
      omega
    exact Prod.ext ha hb

/-- If `ψ L` is an integer, then `den ψ ∣ L`. -/
theorem den_dvd_of_mul_eq_int (ψ : ℚ) {L : ℕ} (hL : 0 < L) {m : ℤ} (h : ψ * L = m) :
    ψ.den ∣ L := by
  have hψ : ψ = Rat.divInt m L := by
    rw [Rat.divInt_eq_div, ← h]
    push_cast
    field_simp
  have := Rat.den_dvd m L
  rw [← hψ] at this
  exact_mod_cast this

/-- If `den ψ ∣ n`, then `ψ n` is an integer. -/
theorem mul_eq_int_of_den_dvd (ψ : ℚ) {n : ℕ} (h : ψ.den ∣ n) : ∃ m : ℤ, ψ * n = m := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨ψ.num * k, ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

theorem squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha0 hb0),
    Nat.factorization_lcm ha0 hb0]
  intro p
  rw [Finsupp.sup_apply]
  exact max_le ((Nat.squarefree_iff_factorization_le_one ha0).1 ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).1 hb p)

/-- In the situation of the Fourier expansion: if `ψ + W (a₁/l₁ + a₂/l₂)` is an integer, then
`den ψ ∣ [l₁, l₂]`. -/
theorem den_dvd_lcm {W l₁ l₂ a₁ a₂ : ℕ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (ψ : ℚ)
    (h : ∃ k : ℤ, ψ + W * ((a₁ : ℚ) / l₁ + (a₂ : ℚ) / l₂) = k) :
    ψ.den ∣ Nat.lcm l₁ l₂ := by
  obtain ⟨k, hk⟩ := h
  set L := Nat.lcm l₁ l₂
  have hL : 0 < L := Nat.lcm_pos hl₁ hl₂
  obtain ⟨u₁, hu₁⟩ := Nat.dvd_lcm_left l₁ l₂
  obtain ⟨u₂, hu₂⟩ := Nat.dvd_lcm_right l₁ l₂
  apply den_dvd_of_mul_eq_int ψ hL (m := k * L - W * (a₁ * u₁ + a₂ * u₂))
  have e1 : (L : ℚ) = l₁ * u₁ := by exact_mod_cast hu₁
  have e2 : (L : ℚ) = l₂ * u₂ := by exact_mod_cast hu₂
  have hψ : ψ = k - W * ((a₁ : ℚ) / l₁ + (a₂ : ℚ) / l₂) := by linarith
  have hl₁' : (l₁ : ℚ) ≠ 0 := by positivity
  have hl₂' : (l₂ : ℚ) ≠ 0 := by positivity
  rw [hψ]
  push_cast
  have : (a₁ : ℚ) / l₁ * L = a₁ * u₁ := by rw [e1]; field_simp
  have h2 : (a₂ : ℚ) / l₂ * L = a₂ * u₂ := by rw [e2]; field_simp
  linear_combination (-(W : ℚ)) * this - W * h2

/-- In the situation of the Fourier expansion: a prime dividing `l₁` but not `den ψ` divides
`l₂`. -/
theorem dvd_of_dvd_of_not_dvd_den {W l₁ l₂ a₁ a₂ : ℕ} (hl₁ : Squarefree l₁) (hl₂ : Squarefree l₂)
    (hW₂ : l₂.Coprime W) (ha₂ : a₂.Coprime l₂) (ψ : ℚ)
    (h : ∃ k : ℤ, ψ + W * ((a₁ : ℚ) / l₁ + (a₂ : ℚ) / l₂) = k) {p : ℕ} (hp : p.Prime)
    (hpL : p ∣ Nat.lcm l₁ l₂) (hpq : ¬ p ∣ ψ.den) : p ∣ l₁ := by
  by_contra hp₁
  obtain ⟨k, hk⟩ := h
  have hl₁0 : 0 < l₁ := Nat.pos_of_ne_zero hl₁.ne_zero
  have hl₂0 : 0 < l₂ := Nat.pos_of_ne_zero hl₂.ne_zero
  have hp₂ : p ∣ l₂ := by
    rcases (Nat.Prime.dvd_mul hp).1 (hpL.trans (Nat.lcm_dvd_mul l₁ l₂)) with h | h
    · exact absurd h hp₁
    · exact h
  obtain ⟨L', hL'⟩ := hpL
  -- `den ψ ∣ L'` and `l₁ ∣ L'`
  have hqL := den_dvd_lcm (W := W) (a₁ := a₁) (a₂ := a₂) hl₁0 hl₂0 ψ ⟨k, hk⟩
  rw [hL'] at hqL
  have hqL' : ψ.den ∣ L' :=
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq)).dvd_of_dvd_mul_left hqL
  have hl₁L' : l₁ ∣ L' := by
    have : l₁ ∣ p * L' := hL' ▸ Nat.dvd_lcm_left l₁ l₂
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hp₁)).dvd_of_dvd_mul_left this
  obtain ⟨m, hm⟩ := mul_eq_int_of_den_dvd ψ hqL'
  obtain ⟨v, hv⟩ := hl₁L'
  -- `l₂ ∣ W a₂ L'`
  have hdiv : (l₂ : ℤ) ∣ W * a₂ * L' := by
    refine ⟨k * L' - m - W * a₁ * v, ?_⟩
    have hl₂' : (l₂ : ℚ) ≠ 0 := by positivity
    have hl₁' : (l₁ : ℚ) ≠ 0 := by positivity
    have e : (L' : ℚ) = l₁ * v := by exact_mod_cast hv
    have key : ψ * L' + W * ((a₁ : ℚ) / l₁ * L' + (a₂ : ℚ) / l₂ * L') = k * L' := by
      rw [← hk]; ring
    have e2 : (a₁ : ℚ) / l₁ * L' = a₁ * v := by rw [e]; field_simp
    rw [hm, e2] at key
    have : ((W * a₂ * L' : ℤ) : ℚ) = ((l₂ * (k * L' - m - W * a₁ * v) : ℤ) : ℚ) := by
      push_cast
      field_simp at key ⊢
      linear_combination key
    exact_mod_cast this
  have hpdiv : p ∣ W * a₂ * L' := by
    have : (p : ℤ) ∣ W * a₂ * L' := (Int.natCast_dvd_natCast.2 hp₂).trans hdiv
    exact_mod_cast this
  rcases (Nat.Prime.dvd_mul hp).1 hpdiv with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · -- `p ∣ W` and `p ∣ l₂`
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hW₂ ▸ Nat.dvd_gcd hp₂ h))
    · exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (ha₂ ▸ Nat.dvd_gcd h hp₂))
  · -- `p² ∣ L ∣ l₁ l₂`, so `p² ∣ l₂`
    have hpp : p * p ∣ l₁ * l₂ := by
      have : p * p ∣ Nat.lcm l₁ l₂ := hL' ▸ Nat.mul_dvd_mul_left p h
      exact this.trans (Nat.lcm_dvd_mul l₁ l₂)
    have hcop : (p * p).Coprime l₁ :=
      Nat.coprime_mul_iff_left.2 ⟨(Nat.Prime.coprime_iff_not_dvd hp).2 hp₁,
        (Nat.Prime.coprime_iff_not_dvd hp).2 hp₁⟩
    have := hcop.dvd_of_dvd_mul_left hpp
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hl₂ p this))

theorem dvd_of_forall_prime_dvd {t m : ℕ} (ht : Squarefree t)
    (h : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ m) : t ∣ m := by
  rw [← Nat.prod_primeFactors_of_squarefree ht]
  exact Finset.prod_primes_dvd m (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- The structure of a contributing pair `(l₁, l₂)`: with `q = den ψ` and `t = [l₁, l₂]/q`,
`[l₁, l₂] = q t`, `(q, t) = 1` and `t ∣ gcd(l₁, l₂)`. -/
theorem lcm_structure {W l₁ l₂ a₁ a₂ : ℕ} (hl₁ : Squarefree l₁) (hl₂ : Squarefree l₂)
    (hW₁ : l₁.Coprime W) (hW₂ : l₂.Coprime W) (ha₁ : a₁.Coprime l₁) (ha₂ : a₂.Coprime l₂)
    (ψ : ℚ) (h : ∃ k : ℤ, ψ + W * ((a₁ : ℚ) / l₁ + (a₂ : ℚ) / l₂) = k) :
    ψ.den * (Nat.lcm l₁ l₂ / ψ.den) = Nat.lcm l₁ l₂ ∧ ψ.den.Coprime (Nat.lcm l₁ l₂ / ψ.den) ∧
      Nat.lcm l₁ l₂ / ψ.den ∣ l₁ ∧ Nat.lcm l₁ l₂ / ψ.den ∣ l₂ := by
  have hl₁0 : 0 < l₁ := Nat.pos_of_ne_zero hl₁.ne_zero
  have hl₂0 : 0 < l₂ := Nat.pos_of_ne_zero hl₂.ne_zero
  have hqL := den_dvd_lcm (W := W) hl₁0 hl₂0 ψ h
  have hL := squarefree_lcm hl₁ hl₂
  have hmul : ψ.den * (Nat.lcm l₁ l₂ / ψ.den) = Nat.lcm l₁ l₂ := Nat.mul_div_cancel' hqL
  have hcop : ψ.den.Coprime (Nat.lcm l₁ l₂ / ψ.den) :=
    Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hL)
  have ht : Squarefree (Nat.lcm l₁ l₂ / ψ.den) :=
    hL.squarefree_of_dvd (Nat.div_dvd_of_dvd hqL)
  have hnot : ∀ p : ℕ, p.Prime → p ∣ Nat.lcm l₁ l₂ / ψ.den → ¬ p ∣ ψ.den := by
    intro p hp hpt hpq
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hpq hpt))
  have hdvdL : ∀ p : ℕ, p ∣ Nat.lcm l₁ l₂ / ψ.den → p ∣ Nat.lcm l₁ l₂ :=
    fun p hp => hp.trans (Nat.div_dvd_of_dvd hqL)
  refine ⟨hmul, hcop, ?_, ?_⟩
  · exact dvd_of_forall_prime_dvd ht fun p hp hpt =>
      dvd_of_dvd_of_not_dvd_den hl₁ hl₂ hW₂ ha₂ ψ h hp (hdvdL p hpt) (hnot p hp hpt)
  · have h' : ∃ k : ℤ, ψ + W * ((a₂ : ℚ) / l₂ + (a₁ : ℚ) / l₁) = k := by
      obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [add_comm ((a₂ : ℚ) / l₂)]; exact hk⟩
    exact dvd_of_forall_prime_dvd ht fun p hp hpt =>
      dvd_of_dvd_of_not_dvd_den hl₂ hl₁ hW₁ ha₁ ψ h' hp (Nat.lcm_comm l₁ l₂ ▸ hdvdL p hpt)
        (hnot p hp hpt)

/-- `h_W(l₁) h_W(l₂) φ(gcd(l₁, l₂)) = h_W(q) h_W(t)` when `[l₁, l₂] = q t` with `(q, t) = 1`
(squarefree `l₁, l₂` coprime to `W`). -/
theorem sieveH_mul_sieveH_mul_totient_gcd {W l₁ l₂ q t : ℕ} (hl₁ : Squarefree l₁)
    (hl₂ : Squarefree l₂) (hW₁ : l₁.Coprime W) (hW₂ : l₂.Coprime W)
    (hL : q * t = Nat.lcm l₁ l₂) (hqt : q.Coprime t) :
    sieveH W l₁ * sieveH W l₂ * (Nat.gcd l₁ l₂).totient = sieveH W q * sieveH W t := by
  have hl₁0 : 0 < l₁ := Nat.pos_of_ne_zero hl₁.ne_zero
  set g := Nat.gcd l₁ l₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hl₁0
  set u₁ := l₁ / g
  set u₂ := l₂ / g
  have e₁ : g * u₁ = l₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left l₁ l₂)
  have e₂ : g * u₂ = l₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right l₁ l₂)
  have c₁ : g.Coprime u₁ := Nat.coprime_of_squarefree_mul (e₁ ▸ hl₁)
  have c₂ : g.Coprime u₂ := Nat.coprime_of_squarefree_mul (e₂ ▸ hl₂)
  have c₁₂ : u₁.Coprime u₂ := Nat.coprime_div_gcd_div_gcd hg
  have eL : Nat.lcm l₁ l₂ = g * u₁ * u₂ := by
    have h1 : g * Nat.lcm l₁ l₂ = g * (g * u₁ * u₂) := by
      rw [Nat.gcd_mul_lcm]
      conv_lhs => rw [← e₁, ← e₂]
      ring
    exact Nat.eq_of_mul_eq_mul_left hg h1
  have hLsq : Squarefree (Nat.lcm l₁ l₂) := squarefree_lcm hl₁ hl₂
  have hLW : (Nat.lcm l₁ l₂).Coprime W :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul l₁ l₂) (Nat.coprime_mul_iff_left.2 ⟨hW₁, hW₂⟩)
  have hqsq : Squarefree q := hLsq.squarefree_of_dvd (hL ▸ dvd_mul_right q t)
  have htsq : Squarefree t := hLsq.squarefree_of_dvd (hL ▸ dvd_mul_left t q)
  have hqW : q.Coprime W := Nat.Coprime.coprime_dvd_left (hL ▸ dvd_mul_right q t) hLW
  have htW : t.Coprime W := Nat.Coprime.coprime_dvd_left (hL ▸ dvd_mul_left t q) hLW
  rw [sieveH_of_squarefree hl₁ hW₁, sieveH_of_squarefree hl₂ hW₂, sieveH_of_squarefree hqsq hqW,
    sieveH_of_squarefree htsq htW]
  have hφ : (q.totient : ℝ) * t.totient = g.totient * u₁.totient * u₂.totient := by
    rw [← Nat.cast_mul, ← Nat.totient_mul hqt, hL, eL,
      Nat.totient_mul (Nat.coprime_mul_iff_left.2 ⟨c₂, c₁₂⟩), Nat.totient_mul c₁]
    push_cast; ring
  have hφ₁ : (l₁.totient : ℝ) = g.totient * u₁.totient := by
    rw [← e₁, Nat.totient_mul c₁]; push_cast; ring
  have hφ₂ : (l₂.totient : ℝ) = g.totient * u₂.totient := by
    rw [← e₂, Nat.totient_mul c₂]; push_cast; ring
  have hpos : ∀ n : ℕ, 0 < n → (0 : ℝ) < n.totient := fun n hn => by
    exact_mod_cast Nat.totient_pos.2 hn
  have hu₁ : 0 < u₁ := Nat.pos_of_ne_zero fun h => by simp [h] at e₁; omega
  have hu₂ : 0 < u₂ := Nat.pos_of_ne_zero fun h => by
    simp [h] at e₂; exact hl₂.ne_zero e₂.symm
  have := hpos g hg
  have := hpos u₁ hu₁
  have := hpos u₂ hu₂
  have hq0 : (0 : ℝ) < q.totient := hpos q (Nat.pos_of_ne_zero hqsq.ne_zero)
  have ht0 : (0 : ℝ) < t.totient := hpos t (Nat.pos_of_ne_zero htsq.ne_zero)
  rw [hφ₁, hφ₂]
  field_simp
  linear_combination hφ

/-- `Σ_{s ∣ q} τ(s) = 3^ω(q)` for squarefree `q`. -/
theorem sum_card_divisors_divisors {q : ℕ} (hq : Squarefree q) :
    ∑ s ∈ q.divisors, s.divisors.card = 3 ^ ArithmeticFunction.cardDistinctFactors q := by
  have h :=
    (ArithmeticFunction.isMultiplicative_sigma (k := 0)).prodPrimeFactors_one_add_of_squarefree hq
  simp only [ArithmeticFunction.sigma_zero_apply] at h
  rw [← h, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.Prime.divisors (Nat.prime_of_mem_primeFactors hp), Finset.card_pair
    (Nat.prime_of_mem_primeFactors hp).one_lt.ne]

/-- For squarefree `q` and `t ≥ 1` coprime to `q`: at most `3^ω(q)` pairs `(l₁, l₂)` have
`[l₁, l₂] = q t` and `t ∣ l₁`, `t ∣ l₂`. -/
theorem card_pairs_lcm_le {q t : ℕ} (hq : Squarefree q) (hqt : q.Coprime t) (ht : 0 < t)
    (V : Finset (ℕ × ℕ))
    (hV : ∀ x ∈ V, Nat.lcm x.1 x.2 = q * t ∧ t ∣ x.1 ∧ t ∣ x.2) :
    V.card ≤ 3 ^ ArithmeticFunction.cardDistinctFactors q := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  set P := (q.divisors ×ˢ q.divisors).filter fun s => q ∣ s.1 * s.2
  -- each `l` with `l ∣ q t` and `t ∣ l` is `gcd(l, q) t`
  have hdecomp : ∀ l, l ∣ q * t → t ∣ l → l = Nat.gcd l q * t := by
    intro l hl htl
    have := Nat.Coprime.gcd_mul l hqt
    rw [Nat.gcd_eq_left hl, Nat.gcd_eq_right htl] at this
    exact this
  have hdl : ∀ x ∈ V, x.1 ∣ q * t ∧ x.2 ∣ q * t := fun x hx =>
    ⟨(hV x hx).1 ▸ Nat.dvd_lcm_left _ _, (hV x hx).1 ▸ Nat.dvd_lcm_right _ _⟩
  calc V.card ≤ P.card := by
        apply Finset.card_le_card_of_injOn (fun x => (Nat.gcd x.1 q, Nat.gcd x.2 q))
        · intro x hx
          obtain ⟨hL, ht₁, ht₂⟩ := hV x hx
          obtain ⟨hd₁, hd₂⟩ := hdl x hx
          simp only [P, Finset.coe_filter, Finset.mem_product, Nat.mem_divisors,
            Set.mem_ofPred_eq]
          refine ⟨⟨⟨Nat.gcd_dvd_right _ _, hq0.ne'⟩, ⟨Nat.gcd_dvd_right _ _, hq0.ne'⟩⟩, ?_⟩
          have h1 : q * t ∣ x.1 * x.2 := hL ▸ Nat.lcm_dvd_mul x.1 x.2
          rw [hdecomp _ hd₁ ht₁, hdecomp _ hd₂ ht₂] at h1
          have h2 : q * t ∣ (Nat.gcd x.1 q * Nat.gcd x.2 q * t) * t := by
            convert h1 using 1; ring
          have h3 := Nat.dvd_of_mul_dvd_mul_right ht h2
          exact hqt.dvd_of_dvd_mul_right h3
        · intro x hx x' hx' h
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, ht₁, ht₂⟩ := hV x hx
          obtain ⟨-, ht₁', ht₂'⟩ := hV x' hx'
          obtain ⟨hd₁, hd₂⟩ := hdl x hx
          obtain ⟨hd₁', hd₂'⟩ := hdl x' hx'
          refine Prod.ext ?_ ?_
          · rw [hdecomp _ hd₁ ht₁, hdecomp _ hd₁' ht₁', h.1]
          · rw [hdecomp _ hd₂ ht₂, hdecomp _ hd₂' ht₂', h.2]
    _ = ∑ s ∈ q.divisors, ((q.divisors).filter fun s₂ => q ∣ s * s₂).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ s ∈ q.divisors, s.divisors.card := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsq : s ∣ q := Nat.dvd_of_mem_divisors hs
        have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hsq hq0
        have es : s * (q / s) = q := Nat.mul_div_cancel' hsq
        have cs : s.Coprime (q / s) := Nat.coprime_of_squarefree_mul (by rw [es]; exact hq)
        apply Finset.card_le_card_of_injOn (fun s₂ => Nat.gcd s₂ s)
        · intro s₂ _
          simp only [Nat.mem_divisors, Finset.mem_coe]
          exact ⟨Nat.gcd_dvd_right _ _, hs0.ne'⟩
        · -- `s₂ = gcd(s₂, s) (q/s)`
          have key : ∀ s₂ ∈ (q.divisors).filter (fun s₂ => q ∣ s * s₂),
              s₂ = Nat.gcd s₂ s * (q / s) := by
            intro s₂ hs₂
            simp only [Finset.mem_filter, Nat.mem_divisors] at hs₂
            obtain ⟨⟨h1, -⟩, h2⟩ := hs₂
            have h3 : q / s ∣ s₂ := by
              rw [← es] at h2
              exact Nat.dvd_of_mul_dvd_mul_left hs0 h2
            have := Nat.Coprime.gcd_mul s₂ cs
            rw [es, Nat.gcd_eq_left h1, Nat.gcd_eq_right h3] at this
            exact this
          intro s₂ h₂ s₂' h₂' h
          simp only at h
          rw [key s₂ h₂, key s₂' h₂', h]
    _ = 3 ^ ArithmeticFunction.cardDistinctFactors q := sum_card_divisors_divisors hq

/-- **Fibre bound** (Green–Tao, Proposition 7.1; Ramaré–Ruzsa). Let `S` be a set of pairs of
reduced fractions `(a₁/l₁, a₂/l₂)` with `l₁, l₂ ≤ R` such that `ψ + W (a₁/l₁ + a₂/l₂)` is an
integer for all of them. Then `Σ_S h_W(l₁) h_W(l₂) ≤ 3^ω(q) h_W(q) G_W(R)` with `q = den ψ`. -/
theorem sum_sieveH_mul_sieveH_le (W R : ℕ) (ψ : ℚ) (S : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS : ∀ x ∈ S, x.1.1 ∈ Icc 1 R ∧ x.2.1 ∈ Icc 1 R ∧ x.1.2 < x.1.1 ∧ x.1.2.Coprime x.1.1 ∧
      x.2.2 < x.2.1 ∧ x.2.2.Coprime x.2.1)
    (hψ : ∀ x ∈ S, ∃ k : ℤ, ψ + W * ((x.1.2 : ℚ) / x.1.1 + (x.2.2 : ℚ) / x.2.1) = k) :
    ∑ x ∈ S, sieveH W x.1.1 * sieveH W x.2.1 ≤
      3 ^ ArithmeticFunction.cardDistinctFactors ψ.den * sieveH W ψ.den * sieveG W R := by
  classical
  set q := ψ.den
  set F : ℕ × ℕ → ℝ := fun ls => sieveH W ls.1 * sieveH W ls.2
  have hF0 : ∀ ls, 0 ≤ F ls := fun ls => mul_nonneg (sieveH_nonneg W _) (sieveH_nonneg W _)
  set S' := S.filter fun x => F (x.1.1, x.2.1) ≠ 0
  have h1 : ∑ x ∈ S, sieveH W x.1.1 * sieveH W x.2.1 = ∑ x ∈ S', F (x.1.1, x.2.1) := by
    rw [Finset.sum_filter_of_ne]
    intro x _ hx
    exact hx
  have hS' : ∀ x ∈ S', Squarefree x.1.1 ∧ x.1.1.Coprime W ∧ Squarefree x.2.1 ∧
      x.2.1.Coprime W := by
    intro x hx
    have hne := (Finset.mem_filter.1 hx).2
    have ha : sieveH W x.1.1 ≠ 0 := fun h => hne (by simp [F, h])
    have hb : sieveH W x.2.1 ≠ 0 := fun h => hne (by simp [F, h])
    exact ⟨(squarefree_coprime_of_sieveH_ne_zero ha).1, (squarefree_coprime_of_sieveH_ne_zero ha).2,
      (squarefree_coprime_of_sieveH_ne_zero hb).1, (squarefree_coprime_of_sieveH_ne_zero hb).2⟩
  -- blocks with fixed `(l₁, l₂)`
  set B : ℕ × ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun ls => S'.filter fun x => (x.1.1, x.2.1) = ls
  have hmaps : ∀ x ∈ S', (x.1.1, x.2.1) ∈ Icc 1 R ×ˢ Icc 1 R := by
    intro x hx
    obtain ⟨h₁, h₂, -⟩ := hS x (Finset.mem_filter.1 hx).1
    exact Finset.mem_product.2 ⟨h₁, h₂⟩
  have h2 : ∑ x ∈ S', F (x.1.1, x.2.1) = ∑ ls ∈ Icc 1 R ×ˢ Icc 1 R, F ls * (B ls).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ls _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  -- the structure of a nonempty block
  set t : ℕ × ℕ → ℕ := fun ls => Nat.lcm ls.1 ls.2 / q
  have hstr : ∀ ls, (B ls).Nonempty → q * t ls = Nat.lcm ls.1 ls.2 ∧ q.Coprime (t ls) ∧
      t ls ∣ ls.1 ∧ t ls ∣ ls.2 ∧ Squarefree ls.1 ∧ Squarefree ls.2 ∧ ls.1.Coprime W ∧
      ls.2.Coprime W ∧ 0 < ls.1 := by
    rintro ls ⟨x, hx⟩
    have hxS' := (Finset.mem_filter.1 hx).1
    have hls := (Finset.mem_filter.1 hx).2
    have hxS := (Finset.mem_filter.1 hxS').1
    obtain ⟨sq₁, cW₁, sq₂, cW₂⟩ := hS' x hxS'
    obtain ⟨hl₁, -, -, ca₁, -, ca₂⟩ := hS x hxS
    obtain ⟨hm, hc, ht₁, ht₂⟩ := lcm_structure sq₁ sq₂ cW₁ cW₂ ca₁ ca₂ ψ (hψ x hxS)
    rw [← hls]
    exact ⟨hm, hc, ht₁, ht₂, sq₁, sq₂, cW₁, cW₂, (Finset.mem_Icc.1 hl₁).1⟩
  -- per-block bound
  have h3 : ∀ ls ∈ Icc 1 R ×ˢ Icc 1 R, F ls * (B ls).card ≤
      if (B ls).Nonempty then sieveH W q * sieveH W (t ls) else 0 := by
    intro ls _
    split_ifs with hne
    · obtain ⟨hm, hc, -, -, sq₁, sq₂, cW₁, cW₂, -⟩ := hstr ls hne
      have hcard : (B ls).card ≤ (Nat.gcd ls.1 ls.2).totient := by
        have hfst : ∀ x ∈ B ls, x.1.1 = ls.1 ∧ x.2.1 = ls.2 := fun x hx => by
          have := (Finset.mem_filter.1 hx).2
          rw [← this]; exact ⟨rfl, rfl⟩
        have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.2, x.2.2)) (B ls : Set _) := by
          intro x hx x' hx' h
          simp only [Prod.mk.injEq] at h
          obtain ⟨e₁, e₂⟩ := hfst x hx
          obtain ⟨e₁', e₂'⟩ := hfst x' hx'
          exact Prod.ext (Prod.ext (e₁.trans e₁'.symm) h.1) (Prod.ext (e₂.trans e₂'.symm) h.2)
        rw [← Finset.card_image_of_injOn hinj]
        apply card_le_totient_gcd sq₁ cW₁ cW₂
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨e₁, e₂⟩ := hfst x hx
          obtain ⟨-, -, h₁, h₂, h₃, -⟩ := hS x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
          exact ⟨e₁ ▸ h₁, e₂ ▸ h₃, e₁ ▸ h₂⟩
        · intro y hy y' hy'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
          obtain ⟨e₁, e₂⟩ := hfst x hx
          obtain ⟨e₁', e₂'⟩ := hfst x' hx'
          have hxS := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
          have hxS' := (Finset.mem_filter.1 (Finset.mem_filter.1 hx').1).1
          obtain ⟨k, hk⟩ := hψ x hxS
          obtain ⟨k', hk'⟩ := hψ x' hxS'
          rw [e₁, e₂] at hk
          rw [e₁', e₂'] at hk'
          have hl₁0 : (ls.1 : ℚ) ≠ 0 := by exact_mod_cast sq₁.ne_zero
          have hl₂0 : (ls.2 : ℚ) ≠ 0 := by exact_mod_cast sq₂.ne_zero
          refine ⟨k - k', ?_⟩
          have : ((W * ((ls.2 * x.1.2 + ls.1 * x.2.2 : ℕ) - (ls.2 * x'.1.2 + ls.1 * x'.2.2 : ℕ)) :
              ℤ) : ℚ) = (((ls.1 * ls.2 : ℕ) * (k - k') : ℤ) : ℚ) := by
            push_cast
            have hd : (W : ℚ) * ((x.1.2 : ℚ) / ls.1 + (x.2.2 : ℚ) / ls.2) -
                W * ((x'.1.2 : ℚ) / ls.1 + (x'.2.2 : ℚ) / ls.2) = k - k' := by
              linear_combination hk - hk'
            field_simp at hd
            linear_combination hd
          exact_mod_cast this
      calc F ls * (B ls).card ≤ F ls * (Nat.gcd ls.1 ls.2).totient :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (hF0 ls)
        _ = sieveH W q * sieveH W (t ls) :=
            sieveH_mul_sieveH_mul_totient_gcd sq₁ sq₂ cW₁ cW₂ hm hc
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  -- regroup by `t`
  set V := (Icc 1 R ×ˢ Icc 1 R).filter fun ls => (B ls).Nonempty
  have hVmaps : ∀ ls ∈ V, t ls ∈ Icc 1 R := by
    intro ls hls
    obtain ⟨hls₁, hne⟩ := Finset.mem_filter.1 hls
    obtain ⟨hm, -, ht₁, -, sq₁, sq₂, -, -, hpos⟩ := hstr ls hne
    have hR := (Finset.mem_Icc.1 (Finset.mem_product.1 hls₁).1).2
    have htpos : 0 < t ls := by
      rcases Nat.eq_zero_or_pos (t ls) with h | h
      · rw [h, mul_zero] at hm
        exact absurd hm.symm (Nat.lcm_ne_zero sq₁.ne_zero sq₂.ne_zero)
      · exact h
    exact Finset.mem_Icc.2 ⟨htpos, (Nat.le_of_dvd hpos ht₁).trans hR⟩
  calc ∑ x ∈ S, sieveH W x.1.1 * sieveH W x.2.1
      = ∑ ls ∈ Icc 1 R ×ˢ Icc 1 R, F ls * (B ls).card := by rw [h1, h2]
    _ ≤ ∑ ls ∈ Icc 1 R ×ˢ Icc 1 R,
          if (B ls).Nonempty then sieveH W q * sieveH W (t ls) else 0 := Finset.sum_le_sum h3
    _ = ∑ ls ∈ V, sieveH W q * sieveH W (t ls) := by rw [Finset.sum_filter]
    _ = ∑ t' ∈ Icc 1 R, ∑ ls ∈ V with t ls = t', sieveH W q * sieveH W t' := by
        rw [← Finset.sum_fiberwise_of_maps_to hVmaps]
        refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun ls hls => ?_
        rw [(Finset.mem_filter.1 hls).2]
    _ ≤ ∑ t' ∈ Icc 1 R, (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q *
          (sieveH W q * sieveH W t') := by
        refine Finset.sum_le_sum fun t' ht' => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sieveH_nonneg W q) (sieveH_nonneg W t'))
        rcases (V.filter fun ls => t ls = t').eq_empty_or_nonempty with he | ⟨ls₀, hls₀⟩
        · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
        obtain ⟨hm₀, hc₀, -⟩ := hstr ls₀ (Finset.mem_filter.1 (Finset.mem_filter.1 hls₀).1).2
        have ht₀ := (Finset.mem_filter.1 hls₀).2
        obtain ⟨-, -, -, -, sq₁, sq₂, -⟩ :=
          hstr ls₀ (Finset.mem_filter.1 (Finset.mem_filter.1 hls₀).1).2
        have hqsq : Squarefree q :=
          (squarefree_lcm sq₁ sq₂).squarefree_of_dvd (hm₀ ▸ dvd_mul_right q _)
        rw [ht₀] at hc₀
        have : (V.filter fun ls => t ls = t').card ≤
            3 ^ ArithmeticFunction.cardDistinctFactors q := by
          apply card_pairs_lcm_le hqsq hc₀ (Finset.mem_Icc.1 ht').1
          intro ls hls
          obtain ⟨hlsV, hlt⟩ := Finset.mem_filter.1 hls
          obtain ⟨hm, -, ht₁, ht₂, -⟩ := hstr ls (Finset.mem_filter.1 hlsV).2
          rw [hlt] at hm ht₁ ht₂
          exact ⟨hm.symm, ht₁, ht₂⟩
        exact_mod_cast this
    _ = 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q * sieveG W R := by
        rw [sieveG, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        ring

end TopComb.NumberTheory.ThreePrimeWindows
