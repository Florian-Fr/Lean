module

public import SymRestr.Lib.Schur.Rule
public import SymRestr.Lib.Torus.Ideal

/-!
# Odd powers of `∏_{i<j} (x_i + x_j)` times the Vandermonde product

Let `s = ∏_{i<j} (x_i + x_j)` and `ρ = (r - 1, …, 1, 0)`, and let `a_v` be the alternant with the
exponents `v`. For every `t ≥ 1` the polynomial `s^{2t+1} · a_ρ` has a positive coefficient at a
monomial whose exponents are at most `r / 2 + (t + 1)(r - 1)`.

*Proof.* By the rule `pairProd_mul_alternant`, a sum of alternants `a_w` with strictly decreasing
`w` remains such a sum after multiplication with `s`, and if `a_v` is among the summands and `T`
is a tableau that satisfies the condition of the rule for `v`, then `a_{v + wt T}` is among the
new summands. For `u < r` let `T_u` be the tableau with columns of heights `1, …, r - 1` such
that the columns of height `h ≤ u` contain the `h` largest numbers and the other columns contain
the numbers `1, …, h`. It satisfies the condition for all `v` if `u = 0`, and for all `v` with
differences at least `2` for every `u`. We have `wt T_0 = ρ` and `wt T_{r-1} = (0, 1, …, r - 1)`,
and for `u = ⌊(r - 1) / 2⌋` the vector `μ = wt T_u` is constant with value `(r - 1) / 2` for odd
`r`, and has `r / 2` entries `r / 2` followed by `r / 2` entries `r / 2 - 1` for even `r`. With
`T_0`, `T_u` and `T_{r-1}` we get
`ρ → 2ρ → 2ρ + μ → μ + ρ + (r - 1, …, r - 1)`,
and `T_0`, `T_{r-1}` add `(r - 1, …, r - 1)` again for each factor `s²`. So `s^{2t+1} · a_ρ` has the
summand `a_v` with `v = μ + ρ + t (r - 1, …, r - 1)`, and the coefficient of `x^v` is the number of
summands equal to `a_v`.

* `SymRestr.Schur.HasSummand`: sums of alternants with a given summand;
* `SymRestr.Schur.HasSummand.mul_split`: multiplication with `s`;
* `SymRestr.Schur.coeff_pairProd_pow_pos`: the positive coefficient;
* `SymRestr.even_not_mem`: the consequence for the ideal `(x₁ⁿ, …, xᵣⁿ)`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace SymRestr

namespace Schur

variable {r : ℕ} {v w : ℕ → ℕ} {f : MvPolynomial (Fin r) ℚ}

/-- `f` is a sum of alternants `a_w` with strictly decreasing `w`, and `a_v` is a summand. -/
def HasSummand (r : ℕ) (f : MvPolynomial (Fin r) ℚ) (v : ℕ → ℕ) : Prop :=
  ∃ M : Multiset (ℕ → ℕ), (∀ w ∈ M, IsStrict r w) ∧ f = (M.map (alternant r)).sum ∧
    ∃ w ∈ M, ∀ i < r, w i = v i

theorem hasSummand_alternant (hv : IsStrict r v) : HasSummand r (alternant r v) v :=
  ⟨{v}, by simpa using hv, by simp, v, by simp, fun _ _ => rfl⟩

/-- The coefficient at the exponents of a summand is positive. -/
theorem HasSummand.coeff_pos (h : HasSummand r f v) : 0 < f.coeff (expo r v) := by
  obtain ⟨M, hM, rfl, w, hw, hwv⟩ := h
  have he : expo r v = expo r w := Finsupp.ext fun i => (hwv i i.2).symm
  have h0 : ∀ N : Multiset (ℕ → ℕ), (∀ w ∈ N, IsStrict r w) →
      0 ≤ ((N.map (alternant r)).sum).coeff (expo r w) := by
    intro N
    induction N using Multiset.induction with
    | empty => simp
    | cons a N ih =>
      intro hN
      rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_alternant (hN a (Multiset.mem_cons_self a N)) (hM w hw)]
      have := ih fun b hb => hN b (Multiset.mem_cons_of_mem hb)
      split_ifs <;> linarith
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [he, Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_alternant (hM w hw) (hM w hw), ite_eq_left rfl]
  have := h0 N fun b hb => hM b (Multiset.mem_cons_of_mem hb)
  linarith

/-- If `a_v` is a summand of `f` and the tableau `T` satisfies the condition of the rule for `v`,
then `a_{v + wt T}` is a summand of `s · f`. -/
theorem HasSummand.mul (h : HasSummand r f v) {g : ℕ → ℕ → ℕ} (hg : IsPattern r g)
    (hgood : Good r v g) : HasSummand r (pairProd r * f) (v + weight r g) := by
  classical
  obtain ⟨M, hM, rfl, w, hw, hwv⟩ := h
  have hgood' : Good r w g := fun k j hk => by
    have := hgood k j hk
    rwa [gap, ← hwv k (by omega), ← hwv (k + 1) hk] at this
  refine ⟨M.bind fun w => {g ∈ patterns r | Good r w g}.val.map fun g => w + weight r g,
    fun a ha => ?_, ?_, w + weight r g, ?_, fun i hi => ?_⟩
  · obtain ⟨w, -, ha⟩ := Multiset.mem_bind.1 ha
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 ha
    have hg := mem_filter.1 (Finset.mem_def.2 hg)
    exact hg.2.isStrict (mem_patterns.1 hg.1)
  · rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun w hw => ?_)
    rw [pairProd_mul_alternant (hM w hw), Multiset.map_map]
    rfl
  · exact Multiset.mem_bind.2 ⟨w, hw, Multiset.mem_map.2
      ⟨g, Finset.mem_def.1 (mem_filter.2 ⟨mem_patterns.2 hg, hgood'⟩), rfl⟩⟩
  · rw [Pi.add_apply, Pi.add_apply, hwv i hi]

/-- Multiplication with `s`, for the tableaux `splitPattern`. -/
theorem HasSummand.mul_split (h : HasSummand r f v) {u : ℕ} (hu : u < r) (hv : IsStrict r v)
    (h2 : u = 0 ∨ ∀ k, k + 1 < r → v (k + 1) + 2 ≤ v k)
    (hw : ∀ k < r, w k = v k + ((u + k + 1 - r) + (r - 1 - max k u))) :
    HasSummand r (pairProd r * f) w := by
  obtain ⟨M, hM, hf, a, ha, hav⟩ := h.mul (isPattern_split hu) (good_split hu hv h2)
  refine ⟨M, hM, hf, a, ha, fun i hi => ?_⟩
  rw [hav i hi, Pi.add_apply, weight_split hu hi, hw i hi]

/-- The vector `μ + ρ + t (r - 1, …, r - 1)`. -/
def balanced (r t k : ℕ) : ℕ :=
  ((r - 1) / 2 + k + 1 - r) + (r - 1 - max k ((r - 1) / 2)) + (r - 1 - k) + t * (r - 1)

theorem isStrict_balanced (r t : ℕ) : IsStrict r (balanced r t) := fun k hk => by
  simp only [balanced]
  omega

theorem balanced_le {t k : ℕ} (hk : k < r) : balanced r t k ≤ r / 2 + (t + 1) * (r - 1) := by
  have : (t + 1) * (r - 1) = t * (r - 1) + (r - 1) := by ring
  simp only [balanced]
  omega

theorem hasSummand_pow (hr : 0 < r) (t : ℕ) :
    HasSummand r (pairProd r ^ (2 * (t + 1) + 1) * alternant r (staircase r))
      (balanced r (t + 1)) := by
  induction t with
  | zero =>
    have h1 : HasSummand r (pairProd r * alternant r (staircase r)) fun k => 2 * (r - 1 - k) :=
      (hasSummand_alternant (isStrict_staircase r)).mul_split hr (isStrict_staircase r)
        (Or.inl rfl) fun k _ => by simp only [staircase]; omega
    have h2 : HasSummand r (pairProd r * (pairProd r * alternant r (staircase r))) fun k =>
        2 * (r - 1 - k) + (((r - 1) / 2 + k + 1 - r) + (r - 1 - max k ((r - 1) / 2))) :=
      h1.mul_split (u := (r - 1) / 2) (by omega) (fun k hk => by dsimp only; omega)
        (Or.inr fun k hk => by omega) fun k _ => rfl
    have h3 := h2.mul_split (w := balanced r (0 + 1)) (u := r - 1) (by omega)
      (fun k hk => by dsimp only; omega) (Or.inr fun k hk => by omega)
      fun k hk => by simp only [balanced]; omega
    have e : pairProd r ^ (2 * (0 + 1) + 1) * alternant r (staircase r) =
        pairProd r * (pairProd r * (pairProd r * alternant r (staircase r))) := by ring
    rw [e]
    exact h3
  | succ t ih =>
    have hb := isStrict_balanced r (t + 1)
    have h1 : HasSummand r (pairProd r *
        (pairProd r ^ (2 * (t + 1) + 1) * alternant r (staircase r))) fun k =>
        balanced r (t + 1) k + (r - 1 - k) :=
      ih.mul_split hr hb (Or.inl rfl) fun k _ => by omega
    have hm : (t + 1 + 1) * (r - 1) = (t + 1) * (r - 1) + (r - 1) := by ring
    have h2 := h1.mul_split (w := balanced r (t + 1 + 1)) (u := r - 1) (by omega)
      (fun k hk => by have := hb k hk; dsimp only; omega)
      (Or.inr fun k hk => by have := hb k hk; omega)
      fun k hk => by simp only [balanced]; omega
    have e : pairProd r ^ (2 * (t + 1 + 1) + 1) * alternant r (staircase r) = pairProd r *
        (pairProd r * (pairProd r ^ (2 * (t + 1) + 1) * alternant r (staircase r))) := by ring
    rw [e]
    exact h2

/-- For `t ≥ 1`, the polynomial `s^{2t+1} · a_ρ` has a positive coefficient at an exponent vector
with all entries at most `r / 2 + (t + 1)(r - 1)`. -/
theorem coeff_pairProd_pow_pos (hr : 0 < r) {t : ℕ} (ht : 0 < t) :
    ∃ a : Fin r →₀ ℕ, (∀ j, a j ≤ r / 2 + (t + 1) * (r - 1)) ∧
      0 < (pairProd r ^ (2 * t + 1) * alternant r (staircase r)).coeff a := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  exact ⟨_, fun j => balanced_le j.2, (hasSummand_pow hr t).coeff_pos⟩

theorem exists_alternant_eq (r : ℕ) : ∃ d : MvPolynomial (Fin r) ℚ,
    alternant r (staircase r) = (∏ i, ∏ j ∈ Ioi i, (X i - X j)) * d := by
  refine ⟨((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) : MvPolynomial (Fin r) ℚ) *
    ∏ i : Fin r, ∏ _j ∈ Ioi i, (-1), ?_⟩
  rw [alternant_staircase, zsmul_eq_mul, mul_left_comm]
  simp only [← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

end Schur

open Schur

/-- For `t ≥ 1` and `m = 2t`, the product
`(∏_i 2x_i)^m · (∏_{i<j} (x_i + x_j))^m · ∏_i x_i · ∏_{i<j} (x_i² - x_j²)` is not in the ideal
`(x₁ⁿ, …, xᵣⁿ)` if `2n ≥ (m + 3)r + m + 1`. -/
theorem even_not_mem {r t n : ℕ} (hr : 0 < r) (ht : 0 < t)
    (hn : (2 * t + 3) * r + 2 * t + 1 ≤ 2 * n) :
    ((∏ i : Fin r, (X i + X i)) * ∏ i, ∏ j ∈ Ioi i, (X i + X j)) ^ (2 * t) * stiefelProd r ℚ ∉
      powIdeal (Fin r) ℚ n := by
  obtain ⟨d, hd⟩ := exists_alternant_eq r
  refine left_not_mem_of_mul_not_mem (Q := d) ?_
  have h : ((∏ i : Fin r, (X i + X i)) * ∏ i, ∏ j ∈ Ioi i, (X i + X j)) ^ (2 * t) *
      stiefelProd r ℚ * d = monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin r => 2 * t + 1)
        ((2 : ℚ) ^ (r * (2 * t))) * (pairProd r ^ (2 * t + 1) * alternant r (staircase r)) := by
    have h1 : monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin r => 2 * t + 1)
        ((2 : ℚ) ^ (r * (2 * t))) =
        (∏ i : Fin r, (X i + X i)) ^ (2 * t) * ∏ i, (X i : MvPolynomial (Fin r) ℚ) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      change _ * ∏ i, X i ^ (2 * t + 1) = _
      simp only [← two_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        Finset.prod_pow, mul_pow, ← pow_mul, map_pow]
      rw [show (C 2 : MvPolynomial (Fin r) ℚ) = 2 from map_ofNat C 2]
      ring
    have h2 : ∏ i : Fin r, ∏ j ∈ Ioi i, (X i ^ 2 - X j ^ 2 : MvPolynomial (Fin r) ℚ) =
        (∏ i, ∏ j ∈ Ioi i, (X i + X j)) * ∏ i, ∏ j ∈ Ioi i, (X i - X j) := by
      simp only [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
    rw [stiefelProd, h1, h2, hd, pairProd]
    ring
  rw [h, not_mem_powIdeal_iff]
  obtain ⟨a, ha, hpos⟩ := coeff_pairProd_pow_pos hr ht
  refine ⟨(Finsupp.equivFunOnFinite.symm fun _ : Fin r => 2 * t + 1) + a, fun j => ?_, ?_⟩
  · change 2 * t + 1 + a j < n
    have h1 := ha j
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    have h2 : (2 * t + 3) * (q + 1) = 2 * ((t + 1) * q) + q + 2 * t + 3 := by ring
    omega
  · rw [coeff_monomial_mul]
    exact mul_ne_zero (by positivity) hpos.ne'

end SymRestr
