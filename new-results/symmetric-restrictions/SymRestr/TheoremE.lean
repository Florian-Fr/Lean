module

public import SymRestr.Lib.HermiteSelberg
public import SymRestr.Lib.TorusAverage
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# The coefficient of Theorem E

Let `k ≥ 1`, let `F_d(y) = ∏_{|ℓ|=d} ⟨ℓ, y⟩` over the vectors `ℓ ∈ ℕᵏ` with the sum `d`, and suppose
that `k` divides `M = ∑ C(dᵢ + k - 1, k - 1)`. The number in this file is `1/k!` times the
coefficient of `(y₁ ⋯ y_k)^{n-1}` in `∏ F_{dᵢ}(y) ∏_{i≠j} (y_i - y_j)`, for `n = k + M/k`. By the
proof of Lemma 5.1 of the manuscript it is the integral of the top Chern class of `⨁ Sym^{dᵢ} S*`
over the Grassmannian of the `k`-dimensional subspaces of `ℂⁿ`. It is the number of the
`k`-dimensional subspaces on which generic forms of the degrees `dᵢ` vanish; this is proved in
`SymRestr/ComplexSubspaces/Count.lean`.

* `SymRestr.complexCountCoeff k d`: the number above;
* `SymRestr.lemma_5_1`: the integral formula of Lemma 5.1 for `1/k!` times the coefficient of
  `(y₁ ⋯ y_k)^{n-1}` in `Φ(y) ∏_{i≠j} (y_i - y_j)`;
* `SymRestr.sum_piAntidiag_apply`, `SymRestr.sum_piAntidiag_mul`, `SymRestr.sum_piAntidiag_sq`: the
  moments of the vectors `ℓ ∈ ℕᵏ` with `|ℓ| = d`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real

namespace SymRestr

/-! ### Definitions -/

/-- The product `F_d(y) = ∏ ⟨ℓ, y⟩` over the `ℓ ∈ ℕᵏ` with `ℓ₁ + ⋯ + ℓ_k = d`. -/
def weightProd (k d : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, ∑ j, (ℓ j : ℚ) • MvPolynomial.X j

/-- The product `∏_{i≠j} (y_i - y_j)`. -/
def offDiagProd (k : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin k) R :=
  ∏ i, ∏ j ∈ univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)

/-- The number `M_d = C(d + k - 1, k - 1)` of the monomials of degree `d` in `k` variables. -/
def monomialCount (k d : ℕ) : ℕ := (d + k - 1).choose (k - 1)

/-- The exponent `(e, …, e)`. -/
def constExp (k e : ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => e

/-- The coefficient of `(y₁ ⋯ y_k)^{n-1}` in `∏ᵢ F_{dᵢ}(y) ∏_{i≠j} (y_i - y_j)`, divided by `k!`,
for `n = k + M/k` and `M = ∑ C(dᵢ + k - 1, k - 1)`. It is defined as a coefficient of an explicit
polynomial, not as a number of subspaces. The definition is used if `k` divides `M`. -/
def complexCountCoeff (k : ℕ) {m : ℕ} (d : Fin m → ℕ) : ℚ :=
  (k.factorial : ℚ)⁻¹ * ((∏ i, weightProd k (d i)) * offDiagProd k ℚ).coeff
    (constExp k (k + (∑ i, monomialCount k (d i)) / k - 1))

/-! ### Lemma 5.1 -/

/-- A product over the pairs `i ≠ j` as a product over the pairs `i < j`. -/
theorem prod_erase_eq_prod_Ioi {R : Type*} [CommMonoid R] {k : ℕ} (f : Fin k → Fin k → R) :
    ∏ i, ∏ j ∈ univ.erase i, f i j = ∏ i, ∏ j ∈ Ioi i, (f i j * f j i) := by
  have h1 (i : Fin k) : ∏ j ∈ univ.erase i, f i j = (∏ j ∈ Ioi i, f i j) * ∏ j ∈ Iio i, f i j := by
    rw [← prod_union]
    · refine prod_congr (Finset.ext fun j => ?_) fun _ _ => rfl
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
      rw [ne_comm, ne_iff_lt_or_gt]
    · exact disjoint_left.2 fun j h h' => lt_asymm (mem_Ioi.1 h) (mem_Iio.1 h')
  simp only [h1, prod_mul_distrib]
  congr 1
  exact prod_comm' (by simp)

/-- On the torus `∏_{i≠j} (z_i - z_j) = |Δ(z)|² (z₁ ⋯ z_k)^{k-1}`. -/
theorem prod_erase_sub_eq {k : ℕ} {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ∏ i, ∏ j ∈ univ.erase i, (z i - z j) =
      ((‖vandProd z‖ ^ 2 : ℝ) : ℂ) * (∏ j, z j) ^ (k - 1) := by
  have h1 : (∏ j, z j) ^ (k - 1) = ∏ i, ∏ j ∈ Ioi i, (z i * z j) := by
    rw [← prod_erase_eq_prod_Ioi fun i _ => z i, ← prod_pow]
    exact prod_congr rfl fun i _ => by
      rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have h2 : ((‖vandProd z‖ ^ 2 : ℝ) : ℂ) =
      ∏ i, ∏ j ∈ Ioi i, ((z j - z i) * (starRingEnd ℂ) (z j - z i)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [vandProd, map_prod, prod_mul_distrib]
  have h3 (j : Fin k) : z j ≠ 0 := norm_ne_zero_iff.1 (by rw [hz j]; exact one_ne_zero)
  have h4 (j : Fin k) : (starRingEnd ℂ) (z j) = (z j)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz j]
    simp
  rw [prod_erase_eq_prod_Ioi, h1, h2, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [map_sub, h4, h4]
  field_simp [h3 i, h3 j]

theorem eval_offDiagProd {k : ℕ} (z : Fin k → ℂ) :
    MvPolynomial.eval z (offDiagProd k ℂ) = ∏ i, ∏ j ∈ univ.erase i, (z i - z j) := by
  simp [offDiagProd, map_prod]

theorem prod_exp_neg_constExp {k : ℕ} (e : ℕ) (θ : Fin k → ℝ) :
    ∏ j, Complex.exp (-(Complex.I * (constExp k e j * θ j))) =
      ((∏ j, torusPoint θ j) ^ e)⁻¹ := by
  rw [← prod_pow, ← prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [torusPoint, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  simp only [constExp, Finsupp.equivFunOnFinite_symm_apply_apply]
  ring

/-- The integrand of Lemma 5.1 on the torus. -/
theorem eval_mul_offDiagProd {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (Φ : MvPolynomial (Fin k) ℂ)
    (θ : Fin k → ℝ) :
    MvPolynomial.eval (torusPoint θ) (Φ * offDiagProd k ℂ) *
        ∏ j, Complex.exp (-(Complex.I * (constExp k (n - 1) j * θ j))) =
      MvPolynomial.eval (torusPoint θ) Φ * ((∏ j, torusPoint θ j) ^ (n - k))⁻¹ *
        ((‖vandProd (torusPoint θ)‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : ∏ j, torusPoint θ j ≠ 0 := prod_ne_zero_iff.2 fun j _ => torusPoint_ne_zero θ j
  rw [prod_exp_neg_constExp, map_mul, eval_offDiagProd, prod_erase_sub_eq (norm_torusPoint θ),
    show n - 1 = (n - k) + (k - 1) by omega, pow_add]
  field_simp

/-- **Lemma 5.1 for the coefficient.** Let `n ≥ k ≥ 1` and let `Φ` be a polynomial in
`y₁, …, y_k`. Then `1/k!` times the coefficient of `(y₁ ⋯ y_k)^{n-1}` in `Φ ∏_{i≠j} (y_i - y_j)` is
`1/(k! (2π)ᵏ) ∫ Φ(z) (z₁ ⋯ z_k)^{-(n-k)} |Δ(z)|² dθ` over `[-π, π]ᵏ`, where `z_j = e^{iθ_j}`. In the
manuscript the left side is the integral of `Φ` over the Grassmannian, for a symmetric polynomial
`Φ` of degree `k(n - k)`. The formula for the coefficient holds for all polynomials. -/
theorem lemma_5_1 {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (Φ : MvPolynomial (Fin k) ℂ) :
    (k.factorial : ℂ)⁻¹ * (Φ * offDiagProd k ℂ).coeff (constExp k (n - 1)) =
      1 / (k.factorial * (2 * π) ^ k) * ∫ θ in torusBox k,
        MvPolynomial.eval (torusPoint θ) Φ * ((∏ j, torusPoint θ j) ^ (n - k))⁻¹ *
          ((‖vandProd (torusPoint θ)‖ ^ 2 : ℝ) : ℂ) := by
  have h := integral_eval_torusPoint (Φ * offDiagProd k ℂ) (constExp k (n - 1))
  simp only [eval_mul_offDiagProd hk hn] at h
  rw [h]
  have : (2 * π : ℂ) ≠ 0 := by simp [pi_ne_zero]
  field_simp

/-! ### Moments of the exponents -/

section Moments

variable {k d : ℕ}

theorem mem_piAntidiag_univ {ℓ : Fin k → ℕ} :
    ℓ ∈ piAntidiag (univ : Finset (Fin k)) d ↔ ∑ j, ℓ j = d := by simp

/-- The number of the `ℓ ∈ ℕᵏ` with `|ℓ| = d` is `M_d`. -/
theorem card_piAntidiag_univ (hk : 1 ≤ k) :
    #(piAntidiag (univ : Finset (Fin k)) d) = monomialCount k d := by
  have h := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin k))) d
  rw [card_univ, Fintype.card_fin] at h
  rw [monomialCount, ← Nat.choose_symm (by omega), show d + k - 1 - (k - 1) = d by omega,
    add_comm d k, ← h, finsuppAntidiag, card_map, card_attach]

/-- A permutation of the coordinates. -/
theorem sum_piAntidiag_comp {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin k))
    (f : (Fin k → ℕ) → M) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, f (ℓ ∘ σ) =
      ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, f ℓ := by
  refine sum_nbij' (fun ℓ => ℓ ∘ σ) (fun ℓ => ℓ ∘ σ.symm) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro ℓ h
    rw [mem_piAntidiag_univ] at h ⊢
    rw [← h]
    exact Equiv.sum_comp σ ℓ
  · intro ℓ h
    rw [mem_piAntidiag_univ] at h ⊢
    rw [← h]
    exact Equiv.sum_comp σ.symm ℓ
  · intro ℓ _
    funext j
    simp
  · intro ℓ _
    funext j
    simp

/-- The power sums do not depend on the coordinate. -/
theorem sum_piAntidiag_coord {M : Type*} [AddCommMonoid M] (f : ℕ → M) (i j : Fin k) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, f (ℓ i) =
      ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, f (ℓ j) := by
  have h := sum_piAntidiag_comp (d := d) (Equiv.swap i j) fun ℓ => f (ℓ j)
  simpa using h

/-- `∑_ℓ ℓ_j = d M_d / k`. -/
theorem sum_piAntidiag_apply (hk : 1 ≤ k) (j : Fin k) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, (ℓ j : ℝ) = d * monomialCount k d / k := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h1 : ∑ i : Fin k, ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, (ℓ i : ℝ) =
      d * monomialCount k d := by
    rw [sum_comm, sum_congr rfl fun ℓ hℓ => show ∑ i, (ℓ i : ℝ) = d by
      exact_mod_cast mem_piAntidiag_univ.1 hℓ, sum_const, card_piAntidiag_univ hk, nsmul_eq_mul,
      mul_comm]
  rw [sum_congr rfl fun i _ => sum_piAntidiag_coord (fun n : ℕ => (n : ℝ)) i j, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [eq_div_iff hk0, mul_comm]
  exact h1

/-- `∑_{a+b=s} (a(a-1) - 2ab) = 0`. -/
theorem sum_antidiagonal_mul_eq_zero (s : ℕ) :
    ∑ p ∈ antidiagonal s, ((p.1 : ℝ) * (p.1 - 1) - 2 * p.1 * p.2) = 0 := by
  have h1 (n : ℕ) (t : ℝ) : ∑ a ∈ range (n + 1), ((a : ℝ) * (a - 1) - 2 * a * (t - a)) =
      n * (n + 1) * (n - t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h2 := h1 s s
  rw [sub_self, mul_zero] at h2
  rw [← h2]
  refine sum_congr rfl fun a ha => ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 ha))]

theorem sum_eq_add_add {M : Type*} [AddCommMonoid M] {i j : Fin k} (hij : i ≠ j) (f : Fin k → M) :
    ∑ x, f x = f i + (f j + ∑ x ∈ (univ.erase i).erase j, f x) := by
  rw [add_sum_erase _ f (mem_erase.2 ⟨hij.symm, mem_univ j⟩), add_sum_erase _ f (mem_univ i)]

/-- `∑_ℓ ℓ_i (ℓ_i - 1) = 2 ∑_ℓ ℓ_i ℓ_j` for `i ≠ j`. The sum of the differences over the vectors
with the same sum `ℓ_i + ℓ_j` and the same other coordinates is zero. -/
theorem sum_piAntidiag_sub_eq_zero {i j : Fin k} (hij : i ≠ j) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, ((ℓ i : ℝ) * (ℓ i - 1) - 2 * ℓ i * ℓ j) = 0 := by
  let T : Finset (Σ _ : Fin k → ℕ, ℕ × ℕ) :=
    {m ∈ piAntidiag (univ : Finset (Fin k)) d | m j = 0}.sigma fun m => antidiagonal (m i)
  have h1 : ∑ t ∈ T, ((t.2.1 : ℝ) * (t.2.1 - 1) - 2 * t.2.1 * t.2.2) = 0 := by
    rw [sum_sigma]
    exact sum_eq_zero fun m _ => sum_antidiagonal_mul_eq_zero (m i)
  rw [← h1]
  let F (ℓ : Fin k → ℕ) : Σ _ : Fin k → ℕ, ℕ × ℕ :=
    ⟨Function.update (Function.update ℓ i (ℓ i + ℓ j)) j 0, (ℓ i, ℓ j)⟩
  let G (t : Σ _ : Fin k → ℕ, ℕ × ℕ) : Fin k → ℕ :=
    Function.update (Function.update t.1 i t.2.1) j t.2.2
  have hrest (ℓ : Fin k → ℕ) (a b : ℕ) :
      ∑ x ∈ (univ.erase i).erase j, Function.update (Function.update ℓ i a) j b x =
        ∑ x ∈ (univ.erase i).erase j, ℓ x := by
    refine sum_congr rfl fun x hx => ?_
    simp only [mem_erase, mem_univ, and_true] at hx
    rw [Function.update_of_ne hx.1, Function.update_of_ne hx.2]
  have hsum (ℓ : Fin k → ℕ) (a b : ℕ) :
      ∑ x, Function.update (Function.update ℓ i a) j b x =
        a + (b + ∑ x ∈ (univ.erase i).erase j, ℓ x) := by
    rw [sum_eq_add_add hij, hrest, Function.update_of_ne hij, Function.update_self,
      Function.update_self]
  refine sum_nbij' F G ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro ℓ hℓ
    rw [mem_piAntidiag_univ, sum_eq_add_add hij] at hℓ
    simp only [F, T, mem_sigma, mem_filter, mem_piAntidiag_univ, hsum, mem_antidiagonal,
      Function.update_self, Function.update_of_ne hij, and_true]
    omega
  · rintro ⟨m, a, b⟩ ht
    simp only [T, mem_sigma, mem_filter, mem_piAntidiag_univ, mem_antidiagonal] at ht
    rw [sum_eq_add_add hij] at ht
    simp only [G, mem_piAntidiag_univ, hsum]
    omega
  · intro ℓ _
    funext x
    simp only [F, G]
    by_cases hx : x = j
    · subst hx
      simp
    · by_cases hx' : x = i
      · subst hx'
        simp [hx]
      · simp [hx, hx']
  · rintro ⟨m, a, b⟩ ht
    simp only [T, mem_sigma, mem_filter, mem_piAntidiag_univ, mem_antidiagonal] at ht
    simp only [F, G]
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · funext x
      by_cases hx : x = j
      · subst hx
        simp [ht.1.2]
      · by_cases hx' : x = i
        · subst hx'
          simp [hx, ht.2]
        · simp [hx, hx']
    · simp [hij]

/-- The number `∑_ℓ ℓ_i ℓ_j = d(d-1) M_d / (k(k+1))`, for `i ≠ j`. -/
def mixedMoment (k d : ℕ) : ℝ := d * (d - 1) * monomialCount k d / (k * (k + 1))

theorem sum_piAntidiag_sq_and_mul (hk : 1 ≤ k) : (∀ j : Fin k,
      ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, (ℓ j : ℝ) ^ 2 =
        d * monomialCount k d / k + 2 * mixedMoment k d) ∧ ∀ i j : Fin k, i ≠ j →
      ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, (ℓ i : ℝ) * ℓ j = mixedMoment k d := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  let P := piAntidiag (univ : Finset (Fin k)) d
  let j₀ : Fin k := ⟨0, by omega⟩
  let S₁ : ℝ := d * monomialCount k d / k
  let S₂ : ℝ := ∑ ℓ ∈ P, (ℓ j₀ : ℝ) ^ 2
  have h2 (j : Fin k) : ∑ ℓ ∈ P, (ℓ j : ℝ) ^ 2 = S₂ :=
    sum_piAntidiag_coord (fun n : ℕ => (n : ℝ) ^ 2) j j₀
  have h11 (i j : Fin k) (hij : i ≠ j) : ∑ ℓ ∈ P, (ℓ i : ℝ) * ℓ j = (S₂ - S₁) / 2 := by
    have h := sum_piAntidiag_sub_eq_zero (d := d) hij
    have h' : ∑ ℓ ∈ P, ((ℓ i : ℝ) * (ℓ i - 1) - 2 * ℓ i * ℓ j) =
        ∑ ℓ ∈ P, (ℓ i : ℝ) ^ 2 - ∑ ℓ ∈ P, (ℓ i : ℝ) - 2 * ∑ ℓ ∈ P, (ℓ i : ℝ) * ℓ j := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun ℓ _ => by ring
    rw [h, h2 i, sum_piAntidiag_apply hk i] at h'
    linarith
  -- the sum of the squares `(ℓ₁ + ⋯ + ℓ_k)² = d²`
  have h3 : (k : ℝ) * S₂ + k * (k - 1) * ((S₂ - S₁) / 2) = d ^ 2 * monomialCount k d := by
    have h4 : ∑ ℓ ∈ P, (∑ i, (ℓ i : ℝ)) * ∑ j, (ℓ j : ℝ) = d ^ 2 * monomialCount k d := by
      rw [sum_congr rfl fun ℓ hℓ => show (∑ i, (ℓ i : ℝ)) * ∑ j, (ℓ j : ℝ) = d ^ 2 by
        have : ∑ i, (ℓ i : ℝ) = d := by exact_mod_cast mem_piAntidiag_univ.1 hℓ
        rw [this, sq], sum_const, card_piAntidiag_univ hk, nsmul_eq_mul, mul_comm]
    rw [← h4]
    simp only [sum_mul_sum]
    rw [sum_comm]
    have h5 (i : Fin k) : ∑ ℓ ∈ P, ∑ j, (ℓ i : ℝ) * ℓ j = S₂ + (k - 1) * ((S₂ - S₁) / 2) := by
      rw [sum_comm, ← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun j hj =>
        h11 i j (ne_of_mem_erase hj).symm, sum_const, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one, ← h2 i]
      congr 1
      exact sum_congr rfl fun ℓ _ => (sq _).symm
    simp only [h5]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : (S₂ - S₁) / 2 = mixedMoment k d := by
    rw [mixedMoment, eq_div_iff (mul_ne_zero hk0 hk1)]
    have h5 : (k : ℝ) * S₁ = d * monomialCount k d := mul_div_cancel₀ _ hk0
    linear_combination h3 - h5
  refine ⟨fun j => ?_, fun i j hij => (h11 i j hij).trans h4⟩
  rw [h2 j, ← h4]
  ring

/-- `∑_ℓ ℓ_j² = d M_d / k + 2 d(d-1) M_d / (k(k+1))`. -/
theorem sum_piAntidiag_sq (hk : 1 ≤ k) (j : Fin k) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, (ℓ j : ℝ) ^ 2 =
      d * monomialCount k d / k + 2 * mixedMoment k d := (sum_piAntidiag_sq_and_mul hk).1 j

/-- `∑_ℓ ℓ_i ℓ_j = d(d-1) M_d / (k(k+1))` for `i ≠ j`. -/
theorem sum_piAntidiag_mul (hk : 1 ≤ k) {i j : Fin k} (hij : i ≠ j) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) d, (ℓ i : ℝ) * ℓ j = mixedMoment k d :=
  (sum_piAntidiag_sq_and_mul hk).2 i j hij

end Moments

end SymRestr
