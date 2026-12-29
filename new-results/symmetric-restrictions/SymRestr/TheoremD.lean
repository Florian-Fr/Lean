module

public import SymRestr.TheoremBOdd
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# The coefficient of Theorem D

Let `d₁, …, dₘ` be odd and `τ = ¼ ∑ C(dᵢ + 3, 3)`. For `n = τ + 4` let `e(E)` be the product of the
linear forms of the weights of `T²` on the forms of the degrees `d₁, …, dₘ`. The number in this file
is `N_ℝ(d) = |[x^{n-2} y^{n-4}] x² e(E) - [x^{n-4} y^{n-2}] x² e(E)|`. By (2.2) of the manuscript it
is one quarter of the absolute value of the integral of `x² e(E)` over the manifold of the pairs of
orthogonal oriented planes in `ℝⁿ`. This file contains the formula of Theorem D for this number.
It is the absolute value of a signed count of 4-dimensional subspaces; this is proved in
`SymRestr/RealSubspaces/Count.lean`.

* `SymRestr.realCountCoeff d`: the number above;
* `SymRestr.factorC d`, `SymRestr.polyG d`, `SymRestr.varV d`: the number `c_d`, the polynomial
  `g_d` and the number `v_d` of Theorem D;
* `SymRestr.prod_weightIndex_two`: a product over the weights of `T²` with their multiplicities;
* `SymRestr.theorem_D_formula`: `N_ℝ(d) = ∏ c_{dᵢ} · ([t^{b/2}] g + [t^{b/2-1}] g)` for
  `g = ∏ g_{dᵢ}`, whose degree `b` is even.
-/

@[expose] public section

noncomputable section

open Finset

namespace SymRestr

/-! ### Definitions -/

/-- The product `e(E)` of the linear forms `ux + vy` of the weights `(u, v)` of `T²` on the forms of
the degrees `d₁, …, dₘ`, up to sign and with multiplicities. -/
def eulerProductTwo {m : ℕ} (d : Fin m → ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∏ l : Σ i, WeightIndex 2 (d i), ∑ j, (weight l.2.1 j : ℚ) • MvPolynomial.X j

/-- The number `|[x^{n-2} y^{n-4}] x² e(E) - [x^{n-4} y^{n-2}] x² e(E)|` for `n = τ + 4`, where `τ`
is `SymRestr.tau d` and `e(E)` is `SymRestr.eulerProductTwo d`. It is defined as a coefficient of an
explicit polynomial, not as a number of subspaces. -/
def realCountCoeff {m : ℕ} (d : Fin m → ℕ) : ℚ :=
  |(MvPolynomial.X 0 ^ 2 * eulerProductTwo d).coeff
      (Finsupp.single 0 (tau d + 2) + Finsupp.single 1 (tau d)) -
    (MvPolynomial.X 0 ^ 2 * eulerProductTwo d).coeff
      (Finsupp.single 0 (tau d) + Finsupp.single 1 (tau d + 2))|

/-- The pairs `(u, v)` with `u, v ≥ 1`, `u + v ≤ d` and `u + v` odd. -/
def oddPairs (d : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ Icc 1 d ×ˢ Icc 1 d | p.1 + p.2 ≤ d ∧ Odd (p.1 + p.2)}

/-- The exponent `(d - u - v)/2 + 1`. -/
def pairMult (d : ℕ) (p : ℕ × ℕ) : ℕ := (d - p.1 - p.2) / 2 + 1

/-- The number `c_d = ∏ u^{d-u+2}` over the odd `u` with `1 ≤ u ≤ d`. -/
def factorC (d : ℕ) : ℕ := ∏ u ∈ Icc 1 d with Odd u, u ^ (d - u + 2)

/-- The polynomial `g_d(t) = ∏ (u² t + v²)^{(d-u-v)/2+1}` over the pairs `(u, v)` with `u, v ≥ 1`,
`u + v ≤ d` and `u + v` odd. -/
def polyG (d : ℕ) : Polynomial ℕ :=
  ∏ p ∈ oddPairs d,
    (Polynomial.C (p.1 ^ 2) * Polynomial.X + Polynomial.C (p.2 ^ 2)) ^ pairMult d p

/-- The number `v_d = ∑ ((d-u-v)/2+1) u²v²/(u²+v²)²` over the pairs `(u, v)` with `u, v ≥ 1`,
`u + v ≤ d` and `u + v` odd. -/
def varV (d : ℕ) : ℝ :=
  ∑ p ∈ oddPairs d, (pairMult d p : ℝ) * ((p.1 : ℝ) ^ 2 * p.2 ^ 2 / ((p.1 : ℝ) ^ 2 + p.2 ^ 2) ^ 2)

theorem mem_oddPairs {d : ℕ} {p : ℕ × ℕ} :
    p ∈ oddPairs d ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ d ∧ Odd (p.1 + p.2) := by
  simp only [oddPairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1.1, h2.1, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, by omega⟩, h2, by omega⟩, h3, h4⟩

/-- The pairs and their multiplicities are symmetric. -/
theorem sum_oddPairs_swap {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ oddPairs d, f p.swap = ∑ p ∈ oddPairs d, f p :=
  sum_nbij' Prod.swap Prod.swap
    (fun p hp => by
      rw [mem_oddPairs] at hp ⊢
      exact ⟨hp.2.1, hp.1, by simpa [add_comm] using hp.2.2⟩)
    (fun p hp => by
      rw [mem_oddPairs] at hp ⊢
      exact ⟨hp.2.1, hp.1, by simpa [add_comm] using hp.2.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

theorem pairMult_swap (d : ℕ) (p : ℕ × ℕ) : pairMult d p.swap = pairMult d p := by
  simp only [pairMult, Prod.fst_swap, Prod.snd_swap]
  rw [Nat.sub_right_comm]

/-! ### The weights with their multiplicities -/

/-- **The multiplicity (3.1).** The weight `(u, v)` occurs `(d - |u| - |v|)/2 + 1` times. -/
theorem card_weight_eq_two {d : ℕ} {u v : ℤ} (hp : 0 < u ∨ u = 0 ∧ 0 < v)
    (hd : u.natAbs + v.natAbs ≤ d) (he : 2 ∣ d - u.natAbs - v.natAbs) :
    #{l : WeightIndex 2 d | (weight l.1 0, weight l.1 1) = (u, v)} =
      (d - u.natAbs - v.natAbs) / 2 + 1 := by
  set N := (d - u.natAbs - v.natAbs) / 2 with hN
  rw [← card_range (N + 1), eq_comm]
  let F (i : ℕ) : ExpPair 2 := Finsupp.equivFunOnFinite.symm
    (Sum.elim ![i + u.toNat, N - i + v.toNat] ![i + (-u).toNat, N - i + (-v).toNat])
  have hF (i : ℕ) (hi : i < N + 1) : (F i).degree = d ∧ IsPos (weight (F i)) := by
    refine ⟨?_, isPos_two_iff.2 ?_⟩
    · rw [degree_expPair]
      simp only [F, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · simp only [F, weight, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  refine card_bij (fun i hi => ⟨F i, hF i (mem_range.1 hi)⟩) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, F, weight,
      Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · intro i _ i' _ h
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h) (.inl 0)
    simp only [F, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl,
      Matrix.cons_val_zero] at h1
    omega
  · rintro ⟨l, h1, h2⟩ hl
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, weight] at hl
    rw [degree_expPair] at h1
    refine ⟨min (l (.inl 0)) (l (.inr 0)), mem_range.2 (by omega), Subtype.ext ?_⟩
    refine expPair_ext ?_ ?_ ?_ ?_ <;>
    · simp only [F, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega

/-- **The product (2.4) for `T²` and odd degrees.** The weights are `(u, 0)` and `(0, u)` with odd
`u`, each `(d - u)/2 + 1` times, and `(u, v)` and `(u, -v)` with `u, v ≥ 1` and `u + v` odd, each
`(d - u - v)/2 + 1` times. -/
theorem prod_weightIndex_two {M : Type*} [CommMonoid M] {d : ℕ} (hd : Odd d) (F : ℤ × ℤ → M) :
    ∏ l : WeightIndex 2 d, F (weight l.1 0, weight l.1 1) =
      (∏ u ∈ Icc 1 d with Odd u, (F (u, 0) * F (0, u)) ^ ((d - u) / 2 + 1)) *
        ∏ p ∈ oddPairs d, (F (p.1, p.2) * F (p.1, -p.2)) ^ pairMult d p := by
  classical
  obtain ⟨r, hr⟩ := hd
  let U : Finset ℕ := {u ∈ Icc 1 d | Odd u}
  have hU (u : ℕ) : u ∈ U ↔ 1 ≤ u ∧ u ≤ d ∧ u % 2 = 1 := by
    simp only [U, mem_filter, mem_Icc, Nat.odd_iff, and_assoc]
  have hP (p : ℕ × ℕ) : p ∈ oddPairs d ↔
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ d ∧ (p.1 + p.2) % 2 = 1 := by
    rw [mem_oddPairs, Nat.odd_iff]
  let f1 (u : ℕ) : ℤ × ℤ := (u, 0)
  let f2 (u : ℕ) : ℤ × ℤ := (0, u)
  let f3 (p : ℕ × ℕ) : ℤ × ℤ := (p.1, p.2)
  let f4 (p : ℕ × ℕ) : ℤ × ℤ := (p.1, -p.2)
  have hf1 : Function.Injective f1 := fun a b h => by simpa [f1] using h
  have hf2 : Function.Injective f2 := fun a b h => by simpa [f2] using h
  have hf3 : Function.Injective f3 := fun a b h => by
    simp only [f3, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  have hf4 : Function.Injective f4 := fun a b h => by
    simp only [f4, Prod.mk.injEq, Nat.cast_inj, neg_inj] at h
    exact Prod.ext h.1 h.2
  let T : Finset (ℤ × ℤ) :=
    (U.image f1 ∪ U.image f2) ∪ ((oddPairs d).image f3 ∪ (oddPairs d).image f4)
  have hT : ∀ l ∈ (univ : Finset (WeightIndex 2 d)), (weight l.1 0, weight l.1 1) ∈ T := by
    rintro ⟨l, h1, h2⟩ -
    have h2 := isPos_two_iff.1 h2
    rw [degree_expPair] at h1
    simp only [weight] at h2
    simp only [T, mem_union, mem_image, weight, f1, f2, f3, f4, Prod.mk.injEq, hU, hP,
      Prod.exists]
    set a := l (.inl 0)
    set b := l (.inr 0)
    set a' := l (.inl 1)
    set b' := l (.inr 1)
    by_cases h0 : (a' : ℤ) - b' = 0
    · exact .inl (.inl ⟨a - b, by omega, by omega, by omega⟩)
    · by_cases h0' : (a : ℤ) - b = 0
      · exact .inl (.inr ⟨a' - b', by omega, by omega, by omega⟩)
      · by_cases h3 : 0 < (a' : ℤ) - b'
        · exact .inr (.inl ⟨a - b, a' - b', by omega, by omega, by omega⟩)
        · exact .inr (.inr ⟨a - b, b' - a', by omega, by omega, by omega⟩)
  have key (w : ℤ × ℤ) (hw : w ∈ T) :
      ∏ l : WeightIndex 2 d with (weight l.1 0, weight l.1 1) = w,
        F (weight l.1 0, weight l.1 1) = F w ^ ((d - w.1.natAbs - w.2.natAbs) / 2 + 1) := by
    rw [prod_congr rfl fun l hl => congrArg F (mem_filter.1 hl).2, prod_const]
    congr 1
    simp only [T, mem_union, mem_image, f1, f2, f3, f4, hU, hP, Prod.exists] at hw
    rcases hw with (⟨u, h, rfl⟩ | ⟨u, h, rfl⟩) | (⟨u, v, h, rfl⟩ | ⟨u, v, h, rfl⟩) <;>
      exact card_weight_eq_two (by omega) (by omega) (by omega)
  rw [← prod_fiberwise_of_maps_to hT, prod_congr rfl key, prod_union, prod_union, prod_union,
    prod_image hf1.injOn, prod_image hf2.injOn, prod_image hf3.injOn, prod_image hf4.injOn,
    ← prod_mul_distrib, ← prod_mul_distrib]
  · refine congrArg₂ _ (prod_congr rfl fun u _ => ?_) (prod_congr rfl fun p _ => ?_)
    · simp [f1, f2, mul_pow]
    · simp [f3, f4, mul_pow, pairMult]
  · refine disjoint_left.2 fun w h h' => ?_
    simp only [mem_image, f3, f4, hP, Prod.exists] at h h'
    obtain ⟨u, v, h1, rfl⟩ := h
    obtain ⟨u', v', h1', h2⟩ := h'
    simp only [Prod.mk.injEq] at h2
    omega
  · refine disjoint_left.2 fun w h h' => ?_
    simp only [mem_image, f1, f2, hU] at h h'
    obtain ⟨u, h1, rfl⟩ := h
    obtain ⟨u', h1', h2⟩ := h'
    simp only [Prod.mk.injEq] at h2
    omega
  · refine disjoint_left.2 fun w h h' => ?_
    simp only [mem_union, mem_image, f1, f2, f3, f4, hU, hP, Prod.exists] at h h'
    rcases h with ⟨u, h, rfl⟩ | ⟨u, h, rfl⟩ <;>
    rcases h' with ⟨u', v', h', h2⟩ | ⟨u', v', h', h2⟩ <;>
    · simp only [Prod.mk.injEq] at h2
      omega

/-! ### The formula -/

/-- The degree `b_d = ∑ ((d-u-v)/2+1)` of `g_d`. -/
def degG (d : ℕ) : ℕ := ∑ p ∈ oddPairs d, pairMult d p

/-- The number `A_d = ∑ ((d-u)/2+1)` of the weights `(u, 0)`, with odd `u` and `1 ≤ u ≤ d`. -/
def axisCount (d : ℕ) : ℕ := ∑ u ∈ Icc 1 d with Odd u, ((d - u) / 2 + 1)

theorem linear_ne_zero {p : ℕ × ℕ} {d : ℕ} (hp : p ∈ oddPairs d) :
    (Polynomial.C (p.1 ^ 2) * Polynomial.X + Polynomial.C (p.2 ^ 2) : Polynomial ℕ) ≠ 0 := by
  have h1 : p.1 ^ 2 ≠ 0 := pow_ne_zero _ (by have := (mem_oddPairs.1 hp).1; omega)
  intro h
  have := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_linear h1] at this
  simp at this

theorem polyG_ne_zero (d : ℕ) : polyG d ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp => pow_ne_zero _ (linear_ne_zero hp)

theorem natDegree_polyG (d : ℕ) : (polyG d).natDegree = degG d := by
  rw [polyG, Polynomial.natDegree_prod _ _ fun p hp => pow_ne_zero _ (linear_ne_zero hp)]
  refine sum_congr rfl fun p hp => ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_linear
    (pow_ne_zero _ (by have := (mem_oddPairs.1 hp).1; omega)), mul_one]

theorem natDegree_prod_polyG {m : ℕ} (d : Fin m → ℕ) :
    (∏ i, polyG (d i)).natDegree = ∑ i, degG (d i) := by
  rw [Polynomial.natDegree_prod _ _ fun i _ => polyG_ne_zero _]
  exact sum_congr rfl fun i _ => natDegree_polyG _

/-- The degree of `g_d` is even: the pairs `(u, v)` and `(v, u)` are different and have the same
multiplicity. -/
theorem even_degG (d : ℕ) : Even (degG d) := by
  have h : ∑ p ∈ oddPairs d with p.1 < p.2, pairMult d p =
      ∑ p ∈ oddPairs d with ¬p.1 < p.2, pairMult d p := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      fun p _ => (pairMult_swap d p).symm
    all_goals
      rintro ⟨u, v⟩ hp
      simp only [mem_filter, mem_oddPairs, Prod.fst_swap, Prod.snd_swap, Nat.odd_iff] at hp ⊢
      omega
  rw [degG, ← sum_filter_add_sum_filter_not _ fun p => p.1 < p.2, h]
  exact ⟨_, rfl⟩

/-- The number of the weights is `2 (A_d + b_d)`. -/
theorem card_weightIndex_two_odd {d : ℕ} (hd : Odd d) :
    Fintype.card (WeightIndex 2 d) = 2 * (axisCount d + degG d) := by
  have h := prod_weightIndex_two hd fun _ => 2
  simp only [prod_const, card_univ, ← pow_two, ← pow_mul] at h
  rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← mul_sum, ← mul_sum, ← pow_add, ← mul_add] at h
  exact Nat.pow_right_injective le_rfl h

/-- `τ = ∑ (A_{dᵢ} + b_{dᵢ})`. -/
theorem tau_eq_sum {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, Odd (d i)) :
    tau d = ∑ i, axisCount (d i) + ∑ i, degG (d i) := by
  have h := four_mul_tau hd
  have h1 : ∑ i, (d i + 3).choose 3 = 4 * (∑ i, axisCount (d i) + ∑ i, degG (d i)) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← torusRank_two_odd (hd i), ← two_mul_card_weightIndex, card_weightIndex_two_odd (hd i)]
    ring
  omega

open MvPolynomial in
/-- **The product (3.2) for odd degree.** It is `c_d (xy)^{A_d} ∏ (u²x² - v²y²)^{(d-u-v)/2+1}`. -/
theorem prod_weight_eq_of_odd {d : ℕ} (hd : Odd d) :
    ∏ l : WeightIndex 2 d, ∑ j, (weight l.1 j : ℚ) • (X j : MvPolynomial (Fin 2) ℚ) =
      C (factorC d : ℚ) * (X 0 * X 1) ^ axisCount d *
        ∏ p ∈ oddPairs d,
          (C ((p.1 : ℚ) ^ 2) * X 0 ^ 2 - C ((p.2 : ℚ) ^ 2) * X 1 ^ 2) ^ pairMult d p := by
  have h := prod_weightIndex_two hd fun w =>
    C (w.1 : ℚ) * X 0 + C (w.2 : ℚ) * (X 1 : MvPolynomial (Fin 2) ℚ)
  simp only [Fin.sum_univ_two, smul_eq_C_mul]
  refine h.trans (congrArg₂ _ ?_ (prod_congr rfl fun p _ => ?_))
  · rw [factorC, axisCount, Nat.cast_prod, map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun u hu => ?_
    simp only [mem_filter, mem_Icc, Nat.odd_iff] at hu
    have h1 : d - u + 2 = 2 * ((d - u) / 2 + 1) := by
      have := Nat.odd_iff.1 hd
      omega
    rw [h1, pow_mul]
    simp only [Int.cast_natCast, Int.cast_zero, C_0, zero_mul, add_zero, zero_add, Nat.cast_pow,
      map_pow, ← mul_pow]
    congr 1
    ring
  · congr 1
    simp only [Int.cast_natCast, Int.cast_neg, C_neg, C_pow]
    ring

open MvPolynomial in
/-- A product of factors `(p X - q Y)^k` in terms of the coefficients of `∏ (p t + q)^k`. -/
theorem prod_pow_eq_sum_coeff {ι : Type*} (t : Finset ι) (p q k : ι → ℕ) {R : Type*} [CommRing R]
    [Algebra ℚ R] (x y : R) {G : Polynomial ℕ}
    (hG : G = ∏ j ∈ t, (Polynomial.C (p j) * Polynomial.X + Polynomial.C (q j)) ^ k j) {b : ℕ}
    (hb : b = ∑ j ∈ t, k j) :
    ∏ j ∈ t, ((p j : ℚ) • x - (q j : ℚ) • y) ^ k j =
      ∑ i ∈ range (b + 1), ((-1) ^ (b - i) * G.coeff i : ℚ) • (x ^ i * y ^ (b - i)) := by
  classical
  let L (j : ι) : Polynomial ℚ := Polynomial.C (p j : ℚ) * Polynomial.X + Polynomial.C (q j : ℚ)
  have hL (j : ι) : (L j).natDegree ≤ 1 := Polynomial.natDegree_linear_le
  have hLk (j : ι) : (L j ^ k j).natDegree ≤ k j :=
    (Polynomial.natDegree_pow_le_of_le (k j) (hL j)).trans (by simp)
  have h1 (j : ι) : (L j).homogenize 1 = C (p j : ℚ) * X 0 + C (q j : ℚ) * X 1 := by
    rw [Polynomial.homogenize_add, Polynomial.homogenize_C_mul, Polynomial.homogenize_X one_ne_zero,
      Polynomial.homogenize_C]
    simp
  have h2 (j : ι) (n : ℕ) : (L j ^ n).homogenize n = ((L j).homogenize 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Polynomial.homogenize_mul _ _ ((Polynomial.natDegree_pow_le_of_le n
        (hL j)).trans (by simp)) (hL j), ih, pow_succ]
  have h3 : (∏ j ∈ t, L j ^ k j).homogenize b = ∏ j ∈ t, (C (p j : ℚ) * X 0 + C (q j : ℚ) * X 1) ^
      k j := by
    rw [hb, Polynomial.homogenize_finsetProd fun j _ => hLk j]
    exact prod_congr rfl fun j _ => by rw [h2, h1]
  have h4 : ∏ j ∈ t, L j ^ k j = G.map (Nat.castRingHom ℚ) := by
    rw [hG, Polynomial.map_prod]
    simp [L]
  have h5 := congrArg (aeval ![x, -y]) h3
  rw [map_prod] at h5
  have h6 : ∏ j ∈ t, ((p j : ℚ) • x - (q j : ℚ) • y) ^ k j =
      ∏ j ∈ t, aeval ![x, -y] ((C (p j : ℚ) * X 0 + C (q j : ℚ) * X 1) ^ k j) := by
    refine prod_congr rfl fun j _ => ?_
    rw [map_pow, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_C, aeval_C, Algebra.smul_def,
      Algebra.smul_def]
    simp [sub_eq_add_neg]
  rw [h6, ← h5, h4, Polynomial.homogenize, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, Polynomial.coeff_map]
  simp [Algebra.smul_def, Finsupp.prod_fintype, neg_pow y]
  ring

open MvPolynomial in
/-- The polynomial `x² e(E) = c x² (xy)^A ∑ (-1)^{b-i} [t^i]g · x^{2i} y^{2(b-i)}`. -/
theorem sq_mul_eulerProductTwo {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, Odd (d i)) {A b : ℕ}
    (hA : A = ∑ i, axisCount (d i)) (hb : b = ∑ i, degG (d i)) :
    X 0 ^ 2 * eulerProductTwo d = ∑ i ∈ range (b + 1),
      monomial (Finsupp.single 0 (A + 2 * i + 2) + Finsupp.single 1 (A + 2 * (b - i)))
        ((∏ i, (factorC (d i) : ℚ)) * ((-1) ^ (b - i) * (∏ i, polyG (d i)).coeff i)) := by
  classical
  have h1 := prod_pow_eq_sum_coeff (univ.sigma fun i : Fin m => oddPairs (d i))
    (fun j => j.2.1 ^ 2) (fun j => j.2.2 ^ 2) (fun j => pairMult (d j.1) j.2)
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) (X 1 ^ 2) (G := ∏ i, polyG (d i))
    (by rw [prod_sigma]; rfl) (b := b) (by rw [sum_sigma, hb]; rfl)
  have h2 : eulerProductTwo d = C (∏ i, (factorC (d i) : ℚ)) * (X 0 * X 1) ^ A *
      ∏ j ∈ univ.sigma fun i : Fin m => oddPairs (d i),
        (((j.2.1 ^ 2 : ℕ) : ℚ) • (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) -
          ((j.2.2 ^ 2 : ℕ) : ℚ) • X 1 ^ 2) ^ pairMult (d j.1) j.2 := by
    rw [eulerProductTwo, Fintype.prod_sigma, prod_congr rfl fun i _ => prod_weight_eq_of_odd (hd i),
      prod_mul_distrib, prod_mul_distrib, map_prod, prod_pow_eq_pow_sum, hA, prod_sigma]
    refine congrArg _ (prod_congr rfl fun i _ => prod_congr rfl fun p _ => ?_)
    simp [smul_eq_C_mul]
  rw [h2, h1, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [monomial_eq, C_mul, smul_eq_C_mul]
  simp only [Finsupp.prod_add_index', Finsupp.prod_single_index, pow_zero, pow_add, implies_true]
  ring

open MvPolynomial in
/-- A coefficient of `x² e(E)`. -/
theorem coeff_sq_mul_eulerProductTwo {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, Odd (d i)) {A b : ℕ}
    (hA : A = ∑ i, axisCount (d i)) (hb : b = ∑ i, degG (d i)) {k : ℕ} (hk : k ≤ b) :
    (X 0 ^ 2 * eulerProductTwo d).coeff
        (Finsupp.single 0 (A + 2 * k + 2) + Finsupp.single 1 (A + 2 * (b - k))) =
      (∏ i, (factorC (d i) : ℚ)) * ((-1) ^ (b - k) * (∏ i, polyG (d i)).coeff k) := by
  classical
  rw [sq_mul_eulerProductTwo hd hA hb, coeff_sum, sum_eq_single k]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_monomial, ite_eq_right]
    intro h
    have h1 := DFunLike.congr_fun h 0
    simp at h1
    exact hi h1
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- **Theorem D, the formula.** Let `d₁, …, dₘ` be odd, `g = ∏ g_{dᵢ}` and let `b` be the degree of
`g`. Then `b` is even and `N_ℝ(d) = ∏ c_{dᵢ} · ([t^{b/2}] g + [t^{b/2-1}] g)`. If all degrees are
`1`, then `b = 0`, and the second coefficient is zero. -/
theorem theorem_D_formula {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, Odd (d i)) {g : Polynomial ℕ}
    (hg : g = ∏ i, polyG (d i)) {b : ℕ} (hb : b = g.natDegree) :
    Even b ∧ realCountCoeff d = (∏ i, (factorC (d i) : ℚ)) *
      (g.coeff (b / 2) + if b = 0 then 0 else (g.coeff (b / 2 - 1) : ℚ)) := by
  rw [hg, natDegree_prod_polyG] at hb
  have hb2 : Even b := hb ▸ even_sum _ fun i _ => even_degG (d i)
  refine ⟨hb2, ?_⟩
  obtain ⟨k, hk⟩ := hb2
  set A := ∑ i, axisCount (d i) with hA
  have hτ : tau d = A + b := by rw [tau_eq_sum hd, hb]
  have h1 := coeff_sq_mul_eulerProductTwo hd hA hb (k := k) (by omega)
  rw [show A + 2 * k + 2 = tau d + 2 by omega, show A + 2 * (b - k) = tau d by omega,
    show b - k = k by omega] at h1
  have hc : (0 : ℚ) ≤ ∏ i, (factorC (d i) : ℚ) := prod_nonneg fun i _ => Nat.cast_nonneg _
  rw [realCountCoeff, h1, show b / 2 = k by omega, ← hg]
  rcases k with _ | k
  · have h2 : (MvPolynomial.X 0 ^ 2 * eulerProductTwo d).coeff
        (Finsupp.single 0 (tau d) + Finsupp.single 1 (tau d + 2)) = 0 := by
      rw [sq_mul_eulerProductTwo hd hA hb, MvPolynomial.coeff_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h
      have h3 := DFunLike.congr_fun h 0
      simp at h3
      omega
    rw [h2, ite_eq_left (by omega), sub_zero, abs_of_nonneg (by positivity)]
    simp
  · have h2 := coeff_sq_mul_eulerProductTwo hd hA hb (k := k) (by omega)
    rw [show A + 2 * k + 2 = tau d by omega, show A + 2 * (b - k) = tau d + 2 by omega,
      show b - k = k + 1 + 1 by omega] at h2
    rw [h2, ite_eq_right (by omega), Nat.add_sub_cancel, ← hg, ← mul_sub, abs_mul, abs_of_nonneg hc]
    congr 1
    have h3 : (-1 : ℚ) ^ (k + 1) * g.coeff (k + 1) - (-1) ^ (k + 1 + 1) * g.coeff k =
        (-1) ^ (k + 1) * (g.coeff (k + 1) + g.coeff k) := by ring
    rw [h3, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]

end SymRestr
