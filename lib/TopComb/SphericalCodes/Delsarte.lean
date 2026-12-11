module

public import TopComb.SphericalCodes.Zonal
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# The Delsarte linear programming bound on the sphere

A finite set `C` of unit vectors in `ℝⁿ` with pairwise inner products at most `s` satisfies
`|C| (λ - s) ≤ (1 - s) D` whenever there is a nonnegative combination `g = ∑ fₖ Gₖ` of Gegenbauer
polynomials with `f₀ > 0` such that `(t - λ) g(t)` again has nonnegative Gegenbauer coefficients;
here `D` counts the Gram coordinates of the kernels used. The proof only needs finite sums: the
Schur product of two Gram kernels has a nonnegative total sum, and a Gram kernel with `D`
coordinates satisfies `(trace)² ≤ D · (sum of squares)`.

The test function comes from the three-term recurrence of the Gegenbauer polynomials. We run the
recurrence of a would-be eigenvector of the Jacobi matrix and stop at its first nonpositive entry.
Where `λ² ≤ 4 αⱼ₋₁ γⱼ₊₁ (1 - δ)`, the ratios of successive entries of a positive solution shrink by
the factor `1 - δ` at each step but must stay above `1/2`. So the first nonpositive entry comes
within a bounded number of steps.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/DelsarteBound.lean`.
-/

noncomputable section
namespace TopComb.Zonal

open Finset
open scoped Classical

/-! ### Gram kernels -/

theorem sum4_comm {V ι κ : Type*} (C : Finset V) (A : Finset ι) (B : Finset κ)
    (F : V → V → ι → κ → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, ∑ i ∈ A, ∑ j ∈ B, F x y i j =
      ∑ i ∈ A, ∑ j ∈ B, ∑ x ∈ C, ∑ y ∈ C, F x y i j :=
  calc ∑ x ∈ C, ∑ y ∈ C, ∑ i ∈ A, ∑ j ∈ B, F x y i j
      = ∑ x ∈ C, ∑ i ∈ A, ∑ y ∈ C, ∑ j ∈ B, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ A, ∑ x ∈ C, ∑ y ∈ C, ∑ j ∈ B, F x y i j := Finset.sum_comm
    _ = ∑ i ∈ A, ∑ x ∈ C, ∑ j ∈ B, ∑ y ∈ C, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ A, ∑ j ∈ B, ∑ x ∈ C, ∑ y ∈ C, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The total sum of the Schur product of two Gram kernels. -/
theorem schur_eq {V ι κ : Type*} (C : Finset V) (A : Finset ι) (B : Finset κ)
    (w : ι → ℝ) (v : κ → ℝ) (P : ι → V → ℝ) (Q : κ → V → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, (∑ i ∈ A, w i * P i x * P i y) * (∑ j ∈ B, v j * Q j x * Q j y) =
      ∑ i ∈ A, ∑ j ∈ B, w i * v j * (∑ x ∈ C, P i x * Q j x) ^ 2 := by
  simp_rw [Finset.sum_mul_sum]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem schur_nonneg {V ι κ : Type*} (C : Finset V) (A : Finset ι) (B : Finset κ)
    (w : ι → ℝ) (v : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) (P : ι → V → ℝ)
    (Q : κ → V → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, (∑ i ∈ A, w i * P i x * P i y) * (∑ j ∈ B, v j * Q j x * Q j y) := by
  rw [schur_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hv j)) (sq_nonneg _)

/-- A Gram kernel with `#A` coordinates: `(trace)² ≤ #A · (sum of squares)`. -/
theorem gram_rank {V ι : Type*} (C : Finset V) (A : Finset ι) (W : ι → ℝ) (hW : ∀ i, 0 ≤ W i)
    (P : ι → V → ℝ) :
    (∑ x ∈ C, ∑ i ∈ A, W i * P i x * P i x) ^ 2 ≤
      A.card * ∑ x ∈ C, ∑ y ∈ C, (∑ i ∈ A, W i * P i x * P i y) ^ 2 := by
  have h1 : ∑ x ∈ C, ∑ y ∈ C, (∑ i ∈ A, W i * P i x * P i y) ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, W i * W j * (∑ x ∈ C, P i x * P j x) ^ 2 := by
    rw [← schur_eq C A A W W P P]
    simp only [pow_two]
  have h2 : ∑ i ∈ A, (W i * ∑ x ∈ C, P i x * P i x) ^ 2 ≤
      ∑ i ∈ A, ∑ j ∈ A, W i * W j * (∑ x ∈ C, P i x * P j x) ^ 2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    calc (W i * ∑ x ∈ C, P i x * P i x) ^ 2 = W i * W i * (∑ x ∈ C, P i x * P i x) ^ 2 := by ring
      _ ≤ _ := Finset.single_le_sum (f := fun j => W i * W j * (∑ x ∈ C, P i x * P j x) ^ 2)
          (fun j _ => mul_nonneg (mul_nonneg (hW i) (hW j)) (sq_nonneg _)) hi
  have h3 : ∑ x ∈ C, ∑ i ∈ A, W i * P i x * P i x = ∑ i ∈ A, W i * ∑ x ∈ C, P i x * P i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3, h1]
  calc (∑ i ∈ A, W i * ∑ x ∈ C, P i x * P i x) ^ 2
      ≤ A.card * ∑ i ∈ A, (W i * ∑ x ∈ C, P i x * P i x) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

theorem kernel_sigma {V ι : Type*} (S : Finset ℕ) (A : ℕ → Finset ι) (c : ℕ → ℝ)
    (w : ℕ → ι → ℝ) (P : ℕ → ι → V → ℝ) (x y : V) :
    ∑ k ∈ S, c k * ∑ i ∈ A k, w k i * P k i x * P k i y =
      ∑ p ∈ S.sigma A, (c p.1 * w p.1 p.2) * P p.1 p.2 x * P p.1 p.2 y := by
  rw [Finset.sum_sigma]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- The linear programming bound with an abstract family of Gram kernels. -/
theorem lp_bound {V ι : Type*} (C : Finset V) (T : V → V → ℝ) {s lam : ℝ} (hs1 : s ≤ 1)
    (hsl : s < lam) (hdiag : ∀ x ∈ C, T x x = 1)
    (hoff : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → T x y ≤ s)
    (G : ℕ → ℝ → ℝ) (hG1 : ∀ k, G k 1 = 1)
    (A : ℕ → Finset ι) (w : ℕ → ι → ℝ) (hw : ∀ k i, 0 ≤ w k i) (P : ℕ → ι → V → ℝ)
    (hgram : ∀ k, ∀ x ∈ C, ∀ y ∈ C, G k (T x y) = ∑ i ∈ A k, w k i * P k i x * P k i y)
    (M : ℕ) (hM : 0 < M) (f e : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hf0 : 0 < f 0) (he : ∀ k, 0 ≤ e k)
    (hexp : ∀ t, (t - lam) * ∑ k ∈ range M, f k * G k t = ∑ k ∈ range M, e k * G k t) :
    (C.card : ℝ) * (lam - s) ≤ (1 - s) * ∑ k ∈ range M, ((A k).card : ℝ) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = ∑ k ∈ range M, f k * G k t := ⟨_, fun _ => rfl⟩
  have hgk : ∀ x ∈ C, ∀ y ∈ C, g (T x y) = ∑ p ∈ (range M).sigma A,
      (f p.1 * w p.1 p.2) * P p.1 p.2 x * P p.1 p.2 y := fun x hx y hy => by
    rw [hg, ← kernel_sigma]
    exact Finset.sum_congr rfl fun k _ => by rw [hgram k x hx y hy]
  have hhk : ∀ x ∈ C, ∀ y ∈ C, (T x y - lam) * g (T x y) = ∑ p ∈ (range M).sigma A,
      (e p.1 * w p.1 p.2) * P p.1 p.2 x * P p.1 p.2 y := fun x hx y hy => by
    rw [hg, hexp, ← kernel_sigma]
    exact Finset.sum_congr rfl fun k _ => by rw [hgram k x hx y hy]
  have hW : ∀ p : (Σ _ : ℕ, ι), 0 ≤ f p.1 * w p.1 p.2 := fun p => mul_nonneg (hf _) (hw _ _)
  have hE : ∀ p : (Σ _ : ℕ, ι), 0 ≤ e p.1 * w p.1 p.2 := fun p => mul_nonneg (he _) (hw _ _)
  have g1 : 0 < g 1 := by
    rw [hg, Finset.sum_congr rfl fun k _ => by rw [hG1, mul_one]]
    exact hf0.trans_le (Finset.single_le_sum (fun k _ => hf k) (mem_range.mpr hM))
  have hup : ∑ x ∈ C, ∑ y ∈ C, (T x y - s) * g (T x y) ^ 2 ≤
      C.card * ((1 - s) * g 1 ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.add_sum_erase C _ hx, hdiag x hx]
    have : ∑ y ∈ C.erase x, (T x y - s) * g (T x y) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun y hy => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hoff x hx y (mem_of_mem_erase hy) (Ne.symm (ne_of_mem_erase hy))))
        (sq_nonneg _)
    linarith
  have hschur : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, (T x y - lam) * g (T x y) * g (T x y) := by
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
      rw [hhk x hx y hy, hgk x hx y hy]]
    exact schur_nonneg C _ _ _ _ hE hW _ _
  have hlow : (lam - s) * ∑ x ∈ C, ∑ y ∈ C, g (T x y) ^ 2 ≤
      ∑ x ∈ C, ∑ y ∈ C, (T x y - s) * g (T x y) ^ 2 := by
    have : ∑ x ∈ C, ∑ y ∈ C, (T x y - s) * g (T x y) ^ 2 =
        ∑ x ∈ C, ∑ y ∈ C, (T x y - lam) * g (T x y) * g (T x y) +
          (lam - s) * ∑ x ∈ C, ∑ y ∈ C, g (T x y) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    linarith
  have hrank : ((C.card : ℝ) * g 1) ^ 2 ≤
      ((range M).sigma A).card * ∑ x ∈ C, ∑ y ∈ C, g (T x y) ^ 2 := by
    have h := gram_rank C ((range M).sigma A) _ hW (fun p => P p.1 p.2)
    have e1 : ∑ x ∈ C, ∑ p ∈ (range M).sigma A, (f p.1 * w p.1 p.2) * P p.1 p.2 x * P p.1 p.2 x =
        C.card * g 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => by rw [← hgk x hx x hx, hdiag x hx]
    have e2 : ∑ x ∈ C, ∑ y ∈ C, (∑ p ∈ (range M).sigma A,
        (f p.1 * w p.1 p.2) * P p.1 p.2 x * P p.1 p.2 y) ^ 2 =
        ∑ x ∈ C, ∑ y ∈ C, g (T x y) ^ 2 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hgk x hx y hy]
    rw [e1, e2] at h
    exact h
  have hcard : (((range M).sigma A).card : ℝ) = ∑ k ∈ range M, ((A k).card : ℝ) := by
    rw [Finset.card_sigma]; push_cast; rfl
  rw [← hcard]
  set N : ℝ := (C.card : ℝ)
  set D : ℝ := (((range M).sigma A).card : ℝ)
  set Q := ∑ x ∈ C, ∑ y ∈ C, g (T x y) ^ 2
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have key : (N * g 1 ^ 2) * (N * (lam - s)) ≤ (N * g 1 ^ 2) * ((1 - s) * D) :=
    calc (N * g 1 ^ 2) * (N * (lam - s)) = (lam - s) * (N * g 1) ^ 2 := by ring
      _ ≤ (lam - s) * (D * Q) := mul_le_mul_of_nonneg_left hrank (by linarith)
      _ = D * ((lam - s) * Q) := by ring
      _ ≤ D * (N * ((1 - s) * g 1 ^ 2)) := mul_le_mul_of_nonneg_left (hlow.trans hup) hD
      _ = (N * g 1 ^ 2) * ((1 - s) * D) := by ring
  rcases (show (0 : ℝ) ≤ N from Nat.cast_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact mul_nonneg (by linarith) hD
  · exact le_of_mul_le_mul_left key (by positivity)

/-! ### The Jacobi matrix of the Gegenbauer recurrence -/

/-- The forward coefficient `αₖ` of `t Gₖ = αₖ Gₖ₊₁ + γₖ Gₖ₋₁`. -/
def al (n k : ℕ) : ℝ := if k = 0 then 1 else (k + n - 2 : ℝ) / (2 * k + n - 2)

/-- The backward coefficient `γₖ` of `t Gₖ = αₖ Gₖ₊₁ + γₖ Gₖ₋₁`. -/
def ga (n k : ℕ) : ℝ := k / (2 * k + n - 2 : ℝ)

variable {n : ℕ}

theorem geg_rec (hn : 2 ≤ n) (t : ℝ) (k : ℕ) :
    t * geg n t k = al n k * geg n t (k + 1) + ga n k * geg n t (k - 1) := by
  cases k with
  | zero => simp [al, ga, geg]
  | succ k =>
    show t * geg n t (k + 1) = al n (k + 1) * geg n t (k + 2) + ga n (k + 1) * geg n t k
    rw [geg_three hn t k, al, ga, ite_eq_right (Nat.succ_ne_zero k)]
    push_cast
    ring

/-- The Jacobi matrix applied to a sequence. -/
def jac (n : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 0 else al n (j - 1) * c (j - 1)) + ga n (j + 1) * c (j + 1)

theorem jacobi (hn : 2 ≤ n) (t : ℝ) (c : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (hc : ∀ k, M ≤ k + 1 → c k = 0) :
    t * ∑ k ∈ range M, c k * geg n t k = ∑ j ∈ range M, jac n c j * geg n t j := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have e1 : ∑ k ∈ range (M + 1), c k * (al n k * geg n t (k + 1)) =
      ∑ j ∈ range (M + 1), (if j = 0 then 0 else al n (j - 1) * c (j - 1)) * geg n t j := by
    rw [Finset.sum_range_succ, hc M (by omega), Finset.sum_range_succ', ite_eq_left rfl]
    simp only [zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ => by
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]; ring
  have e2 : ∑ k ∈ range (M + 1), c k * (ga n k * geg n t (k - 1)) =
      ∑ j ∈ range (M + 1), ga n (j + 1) * c (j + 1) * geg n t j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hc (M + 1) (by omega)]
    simp only [ga, Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc t * ∑ k ∈ range (M + 1), c k * geg n t k
      = ∑ k ∈ range (M + 1), (c k * (al n k * geg n t (k + 1)) +
          c k * (ga n k * geg n t (k - 1))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← mul_add, ← geg_rec hn]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, e1, e2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold jac; ring

theorem ga_pos (hn : 2 ≤ n) {k : ℕ} (hk : 0 < k) : 0 < ga n k := by
  unfold ga
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply div_pos <;> linarith

theorem al_ge (hn : 2 ≤ n) (k : ℕ) : 1 / 2 ≤ al n k := by
  unfold al
  split_ifs with h
  · norm_num
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- The would-be eigenvector of the Jacobi matrix for the eigenvalue `lam`. -/
def sub (n : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => lam / ga n 1
  | j + 2 => (lam * sub n lam (j + 1) - al n j * sub n lam j) / ga n (j + 2)

theorem jac_sub (hn : 2 ≤ n) (lam : ℝ) (j : ℕ) : jac n (sub n lam) j = lam * sub n lam j := by
  cases j with
  | zero =>
    have h1 := (ga_pos hn one_pos).ne'
    simp only [jac, ite_eq_left, zero_add, sub]
    field_simp
  | succ j =>
    have h2 := (ga_pos (n := n) hn (k := j + 2) (by omega)).ne'
    show (if j + 1 = 0 then 0 else al n (j + 1 - 1) * sub n lam (j + 1 - 1)) +
      ga n (j + 2) * ((lam * sub n lam (j + 1) - al n j * sub n lam j) / ga n (j + 2)) =
        lam * sub n lam (j + 1)
    rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    field_simp
    ring

/-- Geometric decay of the ratios of a positive solution of the recurrence. -/
theorem decay {f a g : ℕ → ℝ} {lam δ : ℝ} (hlam1 : lam ≤ 1) (hδ : δ ≤ 1)
    (ha : ∀ j, 1 / 2 ≤ a j) (hg : ∀ j, 0 < g (j + 1))
    (hrec : ∀ j, (if j = 0 then 0 else a (j - 1) * f (j - 1)) + g (j + 1) * f (j + 1) = lam * f j)
    {J m : ℕ} (hJ : 1 ≤ J) (hm : (1 - δ) ^ (m + 1) ≤ g J / 2)
    (hcond : ∀ j, J ≤ j → j ≤ J + m → lam ^ 2 ≤ 4 * (1 - δ) * a (j - 1) * g (j + 1)) :
    ¬ ∀ i ≤ J + m + 2, 0 < f i := by
  intro hpos
  have hrec' : ∀ j, 1 ≤ j → a (j - 1) * f (j - 1) + g (j + 1) * f (j + 1) = lam * f j := by
    intro j hj
    have := hrec j
    rwa [ite_eq_right (by omega : ¬ j = 0)] at this
  have hgJ : 0 < g J := by
    have := hg (J - 1)
    rwa [Nat.sub_add_cancel hJ] at this
  have hA : g J * f J ≤ lam * f (J - 1) := by
    have h := hrec (J - 1)
    rw [Nat.sub_add_cancel hJ] at h
    have hnn : 0 ≤ (if J - 1 = 0 then 0 else a (J - 1 - 1) * f (J - 1 - 1)) := by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by linarith [ha (J - 1 - 1)]) (hpos _ (by omega)).le
    linarith
  have hB : ∀ j, J ≤ j → j ≤ J + m → f (j + 1) * f (j - 1) ≤ (1 - δ) * f j ^ 2 := by
    intro j hj1 hj2
    have E := hrec' j (le_trans hJ hj1)
    have ha' : 0 < a (j - 1) := by linarith [ha (j - 1)]
    have hc : 0 < g (j + 1) * (4 * a (j - 1)) := mul_pos (hg j) (by linarith)
    refine le_of_mul_le_mul_right ?_ hc
    calc f (j + 1) * f (j - 1) * (g (j + 1) * (4 * a (j - 1)))
        = lam ^ 2 * f j ^ 2 - (lam * f j - 2 * a (j - 1) * f (j - 1)) ^ 2 := by
          linear_combination (4 * a (j - 1) * f (j - 1)) * E
      _ ≤ lam ^ 2 * f j ^ 2 := sub_le_self _ (sq_nonneg _)
      _ ≤ 4 * (1 - δ) * a (j - 1) * g (j + 1) * f j ^ 2 :=
          mul_le_mul_of_nonneg_right (hcond j hj1 hj2) (sq_nonneg _)
      _ = (1 - δ) * f j ^ 2 * (g (j + 1) * (4 * a (j - 1))) := by ring
  have hC : ∀ i ≤ m + 1, f (J + i) / f (J + i - 1) ≤ (1 - δ) ^ i * (f J / f (J - 1)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hb := hB (J + i) (by omega) (by omega)
      have hp1 := hpos (J + i) (by omega)
      have hp0 := hpos (J + i - 1) (by omega)
      have h2 : f (J + i + 1) / f (J + i) ≤ (1 - δ) * (f (J + i) / f (J + i - 1)) := by
        rw [div_le_iff₀ hp1, show (1 - δ) * (f (J + i) / f (J + i - 1)) * f (J + i) =
          (1 - δ) * f (J + i) ^ 2 / f (J + i - 1) by ring, le_div_iff₀ hp0]
        exact hb
      show f (J + i + 1) / f (J + i) ≤ (1 - δ) ^ (i + 1) * (f J / f (J - 1))
      calc f (J + i + 1) / f (J + i) ≤ (1 - δ) * (f (J + i) / f (J + i - 1)) := h2
        _ ≤ (1 - δ) * ((1 - δ) ^ i * (f J / f (J - 1))) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1 - δ) ^ (i + 1) * (f J / f (J - 1)) := by ring
  have hD : 1 / 2 < f (J + m + 1) / f (J + m) := by
    have E := hrec' (J + m + 1) (by omega)
    rw [Nat.add_sub_cancel] at E
    have hp := hpos (J + m + 1 + 1) (by omega)
    have hpm := hpos (J + m) (by omega)
    have hpm1 := hpos (J + m + 1) (by omega)
    rw [lt_div_iff₀ hpm]
    nlinarith [mul_le_mul_of_nonneg_right (ha (J + m)) hpm.le, mul_pos (hg (J + m + 1)) hp,
      mul_nonneg (sub_nonneg.mpr hlam1) hpm1.le]
  have hJ' : f J / f (J - 1) ≤ 1 / g J := by
    have hp0 := hpos (J - 1) (by omega)
    rw [div_le_div_iff₀ hp0 hgJ]
    nlinarith [mul_le_mul_of_nonneg_right hlam1 hp0.le]
  have h0 := hC (m + 1) le_rfl
  have e : f (J + (m + 1)) / f (J + (m + 1) - 1) = f (J + m + 1) / f (J + m) := rfl
  rw [e] at h0
  have h1 : (1 - δ) ^ (m + 1) * (f J / f (J - 1)) ≤ (1 - δ) ^ (m + 1) * (1 / g J) :=
    mul_le_mul_of_nonneg_left hJ' (pow_nonneg (by linarith) _)
  have h2 : (1 - δ) ^ (m + 1) * (1 / g J) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hgJ]
    linarith
  linarith

theorem exists_trunc (hn : 2 ≤ n) {lam δ : ℝ} (hlam1 : lam ≤ 1) (hδ : δ ≤ 1)
    {J m : ℕ} (hJ : 1 ≤ J) (hm : (1 - δ) ^ (m + 1) ≤ ga n J / 2)
    (hcond : ∀ j, J ≤ j → j ≤ J + m → lam ^ 2 ≤ 4 * (1 - δ) * al n (j - 1) * ga n (j + 1)) :
    ∃ K, K ≤ J + m + 1 ∧ (∀ j ≤ K, 0 < sub n lam j) ∧ sub n lam (K + 1) ≤ 0 := by
  have hd := decay (f := sub n lam) (a := al n) (g := ga n) hlam1 hδ (al_ge hn)
    (fun j => ga_pos hn (Nat.succ_pos j)) (jac_sub hn lam) hJ hm hcond
  push Not at hd
  obtain ⟨i, hi, hi'⟩ := hd
  have hex : ∃ i, sub n lam i ≤ 0 := ⟨i, hi'⟩
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    norm_num [sub] at this
  refine ⟨Nat.find hex - 1, ?_, fun j hj => not_le.mp (Nat.find_min hex (by omega)), ?_⟩
  · have := Nat.find_min' hex hi'
    omega
  · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
    exact Nat.find_spec hex

/-- The eigenvector truncated after its last positive entry. -/
def trunc (n : ℕ) (lam : ℝ) (K j : ℕ) : ℝ := if j ≤ K then sub n lam j else 0

theorem trunc_nonneg {lam : ℝ} {K : ℕ} (hpos : ∀ j ≤ K, 0 < sub n lam j) (j : ℕ) :
    0 ≤ trunc n lam K j := by
  unfold trunc
  split_ifs with h
  · exact (hpos j h).le
  · exact le_rfl

/-- The truncated eigenvector is a sub-eigenvector: the excess has nonnegative entries. -/
theorem trunc_excess (hn : 2 ≤ n) {lam : ℝ} {K : ℕ} (hpos : ∀ j ≤ K, 0 < sub n lam j)
    (hneg : sub n lam (K + 1) ≤ 0) (j : ℕ) :
    0 ≤ jac n (trunc n lam K) j - lam * trunc n lam K j := by
  have hj := jac_sub hn lam j
  unfold jac at hj ⊢
  have e3 : j ≤ K → (if j = 0 then 0 else al n (j - 1) * trunc n lam K (j - 1)) =
      (if j = 0 then 0 else al n (j - 1) * sub n lam (j - 1)) := fun h => by
    split_ifs
    · rfl
    · rw [show trunc n lam K (j - 1) = sub n lam (j - 1) from ite_eq_left (by omega)]
  rcases lt_trichotomy j K with h | h | h
  · have e1 : trunc n lam K j = sub n lam j := ite_eq_left h.le
    have e2 : trunc n lam K (j + 1) = sub n lam (j + 1) := ite_eq_left h
    rw [e1, e2, e3 h.le, hj, sub_self]
  · have e1 : trunc n lam K j = sub n lam j := ite_eq_left h.le
    have e2 : trunc n lam K (j + 1) = 0 := ite_eq_right (by omega)
    have hneg' : sub n lam (j + 1) ≤ 0 := by rw [h]; exact hneg
    have hg := (ga_pos hn (k := j + 1) (by omega)).le
    rw [e1, e2, e3 h.le]
    nlinarith [mul_nonneg hg (neg_nonneg.mpr hneg')]
  · have e1 : trunc n lam K j = 0 := ite_eq_right (by omega)
    have e2 : trunc n lam K (j + 1) = 0 := ite_eq_right (by omega)
    have hif : 0 ≤ (if j = 0 then 0 else al n (j - 1) * trunc n lam K (j - 1)) := by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by linarith [al_ge hn (j - 1)]) (trunc_nonneg hpos _)
    rw [e1, e2]
    linarith

theorem trunc_expansion (hn : 2 ≤ n) (lam : ℝ) (K : ℕ) (t : ℝ) :
    (t - lam) * ∑ k ∈ range (K + 2), trunc n lam K k * geg n t k =
      ∑ k ∈ range (K + 2), (jac n (trunc n lam K) k - lam * trunc n lam K k) * geg n t k := by
  rw [sub_mul, jacobi hn t (trunc n lam K) (by omega) (fun k hk => ite_eq_right (by omega)),
    Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Size of the recurrence coefficients -/

theorem ga_lower (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) {J : ℕ} (hJ : κ * n ≤ J) (hJ1 : 1 ≤ J) :
    κ / (2 * κ + 1) ≤ ga n J := by
  unfold ga
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `4 αⱼ₋₁ γⱼ₊₁ ≥ 1 - 1/(1+2κ)²` once `j ≥ κ n`. -/
theorem four_al_ga (hn : 3 ≤ n) {κ : ℝ} (hκ : 0 < κ) {j : ℕ} (hj : κ * n ≤ j) (hj2 : 2 ≤ j) :
    1 - 1 / (1 + 2 * κ) ^ 2 ≤ 4 * al n (j - 1) * ga n (j + 1) := by
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hcast : ((j - 1 : ℕ) : ℝ) = j - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  unfold al ga
  rw [ite_eq_right (by omega : ¬ j - 1 = 0), hcast]
  push_cast
  set x : ℝ := (j : ℝ)
  set N : ℝ := (n : ℝ)
  have hb : 0 < 2 * x + N := by linarith
  have hb' : 2 * x + N ≠ 0 := hb.ne'
  have h1 : N ^ 2 / (2 * x + N) ^ 2 ≤ 1 / (1 + 2 * κ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h : (1 + 2 * κ) * N ≤ 2 * x + N := by nlinarith
    have h0 : 0 ≤ (1 + 2 * κ) * N := by positivity
    nlinarith [mul_le_mul h h h0 hb.le]
  have e : 4 * (x + N - 3) * (x + 1) * (2 * x + N) ^ 2 -
      4 * x * (x + N) * ((2 * x + N - 4) * (2 * x + N)) =
        4 * (2 * x + N) * (N * (N - 3) + x * (4 * N - 6)) := by ring
  have hnn : 0 ≤ 4 * (2 * x + N) * (N * (N - 3) + x * (4 * N - 6)) :=
    mul_nonneg (by positivity) (by nlinarith)
  calc 1 - 1 / (1 + 2 * κ) ^ 2 ≤ 1 - N ^ 2 / (2 * x + N) ^ 2 := by linarith
    _ = 4 * x * (x + N) / (2 * x + N) ^ 2 := by field_simp; ring
    _ ≤ 4 * (x + N - 3) * (x + 1) / ((2 * x + N - 4) * (2 * x + N)) := by
        rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) hb)]
        nlinarith
    _ = _ := by
        rw [show 2 * (x - 1) + N - 2 = 2 * x + N - 4 by ring,
          show 2 * (x + 1) + N - 2 = 2 * x + N by ring, show x - 1 + N - 2 = x + N - 3 by ring]
        field_simp

/-! ### The bound for spherical codes -/

/-- The Delsarte bound for a spherical code, with the truncated eigenvector as test function. -/
theorem sphere_lp (hn : 3 ≤ n) {s lam δ : ℝ} (hs1 : s ≤ 1) (hsl : s < lam)
    (hlam1 : lam ≤ 1) (hδ1 : δ ≤ 1) {J m : ℕ} (hJ : 1 ≤ J) (hm : (1 - δ) ^ (m + 1) ≤ ga n J / 2)
    (hcond : ∀ j, J ≤ j → j ≤ J + m → lam ^ 2 ≤ 4 * (1 - δ) * al n (j - 1) * ga n (j + 1))
    (C : Finset (Fin n → ℝ)) (hC : ∀ x ∈ C, sq x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∑ i, x i * y i ≤ s) :
    ∃ K, K ≤ J + m + 1 ∧
      (C.card : ℝ) * (lam - s) ≤ (1 - s) * ∑ k ∈ range (K + 2), ((n + k - 1).choose k : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨K, hK, hpos, hneg⟩ := exists_trunc hn2 hlam1 hδ1 hJ hm hcond
  refine ⟨K, hK, ?_⟩
  have h := lp_bound C (fun x y => ∑ i, x i * y i) hs1 hsl (fun x hx => hC x hx) hsep
    (fun k t => geg n t k) (fun k => geg_one hn2 k) (fun k => univ.finsuppAntidiag k)
    (fun k α => wt n k α) (fun k α => wt_nonneg hn2 k α) (fun k α x => (zonal x k).coeff α)
    (fun k x hx y hy => geg_gram hn2 k (hC x hx) (hC y hy)) (K + 2) (by omega)
    (trunc n lam K) (fun j => jac n (trunc n lam K) j - lam * trunc n lam K j)
    (trunc_nonneg hpos) (by simp [trunc, sub]) (trunc_excess hn2 hpos hneg)
    (trunc_expansion hn2 lam K)
  simpa only [card_coords] using h

end TopComb.Zonal
