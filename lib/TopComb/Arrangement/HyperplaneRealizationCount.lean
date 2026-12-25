module

public import TopComb.Arrangement.HyperplaneRealization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import TopComb.RealAlg.Warren

/-!
# The number of set systems realizable by points and hyperplanes

For `1 ≤ h ≤ n m`, at most `(8 ⌈n m / h⌉) ^ ((n + m) d + h + m)` of the `2 ^ (n m)` Boolean matrices
with `m` rows and `n` columns are realizable by points and hyperplanes in `ℝ ^ d`. Hence the least
dimension in which all families of `n` subsets of an `n`-element set are realizable lies between
`n / 32` and `(1 / 2 + o(1)) n`, and the lower bound holds for almost all families.

## Main results

* `realizableMatrices`, `realizationDim`: the realizable matrices and the least dimension in which
  all matrices of a format are realizable.
* `card_realizableMatrices_le`: the count, by Warren's bound for the number of sign patterns of
  polynomials.
* `two_pow_le_of_forall_realizable`: the inequality for the least dimension.
* `card_realizableMatrices_square_le`: for `n ≥ 65` at most `2 ^ (n ^ 2 - n)` square matrices are
  realizable in a dimension less than `n / 32`.
* `le_realizationDim_square`, `realizationDim_square_le`: the two bounds for square matrices.

## References

* N. Alon, P. Frankl, V. Rödl, *Geometrical realization of set systems and probabilistic
  communication complexity*, 26th Annual Symposium on Foundations of Computer Science (1985),
  277–280.
* H. E. Warren, *Lower bounds for approximation by nonlinear manifolds*, Trans. Amer. Math. Soc. 133
  (1968), 167–178.
-/

@[expose] public section

open Finset Real

namespace TopComb

/-- The Boolean matrices with `m` rows and `n` columns that are realizable by points and hyperplanes
in `ℝ ^ d`. -/
noncomputable def realizableMatrices (m n d : ℕ) : Finset (Fin m → Fin n → Bool) :=
  haveI := Classical.decPred fun M : Fin m → Fin n → Bool => IsHyperplaneRealizable M d
  univ.filter fun M => IsHyperplaneRealizable M d

theorem mem_realizableMatrices {m n d : ℕ} {M : Fin m → Fin n → Bool} :
    M ∈ realizableMatrices m n d ↔ IsHyperplaneRealizable M d := by
  simp [realizableMatrices]

/-- The least dimension in which every family of `m` subsets of an `n`-element set is realizable by
points and hyperplanes. -/
noncomputable def realizationDim (n m : ℕ) : ℕ :=
  sInf {d | ∀ M : Fin m → Fin n → Bool, IsHyperplaneRealizable M d}

theorem isHyperplaneRealizable_realizationDim {n m : ℕ} (M : Fin m → Fin n → Bool) :
    IsHyperplaneRealizable M (realizationDim n m) := by
  have h : {d | ∀ M : Fin m → Fin n → Bool, IsHyperplaneRealizable M d}.Nonempty :=
    ⟨n, fun M => isHyperplaneRealizable_of_signChanges_le fun i =>
      (card_filter_le _ _).trans (by simp)⟩
  exact Nat.sInf_mem h M

theorem realizationDim_le {n m d : ℕ}
    (h : ∀ M : Fin m → Fin n → Bool, IsHyperplaneRealizable M d) : realizationDim n m ≤ d :=
  Nat.sInf_le h

/-- A sum over small subsets of a set is at most the exponential bound. -/
theorem sum_filter_card_four_pow_le (κ : Type*) [Fintype κ] (N : ℕ) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    (∑ S ∈ (univ : Finset (Finset κ)).filter (fun S => S.card ≤ N), (4 : ℝ) ^ S.card) ≤
      (1 / y) ^ N * exp (4 * y * Fintype.card κ) := by
  classical
  have h1 : ∀ S ∈ (univ : Finset (Finset κ)).filter (fun S => S.card ≤ N),
      (4 : ℝ) ^ S.card ≤ (1 / y) ^ N * (4 * y) ^ S.card := fun S hS => by
    have h2 := (mem_filter.1 hS).2
    calc (4 : ℝ) ^ S.card = (1 / y) ^ S.card * (4 * y) ^ S.card := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ ((one_le_div hy).2 hy1) h2) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  have h3 : ∑ S : Finset κ, (4 * y) ^ S.card = (4 * y + 1) ^ Fintype.card κ := by
    rw [← powerset_univ]
    have := Finset.sum_pow_mul_eq_add_pow (4 * y) 1 (univ : Finset κ)
    simpa using this
  rw [h3, mul_comm (4 * y) (Fintype.card κ : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _

/-- Warren's bound for the number of realizable matrices, with a free parameter. -/
theorem card_realizableMatrices_le_exp (m n d : ℕ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ((realizableMatrices m n d).card : ℝ) ≤ (4 / y) ^ ((n + m) * d + m) *
      exp (4 * y * (m * n + 2 * ((n + m) * d + m : ℕ))) := by
  classical
  let σ := (Fin n × Fin d) ⊕ (Fin m × Fin d) ⊕ Fin m
  have hσ : Fintype.card σ = (n + m) * d + m := by
    simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  let f : Fin m × Fin n → MvPolynomial σ ℝ := fun ij =>
    ∑ k : Fin d, MvPolynomial.X (Sum.inr (Sum.inl (ij.1, k))) * MvPolynomial.X (Sum.inl (ij.2, k)) +
      MvPolynomial.X (Sum.inr (Sum.inr ij.1))
  have hf : ∀ ij, (f ij).totalDegree ≤ 2 := fun ij => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_X]
      norm_num
  have hreal : ∀ M ∈ realizableMatrices m n d, ∃ x : σ → ℝ, ∀ i j,
      (M i j = true → 0 < MvPolynomial.eval x (f (i, j))) ∧
        (M i j = false → MvPolynomial.eval x (f (i, j)) < 0) := fun M hM => by
    obtain ⟨P, a, b, h⟩ := (mem_realizableMatrices.1 hM).strict
    refine ⟨Sum.elim (fun p => P p.1 p.2) (Sum.elim (fun p => a p.1 p.2) b), fun i j => ?_⟩
    have h1 : MvPolynomial.eval (Sum.elim (fun p : Fin n × Fin d => P p.1 p.2)
        (Sum.elim (fun p : Fin m × Fin d => a p.1 p.2) b)) (f (i, j)) = a i ⬝ᵥ P j + b i := by
      simp [f, dotProduct]
    rw [h1]
    exact h i j
  choose! x hx using hreal
  have hinj : ∀ M ∈ realizableMatrices m n d, ∀ M' ∈ realizableMatrices m n d,
      (∀ ij, 0 < MvPolynomial.eval (x M) (f ij) * MvPolynomial.eval (x M') (f ij)) → M = M' := by
    intro M hM M' hM' h
    funext i j
    have h1 := h (i, j)
    cases h2 : M i j <;> cases h3 : M' i j <;> first | rfl | exfalso
    · exact lt_asymm h1 (mul_neg_of_neg_of_pos ((hx M hM i j).2 h2) ((hx M' hM' i j).1 h3))
    · exact lt_asymm h1 (mul_neg_of_pos_of_neg ((hx M hM i j).1 h2) ((hx M' hM' i j).2 h3))
  have hne : ∀ M ∈ realizableMatrices m n d, ∀ ij, MvPolynomial.eval (x M) (f ij) ≠ 0 := by
    intro M hM ij
    cases h2 : M ij.1 ij.2
    · exact ((hx M hM ij.1 ij.2).2 h2).ne
    · exact ((hx M hM ij.1 ij.2).1 h2).ne'
  have hxinj : Set.InjOn x (realizableMatrices m n d) := fun M hM M' hM' h =>
    hinj M hM M' hM' fun ij => by
      rw [h]
      exact mul_self_pos.2 (hne M' hM' ij)
  have hcount := RealAlg.card_le_of_strictSigns f (k := 2) (by norm_num) hf
    ((realizableMatrices m n d).image x) (by
      intro z hz
      obtain ⟨M, hM, rfl⟩ := mem_image.1 hz
      exact hne M hM) (by
      intro z hz z' hz' h
      obtain ⟨M, hM, rfl⟩ := mem_image.1 hz
      obtain ⟨M', hM', rfl⟩ := mem_image.1 hz'
      rw [hinj M hM M' hM' h])
  rw [card_image_of_injOn hxinj, ← sum_mul, hσ] at hcount
  have h4 : ((realizableMatrices m n d).card : ℝ) ≤
      (∑ S ∈ (univ : Finset (Finset ((Fin m × Fin n) ⊕ σ × Bool))).filter
        (fun S => S.card ≤ (n + m) * d + m), (4 : ℝ) ^ S.card) * (2 * 2) ^ ((n + m) * d + m) := by
    exact_mod_cast hcount
  refine h4.trans ((mul_le_mul_of_nonneg_right
    (sum_filter_card_four_pow_le _ _ hy hy1) (by positivity)).trans (le_of_eq ?_))
  have h5 : (Fintype.card ((Fin m × Fin n) ⊕ σ × Bool) : ℝ) =
      m * n + 2 * ((n + m) * d + m : ℕ) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hσ, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [h5, show (4 : ℝ) / y = 1 / y * (2 * 2) by ring, mul_pow (1 / y)]
  ring

/-- The comparison of the optimized bound with the bound that has the parameter `h`. -/
theorem warren_parameter_le {t N h : ℝ} (hN : 0 < N) (hh : 0 < h) (hlt : 3 * (N + h) ≤ t) :
    N * (1 + log (16 * (t + 2 * N) / N)) ≤ (N + h) * log (8 * t / h) := by
  have ht : 0 < t := by linarith
  set L := log (8 * t / h) with hL
  have h1 : log (16 * (t + 2 * N) / N) ≤ L + log (10 / 3 * (h / N)) := by
    rw [hL, ← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    rw [show 8 * t / h * (10 / 3 * (h / N)) = 80 / 3 * t / N by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have hs : 0 < h / N := by positivity
  have key : 1 + log (10 / 3 * (h / N)) ≤ h / N * L := by
    rcases le_total (h / N) 1 with h2 | h2
    · have h3 : (10 / 3 : ℝ) ≤ L := by
        rw [hL, le_log_iff_exp_le (by positivity)]
        have h4 : (48 : ℝ) ≤ 8 * t / h := by
          rw [le_div_iff₀ hh]
          have := (div_le_one hN).1 h2
          linarith
        refine le_trans ?_ h4
        have h5 : exp (10 / 3 : ℝ) ≤ exp 1 ^ 4 := by
          rw [← exp_nat_mul]
          exact exp_le_exp.2 (by norm_num)
        have h6 : exp (10 / 3 : ℝ) ^ 3 = exp 1 ^ 10 := by
          rw [← exp_nat_mul, ← exp_nat_mul]
          norm_num
        have h7 : exp 1 ^ 10 ≤ (48 : ℝ) ^ 3 := by
          calc exp 1 ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 :=
                pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
            _ ≤ _ := by norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (h6.le.trans h7)
      have h4 := log_le_sub_one_of_pos (show 0 < 10 / 3 * (h / N) by positivity)
      nlinarith
    · have h3 : (3 : ℝ) ≤ L := by
        rw [hL, le_log_iff_exp_le (by positivity)]
        have h4 : (24 : ℝ) ≤ 8 * t / h := by
          rw [le_div_iff₀ hh]
          linarith
        refine le_trans ?_ h4
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
        calc exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
          _ ≤ _ := by norm_num
      have h4 : log (10 / 3 * (h / N)) ≤ 1.1 + 10 / 9 * (h / N) - 1 := by
        have h5 := log_le_sub_one_of_pos (show 0 < 10 / 3 * (h / N) / 3 by positivity)
        have h6 : log (10 / 3 * (h / N)) = log (10 / 3 * (h / N) / 3) + log 3 := by
          rw [← log_mul (by positivity) (by norm_num)]
          congr 1
          ring
        have h7 : log 3 ≤ 1.1 := by
          rw [log_le_iff_le_exp (by norm_num)]
          have h8 : (3 : ℝ) ^ 10 ≤ exp 1.1 ^ 10 := by
            rw [← exp_nat_mul, show ((10 : ℕ) : ℝ) * 1.1 = (11 : ℕ) * 1 by norm_num, exp_nat_mul]
            calc (3 : ℝ) ^ 10 ≤ (2.7182818283 : ℝ) ^ 11 := by norm_num
              _ ≤ _ := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
          exact le_of_pow_le_pow_left₀ (by norm_num) (exp_pos _).le h8
        linarith
      nlinarith
  have h2 : h / N * L * N = h * L := by field_simp
  have h3 := mul_le_mul_of_nonneg_right key hN.le
  rw [h2] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hN.le
  linarith

/-- **The number of realizable set systems**: for `1 ≤ h ≤ n m`, at most `(8 ⌈n m / h⌉) ^ ((n + m) d
+ h + m)` families of `m` subsets of an `n`-element set are realizable by points and hyperplanes in
`ℝ ^ d`. -/
theorem card_realizableMatrices_le (m n d : ℕ) {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n * m) :
    (realizableMatrices m n d).card ≤
      (8 * ⌈((n * m : ℕ) : ℝ) / h⌉₊) ^ ((n + m) * d + h + m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hhn; omega
  set N : ℕ := (n + m) * d + m with hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have hexp : (n + m) * d + h + m = N + h := by omega
  have hc1 : 1 ≤ ⌈((n * m : ℕ) : ℝ) / h⌉₊ := Nat.one_le_ceil_iff.2
    (div_pos (Nat.cast_pos.2 (hh.trans hhn)) hh0)
  rw [hexp]
  rcases le_or_gt (n * m) (3 * (N + h)) with hcase | hcase
  · calc (realizableMatrices m n d).card ≤ Fintype.card (Fin m → Fin n → Bool) := card_le_univ _
      _ = 2 ^ (n * m) := by simp [← pow_mul]
      _ ≤ 2 ^ (3 * (N + h)) := Nat.pow_le_pow_right (by norm_num) hcase
      _ = 8 ^ (N + h) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  · set t : ℝ := ((n * m : ℕ) : ℝ) with ht
    have hcase' : 3 * ((N : ℝ) + h) ≤ t := by
      rw [ht]
      exact_mod_cast hcase.le
    have ht0 : 0 < t := by linarith
    have h1 := card_realizableMatrices_le_exp m n d (y := N / (4 * (t + 2 * N))) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))
    rw [← hN, show (m : ℝ) * n = t by rw [ht]; push_cast; ring,
      show 4 * (N / (4 * (t + 2 * N))) * (t + 2 * (N : ℝ)) = N * 1 by field_simp,
      show 4 / ((N : ℝ) / (4 * (t + 2 * N))) = 16 * (t + 2 * N) / N by field_simp; ring,
      exp_nat_mul, ← mul_pow] at h1
    have h2 : (16 * (t + 2 * N) / N * exp 1) ^ N ≤ (8 * t / h) ^ (N + h) := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow,
        log_mul (by positivity) (exp_pos _).ne', log_exp, add_comm _ (1 : ℝ),
        Nat.cast_add N h]
      exact warren_parameter_le hN0 hh0 hcase'
    have h3 : (8 * t / h) ^ (N + h) ≤ (8 * (⌈t / h⌉₊ : ℝ)) ^ (N + h) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
    exact_mod_cast (h1.trans h2).trans h3

/-- **The inequality for the least dimension** (Theorem 1.1 (iii) of N. Alon, P. Frankl and V. Rödl,
*Geometrical realization of set systems and probabilistic communication complexity*, 1985). -/
theorem two_pow_le_realizationDim (n m : ℕ) {h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n * m) :
    2 ^ (n * m) ≤ (8 * ⌈((n * m : ℕ) : ℝ) / h⌉₊) ^ ((n + m) * realizationDim n m + h + m) := by
  refine le_trans (le_of_eq ?_) (card_realizableMatrices_le m n (realizationDim n m) hh hhn)
  have h1 : realizableMatrices m n (realizationDim n m) = univ := eq_univ_iff_forall.2 fun M =>
    mem_realizableMatrices.2 (isHyperplaneRealizable_realizationDim M)
  rw [h1, card_univ]
  simp [← pow_mul]

/-- **Almost all set systems need dimension `n / 32`**: for `n ≥ 65`, of the `2 ^ (n ^ 2)` families
of `n` subsets of an `n`-element set at most `2 ^ (n ^ 2 - n)` are realizable by points and
hyperplanes in a dimension less than `n / 32`. -/
theorem card_realizableMatrices_square_le {n d : ℕ} (hn : 65 ≤ n) (hd : 32 * d < n) :
    (realizableMatrices n n d).card ≤ 2 ^ (n ^ 2 - n) := by
  obtain ⟨h, hh1, hh2⟩ : ∃ h, n * n ≤ 16 * h ∧ 16 * h ≤ n * n + 15 := ⟨(n * n + 15) / 16, by omega,
    by omega⟩
  have hnn : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have h1 := card_realizableMatrices_le n n d (h := h) (by omega) (by omega)
  have h2 : ⌈((n * n : ℕ) : ℝ) / h⌉₊ ≤ 16 := by
    refine Nat.ceil_le.2 ?_
    have h0 : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
    rw [div_le_iff₀ h0]
    exact_mod_cast hh1
  refine h1.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 h2) _).trans ?_)
  rw [show 8 * 16 = 2 ^ 7 by norm_num, ← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) (Nat.le_sub_of_add_le ?_)
  have h3 : n * (32 * d + 1) ≤ n * n := Nat.mul_le_mul_left n hd
  have h4 : (n + n) * d * 16 = n * (32 * d) := by ring
  rw [mul_add, mul_one] at h3
  rw [sq]
  omega

/-- Four times the logarithm of `8 n` is less than `n` in the range used below. -/
theorem eight_mul_pow_four_lt {n : ℕ} (h1 : 33 ≤ n) (h2 : n ≤ 64) : (8 * n) ^ 4 < 2 ^ n := by
  interval_cases n <;> norm_num

/-- A set with two elements or more has subsets that are not realizable in dimension zero. -/
theorem one_le_realizationDim {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) : 1 ≤ realizationDim n m := by
  by_contra hcon
  obtain ⟨P, a, b, h⟩ := isHyperplaneRealizable_realizationDim (n := n) (m := m)
    fun _ j => decide (j.1 = 0)
  have hz : ∀ (x y : Fin (realizationDim n m) → ℝ), x ⬝ᵥ y = 0 := fun x y =>
    Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
  have h1 := (h ⟨0, by omega⟩ ⟨0, by omega⟩).1 (by simp)
  have h2 := (h ⟨0, by omega⟩ ⟨1, by omega⟩).2 (by
    rw [hz] at h1 ⊢
    exact h1)
  simp at h2

/-- **The lower bound for square systems** (Corollary 1.2 of N. Alon, P. Frankl and V. Rödl,
*Geometrical realization of set systems and probabilistic communication complexity*, 1985): for
`n ≥ 2` the least dimension in which every family of `n` subsets of an `n`-element set is
realizable by points and hyperplanes is at least `n / 32`. -/
theorem le_realizationDim_square {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) / 32 ≤ realizationDim n n := by
  set d := realizationDim n n with hd
  suffices h : n ≤ 32 * d by
    rw [div_le_iff₀ (by norm_num)]
    have : (n : ℝ) ≤ 32 * d := by exact_mod_cast h
    linarith
  by_contra hcon
  push Not at hcon
  rcases le_or_gt n 32 with h32 | h32
  · have := one_le_realizationDim hn (show 1 ≤ n by omega)
    omega
  rcases le_or_gt n 64 with h64 | h64
  · have hd1 : d ≤ 1 := by omega
    have h1 := two_pow_le_realizationDim n n (h := n) (by omega)
      (Nat.le_mul_of_pos_left n (by omega))
    have h2 : ⌈((n * n : ℕ) : ℝ) / n⌉₊ = n := by
      have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Nat.cast_mul, mul_div_assoc, div_self h0, mul_one, Nat.ceil_natCast]
    rw [h2, ← hd] at h1
    have h3 : (8 * n) ^ ((n + n) * d + n + n) ≤ (8 * n) ^ (4 * n) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      have := Nat.mul_le_mul_left (n + n) hd1
      omega
    have h4 := h1.trans h3
    rw [pow_mul, pow_mul] at h4
    exact absurd h4 (not_le.2 (Nat.pow_lt_pow_left (eight_mul_pow_four_lt h32 h64) (by omega)))
  · have h1 := card_realizableMatrices_square_le (d := d) h64 hcon
    have h2 : realizableMatrices n n d = univ := eq_univ_iff_forall.2 fun M =>
      mem_realizableMatrices.2 (isHyperplaneRealizable_realizationDim M)
    rw [h2, card_univ] at h1
    have h3 : Fintype.card (Fin n → Fin n → Bool) = 2 ^ n ^ 2 := by simp [← pow_mul, sq]
    rw [h3] at h1
    have h4 := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
    have h5 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    omega

/-- **The upper bound**: the least dimension in which every family of `m` subsets of an
`n`-element set is realizable is at most `(1 / 2 + ε) n` if `m ≤ exp (δ n)` and `n` is large
(Theorem 1.1 (i) of N. Alon, P. Frankl and V. Rödl, *Geometrical realization of set systems and
probabilistic communication complexity*, 1985). -/
theorem realizationDim_le_half_add {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ exp (δ * n) →
      (realizationDim n m : ℝ) ≤ (1 / 2 + ε) * n := by
  obtain ⟨δ, hδ, N, h⟩ := isHyperplaneRealizable_half_add hε
  refine ⟨δ, hδ, N, fun n hn m hm => ?_⟩
  exact (Nat.cast_le.2 (realizationDim_le (h n hn m hm))).trans (Nat.floor_le (by positivity))

/-- The upper bound for square systems (Corollary 1.2 of N. Alon, P. Frankl and V. Rödl,
*Geometrical realization of set systems and probabilistic communication complexity*, 1985). -/
theorem realizationDim_square_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (realizationDim n n : ℝ) ≤ (1 / 2 + ε) * n := by
  obtain ⟨δ, hδ, N, h⟩ := realizationDim_le_half_add hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ ^ 2)
  refine ⟨max N K, fun n hn => h n ((le_max_left _ _).trans hn) n ?_⟩
  have h1 : 2 / δ ^ 2 < n := hK.trans_le (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 := quadratic_le_exp_of_nonneg (show 0 ≤ δ * n by positivity)
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : 0 ≤ δ * n := by positivity
  nlinarith

end TopComb
