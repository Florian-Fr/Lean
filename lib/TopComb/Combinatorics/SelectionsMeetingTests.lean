module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Derangements.Finite

/-!
# Selections that pass many tests on every large subset

For every index `i` of a finite set `ι` of `N` elements an element of a finite set `T` is selected.
A *test* `j` forbids for every index `i` at most the share `q` of the elements of `T`. A subset `G`
of `ι` passes the test for the selection `p` if `p i` is not forbidden for some `i ∈ G`. If the
number of tests is bounded by a polynomial in `N` and `q ^ m < ε`, then for large `N` there are `m`
selections such that every `G` with at least `ε N` elements passes all tests for one of the
selections (`TopComb.exists_selections`).

The proof is a first moment argument. For a sequence of `m` tests, one for each selection, the
number of the indices `i` for which all `m` tests forbid the selected element is a sum of
independent variables with mean at most `q ^ m N`. By Markov's inequality for the exponential
moments it is at least `ε N` with exponentially small probability.

Two facts that are used together with this statement are also contained here.

* `TopComb.card_forall_ne_le_numDerangements`: for a map `f : Fin r → Fin r` at most as many
  permutations `σ` satisfy `σ j ≠ f j` for all `j` as there are derangements of `r` elements. So a
  random permutation agrees with `f` at some element at least with the probability that it has a
  fixed point.
* `TopComb.pow_lt_iff_floor_log_div_log_lt`: the least `m` with `q ^ m < ε` is
  `⌊log ε / log q⌋ + 1`.

## References

* P. Soberón, *Robust Tverberg and colourful Carathéodory results via random choice*, Combin.
  Probab. Comput. 27 (2018), 427–440.
* P. Soberón, *Tverberg partitions as weak epsilon-nets*, Combinatorica 39 (2019), 447–458,
  arXiv:1711.11496.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb

/-! ### The first moment argument -/

/-- For `q < ε` some factor `x > 1` satisfies `1 + q (x - 1) < x ^ ε`. -/
theorem exists_one_add_mul_exp_sub_one_lt {q ε : ℝ} (hq : 0 ≤ q) (hqε : q < ε) :
    ∃ l : ℝ, 0 < l ∧ 1 + q * (Real.exp l - 1) < Real.exp (l * ε) := by
  have hε : 0 < ε + 1 := by linarith
  have h1 : (ε - q) / (ε + 1) ≤ 1 := (div_le_one hε).2 (by linarith)
  have h0 : 0 < (ε - q) / (ε + 1) := div_pos (by linarith) hε
  refine ⟨(ε - q) / (ε + 1), h0, ?_⟩
  set l := (ε - q) / (ε + 1) with hl
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, h1⟩))).2
  have h3 := Real.add_one_le_exp (l * ε)
  have h4 : l * (ε + 1) = ε - q := div_mul_cancel₀ _ hε.ne'
  have h5 : q * (Real.exp l - 1) ≤ q * (l + l ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hq
  have h6 : q * l < ε - q := by
    rw [← h4]
    nlinarith
  nlinarith

/-- **Selections by the first moment method.** For every `i ∈ ι` let each of finitely many tests `j`
forbid at most the share `q` of the elements of `T`. If the number of tests is less than
`(exp (l ε) / (1 + q (exp l - 1))) ^ |ι|` for some `l ≥ 0`, then there is a selection `p` such that
for each test fewer than `ε |ι|` of the elements `p i` are forbidden. -/
theorem exists_selection_of_card_mul_lt {ι J T : Type*} [Fintype ι] [Fintype J] [Fintype T]
    [DecidableEq T] {q ε l : ℝ} (hl : 0 ≤ l) (bad : J → ι → Finset T)
    (hbad : ∀ j i, (#(bad j i) : ℝ) ≤ q * Fintype.card T)
    (h : Fintype.card J * (1 + q * (Real.exp l - 1)) ^ Fintype.card ι <
      Real.exp (l * ε) ^ Fintype.card ι) (hT : 0 < Fintype.card T) :
    ∃ p : ι → T, ∀ j, (#{i | p i ∈ bad j i} : ℝ) < ε * Fintype.card ι := by
  classical
  by_contra! hp
  have hT' : (0 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have h1 : ∀ p : ι → T, Real.exp (l * ε) ^ Fintype.card ι ≤
      ∑ j, ∏ i, (if p i ∈ bad j i then Real.exp l else 1) := by
    intro p
    obtain ⟨j, hj⟩ := hp p
    refine le_trans ?_ (single_le_sum (f := fun j =>
      ∏ i, (if p i ∈ bad j i then Real.exp l else 1)) (fun j _ => prod_nonneg fun i _ => ?_)
      (mem_univ j))
    · rw [← prod_filter, prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by nlinarith)
    · split_ifs <;> positivity
  have h2 : ∀ j i, ∑ t : T, (if t ∈ bad j i then Real.exp l else 1) ≤
      (1 + q * (Real.exp l - 1)) * Fintype.card T := by
    intro j i
    have h3 : ∀ t : T, (if t ∈ bad j i then Real.exp l else 1) =
        1 + if t ∈ bad j i then Real.exp l - 1 else 0 := fun t => by split_ifs <;> ring
    simp only [h3, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_ite_mem,
      univ_inter]
    have h4 : 0 ≤ Real.exp l - 1 := by linarith [Real.add_one_le_exp l]
    nlinarith [mul_le_mul_of_nonneg_right (hbad j i) h4]
  have h3 : (Fintype.card T : ℝ) ^ Fintype.card ι * Real.exp (l * ε) ^ Fintype.card ι ≤
      Fintype.card J * ((1 + q * (Real.exp l - 1)) * Fintype.card T) ^ Fintype.card ι := by
    calc (Fintype.card T : ℝ) ^ Fintype.card ι * Real.exp (l * ε) ^ Fintype.card ι
        = ∑ _p : ι → T, Real.exp (l * ε) ^ Fintype.card ι := by
          rw [sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ∑ p : ι → T, ∑ j, ∏ i, (if p i ∈ bad j i then Real.exp l else 1) :=
          sum_le_sum fun p _ => h1 p
      _ = ∑ j, ∏ i, ∑ t : T, (if t ∈ bad j i then Real.exp l else 1) := by
          rw [sum_comm]
          exact sum_congr rfl fun j _ => (Fintype.prod_sum fun i t =>
            (if t ∈ bad j i then Real.exp l else 1 : ℝ)).symm
      _ ≤ ∑ _j : J, ((1 + q * (Real.exp l - 1)) * Fintype.card T) ^ Fintype.card ι := by
          refine sum_le_sum fun j _ => ?_
          rw [← card_univ (α := ι), ← prod_const]
          refine prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => ?_) fun i _ => h2 j i
          split_ifs <;> positivity
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_pow, ← mul_assoc, mul_comm] at h3
  exact absurd (le_of_mul_le_mul_right h3 (by positivity)) (not_le.2 h)

/-- **Selections that pass polynomially many tests on every large subset.** Let `q ^ m < ε`. If `N =
|ι|` is large and if each of at most `(s N + 1) ^ D` tests forbids for every `i ∈ ι` at most the
share `q` of the elements of `T`, then there are `m` selections `p k : ι → T` such that for every
subset `G` of `ι` with at least `ε N` elements there is a `k` such that no test forbids all elements
`p k i`, `i ∈ G`. The bound for `N` depends only on `q`, `ε`, `m`, `s` and `D`. -/
theorem exists_selections {q ε : ℝ} (hq : 0 ≤ q) {m : ℕ} (hqε : q ^ m < ε) (s D : ℕ) :
    ∃ N₀ : ℕ, ∀ {ι J T : Type*} [Fintype ι] [Fintype J] [Fintype T] [DecidableEq T],
      N₀ ≤ Fintype.card ι → 0 < Fintype.card T →
      Fintype.card J ≤ (s * Fintype.card ι + 1) ^ D →
      ∀ bad : J → ι → Finset T, (∀ j i, (#(bad j i) : ℝ) ≤ q * Fintype.card T) →
      ∃ p : Fin m → ι → T, ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
        ∃ k, ∀ j, ∃ i ∈ G, p k i ∉ bad j i := by
  obtain ⟨l, hl, hlt⟩ := exists_one_add_mul_exp_sub_one_lt (pow_nonneg hq m) hqε
  have h0 : 0 < 1 + q ^ m * (Real.exp l - 1) := by
    have h1 : 0 ≤ Real.exp l - 1 := by linarith [Real.add_one_le_exp l]
    positivity
  set ρ := (1 + q ^ m * (Real.exp l - 1)) / Real.exp (l * ε) with hρ
  have hρ0 : 0 < ρ := div_pos h0 (Real.exp_pos _)
  have hρ1 : ρ < 1 := (div_lt_one (Real.exp_pos _)).2 hlt
  have h1 : Tendsto (fun n : ℕ => ((s + 1 : ℕ) : ℝ) ^ (D * m) * ((n : ℝ) ^ (D * m) * ρ ^ n)) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one (D * m)
      (by rwa [abs_of_pos hρ0])).const_mul (((s + 1 : ℕ) : ℝ) ^ (D * m))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds one_pos))
  refine ⟨max N₀ 1, fun {ι J T} _ _ _ _ hι hT hJ bad hbad => ?_⟩
  have hι1 : 1 ≤ Fintype.card ι := (le_max_right _ _).trans hι
  have h2 := hN₀ _ ((le_max_left _ _).trans hι)
  obtain ⟨p, hp⟩ := exists_selection_of_card_mul_lt (ι := ι) (J := Fin m → J) (T := Fin m → T)
    (q := q ^ m) (ε := ε) hl.le
    (fun j i => Fintype.piFinset fun k => bad (j k) i) (fun j i => by
      rw [Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow,
        Nat.cast_prod]
      calc ∏ k, (#(bad (j k) i) : ℝ) ≤ ∏ _k : Fin m, (q * Fintype.card T) :=
            prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => hbad (j k) i
        _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]) (by
      have h3 : (Fintype.card (Fin m → J) : ℝ) ≤
          ((s + 1 : ℕ) : ℝ) ^ (D * m) * (Fintype.card ι : ℝ) ^ (D * m) := by
        rw [← mul_pow, Fintype.card_fun, Fintype.card_fin, pow_mul]
        have h4 : s * Fintype.card ι + 1 ≤ (s + 1) * Fintype.card ι := by nlinarith
        exact_mod_cast Nat.pow_le_pow_left (hJ.trans (Nat.pow_le_pow_left h4 D)) m
      have h4 : (Fintype.card (Fin m → J) : ℝ) * ρ ^ Fintype.card ι < 1 := by
        refine lt_of_le_of_lt ?_ h2
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
      rwa [hρ, div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at h4) (by
      rw [Fintype.card_fun]
      positivity)
  refine ⟨fun k i => p i k, fun G hG => ?_⟩
  by_contra! hno
  choose j hj using hno
  refine absurd (hp j) (not_lt.2 (hG.trans (Nat.cast_le.2 (card_le_card fun i hi => ?_))))
  exact mem_filter.2 ⟨mem_univ i, Fintype.mem_piFinset.2 fun k => hj k i hi⟩

/-! ### Permutations that avoid a map -/

/-- If `f b` is replaced by an element that is not a value of `f`, then the number of the
permutations that agree nowhere with `f` does not decrease. -/
theorem card_forall_ne_le_update {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (b y : α)
    (hy : ∀ a, f a ≠ y) :
    #{σ : Equiv.Perm α | ∀ a, σ a ≠ f a} ≤
      #{σ : Equiv.Perm α | ∀ a, σ a ≠ Function.update f b y a} := by
  -- a permutation with the value `y` at `b` is composed with the transposition of `y` and `f b`
  let g : Equiv.Perm α → Equiv.Perm α := fun σ =>
    if σ b = y then σ.trans (Equiv.swap (f b) y) else σ
  have hg : ∀ σ : Equiv.Perm α, σ b = y → g σ b = f b := fun σ h => by
    simp only [g, ite_eq_left h, Equiv.trans_apply, h, Equiv.swap_apply_right]
  have hg' : ∀ σ : Equiv.Perm α, σ b ≠ y → g σ = σ := fun σ h => ite_eq_right h
  refine card_le_card_of_injOn g (fun σ hσ => ?_) fun σ hσ τ hτ h => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    intro a
    by_cases h1 : σ b = y
    · by_cases ha : a = b
      · rw [ha, hg σ h1, Function.update_self]
        exact hy b
      · rw [Function.update_of_ne ha]
        simp only [g, ite_eq_left h1, Equiv.trans_apply]
        by_cases h2 : σ a = f b
        · rw [h2, Equiv.swap_apply_left]
          exact (hy a).symm
        · rw [Equiv.swap_apply_of_ne_of_ne h2 fun h3 => ha (σ.injective (h3.trans h1.symm))]
          exact hσ a
    · rw [hg' σ h1]
      by_cases ha : a = b
      · rwa [ha, Function.update_self]
      · rw [Function.update_of_ne ha]
        exact hσ a
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ hτ
    by_cases h1 : σ b = y <;> by_cases h2 : τ b = y
    · simp only [g, ite_eq_left h1, ite_eq_left h2] at h
      exact Equiv.ext fun a => (Equiv.swap (f b) y).injective (Equiv.congr_fun h a)
    · rw [hg' τ h2] at h
      exact absurd ((hg σ h1).symm.trans (Equiv.congr_fun h b)).symm (hτ b)
    · rw [hg' σ h1] at h
      exact absurd (((Equiv.congr_fun h b).trans (hg τ h2))) (hσ b)
    · rwa [hg' σ h1, hg' τ h2] at h

/-- **Permutations that agree nowhere with a map.** For every map `f` of a set of `r` elements to
itself at most as many permutations `σ` satisfy `σ a ≠ f a` for all `a` as there are derangements of
`r` elements. Equality holds if `f` is a permutation. -/
theorem card_forall_ne_le_numDerangements {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) :
    #{σ : Equiv.Perm α | ∀ a, σ a ≠ f a} ≤ numDerangements (Fintype.card α) := by
  induction h : Fintype.card α - #(univ.image f) using Nat.strong_induction_on generalizing f with
  | _ k ih =>
    by_cases hf : Function.Surjective f
    · -- the permutation `f`
      let e : Equiv.Perm α := Equiv.ofBijective f (Finite.injective_iff_bijective.1
        (Finite.injective_iff_surjective.2 hf))
      rw [← card_derangements_eq_numDerangements, ← Fintype.card_subtype]
      refine Fintype.card_le_of_injective (fun σ => (⟨σ.1.trans e.symm, fun a ha => ?_⟩ :
        derangements α)) fun σ τ hστ => ?_
      · refine σ.2 a ?_
        rw [Equiv.trans_apply, Equiv.symm_apply_eq] at ha
        exact ha
      · refine Subtype.ext (Equiv.ext fun a => e.symm.injective ?_)
        exact Equiv.congr_fun (congrArg Subtype.val hστ) a
    · obtain ⟨y, hy⟩ : ∃ y, ∀ a, f a ≠ y := by simpa [Function.Surjective] using hf
      obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
        have h1 : ¬ Function.Injective f := fun h1 => hf (Finite.injective_iff_surjective.1 h1)
        simpa [Function.Injective] using h1
      refine (card_forall_ne_le_update f b y hy).trans (ih _ ?_ _ rfl)
      have h1 : insert y (univ.image f) ⊆ univ.image (Function.update f b y) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_image.2 ⟨b, mem_univ _, Function.update_self ..⟩
        · obtain ⟨c, -, rfl⟩ := mem_image.1 hx
          by_cases hc : c = b
          · refine mem_image.2 ⟨a, mem_univ _, ?_⟩
            rw [Function.update_of_ne hne, hab, hc]
          · exact mem_image.2 ⟨c, mem_univ _, Function.update_of_ne hc _ _⟩
      have h2 := card_le_card h1
      rw [card_insert_of_notMem (by simpa using hy)] at h2
      have h3 := card_le_univ (univ.image (Function.update f b y))
      omega

/-- There are fewer derangements than permutations of a nonempty set. -/
theorem numDerangements_lt_factorial {r : ℕ} (hr : 1 ≤ r) : numDerangements r < r.factorial := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [← card_derangements_fin_eq_numDerangements, ← Fintype.card_fin r, ← Fintype.card_perm,
    Fintype.card_fin]
  refine Fintype.card_subtype_lt (x := (1 : Equiv.Perm (Fin r))) fun h => ?_
  exact h (Classical.arbitrary _) rfl

/-! ### The least exponent -/

/-- For `0 ≤ q < 1` and `0 < ε ≤ 1` the inequality `q ^ m < ε` holds if and only if
`m > ⌊log ε / log q⌋`. For `q = 0` the quotient is `0`. -/
theorem pow_lt_iff_floor_log_div_log_lt {q ε : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (m : ℕ) : q ^ m < ε ↔ ⌊Real.log ε / Real.log q⌋₊ < m := by
  rcases hq.eq_or_lt with rfl | hq
  · rw [Real.log_zero, div_zero, Nat.floor_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hε1
    · simpa [hm, hm.ne'] using hε
  · have h1 := Real.log_neg hq hq1
    rw [Nat.floor_lt (div_nonneg_of_nonpos (Real.log_nonpos hε.le hε1) h1.le),
      div_lt_iff_of_neg h1, ← Real.log_pow, Real.log_lt_log_iff (by positivity) hε]

end TopComb
