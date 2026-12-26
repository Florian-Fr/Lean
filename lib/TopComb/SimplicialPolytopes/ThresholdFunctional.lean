module

public import Mathlib.Order.CountableDenseLinearOrder
public import TopComb.SimplicialPolytopes.Macaulay
public import TopComb.SimplicialPolytopes.SqueezedFacets

/-!
# A functional that separates the facets of a compressed order ideal

Let `M` be a compressed order ideal of monomials in `r` variables, and let `t_0 < t_1 < …` be real
numbers that grow fast. For a monomial `m` of degree at most `k` let `p_m` be the polynomial
`∏_{v ∈ F} (T - t_v)` of degree `2 k`, where `F = ballFacet k 0 m`.

* `TopComb.SimplicialPolytopes.exists_growing`: numbers `t_v` that grow fast.
* `TopComb.SimplicialPolytopes.mul_eval_lt_eval`: at `t_{2(k-i)}` the values of `p_m` for `m ∈ M`
  are much smaller than the values of `p_n` for the monomials `n ∉ M` of degree `i ≤ deg m`.
* `TopComb.SimplicialPolytopes.exists_thresholdFunctional`: there is a linear functional `L` on the
  polynomials with `L(p_m) > 0` for `m ∈ M` and `L(p_n) < 0` for `n ∉ M`. It has the form
  `L(p) = θ · p_{2k} - ∑_{i=1}^k c_i⁻¹ p(t_{2(k-i)})`, where `p_{2k}` is the coefficient of
  `T^{2k}`.

For the cyclic polytope of dimension `2 k` with the vertices `t_0, …, t_{2k+r-1}` on the moment
curve the functional is, up to a projective transformation, a point that lies beyond the facets with
`L < 0` and beneath the facets with `L > 0`. The choice of points beyond given facets of a cyclic
polytope is the idea of L. J. Billera, C. W. Lee, *A proof of the sufficiency of McMullen's
conditions for f-vectors of simplicial convex polytopes*, J. Combin. Theory Ser. A 31 (1981),
237–255. The functional used here is a different choice.
-/

@[expose] public section

open Finset Polynomial TopComb.GTheorem

namespace TopComb.SimplicialPolytopes

variable {r k : ℕ} {t : ℕ → ℝ}

/-- There are numbers `t_v ≥ 1` that grow fast. -/
theorem exists_growing (k : ℕ) :
    ∃ t : ℕ → ℝ, (∀ v, 1 ≤ t v) ∧ ∀ v, t v + (k + 1) * t v ^ (2 * k) < t (v + 1) := by
  let t : ℕ → ℝ := fun v => Nat.rec 1 (fun _ x => x + (k + 1) * x ^ (2 * k) + 1) v
  have h1 : ∀ v, t (v + 1) = t v + (k + 1) * t v ^ (2 * k) + 1 := fun v => rfl
  have h2 : ∀ v, 1 ≤ t v := fun v => by
    induction v with
    | zero => exact le_rfl
    | succ v ih =>
      rw [h1]
      have : 0 ≤ (k + 1) * t v ^ (2 * k) := by positivity
      linarith
  exact ⟨t, h2, fun v => by rw [h1]; exact lt_add_one _⟩

section Growing

variable (h1 : ∀ v, 1 ≤ t v) (hg : ∀ v, t v + (k + 1) * t v ^ (2 * k) < t (v + 1))
include h1 hg

theorem add_one_lt_of_growing (v : ℕ) : t v + 1 < t (v + 1) := by
  refine lt_of_le_of_lt ?_ (hg v)
  have h2 : (1 : ℝ) ≤ t v ^ (2 * k) := one_le_pow₀ (h1 v)
  have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem strictMono_of_growing : StrictMono t :=
  strictMono_nat_of_lt_succ fun v => by linarith [add_one_lt_of_growing h1 hg v]

theorem one_le_abs_sub_of_growing {a b : ℕ} (hab : a ≠ b) : 1 ≤ |t a - t b| := by
  have hmono := (strictMono_of_growing h1 hg).monotone
  rcases lt_or_gt_of_ne hab with h | h
  · have h2 := hmono (Nat.succ_le_of_lt h)
    have h3 := add_one_lt_of_growing h1 hg a
    rw [abs_sub_comm]
    exact le_trans (by simp only [Nat.succ_eq_add_one] at h2; linarith) (le_abs_self _)
  · have h2 := hmono (Nat.succ_le_of_lt h)
    have h3 := add_one_lt_of_growing h1 hg b
    exact le_trans (by simp only [Nat.succ_eq_add_one] at h2; linarith) (le_abs_self _)

/-- **Comparison of two products.** If `x` is the largest element in which `F` and `G` differ,
`x ∈ G`, and `s < x`, `s ∉ G`, then the product `∏_{v ∈ G} |t_s - t_v|` is much larger than the
product over `F`. -/
theorem mul_prod_abs_lt {F G : Finset ℕ} {s x : ℕ} (hF : F.card ≤ 2 * k) (hs : s < x) (hsG : s ∉ G)
    (hxF : x ∉ F) (hxG : x ∈ G) (hFG : ∀ y, x < y → (y ∈ F ↔ y ∈ G)) :
    (k + 1) * ∏ v ∈ F, |t s - t v| < ∏ v ∈ G, |t s - t v| := by
  have hmono := (strictMono_of_growing h1 hg).monotone
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  have hC : F.filter (z + 1 < ·) = G.filter (z + 1 < ·) := by
    ext y
    rw [mem_filter, mem_filter]
    exact and_congr_left fun h => hFG y h
  rw [← prod_filter_mul_prod_filter_not F (z + 1 < ·),
    ← prod_filter_mul_prod_filter_not G (z + 1 < ·), hC]
  have hpos : 0 < ∏ v ∈ G.filter (z + 1 < ·), |t s - t v| := prod_pos fun v hv => by
    have := (mem_filter.mp hv).2
    exact lt_of_lt_of_le one_pos (one_le_abs_sub_of_growing h1 hg (by omega))
  have h2 : ∏ v ∈ F.filter (fun v => ¬ z + 1 < v), |t s - t v| ≤ t z ^ (2 * k) := by
    refine (prod_le_prod₀ (g := fun _ => t z) (fun v _ => abs_nonneg _) fun v hv => ?_).trans
      ((prod_const _).le.trans (pow_le_pow_right₀ (h1 z) ((card_filter_le _ _).trans hF)))
    obtain ⟨h3, h4⟩ := mem_filter.mp hv
    have h5 : v ≠ z + 1 := fun h => hxF (h ▸ h3)
    have h6 := hmono (show v ≤ z by omega)
    have h7 := hmono (show s ≤ z by omega)
    have h8 := h1 v
    have h9 := h1 s
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h3 : t (z + 1) - t z ≤ ∏ v ∈ G.filter (fun v => ¬ z + 1 < v), |t s - t v| := by
    rw [← mul_prod_erase _ _ (mem_filter.mpr ⟨hxG, lt_irrefl _⟩)]
    have h4 : 1 ≤ ∏ v ∈ (G.filter fun v => ¬ z + 1 < v).erase (z + 1), |t s - t v| :=
      one_le_prod₀ fun v hv => by
        refine one_le_abs_sub_of_growing h1 hg fun h => hsG ?_
        rw [h]
        exact (mem_filter.mp (mem_erase.mp hv).2).1
    have h5 : t (z + 1) - t z ≤ |t s - t (z + 1)| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith [hmono (show s ≤ z by omega)]) (le_abs_self _)
    exact h5.trans (le_mul_of_one_le_right (abs_nonneg _) h4)
  rw [mul_left_comm]
  have h4 : (k + 1) * ∏ v ∈ F.filter (fun v => ¬ z + 1 < v), |t s - t v| ≤
      (k + 1) * t z ^ (2 * k) := mul_le_mul_of_nonneg_left h2 (by positivity)
  exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h4 (lt_of_lt_of_le (by linarith [hg z]) h3)) hpos

end Growing

theorem tail_anti (m : Fin r →₀ ℕ) : Antitone (tail m) := fun v w hvw =>
  sum_le_sum fun u _ => by split_ifs <;> omega

theorem tail_congr {m n : Fin r →₀ ℕ} {v : ℕ} (h : ∀ u : Fin r, v ≤ u → m u = n u) :
    tail m v = tail n v :=
  sum_congr rfl fun u _ => by
    split_ifs with h1
    · exact h u h1
    · rfl

/-- Two monomials `m ∈ M` and `n ∉ M` with `deg n ≤ deg m`, for a compressed order ideal `M`: at the
last place where the degrees in the last variables differ, the degree is larger for `n`. -/
theorem exists_tail_lt {M : Set (Fin r →₀ ℕ)} (hM : IsLowerSet M) (hc : IsCompressed M)
    {m n : Fin r →₀ ℕ} (hm : m ∈ M) (hn : n ∉ M) (hmn : n.degree ≤ m.degree) :
    ∃ u < r, tail m u < tail n u ∧ ∀ w, u < w → tail m w = tail n w := by
  set i := n.degree with hi
  obtain ⟨m', hm'⟩ := exists_tail_eq (r := r) (τ := fun v => min (tail m v) i)
    (fun v _ => min_le_min_right _ (tail_anti m (Nat.le_succ v)))
    (fun v hv => by rw [tail_of_le m hv, Nat.zero_min])
  have hle : m' ≤ m := fun v => by
    have h1 := tail_eq_add m v
    have h2 := tail_eq_add m' v
    rw [hm', hm'] at h2
    omega
  have hdeg : n.degree = m'.degree := by
    rw [← tail_zero m', hm', tail_zero]
    omega
  have hm'M := hM hle hm
  have hlt : toColex m' < toColex n := by
    rcases lt_trichotomy (toColex n) (toColex m') with h | h | h
    · exact absurd (hc _ hm'M _ hdeg h) hn
    · exact absurd (toColex_inj.mp h ▸ hm'M) hn
    · exact h
  obtain ⟨u, h1, h2⟩ := Finsupp.Colex.lt_iff.mp hlt
  have h3 : ∀ w, (u : ℕ) < w → tail m' w = tail n w := fun w hw =>
    tail_congr fun v hv => h1 v (Fin.lt_def.mpr (by omega))
  have h4 : tail m' u < tail n u := by
    rw [tail_eq_add, tail_eq_add n, h3 _ (Nat.lt_succ_self _)]
    exact Nat.add_lt_add_right h2 _
  have h5 : tail n u ≤ i := tail_le n u
  have h6 := hm' u
  refine ⟨u, u.2, by omega, fun w hw => ?_⟩
  have h7 := hm' w
  have h8 := tail_anti m hw.le
  have h9 := h3 w hw
  omega

/-- **The values at `t_{2(k-i)}`.** Let `M` be a compressed order ideal, `m ∈ M`, and let `n ∉ M` be
a monomial of degree `i ≤ deg m`. The value at `t_{2(k-i)}` of the polynomial of `n` is more than
`k + 1` times the value of the polynomial of `m`. -/
theorem mul_eval_lt_eval (h1 : ∀ v, 1 ≤ t v)
    (hg : ∀ v, t v + (k + 1) * t v ^ (2 * k) < t (v + 1)) {M : Set (Fin r →₀ ℕ)}
    (hM : IsLowerSet M) (hc : IsCompressed M) {m n : Fin r →₀ ℕ} (hm : m ∈ M) (hn : n ∉ M)
    (hmn : n.degree ≤ m.degree) (hmk : m.degree ≤ k) :
    (k + 1) * (Lagrange.nodal (ballFacet k 0 m) t).eval (t (2 * (k - n.degree))) <
      (Lagrange.nodal (ballFacet k 0 n) t).eval (t (2 * (k - n.degree))) := by
  obtain ⟨u, hu, hlt, heq⟩ := exists_tail_lt hM hc hm hn hmn
  have hnk := hmn.trans hmk
  set s := 2 * (k - n.degree) with hs
  set x := gap k m u with hx
  have hsn : gap k n 0 = s := by rw [gap, tail_zero, zero_add]
  have hs0 : s ∈ gapSet k n := mem_gapSet.mpr ⟨0, by omega, hsn⟩
  have hnu := tail_le n u
  have hgu : gap k n u < x := by
    rw [hx, gap, gap]
    omega
  have hgw : ∀ w, u < w → gap k n w = gap k m w := fun w hw => by rw [gap, gap, heq w hw]
  have hsx : s < x := by
    rw [← hsn]
    refine lt_of_le_of_lt ?_ hgu
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h]
    · exact (gap_lt_gap hnk h hu.le).le
  have hngap : ∀ v < r, x ≤ gap k n v → u < v := fun v hv h => by
    by_contra h2
    rcases (not_lt.mp h2).eq_or_lt with h3 | h3
    · rw [h3] at h
      omega
    · have := gap_lt_gap hnk h3 hu.le
      omega
  have key := mul_prod_abs_lt h1 hg (F := ballFacet k 0 m) (G := ballFacet k 0 n) (s := s) (x := x)
    (card_ballFacet hmk).le hsx (fun h => (mem_ballFacet_iff.mp h).2 hs0)
    (fun h => (mem_ballFacet_iff.mp h).2 (mem_gapSet.mpr ⟨u, hu, rfl⟩))
    (mem_ballFacet_iff.mpr ⟨gap_lt hmk hu, fun h => by
      obtain ⟨v, hv, h2⟩ := mem_gapSet.mp h
      have h3 := hngap v hv h2.ge
      have h4 := gap_lt_gap hmk h3 hv.le
      rw [hgw v h3] at h2
      omega⟩) fun y hy => by
      rw [mem_ballFacet_iff, mem_ballFacet_iff, mem_gapSet, mem_gapSet]
      refine and_congr_right fun _ => not_congr (exists_congr fun v => and_congr_right fun hv => ?_)
      constructor
      · intro h
        have : u < v := by
          by_contra h2
          rcases (not_lt.mp h2).eq_or_lt with h3 | h3
          · rw [h3] at h
            omega
          · have := gap_lt_gap hmk h3 hu.le
            omega
        rwa [hgw v this]
      · intro h
        rwa [← hgw v (hngap v hv (by omega))]
  rw [← abs_prod, ← abs_prod, ← Lagrange.eval_nodal, ← Lagrange.eval_nodal,
    abs_of_pos (eval_nodal_ballFacet_pos (strictMono_of_growing h1 hg) hnk hs0)] at key
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) key

/-- The number between the values of the polynomials of the monomials in `M` and the values of the
polynomials of the monomials of degree `i` that are not in `M`. -/
theorem exists_threshold (h1 : ∀ v, 1 ≤ t v)
    (hg : ∀ v, t v + (k + 1) * t v ^ (2 * k) < t (v + 1)) {M : Set (Fin r →₀ ℕ)}
    (hM : IsLowerSet M) (hc : IsCompressed M) (h0 : 0 ∈ M) {i : ℕ} (hi : i ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      (∀ m ∈ M, i ≤ m.degree → m.degree ≤ k →
        (k + 1) * (Lagrange.nodal (ballFacet k 0 m) t).eval (t (2 * (k - i))) < c) ∧
      ∀ n ∉ M, n.degree = i → c < (Lagrange.nodal (ballFacet k 0 n) t).eval (t (2 * (k - i))) := by
  classical
  have ht := strictMono_of_growing h1 hg
  let B : Finset (Fin r →₀ ℕ) := (Finsupp.finite_of_degree_le k).toFinset
  have hB : ∀ m : Fin r →₀ ℕ, m ∈ B ↔ m.degree ≤ k := fun m => Set.Finite.mem_toFinset _
  let f : (Fin r →₀ ℕ) → ℝ := fun m =>
    (Lagrange.nodal (ballFacet k 0 m) t).eval (t (2 * (k - i)))
  obtain ⟨c, hlo, hhi⟩ := Order.exists_between_finsets
    (insert 0 ((B.filter fun m => m ∈ M ∧ i ≤ m.degree).image fun m => (k + 1) * f m))
    ((B.filter fun n => n ∉ M ∧ n.degree = i).image f) (by
      intro x hx y hy
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      obtain ⟨hnB, hnM, hni⟩ := mem_filter.mp hn
      rcases mem_insert.mp hx with rfl | hx
      · have hr : 0 < r := by
          refine Nat.pos_of_ne_zero fun h => ?_
          subst h
          exact hnM (Subsingleton.elim 0 n ▸ h0)
        refine eval_nodal_ballFacet_pos ht ((hB n).mp hnB) (mem_gapSet.mpr ⟨0, hr, ?_⟩)
        rw [gap, tail_zero, zero_add, hni]
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
        obtain ⟨hmB, hmM, hmi⟩ := mem_filter.mp hm
        subst hni
        exact mul_eval_lt_eval h1 hg hM hc hmM hnM hmi ((hB m).mp hmB))
  refine ⟨c, hlo 0 (mem_insert_self _ _), fun m hm h2 h3 => hlo _ (mem_insert_of_mem
    (mem_image_of_mem _ (mem_filter.mpr ⟨(hB m).mpr h3, hm, h2⟩))), fun n hn h2 => hhi _
      (mem_image_of_mem _ (mem_filter.mpr ⟨(hB n).mpr (h2.trans_le hi), hn, h2⟩))⟩

/-- **A functional that separates the facets.** Let `M` be a compressed order ideal of monomials in
`r` variables. There are real numbers `t_0 < t_1 < ⋯` and a linear functional `L` on the polynomials
with the following properties: `L(p_m) > 0` for the monomials `m ∈ M` of degree at most `k`, and
`L(p_n) < 0` for the monomials `n ∉ M` of degree at most `k`, where `p_m` is the product of
`T - t_v` for `v` in `ballFacet k 0 m`; `L(g) ≤ 0` for each polynomial `g` without the term `T^{2k}`
that is nonnegative at `t_0, …, t_{2k+r-1}`; and `L` does not vanish on the products of `T - t_v`
over sets of `2 k` of these numbers. -/
theorem exists_thresholdFunctional (k : ℕ) {M : Set (Fin r →₀ ℕ)}
    (hM : IsLowerSet M) (hc : IsCompressed M) (h0 : 0 ∈ M) :
    ∃ (t : ℕ → ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ), StrictMono t ∧
      (∀ m ∈ M, m.degree ≤ k → 0 < L (Lagrange.nodal (ballFacet k 0 m) t)) ∧
      (∀ n ∉ M, n.degree ≤ k → L (Lagrange.nodal (ballFacet k 0 n) t) < 0) ∧
      (∀ g : ℝ[X], g.coeff (2 * k) = 0 → (∀ v < 2 * k + r, 0 ≤ g.eval (t v)) → L g ≤ 0) ∧
      ∀ Z ⊆ range (2 * k + r), Z.card = 2 * k → L (Lagrange.nodal Z t) ≠ 0 := by
  classical
  obtain ⟨t, h1, hg⟩ := exists_growing k
  have ht := strictMono_of_growing h1 hg
  choose! c hc0 hcM hcn using fun (i : ℕ) (hi : i ≤ k) => exists_threshold h1 hg hM hc h0 hi
  -- the sum of the values at the points `t_{2(k-i)}`
  let A : ℝ[X] →ₗ[ℝ] ℝ := ∑ i ∈ Icc 1 k, (c i)⁻¹ • Polynomial.leval (t (2 * (k - i)))
  have hA : ∀ p, A p = ∑ i ∈ Icc 1 k, (c i)⁻¹ * p.eval (t (2 * (k - i))) := fun p => by
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, leval_apply, smul_eq_mul]
  have hterm : ∀ p : ℝ[X], (∀ v < 2 * k + r, 0 ≤ p.eval (t v)) →
      ∀ i ∈ Icc 1 k, 0 ≤ (c i)⁻¹ * p.eval (t (2 * (k - i))) := fun p hp i hi => by
    rw [mem_Icc] at hi
    exact mul_nonneg (inv_pos.mpr (hc0 i hi.2)).le (hp _ (by omega))
  have hgood : ∀ m ∈ M, m.degree ≤ k → A (Lagrange.nodal (ballFacet k 0 m) t) < 1 := by
    intro m hm hmk
    have h2 : ∀ i ∈ Icc 1 k, (c i)⁻¹ * (Lagrange.nodal (ballFacet k 0 m) t).eval
        (t (2 * (k - i))) ≤ (k + 1 : ℝ)⁻¹ := by
      intro i hi
      rw [mem_Icc] at hi
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      by_cases h3 : i ≤ m.degree
      · have h4 := hcM i hi.2 m hm h3 hmk
        rw [inv_mul_le_iff₀ (hc0 i hi.2), ← div_eq_mul_inv, le_div_iff₀ hk0, mul_comm]
        exact h4.le
      · rw [(eval_nodal_eq_zero_iff ht).mpr, mul_zero]
        · exact (inv_pos.mpr hk0).le
        · refine mem_ballFacet_iff.mpr ⟨by omega, fun h => ?_⟩
          obtain ⟨v, hv, h5⟩ := mem_gapSet.mp h
          have h6 := tail_le m v
          rw [gap] at h5
          omega
    rw [hA]
    refine lt_of_le_of_lt (sum_le_sum h2) ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← div_eq_mul_inv,
      div_lt_one (by positivity)]
    exact lt_add_one _
  have hbad : ∀ n ∉ M, n.degree ≤ k → 1 < A (Lagrange.nodal (ballFacet k 0 n) t) := by
    intro n hn hnk
    have hi : n.degree ∈ Icc 1 k := by
      refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr fun h => hn ?_, hnk⟩
      rwa [(Finsupp.degree_eq_zero_iff n).mp h]
    rw [hA]
    refine lt_of_lt_of_le ?_ (single_le_sum (hterm _ fun v hv =>
      eval_nodal_ballFacet_nonneg ht hnk hv) hi)
    rw [lt_inv_mul_iff₀ (hc0 _ hnk), mul_one]
    exact hcn _ hnk n hn rfl
  let B : Finset (Fin r →₀ ℕ) := (Finsupp.finite_of_degree_le k).toFinset
  have hB : ∀ m : Fin r →₀ ℕ, m ∈ B ↔ m.degree ≤ k := fun m => Set.Finite.mem_toFinset _
  let f : (Fin r →₀ ℕ) → ℝ := fun m => A (Lagrange.nodal (ballFacet k 0 m) t)
  obtain ⟨θ₁, h2, h3⟩ := Order.exists_between_finsets {1}
    ((B.filter fun n => n ∉ M).image f) (by
      intro x hx y hy
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      obtain ⟨hnB, hnM⟩ := mem_filter.mp hn
      rw [mem_singleton.mp hx]
      exact hbad n hnM ((hB n).mp hnB))
  obtain ⟨θ, h4, h5⟩ := (Set.Ioo_infinite (h2 1 (mem_singleton_self _))).exists_notMem_finset
    (((range (2 * k + r)).powersetCard (2 * k)).image fun Z => A (Lagrange.nodal Z t))
  let L : ℝ[X] →ₗ[ℝ] ℝ := θ • Polynomial.lcoeff ℝ (2 * k) - A
  have hL : ∀ p, L p = θ * p.coeff (2 * k) - A p := fun p => by
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, lcoeff_apply, smul_eq_mul]
  have hL1 : ∀ Z : Finset ℕ, Z.card = 2 * k → L (Lagrange.nodal Z t) = θ - A (Lagrange.nodal Z t) :=
    fun Z hZ => by
      have h6 : (Lagrange.nodal Z t).coeff (2 * k) = 1 := by
        rw [← hZ, ← Lagrange.natDegree_nodal (s := Z) (v := t)]
        exact Lagrange.nodal_monic
      rw [hL, h6, mul_one]
  have hcard : ∀ m : Fin r →₀ ℕ, m.degree ≤ k → (ballFacet k 0 m).card = 2 * k :=
    fun m hm => card_ballFacet hm
  refine ⟨t, L, ht, fun m hm hmk => ?_, fun n hn hnk => ?_, fun g hg0 hg1 => ?_,
    fun Z hZ hZc h => ?_⟩
  · rw [hL1 _ (hcard m hmk)]
    linarith [hgood m hm hmk, h4.1]
  · rw [hL1 _ (hcard n hnk)]
    have := h3 _ (mem_image_of_mem f (mem_filter.mpr ⟨(hB n).mpr hnk, hn⟩))
    linarith [h4.2]
  · rw [hL, hg0, mul_zero, zero_sub, neg_nonpos, hA]
    exact sum_nonneg (hterm g hg1)
  · rw [hL1 Z hZc] at h
    exact h5 (mem_image.mpr ⟨Z, mem_powersetCard.mpr ⟨hZ, hZc⟩, by linarith⟩)

end TopComb.SimplicialPolytopes
