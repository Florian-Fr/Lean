module

public import TopComb.KSets.MonotoneMaxima
public import TopComb.KSets.ParallelCopies
public import TopComb.KSets.TothStep
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Point sets with more than `n (log n) ^ c` halving edges

The construction of G. Tóth gives sets of `n` points in the plane with `n e^(c √(log n))` halving
edges. It starts with two lines and one vertex. In the step with the number `m` every line is
replaced by a bundle of `4 * 8 ^ m` lines and by `8 ^ m` pairs of auxiliary lines, where `8 ^ m` is
a bound for the number of the selected vertices on a line. So the number of lines is multiplied by
`6 * 8 ^ m` and the number of selected vertices of the middle level by `8 * 8 ^ m`. The products are
`n_m = 2 * 6 ^ m * 8 ^ (m (m - 1) / 2)` and `f_m = 8 ^ m * 8 ^ (m (m - 1) / 2)`.

The quotient of two consecutive numbers `n_m` is much larger than the gain in the quotient
`f_m / n_m`. For the other even numbers `n` the lines for the largest `n_m ≤ n` are therefore
replaced by bundles of `⌊n / n_m⌋` parallel lines, before the monotonicity of the largest number of
halving edges is used.

## Main results

* `TopComb.KSets.exists_lines_toth`: **the lines of the construction**.
* `TopComb.KSets.pow_mul_pow_le_maxHalvingFacets`: the number of halving edges for `n_m` points.
* `TopComb.KSets.mul_exp_sqrt_log_le`: **`n e^(√(log n) / 5) ≤ 8 HFAC_2(n)` for every even `n`**.
* `TopComb.KSets.eventually_mul_exp_sqrt_log_le`: the same without the factor `8` for large `n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
* G. Tóth, *Point sets with many k-sets*, Discrete Comput. Geom. 26 (2001), 187–194.
-/

public section

open Finset

namespace TopComb.KSets

/-! ### The lines -/

private theorem choose_two_succ (m : ℕ) : (m + 1).choose 2 = m + m.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- **The lines of the construction of Tóth** with the invariants of the induction: the lines are
divided by `T` into two classes, and `E` is a set of vertices of the middle level, each on one line
of both classes, such that every line contains at most `8 ^ m` of them. -/
private theorem exists_system (m : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (l : ι → ℝ × ℝ) (T : ι → Bool) (E : Finset (ι × ι)), LinesInGeneralPosition l ∧
      Fintype.card ι = 2 * 6 ^ m * 8 ^ m.choose 2 ∧
      (∀ p ∈ E, T p.1 = true ∧ T p.2 = false ∧ MeetInMiddle l p.1 p.2) ∧
      (∀ i, #{p ∈ E | p.1 = i} ≤ 8 ^ m) ∧ (∀ j, #{p ∈ E | p.2 = j} ≤ 8 ^ m) ∧
        #E = 8 ^ m * 8 ^ m.choose 2 := by
  induction m with
  | zero =>
    let l : Fin 2 → ℝ × ℝ := ![(0, 0), (1, 0)]
    have h : MeetInMiddle l 0 1 := by
      refine ⟨by simp [l], 0, by simp [l, lineHeight], ?_⟩
      simp [lineBalance, l, lineHeight]
    refine ⟨Fin 2, inferInstance, inferInstance, l, ![true, false], {(0, 1)},
      ⟨fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩, by simp, fun p hp => ?_,
      fun i => (card_filter_le _ _).trans (by simp), fun j => (card_filter_le _ _).trans (by simp),
      by simp⟩
    · fin_cases i <;> fin_cases j <;> simp_all [l]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · obtain rfl := mem_singleton.1 hp
      exact ⟨rfl, rfl, h⟩
  | succ m ih =>
    obtain ⟨ι, _, _, l, T, E, hl, hn, hE, h1, h2, hf⟩ := ih
    obtain ⟨l', T', E', hl', hE', h1', h2', hf'⟩ := exists_bundledLines hl hE h1 h2 (4 * 8 ^ m)
    refine ⟨_, inferInstance, inferInstance, l', T', E', hl', ?_, hE',
      fun t => (h1' t).trans ?_, fun t => (h2' t).trans ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_bool, hn, choose_two_succ]
      ring
    · exact le_of_eq (by ring)
    · rw [pow_succ]
      omega
    · rw [hf', hf, choose_two_succ]
      ring

/-- **The construction of Tóth**: for every `m` there are `n = 2 * 6 ^ m * 8 ^ (m (m - 1) / 2)`
lines in general position and a set `E` of `8 ^ m * 8 ^ (m (m - 1) / 2)` halving edges of the dual
points, which correspond to the vertices of the middle level, such that every line contains at most
`8 ^ m` of the vertices from `E`. -/
theorem exists_lines_toth (m : ℕ) :
    ∃ (l : Fin (2 * 6 ^ m * 8 ^ m.choose 2) → ℝ × ℝ)
      (E : Finset (Finset (Fin (2 * 6 ^ m * 8 ^ m.choose 2)))), LinesInGeneralPosition l ∧
      (E : Set (Finset (Fin (2 * 6 ^ m * 8 ^ m.choose 2)))) ⊆
        halvingFacets (fun i => pointOfLine (l i)) ∧
      #E = 8 ^ m * 8 ^ m.choose 2 ∧ ∀ i, #{e ∈ E | i ∈ e} ≤ 8 ^ m := by
  obtain ⟨ι, _, _, l, T, E, hl, hn, hE, h1, h2, hf⟩ := exists_system m
  let e : Fin (2 * 6 ^ m * 8 ^ m.choose 2) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  have hl' := hl.comp_injective e.injective
  let φ : ι × ι → Finset (Fin (2 * 6 ^ m * 8 ^ m.choose 2)) := fun p => {e.symm p.1, e.symm p.2}
  have hφ : ∀ p i, i ∈ φ p ↔ e i = p.1 ∨ e i = p.2 := fun p i => by
    simp only [φ, mem_insert, mem_singleton, Equiv.eq_symm_apply]
  refine ⟨l ∘ e, E.image φ, hl', fun s hs => ?_, ?_, fun i => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hs)
    refine ((halvingGraph_adj_iff_meetInMiddle hl'.1).2 ((meetInMiddle_comp_equiv e).2 ?_)).2
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact (hE p hp).2.2
  · rw [card_image_of_injOn, hf]
    intro p hp p' hp' h
    have h3 := hE p hp
    have h4 := hE p' hp'
    have h5 := (hφ p' (e.symm p.1)).1 (h ▸ mem_insert_self _ _)
    have h6 := (hφ p' (e.symm p.2)).1 (h ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [e.apply_symm_apply] at h5 h6
    refine Prod.ext (h5.resolve_right fun h7 => ?_) (h6.resolve_left fun h7 => ?_)
    · rw [h7, h4.2.1] at h3
      exact Bool.false_ne_true h3.1
    · rw [h7, h4.1] at h3
      exact Bool.false_ne_true h3.2.1.symm
  · rcases h : T (e i) with _ | _
    · refine le_trans (card_le_card (t := {p ∈ E | p.2 = e i}.image φ) fun s hs => ?_)
        (card_image_le.trans (h2 (e i)))
      obtain ⟨hs, his⟩ := mem_filter.1 hs
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
      refine mem_image_of_mem φ (mem_filter.2 ⟨hp, (((hφ p i).1 his).resolve_left ?_).symm⟩)
      intro h3
      rw [h3, (hE p hp).1] at h
      exact Bool.false_ne_true h.symm
    · refine le_trans (card_le_card (t := {p ∈ E | p.1 = e i}.image φ) fun s hs => ?_)
        (card_image_le.trans (h1 (e i)))
      obtain ⟨hs, his⟩ := mem_filter.1 hs
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
      refine mem_image_of_mem φ (mem_filter.2 ⟨hp, (((hφ p i).1 his).resolve_right ?_).symm⟩)
      intro h3
      rw [h3, (hE p hp).2.1] at h
      exact Bool.false_ne_true h

/-- **Halving edges of the construction**: `2 * 6 ^ m * 8 ^ (m (m - 1) / 2)` points in the plane can
have `8 ^ m * 8 ^ (m (m - 1) / 2)` halving edges. -/
theorem pow_mul_pow_le_maxHalvingFacets (m : ℕ) :
    8 ^ m * 8 ^ m.choose 2 ≤ maxHalvingFacets 2 (2 * 6 ^ m * 8 ^ m.choose 2) := by
  obtain ⟨l, E, hl, h, h', -⟩ := exists_lines_toth m
  have h := Set.ncard_le_ncard h (Set.toFinite _)
  rw [Set.ncard_coe_finset, h'] at h
  have h1 := ncard_halvingFacets_le_maxHalvingFacets hl.inGeneralPosition
  rw [Nat.card_fin] at h1
  exact h.trans h1

/-! ### All even numbers -/

/-- Every `n ≥ 2` lies between two consecutive numbers of the construction. -/
private theorem exists_between {n : ℕ} (hn : 2 ≤ n) : ∃ m, 2 * 6 ^ m * 8 ^ m.choose 2 ≤ n ∧
    n < 2 * 6 ^ (m + 1) * 8 ^ (m + 1).choose 2 := by
  have h : ∃ k, n < 2 * 6 ^ k * 8 ^ k.choose 2 := by
    refine ⟨n, ?_⟩
    have h1 : n < 6 ^ n := Nat.lt_pow_self (by omega)
    have h2 : 0 < 8 ^ n.choose 2 := by positivity
    nlinarith
  classical
  have h1 := Nat.find_spec h
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0] at h1
    simp at h1
    omega
  exact ⟨m, not_lt.1 (Nat.find_min h (by omega)), hm ▸ h1⟩

/-- The logarithm of the numbers of the construction is quadratic in `m`. -/
private theorem sqrt_log_le {n m : ℕ} (hn : 0 < n)
    (h : n < 2 * 6 ^ (m + 1) * 8 ^ (m + 1).choose 2) :
    Real.sqrt (Real.log n) ≤ 5 / 4 * (m + 2) := by
  have h1 : n ≤ 2 ^ (1 + 3 * (m + 1) + 3 * (m + 1).choose 2) := by
    refine h.le.trans ?_
    rw [pow_add 2, pow_add 2, pow_mul, pow_mul]
    gcongr <;> norm_num
  have h2 : Real.log n ≤ (1 + 3 * (m + 1) + 3 * ((m + 1) * m / 2)) * Real.log 2 := by
    have h3 : (n : ℝ) ≤ 2 ^ (1 + 3 * (m + 1) + 3 * (m + 1).choose 2) := by exact_mod_cast h1
    have h4 := Real.log_le_log (by exact_mod_cast hn) h3
    rw [Real.log_pow] at h4
    refine h4.trans (le_of_eq ?_)
    push_cast [Nat.cast_choose_two]
    ring
  have h5 := Real.log_two_lt_d9
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans ?_⟩
  have h6 : (1 + 3 * ((m : ℝ) + 1) + 3 * ((m + 1) * m / 2)) * Real.log 2 ≤
      (1 + 3 * ((m : ℝ) + 1) + 3 * ((m + 1) * m / 2)) * 0.7 := by
    gcongr
    linarith
  nlinarith

/-- **The lower bound of Tóth for all even `n`**: there are `n` points in general position in the
plane with at least `n e^(√(log n) / 5) / 8` halving edges. -/
theorem mul_exp_sqrt_log_le {n : ℕ} (hn : Even n) :
    n * Real.exp (Real.sqrt (Real.log n) / 5) ≤ 8 * maxHalvingFacets 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp
  have h2 : 2 ≤ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  obtain ⟨m, h3, h4⟩ := exists_between h2
  -- `b` copies of the lines of the construction
  set N := 2 * 6 ^ m * 8 ^ m.choose 2 with hN
  have hN0 : 0 < N := by positivity
  set b := n / N with hb
  have hb1 : 1 ≤ b := Nat.div_pos h3 hN0
  have h5 : b * N ≤ n := Nat.div_mul_le_self n N
  have h6 : n < (b + 1) * N := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ n hN0
  have h7 : b * (8 ^ m * 8 ^ m.choose 2) ≤ maxHalvingFacets 2 n :=
    ((Nat.mul_le_mul_left b (pow_mul_pow_le_maxHalvingFacets m)).trans
      (mul_maxHalvingFacets_le b N)).trans (maxHalvingFacets_mono h5 (hn.add even_two))
  -- the comparison of the exponential functions
  have h8 : Real.exp (Real.sqrt (Real.log n) / 5) ≤ 2 * (4 / 3) ^ m := by
    have h9 := sqrt_log_le h0 h4
    have h10 : (1 : ℝ) / 4 ≤ Real.log (4 / 3) := by
      have := Real.one_sub_inv_le_log_of_pos (x := 4 / 3) (by norm_num)
      norm_num at this ⊢
      exact this
    have h11 := Real.log_two_gt_d9
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul two_ne_zero (by positivity),
      Real.log_pow]
    have h12 : (m : ℝ) * (1 / 4) ≤ m * Real.log (4 / 3) := by gcongr
    linarith
  have h13 : (n : ℝ) ≤ 2 * b * N := by
    have : n ≤ 2 * b * N := h6.le.trans (Nat.mul_le_mul_right N (by omega))
    exact_mod_cast this
  have h14 : (b : ℝ) * (8 ^ m * 8 ^ m.choose 2) ≤ maxHalvingFacets 2 n := by exact_mod_cast h7
  have h15 : (6 : ℝ) ^ m * (4 / 3) ^ m = 8 ^ m := by
    rw [← mul_pow]
    norm_num
  calc n * Real.exp (Real.sqrt (Real.log n) / 5) ≤ 2 * b * N * (2 * (4 / 3) ^ m) := by gcongr
    _ = 8 * (b * (8 ^ m * 8 ^ m.choose 2)) := by
      rw [hN, ← h15]
      push_cast
      ring
    _ ≤ 8 * maxHalvingFacets 2 n := by gcongr

/-- **The lower bound of Tóth** without a further factor: for all sufficiently large even `n` there
are `n` points in general position in the plane with at least `n e^(√(log n) / 10)` halving
edges. -/
theorem eventually_mul_exp_sqrt_log_le : ∀ᶠ n : ℕ in Filter.atTop, Even n →
    n * Real.exp (Real.sqrt (Real.log n) / 10) ≤ maxHalvingFacets 2 n := by
  have h : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually_ge_atTop 30] with n h1 hn
  have h2 := mul_exp_sqrt_log_le hn
  set t := Real.sqrt (Real.log n)
  have h3 : (8 : ℝ) ≤ Real.exp (t / 10) := by
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp (3 * 1) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (t / 10) := Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (t / 5) = Real.exp (t / 10) * Real.exp (t / 10) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h5] at h2
  have h6 : 8 * (n * Real.exp (t / 10)) ≤ n * (Real.exp (t / 10) * Real.exp (t / 10)) := by
    have : 0 ≤ (n : ℝ) * Real.exp (t / 10) := by positivity
    nlinarith
  linarith

end TopComb.KSets
