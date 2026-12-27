module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TopComb.Piercing.PQ

/-!
# Fractional numbers and piercing for families with the (p, q)-property

* `TopComb.Piercing.fractionalMatchingNumber_le_of_forall_exists_load`: if for all probability
  weights on a finite family of sets some point has load at least `β`, then `ν* ≤ 1 / β`.
* `TopComb.Piercing.fractionalMatchingNumber_le_of_hasPQProperty`: for finite families of nonempty
  convex sets in a space of dimension `d` with the `(p, d + 1)`-property,
  `ν* ≤ (d + 1) C(d (p - 1) + 1, d + 1)`.
* `TopComb.Piercing.exists_piercing_le_of_convex`: finite families of nonempty convex sets have
  transversals of at most `(2 (d + 1))^d (τ*)^(d + 1)` points.
* `TopComb.Piercing.exists_piercing_le_log_div`: if in every nonempty subfamily some point belongs
  to at least the fraction `β` of the members, then a family of `n` sets has a transversal of at
  most `(ln n) / β + 1` points. The points are chosen one after another.
* `TopComb.Piercing.exists_piercing_le_log_div_of_hasPQProperty`: the case of convex sets with the
  `(p, d + 1)`-property.
* `TopComb.Piercing.hasPQProperty_of_lt_measureReal`: sets of measure more than `c` for a
  probability measure have the `(p, q)`-property for `p c ≥ q - 1`.

## References

* N. Alon, D. J. Kleitman, *Piercing convex sets and the Hadwiger–Debrunner (p, q)-problem*,
  Adv. Math. 96 (1992), 103–112.
* J. Matoušek, *Lectures on Discrete Geometry*, Sections 10.4 and 10.5.
-/

@[expose] public section

open Finset Module MeasureTheory

namespace TopComb.Piercing

variable {ι X E : Type*} [Fintype ι]

/-! ### Fractional matchings -/

/-- If for all probability weights on the finite family `U i` some point has load at least `β > 0`,
then the fractional matching number is at most `1 / β`. -/
theorem fractionalMatchingNumber_le_of_forall_exists_load {U : ι → Set X} {β : ℝ} (hβ : 0 < β)
    (h : ∀ y ∈ probVectors ι, ∃ x, β ≤ load U y x) : fractionalMatchingNumber U ≤ 1 / β := by
  refine csSup_le ⟨0, 0, ⟨le_rfl, fun x => by simp [load]⟩, by simp⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases (sum_nonneg fun i _ => hz.1 i : 0 ≤ ∑ i, z i).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  obtain ⟨x, hx⟩ := h (fun i => z i / ∑ i, z i)
    ⟨fun i => div_nonneg (hz.1 i) h0.le, by rw [← sum_div, div_self h0.ne']⟩
  have h3 : load U (fun i => z i / ∑ i, z i) x = load U z x / ∑ i, z i := by
    simp only [load, sum_div]
  rw [h3, le_div_iff₀ h0] at hx
  rw [le_div_iff₀ hβ, mul_comm]
  exact hx.trans (hz.2 x)

section Convex

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {U : ι → Set E}

/-- **Bounded fractional matching number** (J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 10.5.2). For a finite family of nonempty convex sets in a space of dimension `d` with the
`(p, d + 1)`-property, `p ≥ d + 1`, the fractional matching number is at most
`(d + 1) C(d (p - 1) + 1, d + 1)`. -/
theorem fractionalMatchingNumber_le_of_hasPQProperty (hU : ∀ i, Convex ℝ (U i))
    (hne : ∀ i, (U i).Nonempty) {p : ℕ} (hp : finrank ℝ E + 1 ≤ p)
    (h : HasPQProperty p (finrank ℝ E + 1) U) :
    fractionalMatchingNumber U ≤ (finrank ℝ E + 1) *
      ((finrank ℝ E * (p - 1) + 1).choose (finrank ℝ E + 1) : ℕ) := by
  have hC : 0 < (finrank ℝ E * (p - 1) + 1).choose (finrank ℝ E + 1) := by
    refine Nat.choose_pos ?_
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
    · simp [h0]
    · have : finrank ℝ E * 1 ≤ finrank ℝ E * (p - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  refine (fractionalMatchingNumber_le_of_forall_exists_load (by positivity) fun y hy =>
    exists_forall_le_load_of_hasPQProperty hU hne hp h hy).trans_eq (one_div_one_div _)

/-- **Transversals of finite families of convex sets** (J. Matoušek, *Lectures on Discrete
Geometry*, Corollary 10.4.4). A finite family of nonempty convex sets in a space of dimension `d`
has a transversal of at most `f(d, 1 / τ*)` points, where `f(d, ε) = (2 (d + 1))^d / ε^(d + 1)` is
the number of points in the weak epsilon net theorem. -/
theorem exists_piercing_le_of_convex (hU : ∀ i, Convex ℝ (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ N : Finset E, (#N : ℝ) ≤ (2 * (finrank ℝ E + 1)) ^ finrank ℝ E /
      (1 / fractionalTransversalNumber U) ^ (finrank ℝ E + 1) ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  classical
  obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching hne
  have h1 : fractionalTransversalNumber U = mass w Set.univ := by
    refine IsLeast.csInf_eq ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    exact hwy.trans_le (hy.sum_le hw')
  rw [h1]
  set v := mass w Set.univ with hv
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have := mass_nonneg hw.1 Set.univ
    exact ⟨∅, by simpa using by positivity, fun i => hι.elim i⟩
  have hv0 : 0 < v := by
    refine zero_lt_one.trans_le ((hw.2 i₀).trans ?_)
    rw [hv, mass_univ, mass]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw.1 x
  obtain ⟨N, hN, hNU⟩ := exists_weakNet_mass (w := v⁻¹ • w)
    (smul_nonneg (inv_nonneg.2 hv0.le) hw.1)
    (by rw [mass_smul (inv_ne_zero hv0.ne'), ← hv, inv_mul_cancel₀ hv0.ne'])
    (ε := 1 / v) (by positivity)
  refine ⟨N, hN, fun i => hNU _ (hU i) ?_⟩
  rw [mass_smul (inv_ne_zero hv0.ne'), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hw.2 i) hv0.le

end Convex

/-! ### The greedy choice of points -/

open scoped Classical in
/-- **A logarithmic bound from a fractional Helly theorem** (J. Matoušek, *Lectures on Discrete
Geometry*, p. 258). Suppose that for every nonempty subfamily of `U i` some point lies in at least
the fraction `β > 0` of its members. Then a family of `n` sets has a transversal of at most `(ln n)
/ β + 1` points. -/
theorem exists_piercing_le_log_div {U : ι → Set X} {β : ℝ} (hβ : 0 < β)
    (h : ∀ s : Finset ι, s.Nonempty → ∃ x, β * #s ≤ #{i ∈ s | x ∈ U i}) :
    ∃ N : Finset X, (#N : ℝ) ≤ Real.log (Fintype.card ι) / β + 1 ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, by simp, fun i => hι.elim i⟩
  set n := Fintype.card ι with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hβ1 : β ≤ 1 := by
    obtain ⟨x, hx⟩ := h univ univ_nonempty
    have h1 : (#{i | x ∈ U i} : ℝ) ≤ #(univ : Finset ι) := Nat.cast_le.2 (card_filter_le _ _)
    have h2 : (0 : ℝ) < #(univ : Finset ι) := Nat.cast_pos.2 (card_pos.2 univ_nonempty)
    exact le_of_mul_le_mul_right (by linarith) h2
  -- after `k` steps at most `(1 - β) ^ k n` sets are not met
  have key (k : ℕ) : ∃ N : Finset X, #N ≤ k ∧
      (#{i | ∀ x ∈ N, x ∉ U i} : ℝ) ≤ (1 - β) ^ k * n := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp [hn]⟩
    | succ k ih =>
      obtain ⟨N, hN, hNU⟩ := ih
      set s : Finset ι := {i | ∀ x ∈ N, x ∉ U i} with hs
      rcases s.eq_empty_or_nonempty with h0 | h0
      · refine ⟨N, by omega, ?_⟩
        rw [← hs, h0, card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      · obtain ⟨x, hx⟩ := h s h0
        refine ⟨insert x N, (card_insert_le _ _).trans (by omega), ?_⟩
        have h1 : ({i | ∀ y ∈ insert x N, y ∉ U i} : Finset ι) = s.filter fun i => x ∉ U i := by
          ext i
          simp [hs, and_comm]
        have h2 := card_filter_add_card_filter_not (s := s) (fun i => x ∈ U i)
        have h3 : (#(s.filter fun i => x ∈ U i) : ℝ) + #(s.filter fun i => x ∉ U i) = #s := by
          exact_mod_cast h2
        rw [h1, pow_succ]
        calc (#(s.filter fun i => x ∉ U i) : ℝ) ≤ (1 - β) * #s := by linarith
          _ ≤ (1 - β) * ((1 - β) ^ k * n) := mul_le_mul_of_nonneg_left hNU (by linarith)
          _ = _ := by ring
  obtain ⟨N, hN, hNU⟩ := key (⌊Real.log n / β⌋₊ + 1)
  have hlog : 0 ≤ Real.log n / β := div_nonneg (Real.log_natCast_nonneg n) hβ.le
  refine ⟨N, ?_, fun i => ?_⟩
  · have h1 : (#N : ℝ) ≤ ⌊Real.log n / β⌋₊ + 1 := by exact_mod_cast hN
    linarith [Nat.floor_le hlog]
  · by_contra! hi
    have h1 : 1 ≤ (#{i | ∀ x ∈ N, x ∉ U i} : ℝ) :=
      Nat.one_le_cast.2 (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩)
    have h2 : (1 - β) ^ (⌊Real.log n / β⌋₊ + 1) * n < 1 := by
      have h3 : (1 - β) ^ (⌊Real.log n / β⌋₊ + 1) ≤
          Real.exp (-β * (⌊Real.log n / β⌋₊ + 1 : ℕ)) := by
        rw [mul_comm, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-β)]) _
      have h4 : Real.log n < β * (⌊Real.log n / β⌋₊ + 1 : ℕ) := by
        have h5 := Nat.lt_floor_add_one (Real.log n / β)
        rw [div_lt_iff₀ hβ] at h5
        push_cast
        linarith
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      calc _ ≤ Real.exp (-β * (⌊Real.log n / β⌋₊ + 1 : ℕ)) * n :=
            mul_le_mul_of_nonneg_right h3 hn'.le
        _ = Real.exp (-β * (⌊Real.log n / β⌋₊ + 1 : ℕ) + Real.log n) := by
            rw [Real.exp_add, Real.exp_log hn']
        _ < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith

open scoped Classical in
/-- A family of `n` nonempty convex sets in a space of dimension `d` with the `(p, d + 1)`-property
has a transversal of at most `(d + 1) C(d (p - 1) + 1, d + 1) ln n + 1` points. The proof uses only
the fractional Helly theorem. -/
theorem exists_piercing_le_log_div_of_hasPQProperty [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    (hne : ∀ i, (U i).Nonempty) {p : ℕ} (hp : finrank ℝ E + 1 ≤ p)
    (h : HasPQProperty p (finrank ℝ E + 1) U) :
    ∃ N : Finset E, (#N : ℝ) ≤ (finrank ℝ E + 1) *
      ((finrank ℝ E * (p - 1) + 1).choose (finrank ℝ E + 1) : ℕ) *
        Real.log (Fintype.card ι) + 1 ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  set C : ℝ := (finrank ℝ E + 1) *
    ((finrank ℝ E * (p - 1) + 1).choose (finrank ℝ E + 1) : ℕ) with hC
  have hC0 : 0 < C := by
    have : 0 < (finrank ℝ E * (p - 1) + 1).choose (finrank ℝ E + 1) := by
      refine Nat.choose_pos ?_
      rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
      · simp [h0]
      · have : finrank ℝ E * 1 ≤ finrank ℝ E * (p - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    positivity
  obtain ⟨N, hN, hNU⟩ := exists_piercing_le_log_div (U := U) (one_div_pos.2 hC0) fun s hs => by
    have hs0 : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 hs)
    obtain ⟨x, hx⟩ := exists_forall_le_load_of_hasPQProperty hU hne hp h
      (y := fun i => if i ∈ s then (#s : ℝ)⁻¹ else 0)
      ⟨fun i => by dsimp only; split_ifs <;> positivity, by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs0.ne']⟩
    refine ⟨x, ?_⟩
    have h1 : load U (fun i => if i ∈ s then (#s : ℝ)⁻¹ else 0) x =
        #{i ∈ s | x ∈ U i} / #s := by
      rw [load, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv]
      congr 3
      ext i
      simp [and_comm]
    rw [h1, le_div_iff₀ hs0] at hx
    exact hx
  refine ⟨N, hN.trans_eq ?_, hNU⟩
  rw [div_div_eq_mul_div, div_one, mul_comm]

/-! ### Large sets for a probability measure -/

omit [Fintype ι] in
/-- **Sets of large measure** (J. Matoušek, *Lectures on Discrete Geometry*, p. 256). For a
probability measure `μ`, measurable sets of measure more than `c` have the `(p, q)`-property if
`p c ≥ q - 1` and `p ≥ 1`: some point lies in at least `q` of any `p` of the sets. -/
theorem hasPQProperty_of_lt_measureReal [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {U : ι → Set X} (hU : ∀ i, MeasurableSet (U i)) {c : ℝ} (hc : ∀ i, c < μ.real (U i)) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : (q : ℝ) - 1 ≤ p * c) : HasPQProperty p q U := by
  classical
  intro s hs
  by_contra! hcon
  -- every point lies in at most `q - 1` of the sets
  have h1 (x : X) : (∑ i ∈ s, (U i).indicator (1 : X → ℝ) x) ≤ q - 1 := by
    have h2 : ∑ i ∈ s, (U i).indicator (1 : X → ℝ) x = #{i ∈ s | x ∈ U i} := by
      simp [Set.indicator_apply]
    rw [h2]
    by_contra! hlt
    have h3 : q ≤ #{i ∈ s | x ∈ U i} := by
      have : (q : ℝ) < #{i ∈ s | x ∈ U i} + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    obtain ⟨t, ht, htq⟩ := exists_subset_card_eq h3
    have h4 : x ∈ ⋂ i ∈ t, U i := Set.mem_iInter₂.2 fun i hi => (mem_filter.1 (ht hi)).2
    rw [hcon t (ht.trans (filter_subset _ _)) htq] at h4
    exact h4
  have hint (i : ι) : Integrable ((U i).indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hU i)
  have h2 : ∑ i ∈ s, μ.real (U i) ≤ q - 1 := by
    calc ∑ i ∈ s, μ.real (U i) = ∫ x, ∑ i ∈ s, (U i).indicator (1 : X → ℝ) x ∂μ := by
          rw [integral_finsetSum _ fun i _ => hint i]
          exact sum_congr rfl fun i _ => (integral_indicator_one (hU i)).symm
      _ ≤ ∫ _x, ((q : ℝ) - 1) ∂μ :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (integrable_const _) h1
      _ = q - 1 := by simp
  have h3 : p * c < ∑ i ∈ s, μ.real (U i) := by
    rw [← hs, ← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun i _ => hc i
  linarith

end TopComb.Piercing
