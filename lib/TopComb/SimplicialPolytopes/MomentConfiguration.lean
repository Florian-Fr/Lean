module

public import TopComb.SimplicialPolytopes.ConeSection
public import TopComb.SimplicialPolytopes.ThresholdFunctional

/-!
# The vector configuration of Billera and Lee

Let `L` be a linear functional on the real polynomials and `t_0 < t_1 < …` real numbers. The dual of
the space of dimension `2 k + e + 1`, `e ≤ 1`, is identified with the pairs of a polynomial `f` of
degree at most `2 k` and, for `e = 1`, a number `c`. The configuration consists of the vectors

* `w_v : (f, c) ↦ f(t_v)` for `v < 2 k + r`,
* `w_{2k+r} : (f, c) ↦ L(f) + e c`, and for `e = 1` also `w_{2k+r+1} : (f, c) ↦ L(f) - c`.

* `TopComb.SimplicialPolytopes.momentFunctional k e f c`: the linear functional of a pair `(f, c)`.
* `TopComb.SimplicialPolytopes.momentConfiguration t L k r e`: the vectors.
* `TopComb.SimplicialPolytopes.isGenericConfiguration_momentConfiguration`,
  `TopComb.SimplicialPolytopes.span_momentConfiguration`: if `L` does not vanish on the products of
  `T - t_v` over sets of `2 k` vertices, then the configuration is generic and spans the space.
* `TopComb.SimplicialPolytopes.exists_pos_momentFunctional`: a functional that is positive on all
  vectors, if there is a nonnegative one that is positive at `L`.
-/

@[expose] public section

open Finset Polynomial

namespace TopComb.SimplicialPolytopes

variable {k e r : ℕ}

/-- The vector with the coordinates `a(T^j)` for `j ≤ 2 k` and `c` for `j > 2 k`. -/
noncomputable def momentVector (k e : ℕ) (a : ℝ[X] →ₗ[ℝ] ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin (2 * k + 1 + e)) :=
  WithLp.toLp 2 fun j => if (j : ℕ) < 2 * k + 1 then a (X ^ (j : ℕ)) else c

/-- The linear functional with the coefficients `f_j` for `j ≤ 2 k` and `c` for `j > 2 k`. -/
noncomputable def momentFunctional (k e : ℕ) (f : ℝ[X]) (c : ℝ) :
    EuclideanSpace ℝ (Fin (2 * k + 1 + e)) →ₗ[ℝ] ℝ :=
  ∑ j : Fin (2 * k + 1 + e), (if (j : ℕ) < 2 * k + 1 then f.coeff j else c) • LinearMap.proj j ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin (2 * k + 1 + e) → ℝ)).toLinearMap

theorem momentFunctional_apply (f : ℝ[X]) (c : ℝ) (x : EuclideanSpace ℝ (Fin (2 * k + 1 + e))) :
    momentFunctional k e f c x =
      ∑ j : Fin (2 * k + 1 + e), (if (j : ℕ) < 2 * k + 1 then f.coeff j else c) * x j := by
  rw [momentFunctional, LinearMap.sum_apply]
  rfl

theorem momentFunctional_momentVector {f : ℝ[X]} (hf : f.natDegree ≤ 2 * k) (a : ℝ[X] →ₗ[ℝ] ℝ)
    (c c' : ℝ) : momentFunctional k e f c (momentVector k e a c') = a f + e * (c * c') := by
  have h1 : momentFunctional k e f c (momentVector k e a c') = ∑ j ∈ range (2 * k + 1 + e),
      if j < 2 * k + 1 then f.coeff j * a (X ^ j) else c * c' := by
    rw [momentFunctional_apply, sum_range]
    refine sum_congr rfl fun j _ => ?_
    change _ * (if (j : ℕ) < 2 * k + 1 then a (X ^ (j : ℕ)) else c') = _
    split_ifs <;> rfl
  rw [h1, sum_range_add]
  congr 1
  · conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf), map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_range.mp hj), ← smul_eq_C_mul, map_smul, smul_eq_mul]
  · rw [sum_congr rfl fun j _ => ite_eq_right (by omega), sum_const, card_range, nsmul_eq_mul]

/-- Each linear functional is given by a polynomial and a number. -/
theorem exists_eq_momentFunctional (he : e ≤ 1)
    (l : EuclideanSpace ℝ (Fin (2 * k + 1 + e)) →ₗ[ℝ] ℝ) :
    ∃ (f : ℝ[X]) (c : ℝ), f.natDegree ≤ 2 * k ∧ l = momentFunctional k e f c := by
  classical
  let b : ℕ → ℝ := fun j => if h : j < 2 * k + 1 + e then l (EuclideanSpace.single ⟨j, h⟩ 1) else 0
  have hb : ∀ j : Fin (2 * k + 1 + e), b j = l (EuclideanSpace.single j 1) := fun j =>
    dite_eq_left j.2
  let f : ℝ[X] := ∑ j ∈ range (2 * k + 1), monomial j (b j)
  have hf : ∀ j < 2 * k + 1, f.coeff j = b j := fun j hj => by
    rw [finsetSum_coeff, sum_eq_single_of_mem j (mem_range.mpr hj) fun i _ hi =>
      coeff_monomial_of_ne _ hi.symm, coeff_monomial_same]
  refine ⟨f, b (2 * k + 1), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans ?_
    have := mem_range.mp hj
    omega
  · refine (EuclideanSpace.basisFun (Fin (2 * k + 1 + e)) ℝ).toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, momentFunctional_apply,
      sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (mem_univ j) h), ← hb]
    split_ifs with h
    · simp [hf j h]
    · have : (j : ℕ) = 2 * k + 1 := by omega
      simp [this]

/-- The vectors `w_v` of the configuration of Billera and Lee. -/
noncomputable def momentConfiguration (t : ℕ → ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (k r e : ℕ) (v : ℕ) :
    EuclideanSpace ℝ (Fin (2 * k + 1 + e)) :=
  if v < 2 * k + r then momentVector k e (leval (t v)) 0
  else if v = 2 * k + r then momentVector k e L 1 else momentVector k e L (-1)

variable {t : ℕ → ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ} {f : ℝ[X]} (hf : f.natDegree ≤ 2 * k) (c : ℝ)

section
include hf

theorem momentFunctional_configuration_of_lt {v : ℕ} (hv : v < 2 * k + r) :
    momentFunctional k e f c (momentConfiguration t L k r e v) = f.eval (t v) := by
  rw [momentConfiguration, ite_eq_left hv, momentFunctional_momentVector hf, leval_apply, mul_zero,
    mul_zero, add_zero]

theorem momentFunctional_configuration_left :
    momentFunctional k e f c (momentConfiguration t L k r e (2 * k + r)) = L f + e * c := by
  rw [momentConfiguration, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
    momentFunctional_momentVector hf, mul_one]

theorem momentFunctional_configuration_right :
    momentFunctional k e f c (momentConfiguration t L k r e (2 * k + r + 1)) = L f - e * c := by
  rw [momentConfiguration, ite_eq_right (by omega), ite_eq_right (by omega),
    momentFunctional_momentVector hf]
  ring

end

theorem mem_range_cases (he : e ≤ 1) {v : ℕ} (hv : v ∈ range (2 * k + r + (e + 1))) :
    v < 2 * k + r ∨ v = 2 * k + r ∨ (e = 1 ∧ v = 2 * k + r + 1) := by
  have := mem_range.mp hv
  omega

/-- A functional that vanishes on all vectors with a polynomial `f = 0`. -/
theorem momentFunctional_zero {c : ℝ} (he : e ≤ 1) (hc : (e : ℝ) * c = 0) :
    momentFunctional k e 0 c = 0 := by
  ext x
  rw [momentFunctional_apply]
  refine sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [coeff_zero, zero_mul]
  · obtain rfl : e = 1 := by omega
    rw [Nat.cast_one, one_mul] at hc
    rw [hc, zero_mul]

section Generic

variable (ht : StrictMono t)
include ht

/-- A polynomial of degree at most `2 k` with more than `2 k` zeros `t_v` vanishes. -/
theorem card_le_of_eval_eq_zero (hf : f.natDegree ≤ 2 * k) (hf0 : f ≠ 0) {Z : Finset ℕ}
    (hZ : ∀ v ∈ Z, f.eval (t v) = 0) : Z.card ≤ 2 * k := by
  by_contra h
  refine hf0 (eq_zero_of_degree_lt_of_eval_index_eq_zero Z ht.injective.injOn ?_ hZ)
  exact (degree_le_of_natDegree_le hf).trans_lt (by exact_mod_cast not_le.mp h)

variable (he : e ≤ 1) (hL : ∀ Z ⊆ range (2 * k + r), Z.card = 2 * k → L (Lagrange.nodal Z t) ≠ 0)
include he hL

/-- The configuration spans the space. -/
theorem span_momentConfiguration : Submodule.span ℝ
    (momentConfiguration t L k r e '' (range (2 * k + r + (e + 1)) : Finset ℕ)) = ⊤ := by
  by_contra h
  obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨f, c, hf, rfl⟩ := exists_eq_momentFunctional he l
  have h0 : ∀ v < 2 * k + r + (e + 1),
      momentFunctional k e f c (momentConfiguration t L k r e v) = 0 := fun v hv =>
    hl (Submodule.subset_span ⟨v, mem_coe.mpr (mem_range.mpr hv), rfl⟩)
  have h1 : L f + e * c = 0 := by
    rw [← momentFunctional_configuration_left (t := t) (r := r) hf]
    exact h0 _ (by omega)
  have h2 : (e : ℝ) * c = 0 ∧ L f = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · rw [Nat.cast_zero, zero_mul] at h1 ⊢
      exact ⟨rfl, by linarith⟩
    · have h3 := h0 (2 * k + r + 1) (by omega)
      rw [momentFunctional_configuration_right hf] at h3
      exact ⟨by linarith, by linarith⟩
  -- the polynomial is a multiple of the product of `T - t_v` over `2 k` vertices
  have h3 : f = C (f.coeff (2 * k)) * Lagrange.nodal (range (2 * k)) t := by
    rw [← sub_eq_zero]
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (range (2 * k)) ht.injective.injOn ?_
      fun v hv => ?_
    · rw [card_range]
      refine (degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
      rw [coeff_sub, coeff_C_mul]
      rcases (show 2 * k ≤ j by exact_mod_cast hj).eq_or_lt with rfl | h4
      · have : (Lagrange.nodal (range (2 * k)) t).coeff (2 * k) = 1 := by
          have h5 := Lagrange.nodal_monic (s := range (2 * k)) (v := t)
          rwa [Monic, leadingCoeff, Lagrange.natDegree_nodal, card_range] at h5
        rw [this, mul_one, sub_self]
      · have h5 : (Lagrange.nodal (range (2 * k)) t).natDegree < j := by
          rwa [Lagrange.natDegree_nodal, card_range]
        rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h4), coeff_eq_zero_of_natDegree_lt h5,
          mul_zero, sub_self]
    · rw [eval_sub, eval_mul, Lagrange.eval_nodal_at_node hv, mul_zero, sub_zero]
      have h4 : v < 2 * k + r := by
        have := mem_range.mp hv
        omega
      rw [← momentFunctional_configuration_of_lt (e := e) (L := L) hf c h4]
      exact h0 v (by omega)
  have h4 : f.coeff (2 * k) = 0 := by
    have h5 := h2.2
    rw [h3, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_eq_zero] at h5
    exact h5.resolve_right (hL _ (range_mono (Nat.le_add_right _ _)) (card_range _))
  rw [h4, C_0, zero_mul] at h3
  subst h3
  exact hl0 (momentFunctional_zero he h2.1)

/-- The configuration is generic. -/
theorem isGenericConfiguration_momentConfiguration :
    IsGenericConfiguration (momentConfiguration t L k r e) (range (2 * k + r + (e + 1))) := by
  classical
  intro l hl hne
  obtain ⟨f, c, hf, rfl⟩ := exists_eq_momentFunctional he l
  set S := range (2 * k + r + (e + 1)) with hS
  set w := momentConfiguration t L k r e with hw
  have hf0 : f ≠ 0 := by
    rintro rfl
    refine hne.elim fun v hv => hv.2 ?_
    have h1 := hl (2 * k + r) (mem_range.mpr (by omega))
    rw [momentFunctional_configuration_left hf, map_zero, zero_add] at h1
    rw [momentFunctional_zero he, LinearMap.zero_apply]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · rw [Nat.cast_zero, zero_mul]
    · have h2 := hl (2 * k + r + 1) (mem_range.mpr (by omega))
      rw [momentFunctional_configuration_right hf, map_zero] at h2
      linarith
  -- the zeros of `f`, and a set of `2 k` vertices that contains them
  set Z := (range (2 * k + r)).filter fun v => f.eval (t v) = 0 with hZ
  have hZc : Z.card ≤ 2 * k := card_le_of_eval_eq_zero ht hf hf0 fun v hv => (mem_filter.mp hv).2
  obtain ⟨Z', hZZ', hZ', hZ'c⟩ := exists_subsuperset_card_eq (filter_subset _ _ : Z ⊆ _) hZc
    (by rw [card_range]; omega)
  have hset : {i | i ∈ S ∧ momentFunctional k e f c (w i) = 0} =
      ((S.filter fun i => momentFunctional k e f c (w i) = 0 : Finset ℕ) : Set ℕ) := by
    ext i
    rw [mem_coe, mem_filter]
    rfl
  rw [hset, linearIndepOn_finset_iff]
  intro g hg
  set G : ℕ → ℝ := fun i => if momentFunctional k e f c (w i) = 0 then g i else 0 with hG
  -- the relation evaluated at a functional
  have hrel : ∀ (h : ℝ[X]) (c' : ℝ), h.natDegree ≤ 2 * k →
      (∑ v ∈ range (2 * k + r), G v * h.eval (t v)) + G (2 * k + r) * (L h + e * c') +
        e * (G (2 * k + r + 1) * (L h - e * c')) = 0 := by
    intro h c' hh
    have h1 := congrArg (momentFunctional k e h c') hg
    rw [map_sum, map_zero, sum_filter] at h1
    have h2 : ∀ i ∈ S, (if momentFunctional k e f c (w i) = 0 then
        momentFunctional k e h c' (g i • w i) else 0) =
          G i * momentFunctional k e h c' (w i) := fun i _ => by
      simp only [hG]
      split_ifs
      · rw [map_smul, smul_eq_mul]
      · rw [zero_mul]
    rw [sum_congr rfl h2, hS, ← add_assoc, sum_range_succ, sum_range_add,
      sum_congr rfl fun v hv => by rw [momentFunctional_configuration_of_lt hh c'
        (mem_range.mp hv)]] at h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · rw [range_zero, sum_empty, add_zero, add_zero, momentFunctional_configuration_left hh] at h1
      rw [← h1]
      simp
    · rw [sum_range_one, add_zero, momentFunctional_configuration_left hh,
        momentFunctional_configuration_right hh] at h1
      rw [← h1]
      simp
  have hGZ : ∀ v ∈ range (2 * k + r), v ∉ Z → G v = 0 := fun v hv h => by
    refine ite_eq_right fun h1 => h (mem_filter.mpr ⟨hv, ?_⟩)
    rwa [momentFunctional_configuration_of_lt hf c (mem_range.mp hv)] at h1
  have h1 : G (2 * k + r) = 0 ∧ (e : ℝ) * G (2 * k + r + 1) = 0 := by
    have h2 := hrel (Lagrange.nodal Z' t) 0 (by rw [Lagrange.natDegree_nodal, hZ'c])
    have h3 := hrel 0 1 (by rw [natDegree_zero]; exact Nat.zero_le _)
    rw [sum_eq_zero fun v hv => ?_, zero_add, mul_zero, add_zero, sub_zero] at h2
    · have h4 : (G (2 * k + r) + e * G (2 * k + r + 1)) * L (Lagrange.nodal Z' t) = 0 := by
        linarith
      have h5 := (mul_eq_zero.mp h4).resolve_right (hL Z' hZ' hZ'c)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
      · rw [Nat.cast_zero, zero_mul] at h5 ⊢
        exact ⟨by linarith, rfl⟩
      · simp only [eval_zero, mul_zero, sum_const_zero, map_zero, Nat.cast_one] at h3 h5 ⊢
        exact ⟨by linarith, by linarith⟩
    · by_cases h4 : v ∈ Z
      · rw [Lagrange.eval_nodal_at_node (hZZ' h4), mul_zero]
      · rw [hGZ v hv h4, zero_mul]
  have h2 : ∀ v ∈ Z, G v = 0 := by
    intro v hv
    have h3 := hrel (Lagrange.nodal (Z.erase v) t) 0 (by
      rw [Lagrange.natDegree_nodal]
      exact (card_le_card (erase_subset _ _)).trans hZc)
    rw [h1.1, zero_mul, add_zero, ← mul_assoc, h1.2, zero_mul, add_zero,
      sum_eq_single_of_mem v (mem_filter.mp hv).1 fun u hu hne => ?_] at h3
    · refine (mul_eq_zero.mp h3).resolve_right fun h4 => ?_
      exact (mem_erase.mp ((eval_nodal_eq_zero_iff ht).mp h4)).1 rfl
    · by_cases h4 : u ∈ Z
      · rw [Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hne, h4⟩), mul_zero]
      · rw [hGZ u hu h4, zero_mul]
  intro i hi
  obtain ⟨hiS, hi0⟩ := mem_filter.mp hi
  have h3 : G i = g i := ite_eq_left hi0
  rw [← h3]
  rcases mem_range_cases he hiS with h | rfl | ⟨rfl, rfl⟩
  · by_cases h4 : i ∈ Z
    · exact h2 i h4
    · exact hGZ i (mem_range.mpr h) h4
  · exact h1.1
  · simpa using h1.2

omit ht he hL in
/-- A functional that is positive on the configuration. -/
theorem exists_pos_momentFunctional (he : e ≤ 1) (hf : f.natDegree ≤ 2 * k)
    (h0 : ∀ v < 2 * k + r, 0 ≤ f.eval (t v)) (h1 : 0 < L f) :
    ∃ Q : EuclideanSpace ℝ (Fin (2 * k + 1 + e)) →ₗ[ℝ] ℝ,
      ∀ v ∈ range (2 * k + r + (e + 1)), 0 < Q (momentConfiguration t L k r e v) := by
  set δ := L f / (|L 1| + 1) with hδ
  have h2 : 0 < |L 1| + 1 := by positivity
  have hδ0 : 0 < δ := div_pos h1 h2
  have h3 : (C δ + f).natDegree ≤ 2 * k := by
    refine (natDegree_add_le _ _).trans (max_le ?_ hf)
    rw [natDegree_C]
    exact Nat.zero_le _
  have h4 : 0 < L (C δ + f) := by
    have h5 : L (C δ) = δ * L 1 := by rw [← mul_one (C δ), ← smul_eq_C_mul, map_smul, smul_eq_mul]
    have h6 : δ * (|L 1| + 1) = L f := div_mul_cancel₀ _ h2.ne'
    have h7 := mul_le_mul_of_nonneg_left (neg_abs_le (L 1)) hδ0.le
    rw [map_add, h5]
    linarith
  refine ⟨momentFunctional k e (C δ + f) 0, fun v hv => ?_⟩
  rcases mem_range_cases he hv with h | rfl | ⟨rfl, rfl⟩
  · rw [momentFunctional_configuration_of_lt h3 0 h, eval_add, eval_C]
    exact add_pos_of_pos_of_nonneg hδ0 (h0 v h)
  · rwa [momentFunctional_configuration_left h3, mul_zero, add_zero]
  · rwa [momentFunctional_configuration_right h3, mul_zero, sub_zero]

end Generic

end TopComb.SimplicialPolytopes
