module

public import TopComb.WreathSquare.TowerReduction
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Independence of products of Stiefel–Whitney classes over the iterated spaces

Let `ξ = bundle k m` be the bundle of rank `2^m` over `Q_m = WreathTower k m`, the quotient of
`Pe(ℝ^{k+1}, 2^m)` by the Sylow subgroup `𝒮_m` of `𝔖_{2^m}`, and let `q_j = w_{2^m - 2^j}(ξ)` for
`0 ≤ j < m`. The products `q_0^{e_0} ⋯ q_{m-1}^{e_{m-1}}` with `∑ e_j ≤ k` are linearly independent
in `H*(Q_m; 𝔽₂)` (`linearIndependent_swMonomial`).

The proof reduces to the ring `𝔽₂[V_1, …, V_m]/(V_1^{k+1}, …, V_m^{k+1})`. For the lexicographic
order of the monomials with `V_m > ⋯ > V_1`, the leading monomial of the polynomial `D_j` that
represents `q_j` is `V_{j+1} ⋯ V_m` (`degree_dicksonPart`). The leading monomial of
`D_0^{e_0} ⋯ D_{m-1}^{e_{m-1}}` is then `∏ V_{i+1}^{e_0 + ⋯ + e_i}`; its exponents are at most
`∑ e_j`, and they determine the numbers `e_j`.

This is a step in the proof of Theorem 4.1 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück
and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module
open TopComb.Height TopComb.ProjectionBundle TopComb.WreathSquare

namespace TopComb.ConfigurationRestriction

open WreathTower

/-! ### The leading exponent -/

/-- The exponent vector of `V_{j+1} ⋯ V_m`. -/
def lead (m j : ℕ) : Fin m → ℕ := fun i ↦ if j ≤ i then 1 else 0

theorem tail_lead (m j : ℕ) : Fin.tail (lead (m + 1) j) = lead m (j - 1) := funext fun i ↦ by
  simp only [Fin.tail, lead, Fin.val_succ]
  exact if_congr (by omega) rfl rfl

theorem weight_lead {m j : ℕ} (hj : j ≤ m) : weight (lead m j) + 2 ^ j = 2 ^ m := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [weight]
  | succ m ih =>
    rw [weight_succ, tail_lead]
    rcases j with _ | j
    · have := ih (Nat.zero_le m)
      simp only [lead, Fin.val_zero, le_refl, ite_true, pow_succ, pow_zero, Nat.zero_sub] at this ⊢
      omega
    · have := ih (Nat.succ_le_succ_iff.1 hj)
      have h0 : lead (m + 1) (j + 1) 0 = 0 := ite_eq_right (Nat.not_succ_le_zero j)
      rw [h0, Nat.add_sub_cancel, pow_succ, pow_succ]
      omega

/-- The exponent vectors of the monomials of the total class have weight less than `2^m`. -/
theorem weight_lt_of_chooseProd {m : ℕ} {e : Fin m → ℕ} (h : chooseProd 1 m e ≠ 0) :
    weight e < 2 ^ m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [chooseProd, one_mul] at h
    split_ifs at h with h1
    · obtain ⟨h2, h3⟩ := Nat.mul_ne_zero_iff.1 h
      have h4 := ih h2
      have h5 : e 0 ≤ 2 ^ m - weight (Fin.tail e) := by
        by_contra h6
        exact h3 (Nat.choose_eq_zero_of_lt (not_le.1 h6))
      rw [weight_succ, pow_succ]
      omega
    · exact absurd rfl h

/-- Comparison of exponent vectors from the last entry. -/
def Precedes {m : ℕ} (e f : Fin m → ℕ) : Prop := ∃ i, (∀ j, i < j → e j = f j) ∧ e i < f i

theorem precedes_of_tail {m : ℕ} {e f : Fin (m + 1) → ℕ} (h : Precedes (Fin.tail e) (Fin.tail f)) :
    Precedes e f := by
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨i.succ, fun j hj ↦ ?_, h2⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 (i.succ_pos.trans hj))
  exact h1 j (Fin.succ_lt_succ_iff.1 hj)

/-- A monomial of weight at most `2^m - 2^j` of the total class that is not `V_{j+1} ⋯ V_m`
precedes this monomial. -/
theorem eq_or_precedes_lead {m j : ℕ} (hj : j ≤ m) {e : Fin m → ℕ} (h : chooseProd 1 m e ≠ 0)
    (hw : weight e + 2 ^ j ≤ 2 ^ m) : e = lead m j ∨ Precedes e (lead m j) := by
  induction m generalizing j with
  | zero => exact .inl (Subsingleton.elim _ _)
  | succ m ih =>
    rw [chooseProd, one_mul] at h
    split_ifs at h with h1
    swap
    · exact absurd rfl h
    obtain ⟨h2, h3⟩ := Nat.mul_ne_zero_iff.1 h
    have h4 : e 0 ≤ 2 ^ m - weight (Fin.tail e) := by
      by_contra h6
      exact h3 (Nat.choose_eq_zero_of_lt (not_le.1 h6))
    have h5 := weight_lt_of_chooseProd h2
    rw [weight_succ, pow_succ] at hw
    have hj' : j - 1 ≤ m := by omega
    have hw' : weight (Fin.tail e) + 2 ^ (j - 1) ≤ 2 ^ m := by
      rcases j with _ | j
      · exact h5
      · rw [pow_succ] at hw
        rw [Nat.add_sub_cancel]
        omega
    rcases ih hj' h2 hw' with h6 | h6
    swap
    · exact .inr (precedes_of_tail (by rwa [tail_lead]))
    have h7 := weight_lead hj'
    rw [← h6] at h7
    have h8 : e 0 ≤ lead (m + 1) j 0 := by
      rcases j with _ | j
      · simp only [lead, Fin.val_zero, le_refl, ite_true]
        rw [Nat.zero_sub, pow_zero] at h7
        omega
      · rw [pow_succ] at hw
        rw [Nat.add_sub_cancel] at h7
        omega
    rcases h8.lt_or_eq with h9 | h9
    · refine .inr ⟨0, fun i hi ↦ ?_, h9⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 hi)
      exact (congrFun h6 i).trans (congrFun (tail_lead m j) i).symm
    · refine .inl (funext fun i ↦ Fin.cases h9 (fun i ↦ ?_) i)
      exact (congrFun h6 i).trans (congrFun (tail_lead m j) i).symm

theorem chooseProd_lead {m j : ℕ} (hj : j ≤ m) : chooseProd 1 m (lead m j) = 1 := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have hj' : j - 1 ≤ m := by omega
    have h := weight_lead hj'
    have h1 : weight (lead m (j - 1)) ≤ 2 ^ m := h ▸ Nat.le_add_right _ _
    rw [chooseProd, tail_lead, one_mul, ite_eq_left h1, ih hj', one_mul]
    rcases j with _ | j
    · rw [Nat.zero_sub, pow_zero] at h
      rw [Nat.zero_sub, show 2 ^ m - weight (lead m 0) = 1 by omega]
      rfl
    · have h0 : lead (m + 1) (j + 1) 0 = 0 := ite_eq_right (Nat.not_succ_le_zero j)
      rw [h0, Nat.choose_zero_right]

/-! ### The monomial order -/

/-- The lexicographic order of the monomials in `V_1, …, V_m` with `V_m > ⋯ > V_1`. -/
def colexOrder (m : ℕ) : MonomialOrder (Fin m) where
  syn := Colex (Fin m →₀ ℕ)
  toSyn := { toEquiv := toColex, map_add' := fun _ _ ↦ rfl }
  toSyn_monotone := Finsupp.toColex_monotone

theorem colexOrder_lt_of_precedes {m : ℕ} {e f : Fin m →₀ ℕ} (h : Precedes ⇑e ⇑f) :
    (colexOrder m).toSyn e < (colexOrder m).toSyn f := by
  obtain ⟨i, h1, h2⟩ := h
  exact Finsupp.Colex.lt_iff.2 ⟨i, h1, h2⟩

/-- The polynomial in `V_1, …, V_m` that represents the class `w_{2^m - 2^j}(ξ)`. -/
def dicksonPart (m j : ℕ) : MvPolynomial (Fin m) F := component m (2 ^ m - 2 ^ j) (powPoly 1 m)

theorem coeff_dicksonPart_lead {m j : ℕ} (hj : j ≤ m) :
    (dicksonPart m j).coeff (Finsupp.equivFunOnFinite.symm (lead m j)) = 1 := by
  have h := weight_lead hj
  rw [dicksonPart, coeff_component, coeff_powPoly]
  change (if weight (lead m j) = _ then ((chooseProd 1 m (lead m j) : ℕ) : F) else 0) = 1
  rw [ite_eq_left (by omega), chooseProd_lead hj, Nat.cast_one]

theorem dicksonPart_ne_zero {m j : ℕ} (hj : j ≤ m) : dicksonPart m j ≠ 0 := fun h ↦ by
  have h1 := coeff_dicksonPart_lead hj
  rw [h] at h1
  exact _root_.zero_ne_one h1

/-- **The leading monomial** of the polynomial that represents `w_{2^m - 2^j}(ξ)` is
`V_{j+1} ⋯ V_m`. -/
theorem degree_dicksonPart {m j : ℕ} (hj : j ≤ m) :
    (colexOrder m).degree (dicksonPart m j) = Finsupp.equivFunOnFinite.symm (lead m j) := by
  refine (colexOrder m).toSyn.injective (le_antisymm ?_ ?_)
  · refine (colexOrder m).degree_le_iff.2 fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, dicksonPart, coeff_component, coeff_powPoly] at he
    split_ifs at he with hw
    · have h1 : chooseProd 1 m ⇑e ≠ 0 := fun h ↦ he (by rw [h, Nat.cast_zero])
      have h2 := Nat.pow_le_pow_right two_pos hj
      rcases eq_or_precedes_lead hj h1 (by omega) with h3 | h3
      · exact (congrArg _ (Finsupp.ext fun i ↦ congrFun h3 i)).le
      · exact (colexOrder_lt_of_precedes h3).le
    · exact absurd rfl he
  · refine (colexOrder m).le_degree (MvPolynomial.mem_support_iff.2 ?_)
    rw [coeff_dicksonPart_lead hj]
    exact _root_.one_ne_zero

/-! ### Products -/

/-- The product `D_0^{e_0} ⋯ D_{m-1}^{e_{m-1}}`. -/
def dicksonMonomial {m : ℕ} (e : Fin m → ℕ) : MvPolynomial (Fin m) F :=
  ∏ j : Fin m, dicksonPart m j ^ e j

/-- The exponent of `V_{i+1}` in the leading monomial is `e_0 + ⋯ + e_i`. -/
theorem degree_dicksonMonomial_apply {m : ℕ} (e : Fin m → ℕ) (i : Fin m) :
    (colexOrder m).degree (dicksonMonomial e) i = ∑ j ∈ Finset.Iic i, e j := by
  rw [dicksonMonomial, MonomialOrder.degree_prod fun j _ ↦
    pow_ne_zero _ (dicksonPart_ne_zero j.2.le), Finsupp.finsetSum_apply]
  have h (j : Fin m) : (colexOrder m).degree (dicksonPart m j ^ e j) i =
      if j ∈ Finset.Iic i then e j else 0 := by
    rw [MonomialOrder.degree_pow, degree_dicksonPart j.2.le, Finsupp.smul_apply]
    change e j * (if (j : ℕ) ≤ i then 1 else 0) = _
    simp only [Finset.mem_Iic, Fin.le_def, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_ite_mem, Finset.univ_inter]

theorem degree_dicksonMonomial_injective {m : ℕ} :
    Function.Injective fun e : Fin m → ℕ ↦ (colexOrder m).degree (dicksonMonomial e) := by
  intro e f h
  have h1 (i : Fin m) : ∑ j ∈ Finset.Iic i, e j = ∑ j ∈ Finset.Iic i, f j := by
    rw [← degree_dicksonMonomial_apply, ← degree_dicksonMonomial_apply]
    exact DFunLike.congr_fun h i
  have h2 (i : Fin m) : ∑ j ∈ Finset.Iio i, e j = ∑ j ∈ Finset.Iio i, f j := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have h3 : Finset.Iio i = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
        have := Finset.mem_Iio.1 hj
        rw [Fin.lt_def] at this
        omega
      rw [h3, Finset.sum_empty, Finset.sum_empty]
    · have h3 : Finset.Iio i = Finset.Iic (⟨i - 1, by omega⟩ : Fin m) := Finset.ext fun j ↦ by
        rw [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
        change (j : ℕ) < i ↔ (j : ℕ) ≤ i - 1
        omega
      rw [h3]
      exact h1 _
  funext i
  have h4 := h1 i
  rw [← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self,
    Finset.sum_insert Finset.notMem_Iio_self, h2 i] at h4
  exact Nat.add_right_cancel h4

/-- **Independence of the products in the truncated polynomial ring**: the classes of
`D_0^{e_0} ⋯ D_{m-1}^{e_{m-1}}`, `∑ e_j ≤ k`, are linearly independent in
`𝔽₂[V_1, …, V_m]/(V_i^{k+1})`. -/
theorem linearIndependent_dicksonMonomial (k m : ℕ) :
    LinearIndependent F fun e : {e : Fin m → ℕ // ∑ i, e i ≤ k} ↦
      (Ideal.Quotient.mk _ (dicksonMonomial e.1) : TruncatedPolynomialRing F (Fin m) (k + 1)) := by
  classical
  let D := fun e : Fin m → ℕ ↦ (colexOrder m).degree (dicksonMonomial e)
  have hne (e : Fin m → ℕ) : dicksonMonomial e ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (dicksonPart_ne_zero j.2.le)
  refine linearIndependent_iff.2 fun c hc ↦ ?_
  by_contra hc0
  obtain ⟨e, he, hmax⟩ := c.support.exists_max_image (fun e ↦ (colexOrder m).toSyn (D e.1))
    (Finsupp.support_nonempty_iff.2 hc0)
  have h1 : Finsupp.linearCombination F (fun e : {e : Fin m → ℕ // ∑ i, e i ≤ k} ↦
      (Ideal.Quotient.mk _ (dicksonMonomial e.1) : TruncatedPolynomialRing F (Fin m) (k + 1))) c =
        Ideal.Quotient.mk _ (∑ f ∈ c.support, c f • dicksonMonomial f.1) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    rfl
  rw [h1, Ideal.Quotient.eq_zero_iff_mem, TruncatedPolynomialRing.mem_span_iff] at hc
  have h2 : (∑ f ∈ c.support, c f • dicksonMonomial f.1).coeff (D e.1) ≠ 0 := by
    rw [coeff_sum, Finset.sum_eq_single e]
    · rw [coeff_smul, smul_eq_mul]
      exact mul_ne_zero (Finsupp.mem_support_iff.1 he)
        ((colexOrder m).coeff_degree_ne_zero_iff.2 (hne _))
    · intro f hf hfe
      rw [coeff_smul]
      by_contra h3
      have h4 := (colexOrder m).le_degree (MvPolynomial.mem_support_iff.2 fun h ↦
        h3 (by rw [h, smul_zero]))
      exact hfe (Subtype.ext (degree_dicksonMonomial_injective
        ((colexOrder m).toSyn.injective (le_antisymm (hmax f hf) h4))))
    · exact fun h ↦ absurd he h
  obtain ⟨i, hi⟩ := hc _ (MvPolynomial.mem_support_iff.2 h2)
  have h3 : D e.1 i ≤ k := by
    rw [degree_dicksonMonomial_apply]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans e.2
  omega

/-! ### The classes over the iterated spaces -/

section Tower

variable {k : ℕ} (hk : 1 ≤ k) (m : ℕ)

variable (k) in
/-- The class `q_j = w_{2^m - 2^j}(ξ)` in the cohomology ring of `Q_m`. -/
def towerSW (j : ℕ) : HRing (WreathTower k m) :=
  cls (2 ^ m - 2 ^ j) ((hasRank_bundle k m).sw (2 ^ m - 2 ^ j))

theorem towerSW_mem (j : ℕ) : towerSW k m j ∈ stableSubalgebra hk m := by
  have h := component_mem_stableSubalgebra hk m
    (totalSW_pow_mem_stableSubalgebra hk m 1) (2 ^ m - 2 ^ j)
  rwa [pow_one, HasRank.totalSW_apply] at h

theorem reduction_towerSW (j : ℕ) :
    reduction hk m (towerSW k m j) = Ideal.Quotient.mk _ (dicksonPart m j) := by
  have h := reduction_component hk m (reduction_totalSW_pow hk m 1) (2 ^ m - 2 ^ j)
  rwa [pow_one, HasRank.totalSW_apply] at h

variable (k) {m} in
/-- The product `q_0^{e_0} ⋯ q_{m-1}^{e_{m-1}}`. -/
def swMonomial (e : Fin m → ℕ) : HRing (WreathTower k m) := ∏ j : Fin m, towerSW k m j ^ e j

include hk in
/-- **Independence over the iterated spaces**: the products `q_0^{e_0} ⋯ q_{m-1}^{e_{m-1}}` of the
classes `q_j = w_{2^m - 2^j}(ξ)` with `∑ e_j ≤ k` are linearly independent in the mod-2 cohomology
of `Pe(ℝ^{k+1}, 2^m)/𝒮_m`. -/
theorem linearIndependent_swMonomial :
    LinearIndependent F fun e : {e : Fin m → ℕ // ∑ i, e i ≤ k} ↦ swMonomial k e.1 := by
  let q : Fin m → stableSubalgebra hk m := fun j ↦ ⟨towerSW k m j, towerSW_mem hk m j⟩
  have h1 (e : Fin m → ℕ) : reduction hk m (swMonomial k e) =
      Ideal.Quotient.mk _ (dicksonMonomial e) := by
    have h2 : swMonomial k e = ((∏ j, q j ^ e j : stableSubalgebra hk m) : HRing _) :=
      ((map_prod (stableSubalgebra hk m).val (fun j ↦ q j ^ e j) Finset.univ).trans
        (Finset.prod_congr rfl fun j _ ↦ map_pow (stableSubalgebra hk m).val (q j) (e j))).symm
    rw [h2, ← stableReduction_apply, map_prod, dicksonMonomial, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_pow]
    exact congrArg (· ^ e j) (reduction_towerSW hk m j)
  refine LinearIndependent.of_comp (reduction hk m) ?_
  have h2 : (reduction hk m) ∘ (fun e : {e : Fin m → ℕ // ∑ i, e i ≤ k} ↦ swMonomial k e.1) =
      fun e ↦ Ideal.Quotient.mk _ (dicksonMonomial e.1) := funext fun e ↦ h1 e.1
  rw [h2]
  exact linearIndependent_dicksonMonomial k m

end Tower

end TopComb.ConfigurationRestriction
