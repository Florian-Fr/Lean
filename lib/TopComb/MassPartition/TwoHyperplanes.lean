module

public import TopComb.Index.Dihedral.ExistsZero
public import TopComb.Index.Dihedral.Theta1
public import TopComb.MassPartition.MomentCurve.AvisRamos
public import TopComb.MassPartition.MomentCurve.SliceReference
public import TopComb.MassPartition.Projection

/-!
# Equipartitions by two hyperplanes

P. V. M. Blagojević, F. Frick, A. Haase and G. M. Ziegler proved that any `2^s` absolutely
continuous probability measures on `ℝ^{3·2^{s−1}}` have a common equipartition by two affine
hyperplanes, and any `2^s + 1` such measures on `ℝ^{3·2^{s−1}+2}` for `s ≥ 2` (Theorem 1.5(ii),
(iii) of arXiv:1509.02959, Theorem 5.1 of arXiv:1502.02975). The test map of the orthant masses
is a shielded `D₄`-map (`TopComb.Dihedral.IsD4Map`, `IsShielded`, `equipartProp_of_exists_zero`),
so it has a zero by `TopComb.Dihedral.exists_zero_two_pow`, respectively by
`TopComb.Dihedral.exists_zero_of_isReference₁` with the reference map of `exists_isReference₁`.

* `equipartProp_two_pow`: `EquipartProp (2^s) (3·2^{s−1})` for `s ≥ 1`;
* `equipartProp_two_pow_add_one`: `EquipartProp (2^s + 1) (3·2^{s−1} + 2)` for `s ≥ 2`;
* `delta2 m`: the least such dimension `Δ(m, 2)`, with the exact values `delta2_two_pow`,
  `delta2_two_pow_add_one` and `delta2_two_pow_sub_one`, whose lower bounds are the bound of
  Avis and Ramos for measures (`three_mul_le_of_equipartProp`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d : ℕ}

/-- Exchanging the two hyperplanes and the two signs leaves the orthant unchanged. -/
theorem orthant_comp_swap (x : Fin 2 → EuclideanSpace ℝ (Fin (d + 1))) (β : Fin 2 → ZMod 2) :
    orthant (x ∘ Equiv.swap 0 1) β = orthant x (β ∘ Equiv.swap 0 1) := by
  ext y
  simp only [orthant, Set.mem_ofPred_eq, Function.comp_apply, Fin.forall_fin_two,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact and_comm

/-- For two equal hyperplanes, the orthants with different signs are empty. -/
theorem orthant_diag_eq_empty (p : EuclideanSpace ℝ (Fin (d + 1))) {β : Fin 2 → ZMod 2}
    (hβ : β 0 ≠ β 1) : orthant (fun _ => p) β = ∅ := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  ext y
  simp only [orthant, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
    not_lt]
  rcases h01 (β 0) with h0 | h0 <;> rcases h01 (β 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hβ
  · rcases le_or_gt (hypValue p y) 0 with h | h
    · exact ⟨0, by rw [h0, walshSign_zero, one_mul]; exact h⟩
    · exact ⟨1, by rw [h1, walshSign_one]; linarith⟩
  · rcases le_or_gt (hypValue p y) 0 with h | h
    · exact ⟨1, by rw [h1, walshSign_zero, one_mul]; exact h⟩
    · exact ⟨0, by rw [h0, walshSign_one]; linarith⟩
  · exact absurd (h0.trans h1.symm) hβ

theorem sum_walshSign_pair : ∑ β : Fin 2 → ZMod 2, walshSign (∑ i, β i) = 0 := by
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, walshSign_add, ← Finset.sum_mul_sum]
  have : ∑ x : ZMod 2, walshSign x = 0 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
      walshSign_zero, walshSign_one]
    norm_num
  rw [this, zero_mul]

/-- If every shielded `D₄`-map `(S^c)² → U₂^{⊕m}` has a zero, then any `m` absolutely continuous
probability measures on `ℝ^c` have a common equipartition by two hyperplanes: the orthant masses
minus `1/4` form such a map (arXiv:1509.02959, Section 2). -/
theorem equipartProp_of_exists_zero {m c : ℕ}
    (h : ∀ (F : Dihedral.Pt c → Fin m → (Fin 2 → ZMod 2) → ℝ)
      (G : Dihedral.Pt c → Fin 2 → Fin 0 → ℝ), Dihedral.IsD4Map F G → Dihedral.IsShielded F →
      ∃ x, x ∈ Dihedral.zeroSet F G) :
    EquipartProp m c := by
  intro μ hμ
  have := fun l => (hμ l).1
  let pts : (Fin 2 → Examples.Sphere c) → Fin 2 → EuclideanSpace ℝ (Fin (c + 1)) :=
    fun x i => (x i : EuclideanSpace ℝ (Fin (c + 1)))
  have hpts : ∀ x i, pts x i ≠ 0 := fun x i h0 => by simpa [pts, h0] using (x i).2
  let F : Dihedral.Pt c → Fin m → (Fin 2 → ZMod 2) → ℝ :=
    fun x l β => (μ l).real (orthant (pts x) β) - 1 / 4
  let G : Dihedral.Pt c → Fin 2 → Fin 0 → ℝ := fun _ _ k => k.elim0
  have hnull : ∀ x l i, μ l {y | hypValue (pts x i) y = 0} = 0 := fun x l i =>
    measure_hypValue_eq_zero (hμ l).2 (hpts x i)
  have hsum1 : ∀ x l, ∑ β, (μ l).real (orthant (pts x) β) = 1 := fun x l =>
    sum_measureReal_orthant _ (hnull x l)
  obtain ⟨x, hFx, -⟩ := h F G (Dihedral.IsD4Map.mk
    (continuous_pi fun l => continuous_pi fun β =>
      (continuous_measureReal_orthant (hμ l).2 β).sub continuous_const)
    (continuous_pi fun _ => continuous_pi fun k => k.elim0)
    (fun x l => by
      simp only [F, Finset.sum_sub_distrib, hsum1, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_num)
    (fun x i l β => by
      simp only [F]
      congr 2
      rw [← orthant_update_neg]
      congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [pts, coe_neg_sphere]
      · simp [pts, Function.update_of_ne hj])
    (fun _ _ _ k => k.elim0)
    (fun x l β => by
      simp only [F]
      congr 2
      exact orthant_comp_swap (pts x) β)
    (fun _ _ k => k.elim0))
    (fun x hx l => by
      have hd : pts x = fun _ => pts x 0 := by
        funext i; fin_cases i
        · rfl
        · simp [pts, hx]
      have hmix : ∀ β : Fin 2 → ZMod 2, β 0 ≠ β 1 → (μ l).real (orthant (pts x) β) = 0 :=
        fun β hβ => by rw [hd, orthant_diag_eq_empty _ hβ]; simp
      have h1 := hsum1 x l
      have hterm : ∀ β : Fin 2 → ZMod 2, walshSign (∑ i, β i) *
          (μ l).real (orthant (pts x) β) = (μ l).real (orthant (pts x) β) := by
        intro β
        by_cases hβ : β 0 = β 1
        · rw [Fin.sum_univ_two, hβ, CharTwo.add_self_eq_zero, walshSign_zero, one_mul]
        · rw [hmix β hβ, mul_zero]
      change 0 ≤ ∑ β : Fin 2 → ZMod 2, walshSign (∑ i ∈ Finset.univ, β i) *
        ((μ l).real (orthant (pts x) β) - 1 / 4)
      simp_rw [mul_sub, Finset.sum_sub_distrib, hterm, ← Finset.sum_mul, sum_walshSign_pair, h1]
      norm_num)
  refine ⟨_, _, _, _, fun l => isEquipartition_of_orthant (pts x) fun β => ?_⟩
  have h := congrFun (congrFun hFx l) β
  simp only [F, Pi.zero_apply, sub_eq_zero] at h
  rw [← ofReal_measureReal (measure_ne_top _ _), h, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **Equipartitions of `2^s` measures by two hyperplanes** (Theorem 1.5(ii) of arXiv:1509.02959,
Theorem 5.1 of arXiv:1502.02975): `Δ(2^s, 2) ≤ 3·2^{s−1}` for `s ≥ 1`. -/
theorem equipartProp_two_pow {s : ℕ} (hs : 1 ≤ s) : EquipartProp (2 ^ s) (3 * 2 ^ (s - 1)) :=
  equipartProp_of_exists_zero fun F G hFG hF => by
    obtain ⟨x, hx⟩ := Dihedral.exists_zero_two_pow (e := 0) hs rfl rfl F G hFG.continuous_F
      hFG.continuous_G hFG.sum_eq_zero hFG.F_negAt hFG.G_negAt hFG.F_swap hFG.G_swap hF
    exact ⟨x, hx⟩

/-- **Equipartitions of `2^s + 1` measures by two hyperplanes** (Theorem 1.5(iii) of
arXiv:1509.02959, Theorem 5.1 of arXiv:1502.02975): `Δ(2^s + 1, 2) ≤ 3·2^{s−1} + 2` for `s ≥ 2`.
The reference map on the cell `θ₁` (`exists_isReference₁`) and the degree argument of
`Dihedral.exists_zero_of_isReference₁` give zeros of every shielded `D₄`-map on
`(S^{3·2^{s−1}+2})²`. -/
theorem equipartProp_two_pow_add_one {s : ℕ} (hs : 2 ≤ s) :
    EquipartProp (2 ^ s + 1) (3 * 2 ^ (s - 1) + 2) := by
  have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have h2 : 2 ≤ 2 ^ (s - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = 3 * 2 ^ (s - 1) + 1 := ⟨_, rfl⟩
  have hdim : 2 * (n + 1) = 3 * (2 ^ s + 1) + 2 * 0 + 1 := by omega
  have hodd : Odd (n + 0) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ (s - 1) = 2 * k := ⟨2 ^ (s - 2), by
      rw [← pow_succ']; congr 1; omega⟩
    exact ⟨3 * k, by omega⟩
  rw [show 3 * 2 ^ (s - 1) + 2 = n + 1 by omega]
  obtain ⟨φ, ψ, href⟩ := exists_isReference₁ (n := n) (e := 0) hs hdim
  exact equipartProp_of_exists_zero fun F G hFG hF =>
    Dihedral.exists_zero_of_isReference₁ hdim hodd href hFG hF

/-! ### The number `Δ(m, 2)` -/

/-- `Δ(m, 2)`, the least dimension `d` in which any `m` absolutely continuous probability measures
on `ℝ^d` have a common equipartition by two affine hyperplanes. The set is nonempty for `m ≥ 1`
(`equipartProp_delta2`). -/
def delta2 (m : ℕ) : ℕ := sInf {d | EquipartProp m d}

/-- The equipartition property holds in dimension `delta2 m`. -/
theorem equipartProp_delta2 {m : ℕ} (hm : 1 ≤ m) : EquipartProp m (delta2 m) :=
  Nat.sInf_mem (s := {d | EquipartProp m d}) ⟨_, equipartProp_mlvz hm⟩

/-- `delta2 m` is a threshold: the equipartition property holds in dimension `d` exactly when
`d ≥ delta2 m`. -/
theorem equipartProp_iff_delta2_le {m d : ℕ} (hm : 1 ≤ m) :
    EquipartProp m d ↔ delta2 m ≤ d :=
  ⟨fun h => Nat.sInf_le h, fun h => (equipartProp_delta2 hm).mono_dimension h⟩

/-- The lower bound of Avis and Ramos for `Δ(m, 2)`: `3m ≤ 2 Δ(m, 2)`. -/
theorem three_mul_le_delta2 {m : ℕ} (hm : 1 ≤ m) : 3 * m ≤ 2 * delta2 m :=
  three_mul_le_of_equipartProp (equipartProp_delta2 hm)

/-- `Δ(2^s, 2) = 3·2^{s−1}` for `s ≥ 1` (Theorem 1.5(ii) of arXiv:1509.02959 with the lower bound
of Avis and Ramos). -/
theorem delta2_two_pow {s : ℕ} (hs : 1 ≤ s) : delta2 (2 ^ s) = 3 * 2 ^ (s - 1) := by
  have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  refine le_antisymm (Nat.sInf_le (equipartProp_two_pow hs)) ?_
  have := three_mul_le_delta2 (m := 2 ^ s) Nat.one_le_two_pow
  omega

/-- `Δ(2^s − 1, 2) = 3·2^{s−1} − 1` for `s ≥ 1`: the upper bound of Mani-Levitska, Vrećica and
Živaljević (arXiv:math/0310377, Theorem 39) and the lower bound of Avis and Ramos. -/
theorem delta2_two_pow_sub_one {s : ℕ} (hs : 1 ≤ s) :
    delta2 (2 ^ s - 1) = 3 * 2 ^ (s - 1) - 1 := by
  have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  have hm : 1 ≤ 2 ^ s - 1 := by omega
  have hlog : Nat.log 2 (2 ^ s - 1) = s - 1 := by
    rw [Nat.log_eq_iff (by omega)]
    constructor
    · omega
    · rw [show s - 1 + 1 = s by omega]; omega
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · have h := equipartProp_mlvz hm
    rwa [hlog, show 2 ^ s - 1 + 2 ^ (s - 1) = 3 * 2 ^ (s - 1) - 1 by omega] at h
  · have := three_mul_le_delta2 hm
    omega

/-- `Δ(2^s + 1, 2) = 3·2^{s−1} + 2` for `s ≥ 1` (Theorem 1.5(iii) of arXiv:1509.02959 with the
lower bound of Avis and Ramos; for `s = 1`, `Δ(3, 2) = 5` is the bound of Mani-Levitska, Vrećica
and Živaljević, arXiv:math/0310377). -/
theorem delta2_two_pow_add_one {s : ℕ} (hs : 1 ≤ s) :
    delta2 (2 ^ s + 1) = 3 * 2 ^ (s - 1) + 2 := by
  have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · rcases eq_or_lt_of_le hs with rfl | hs2
    · have h := equipartProp_mlvz (m := 3) (by norm_num)
      norm_num [Nat.log] at h ⊢
      exact h
    · exact equipartProp_two_pow_add_one hs2
  · have := three_mul_le_delta2 (m := 2 ^ s + 1) (by omega)
    omega

end TopComb.MassPartition
