module

public import TopComb.Expansion.RandomComplex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Isolated faces in random complexes below the threshold

The lower part of the theorem of R. Meshulam and N. Wallach, *Homological connectivity of random
k-dimensional complexes* (arXiv:math/0609773): if `p = (k log n - ω) / n` with `ω → ∞`, then the
random complex `Y_k(n, p)` has with probability tending to `1` an isolated face with `k` vertices,
that is, a face that lies in no face with `k + 1` vertices, and hence nontrivial cohomology in
degree `k - 1`.

* `real_no_isolated_le`: by the second moment method, no face is isolated with probability at most
  `1 / μ + p / (1 - p)`, where `μ = C(n, k) (1 - p)^(n - k)` is the expected number of isolated
  faces;
* `tendsto_real_vanishes_zero`: the limit statement.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology

namespace TopComb.Expansion

variable {k : ℕ}

section SecondMoment

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The sets with `k + 1` elements that contain `s`. -/
def upperFaces (k : ℕ) (s : Finset α) : Finset (Finset α) :=
  (univ.powersetCard (k + 1)).filter fun t => s ⊆ t

theorem mem_upperFaces {s t : Finset α} : t ∈ upperFaces k s ↔ #t = k + 1 ∧ s ⊆ t := by
  simp [upperFaces]

theorem card_upperFaces {s : Finset α} (hs : #s = k) :
    #(upperFaces k s) = Fintype.card α - k := by
  have h : upperFaces k s = sᶜ.image fun v => insert v s := by
    ext t
    rw [mem_upperFaces, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, hv, h3⟩ := Finset.exists_eq_insert_iff.2 ⟨h2, by rw [hs, h1]⟩
      exact ⟨v, Finset.mem_compl.2 hv, h3⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv), hs],
        Finset.subset_insert _ _⟩
  rw [h, Finset.card_image_of_injOn, Finset.card_compl, hs]
  intro v hv w hw h1
  have h2 : v ∈ insert w s := by
    have : insert v s = insert w s := h1
    exact this ▸ Finset.mem_insert_self v s
  rcases Finset.mem_insert.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (Finset.mem_compl.1 (Finset.mem_coe.1 hv))

/-- Two different faces with `k` vertices have at most one common face with `k + 1` vertices. -/
theorem card_upperFaces_union {s t : Finset α} (hs : #s = k) (ht : #t = k) (hst : s ≠ t) :
    2 * (Fintype.card α - k) ≤ #(upperFaces k s ∪ upperFaces k t) + 1 := by
  have h1 : #(upperFaces k s ∩ upperFaces k t) ≤ 1 := by
    refine Finset.card_le_one.2 fun u hu w hw => ?_
    have h2 : ∀ u ∈ upperFaces k s ∩ upperFaces k t, u = s ∪ t := fun u hu => by
      obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hu
      obtain ⟨h5, h6⟩ := mem_upperFaces.1 h3
      obtain ⟨-, h7⟩ := mem_upperFaces.1 h4
      refine (Finset.eq_of_subset_of_card_le (Finset.union_subset h6 h7) ?_).symm
      rw [h5, ← hs]
      refine Finset.card_lt_card ⟨Finset.subset_union_left, fun h8 => hst ?_⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans h8)
        (by rw [hs, ht])).symm
    rw [h2 u hu, h2 w hw]
  have h2 := Finset.card_union_add_card_inter (upperFaces k s) (upperFaces k t)
  rw [card_upperFaces hs, card_upperFaces ht] at h2
  omega

/-- **The second moment method for isolated faces.** For `k < n` and `p < 1`, the probability that
the random complex has no isolated face with `k` vertices is at most `1 / μ + p / (1 - p)`, where
`μ = C(n, k) (1 - p)^(n - k)` is the expected number of isolated faces. -/
theorem real_no_isolated_le (hk : k < Fintype.card α) {p : unitInterval} (hp : (p : ℝ) < 1) :
    (linialMeshulam α k p).real {Y | ∀ s : Finset α, #s = k → ∃ t ∈ Y, #t = k + 1 ∧ s ⊆ t} ≤
      1 / ((Fintype.card α).choose k * (1 - p) ^ (Fintype.card α - k)) + p / (1 - p) := by
  classical
  set P := linialMeshulam α k p with hP
  set K := (univ : Finset α).powersetCard k with hK
  set a : ℝ := (1 - p) ^ (Fintype.card α - k) with ha
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  have hq1 : (1 : ℝ) - p ≤ 1 := by linarith [p.2.1]
  have ha0 : 0 < a := by positivity
  have hM0 : (0 : ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos hk.le
  set M : ℝ := (((Fintype.card α).choose k : ℕ) : ℝ) with hM
  have hKM : (#K : ℝ) = M := by rw [hK, Finset.card_powersetCard, Finset.card_univ]
  let E : Finset α → Set (Set (Finset α)) := fun s => {Y | ∀ t ∈ upperFaces k s, t ∉ Y}
  let X : Set (Finset α) → ℝ := fun Y => ∑ s ∈ K, (E s).indicator 1 Y
  have hmeas : ∀ S : Set (Set (Finset α)), MeasurableSet S := fun S =>
    (Set.toFinite S).measurableSet
  have hint : ∀ S : Set (Set (Finset α)), ∫ Y, S.indicator (1 : Set (Finset α) → ℝ) Y ∂P =
      P.real S := fun S => integral_indicator_one (hmeas S)
  have hcard : ∀ s ∈ K, #s = k := fun s hs => (Finset.mem_powersetCard.1 hs).2
  have hE1 : ∀ s ∈ K, P.real (E s) = a := fun s hs => by
    rw [hP, linialMeshulam_real_avoid p fun t ht => (mem_upperFaces.1 ht).1,
      card_upperFaces (hcard s hs)]
  have hE2 : ∀ s ∈ K, ∀ t ∈ K, P.real (E s ∩ E t) ≤ (if s = t then a else 0) + a ^ 2 / (1 - p) := by
    intro s hs t ht
    have hpos : 0 ≤ a ^ 2 / (1 - p : ℝ) := by positivity
    split_ifs with hst
    · subst hst
      rw [Set.inter_self, hE1 s hs]
      linarith
    · have h1 : E s ∩ E t = {Y | ∀ u ∈ upperFaces k s ∪ upperFaces k t, u ∉ Y} := by
        ext Y
        simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
        exact ⟨fun h u hu => hu.elim (h.1 u) (h.2 u), fun h => ⟨fun u hu => h u (Or.inl hu),
          fun u hu => h u (Or.inr hu)⟩⟩
      rw [h1, hP, linialMeshulam_real_avoid p fun u hu => (Finset.mem_union.1 hu).elim
        (fun h => (mem_upperFaces.1 h).1) fun h => (mem_upperFaces.1 h).1, zero_add,
        le_div_iff₀ hq0, ← pow_succ, ha, ← pow_mul]
      refine pow_le_pow_of_le_one hq0.le hq1 ?_
      rw [mul_comm]
      exact card_upperFaces_union (hcard s hs) (hcard t ht) hst
  -- the first two moments
  have hX1 : ∫ Y, X Y ∂P = M * a := by
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    simp_rw [hint]
    rw [Finset.sum_congr rfl hE1, Finset.sum_const, nsmul_eq_mul, hKM]
  have hX2 : ∫ Y, X Y ^ 2 ∂P ≤ M * a + M ^ 2 * (a ^ 2 / (1 - p)) := by
    have h1 : ∀ Y, X Y ^ 2 = ∑ s ∈ K, ∑ t ∈ K, (E s ∩ E t).indicator 1 Y := fun Y => by
      simp only [X, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Set.inter_indicator_one, Pi.mul_apply]
    simp_rw [h1]
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    calc _ = ∑ s ∈ K, ∑ t ∈ K, P.real (E s ∩ E t) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
          simp_rw [hint]
      _ ≤ ∑ s ∈ K, ∑ t ∈ K, ((if s = t then a else 0) + a ^ 2 / (1 - p)) :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hE2 s hs t ht
      _ = ∑ s ∈ K, (a + M * (a ^ 2 / (1 - p))) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq K s, ite_eq_left hs, Finset.sum_const,
            nsmul_eq_mul, hKM]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hKM]; ring
  have hμ : 0 < M * a := by positivity
  -- Chebyshev's inequality
  set Z : Set (Set (Finset α)) := {Y | ∀ s : Finset α, #s = k → ∃ t ∈ Y, #t = k + 1 ∧ s ⊆ t}
  calc P.real Z = ∫ Y, Z.indicator 1 Y ∂P := (hint Z).symm
    _ ≤ ∫ Y, (X Y ^ 2 * (1 / (M * a) ^ 2) - X Y * (2 / (M * a)) + 1) ∂P := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun Y => ?_
        have h1 : X Y ^ 2 * (1 / (M * a) ^ 2) - X Y * (2 / (M * a)) + 1 =
            (X Y / (M * a) - 1) ^ 2 := by field_simp; ring
        dsimp only
        rw [h1]
        by_cases hY : Y ∈ Z
        · have h2 : X Y = 0 := Finset.sum_eq_zero fun s hs => by
            refine Set.indicator_of_notMem (fun h => ?_) _
            obtain ⟨t, h3, h4, h5⟩ := hY s (hcard s hs)
            exact h t (mem_upperFaces.2 ⟨h4, h5⟩) h3
          rw [h2, Set.indicator_of_mem hY]
          simp
        · rw [Set.indicator_of_notMem hY]
          positivity
    _ = (∫ Y, X Y ^ 2 ∂P) * (1 / (M * a) ^ 2) - (∫ Y, X Y ∂P) * (2 / (M * a)) + 1 := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const,
          integral_mul_const]
        simp
    _ ≤ (M * a + M ^ 2 * (a ^ 2 / (1 - p))) * (1 / (M * a) ^ 2) - M * a * (2 / (M * a)) + 1 := by
        rw [hX1]
        gcongr
    _ = _ := by field_simp; ring

/-- The probability that the cohomology of the random complex in degree `k - 1` vanishes is at most
`1 / μ + p / (1 - p)`, where `μ` is the expected number of isolated faces. -/
theorem real_vanishes_le (hk : k < Fintype.card α) {p : unitInterval} (hp : (p : ℝ) < 1) :
    (linialMeshulam α k p).real {Y | CohomologyVanishes (lmComplex k Y) k} ≤
      1 / ((Fintype.card α).choose k * (1 - p) ^ (Fintype.card α - k)) + p / (1 - p) := by
  refine le_trans (measureReal_mono (fun Y hY => ?_) (measure_ne_top _ _))
    (real_no_isolated_le hk hp)
  intro s hs
  by_contra! h
  exact not_cohomologyVanishes_of_isolated hk hs (fun t ht hc => h t ht hc) hY

end SecondMoment

/-- The expected number of isolated faces tends to infinity below the threshold. -/
theorem tendsto_expected_isolated {p : ℕ → unitInterval} (hp0 : Tendsto (fun n => (p n : ℝ)) atTop
    (𝓝 0)) (hsq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n : ℝ) ^ 2 ≤ 1)
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - k * Real.log n) atTop atBot) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) * (1 - p n : ℝ) ^ (n - k)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => 1 / (2 ^ k * k.factorial : ℝ) *
      Real.exp (-(n * (p n : ℝ) - k * Real.log n) - 2)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp hp)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [hsq, hp0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop (2 * k + 1)] with n h2 h3 h4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set q : ℝ := ((p n : unitInterval) : ℝ)
  have hq0 : 0 ≤ q := (p n).2.1
  have h5 : (n : ℝ) ^ k / (2 ^ k * k.factorial) ≤ n.choose k := by
    have h6 := Nat.pow_le_choose (α := ℝ) k n
    refine le_trans ?_ h6
    rw [← div_div, ← div_pow]
    gcongr
    rw [div_le_iff₀ two_pos]
    exact_mod_cast (by omega : n ≤ (n + 1 - k) * 2)
  have h6 : Real.exp (-(n * q) - 2) ≤ (1 - q) ^ (n - k) := by
    have h7 : (0 : ℝ) < 1 - q := by linarith
    calc Real.exp (-(n * q) - 2) ≤ Real.exp (n * Real.log (1 - q)) := by
          rw [Real.exp_le_exp]
          have h8 := Real.one_sub_inv_le_log_of_pos h7
          have h9 : -(q + 2 * q ^ 2) ≤ 1 - (1 - q)⁻¹ := by
            have h10 : 1 - (1 - q)⁻¹ = -(q / (1 - q)) := by field_simp; ring
            rw [h10, neg_le_neg_iff, div_le_iff₀ h7]
            nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) (by linarith : 0 ≤ 1 - 2 * q)]
          have h10 : n * -(q + 2 * q ^ 2) ≤ n * Real.log (1 - q) :=
            mul_le_mul_of_nonneg_left (h9.trans h8) hn0.le
          linarith
      _ = (1 - q) ^ n := by rw [Real.exp_nat_mul, Real.exp_log h7]
      _ ≤ _ := pow_le_pow_of_le_one h7.le (by linarith) (Nat.sub_le n k)
  calc 1 / (2 ^ k * k.factorial : ℝ) * Real.exp (-(n * q - k * Real.log n) - 2) =
        (n : ℝ) ^ k / (2 ^ k * k.factorial) * Real.exp (-(n * q) - 2) := by
        have h7 : Real.exp (-(n * q - k * Real.log n) - 2) =
            (n : ℝ) ^ k * Real.exp (-(n * q) - 2) := by
          have h8 : (n : ℝ) ^ k = Real.exp (k * Real.log n) := by
            rw [Real.exp_nat_mul, Real.exp_log hn0]
          rw [h8, ← Real.exp_add]
          ring_nf
        rw [h7]; ring
    _ ≤ _ := by gcongr

/-- **Homological connectivity of random complexes, lower part** (R. Meshulam and N. Wallach,
arXiv:math/0609773, Theorem 1.1, for the coefficients `ℤ/2`). If `n p_n - k log n → -∞`, then the
cohomology of the random complex `Y_k(n, p_n)` in degree `k - 1` vanishes with probability tending
to `0`. -/
theorem tendsto_real_vanishes_zero {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - k * Real.log n) atTop atBot) :
    Tendsto (fun n => (linialMeshulam (Fin n) k (p n)).real
      {Y | CohomologyVanishes (lmComplex k Y) k}) atTop (𝓝 0) := by
  have hle : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ k * (Real.log n / n) := by
    filter_upwards [hp.eventually_le_atBot 0, eventually_gt_atTop 0] with n h1 h2
    have : (0 : ℝ) < n := by exact_mod_cast h2
    rw [mul_div_assoc', le_div_iff₀ this]
    linarith
  have hlog : ∀ i : ℕ, Tendsto (fun n : ℕ => Real.log n ^ i / n) atTop (𝓝 0) := fun i =>
    (Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun n => (p n).2.1) hle
    simpa using (hlog 1).const_mul (k : ℝ)
  have hsq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n : ℝ) ^ 2 ≤ 1 := by
    have h1 : Tendsto (fun n : ℕ => (k : ℝ) ^ 2 * (Real.log n ^ 2 / n)) atTop (𝓝 0) := by
      simpa using (hlog 2).const_mul ((k : ℝ) ^ 2)
    filter_upwards [hle, h1.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with n h2 h3 h4
    have h5 : (0 : ℝ) < n := by exact_mod_cast h4
    refine le_trans ?_ h3
    calc (n : ℝ) * (p n : ℝ) ^ 2 ≤ n * (k * (Real.log n / n)) ^ 2 := by
          gcongr
          exact (p n).2.1
      _ = _ := by field_simp
  have h1 := (tendsto_expected_isolated hp0 hsq hp).const_div_atTop 1
  have h2 : Tendsto (fun n => (p n : ℝ) / (1 - p n)) atTop (𝓝 0) := by
    have h := hp0.div (hp0.const_sub 1) (by norm_num)
    rw [zero_div] at h
    exact h
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hp0.eventually (gt_mem_nhds one_pos), eventually_gt_atTop k] with n h4 h5
  simpa using real_vanishes_le (α := Fin n) (k := k) (by simpa using h5) h4

end TopComb.Expansion
