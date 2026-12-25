module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Steinitz' lemma on the order of the summands

Finitely many vectors of norm at most `r` with sum zero in a `d`-dimensional real normed space can
be ordered such that all partial sums have norm at most `d r`. The proof is the one of Grinberg and
Sevastyanov: weights in the cube are moved, without changing a linear combination, until at most as
many of them as the dimension are fractional.

## Main results

* `exists_few_fractional`: a combination `∑ t i • w i` with weights in `[0, 1]` can be written with
  weights in `[0, 1]` of which at most `finrank W` are neither `0` nor `1`.
* `exists_subset_norm_sum_sub_le`: rounding of such a combination to a sum over a subset.
* `exists_list_norm_sum_take_le`: **Steinitz' lemma**.
* `exists_list_norm_sum_take_le_add`: the version for vectors whose sum is not zero.

## References

* E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143 (1913),
  128–175.
* V. S. Grinberg, S. V. Sevast'yanov, *Value of the Steinitz constant*, Funct. Anal. Appl. 14
  (1980), 125–126. -/

@[expose] public section

open Finset Module

namespace TopComb

variable {ι : Type*}

/-- Weights in the unit interval can be moved, without changing the combination of the vectors `w
i`, until at most `finrank W` of them are neither `0` nor `1`. -/
theorem exists_few_fractional {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (s : Finset ι) (w : ι → W) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) :
    ∃ t' : ι → ℝ, (∀ i ∈ s, 0 ≤ t' i ∧ t' i ≤ 1) ∧
      ∑ i ∈ s, t' i • w i = ∑ i ∈ s, t i • w i ∧
      (s.filter fun i => 0 < t' i ∧ t' i < 1).card ≤ finrank ℝ W := by
  classical
  induction hN : (s.filter fun i => 0 < t i ∧ t i < 1).card using Nat.strong_induction_on
    generalizing t with
  | _ N ih =>
    set F := s.filter fun i => 0 < t i ∧ t i < 1 with hF
    rcases le_or_gt N (finrank ℝ W) with h | h
    · exact ⟨t, ht, rfl, hN.trans_le h⟩
    -- a linear relation between the vectors with fractional weights
    have hdep : ¬ LinearIndependent ℝ fun i : F => w i := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, hN] at this
      omega
    obtain ⟨g, hg, ⟨j, hj⟩⟩ := Fintype.not_linearIndependent_iff.1 hdep
    let ν : ι → ℝ := fun i => if h : i ∈ F then g ⟨i, h⟩ else 0
    have hν0 : ∀ i, i ∉ F → ν i = 0 := fun i hi => by simp [ν, hi]
    have hνsum : ∑ i ∈ s, ν i • w i = 0 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => 0 < t i ∧ t i < 1) s)
        fun i _ hi => by rw [hν0 i hi, zero_smul], ← hF, ← Finset.sum_coe_sort F, ← hg]
      exact Finset.sum_congr rfl fun i _ => by simp [ν]
    let G := F.filter fun i => ν i ≠ 0
    have hG : G.Nonempty := ⟨j, Finset.mem_filter.2 ⟨j.2, by simpa [ν] using hj⟩⟩
    let c : ι → ℝ := fun i => if 0 < ν i then (1 - t i) / ν i else t i / (-ν i)
    obtain ⟨m, hmG, hmin⟩ := G.exists_min_image c hG
    have hpos : ∀ i ∈ G, 0 < c i := by
      intro i hi
      obtain ⟨hiF, hi0⟩ := Finset.mem_filter.1 hi
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hiF
      simp only [c]
      split_ifs with h3
      · exact div_pos (by linarith) h3
      · exact div_pos h1 (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h3) hi0))
    have hcm := hpos m hmG
    have hub : ∀ i ∈ G, 0 < ν i → c m * ν i ≤ 1 - t i := fun i hi h1 => by
      have h2 := hmin i hi
      rw [show c i = (1 - t i) / ν i from ite_eq_left h1] at h2
      exact (le_div_iff₀ h1).1 h2
    have hlb : ∀ i ∈ G, ν i < 0 → c m * (-ν i) ≤ t i := fun i hi h1 => by
      have h2 := hmin i hi
      rw [show c i = t i / (-ν i) from ite_eq_right (not_lt.2 h1.le)] at h2
      exact (le_div_iff₀ (neg_pos.2 h1)).1 h2
    have hG0 : ∀ i, i ∉ G → ν i = 0 := fun i hiG => by
      by_contra h1
      have hiF : i ∈ F := by
        by_contra h2
        exact h1 (hν0 i h2)
      exact hiG (Finset.mem_filter.2 ⟨hiF, h1⟩)
    have hmem : ∀ i ∈ s, 0 ≤ t i + c m * ν i ∧ t i + c m * ν i ≤ 1 := by
      intro i hi
      obtain ⟨h2, h3⟩ := ht i hi
      by_cases hiG : i ∈ G
      · rcases lt_or_gt_of_ne (Finset.mem_filter.1 hiG).2 with h4 | h4
        · have h5 := hlb i hiG h4
          have h6 := mul_neg_of_pos_of_neg hcm h4
          constructor <;> linarith
        · have h5 := hub i hiG h4
          have h6 := mul_pos hcm h4
          constructor <;> linarith
      · rw [hG0 i hiG, mul_zero, add_zero]
        exact ht i hi
    have hsum : ∑ i ∈ s, (t i + c m * ν i) • w i = ∑ i ∈ s, t i • w i := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib]
      rw [← Finset.smul_sum, hνsum, smul_zero, add_zero]
    have hmF := (Finset.mem_filter.1 hmG).1
    have hlt : (s.filter fun i => 0 < t i + c m * ν i ∧ t i + c m * ν i < 1).card < N := by
      rw [← hN]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun h => ?_⟩)
      · obtain ⟨his, h1, h2⟩ := Finset.mem_filter.1 hi
        by_contra hiF
        rw [hν0 i hiF, mul_zero, add_zero] at h1 h2
        exact hiF (Finset.mem_filter.2 ⟨his, h1, h2⟩)
      · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (h.symm ▸ hmF : m ∈ s.filter fun i =>
          0 < t i + c m * ν i ∧ t i + c m * ν i < 1)
        rcases lt_or_gt_of_ne (Finset.mem_filter.1 hmG).2 with h4 | h4
        · have h5 : c m = t m / (-ν m) := ite_eq_right (not_lt.2 h4.le)
          rw [h5] at h1
          have h6 : t m / (-ν m) * ν m = -t m := by
            rw [div_neg, neg_mul, div_mul_cancel₀ _ h4.ne]
          rw [h6] at h1
          linarith
        · have h5 : c m = (1 - t m) / ν m := ite_eq_left h4
          rw [h5, div_mul_cancel₀ _ h4.ne'] at h2
          linarith
    obtain ⟨t', h1, h2, h3⟩ := ih _ hlt _ hmem rfl
    exact ⟨t', h1, h2.trans hsum, h3⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Rounding of weights**: a combination of vectors of norm at most `r` with weights in the unit
interval is within `finrank E * r` of the sum over a subset. -/
theorem exists_subset_norm_sum_sub_le (s : Finset ι) (v : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ r) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) :
    ∃ s' ⊆ s, ‖∑ i ∈ s', v i - ∑ i ∈ s, t i • v i‖ ≤ finrank ℝ E * r := by
  classical
  obtain ⟨t', h1, h2, h3⟩ := exists_few_fractional s v t ht
  refine ⟨s.filter fun i => t' i = 1, Finset.filter_subset _ _, ?_⟩
  set F := s.filter fun i => 0 < t' i ∧ t' i < 1
  have h4 : ∑ i ∈ s with t' i = 1, v i - ∑ i ∈ s, t i • v i = -∑ i ∈ F, t' i • v i := by
    rw [← h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h5, h6⟩ := h1 i hi
    by_cases h7 : t' i = 1
    · simp [h7]
    · by_cases h8 : t' i = 0
      · simp [h8]
      · rw [ite_eq_right h7, ite_eq_left ⟨lt_of_le_of_ne h5 (Ne.symm h8), lt_of_le_of_ne h6 h7⟩,
          zero_sub]
  rw [h4, norm_neg]
  rcases F.eq_empty_or_nonempty with hF | -
  · rw [hF, Finset.sum_empty, norm_zero]
    positivity
  · calc ‖∑ i ∈ F, t' i • v i‖ ≤ ∑ _i ∈ F, r := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          obtain ⟨his, h5, h6⟩ := Finset.mem_filter.1 hi
          rw [norm_smul, Real.norm_of_nonneg h5.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) h6.le).trans (hv i his)
      _ = F.card * r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h3) hr

/-- The induction in the proof of Steinitz' lemma: the last vector is one whose weight can be made
`0`. -/
theorem exists_list_of_weights (v : ι → E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (s : Finset ι)
    (hs : s.card = n) (hv : ∀ i ∈ s, ‖v i‖ ≤ r)
    (hw : finrank ℝ E ≤ n → ∃ t : ι → ℝ, (∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) ∧
      ∑ i ∈ s, t i = n - finrank ℝ E ∧ ∑ i ∈ s, t i • v i = 0) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ s) ∧
      ∀ j, ‖((l.take j).map v).sum‖ ≤ finrank ℝ E * r := by
  classical
  induction n generalizing s with
  | zero =>
    refine ⟨[], List.nodup_nil, fun i => ?_, fun j => ?_⟩
    · rw [Finset.card_eq_zero.1 hs]
      simp
    · simp only [List.take_nil, List.map_nil, List.sum_nil, norm_zero]
      positivity
  | succ n ih =>
    -- the norm of the sum of all vectors
    have hsum : ‖∑ i ∈ s, v i‖ ≤ finrank ℝ E * r := by
      rcases le_or_gt (finrank ℝ E) (n + 1) with h | h
      · obtain ⟨t, h1, h2, h3⟩ := hw h
        calc ‖∑ i ∈ s, v i‖ = ‖∑ i ∈ s, (1 - t i) • v i‖ := by
              simp only [sub_smul, one_smul, Finset.sum_sub_distrib, h3, sub_zero]
          _ ≤ ∑ i ∈ s, (1 - t i) * r := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
              rw [norm_smul, Real.norm_of_nonneg (by linarith [(h1 i hi).2])]
              exact mul_le_mul_of_nonneg_left (hv i hi) (by linarith [(h1 i hi).2])
          _ = _ := by
              rw [← Finset.sum_mul, Finset.sum_sub_distrib, h2, Finset.sum_const, hs, nsmul_eq_mul]
              ring
      · calc ‖∑ i ∈ s, v i‖ ≤ ∑ _i ∈ s, r := norm_sum_le_of_le _ hv
          _ = s.card * r := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hs.trans_le h.le)) hr
    -- the last vector
    obtain ⟨i, hi, t', ht'⟩ : ∃ i ∈ s, ∃ t : ι → ℝ, finrank ℝ E ≤ n →
        (∀ j ∈ s.erase i, 0 ≤ t j ∧ t j ≤ 1) ∧ ∑ j ∈ s.erase i, t j = n - finrank ℝ E ∧
          ∑ j ∈ s.erase i, t j • v j = 0 := by
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      rcases lt_or_ge n (finrank ℝ E) with h | h
      · obtain ⟨i, hi⟩ := hne
        exact ⟨i, hi, 0, fun h' => absurd h' (not_le.2 h)⟩
      obtain ⟨t, h1, h2, h3⟩ := hw (h.trans n.le_succ)
      set d : ℝ := (finrank ℝ E : ℝ)
      have hd : d ≤ n := Nat.cast_le.2 h
      have hpos : 0 < (n : ℝ) + 1 - d := by linarith
      push_cast at h2
      -- scale the weights and move them
      let q : ℝ := (n - d) / (n + 1 - d)
      have hq0 : 0 ≤ q := div_nonneg (by linarith) hpos.le
      have hq1 : q ≤ 1 := (div_le_one hpos).2 (by linarith)
      obtain ⟨t', h4, h5, h6⟩ := exists_few_fractional (W := ℝ × E) s (fun i => (1, v i))
        (fun i => q * t i) fun i hi => ⟨mul_nonneg hq0 (h1 i hi).1,
          (mul_le_mul hq1 (h1 i hi).2 (h1 i hi).1 zero_le_one).trans (by norm_num)⟩
      have h7 : ∑ i ∈ s, t' i = n - d := by
        have h8 := congrArg Prod.fst h5
        simp only [Prod.fst_sum, Prod.smul_mk, smul_eq_mul, mul_one] at h8
        rw [h8, ← Finset.mul_sum, h2]
        exact div_mul_cancel₀ _ hpos.ne'
      have h9 : ∑ i ∈ s, t' i • v i = 0 := by
        have h8 := congrArg Prod.snd h5
        simp only [Prod.snd_sum, Prod.smul_mk, mul_smul] at h8
        rw [h8, ← Finset.smul_sum, h3, smul_zero]
      obtain ⟨i, hi, hi0⟩ : ∃ i ∈ s, t' i = 0 := by
        by_contra hc
        push Not at hc
        set F := s.filter fun i => 0 < t' i ∧ t' i < 1 with hF
        have h10 : ∑ i ∈ s, t' i = ∑ i ∈ F, t' i + (s.card - F.card : ℕ) := by
          rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < t' i ∧ t' i < 1), ← hF]
          congr 1
          rw [← Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
            Finset.card_eq_sum_ones, Nat.cast_sum]
          refine Finset.sum_congr (by ext; simp; tauto) fun i hi => ?_
          obtain ⟨his, h11⟩ : i ∈ s ∧ ¬ (0 < t' i ∧ t' i < 1) := by
            obtain ⟨his, h11⟩ := Finset.mem_sdiff.1 hi
            exact ⟨his, fun h12 => h11 (Finset.mem_filter.2 ⟨his, h12⟩)⟩
          rw [Nat.cast_one]
          by_contra h12
          exact h11 ⟨lt_of_le_of_ne (h4 i his).1 (hc i his).symm, lt_of_le_of_ne (h4 i his).2 h12⟩
        have h11 : F.card ≤ finrank ℝ E + 1 := by
          rw [finrank_prod, finrank_self] at h6
          omega
        have h12 : F.card ≤ s.card := Finset.card_filter_le _ _
        rw [h7, Nat.cast_sub h12, hs] at h10
        have h13 : (F.card : ℝ) ≤ d + 1 := (Nat.cast_le.2 h11).trans (by push_cast; rfl)
        push_cast at h10
        rcases F.eq_empty_or_nonempty with hFe | hFe
        · rw [hFe, Finset.sum_empty, Finset.card_empty, Nat.cast_zero] at h10
          have : 0 ≤ d := Nat.cast_nonneg _
          linarith
        · have : 0 < ∑ i ∈ F, t' i := Finset.sum_pos (fun i hi => (Finset.mem_filter.1 hi).2.1) hFe
          linarith
      refine ⟨i, hi, t', fun _ => ⟨fun j hj => h4 j (Finset.mem_of_mem_erase hj), ?_, ?_⟩⟩
      · rw [← h7, ← Finset.add_sum_erase s _ hi, hi0, zero_add]
      · rw [← h9, ← Finset.add_sum_erase s _ hi, hi0, zero_smul, zero_add]
    obtain ⟨l, hl, hls, hlj⟩ := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      (fun j hj => hv j (Finset.mem_of_mem_erase hj)) fun h => ⟨t', ht' h⟩
    have hil : i ∉ l := fun h => absurd ((hls i).1 h) (Finset.notMem_erase i s)
    refine ⟨l ++ [i], ?_, fun j => ?_, fun j => ?_⟩
    · rw [List.nodup_append]
      exact ⟨hl, List.nodup_singleton _, fun a ha b hb h => hil (by
        rw [List.mem_singleton] at hb
        rwa [← hb, ← h])⟩
    · rw [List.mem_append, hls, List.mem_singleton, Finset.mem_erase]
      by_cases hji : j = i
      · simp [hji, hi]
      · simp [hji]
    · rcases le_or_gt j l.length with h | h
      · rw [List.take_append_of_le_length h]
        exact hlj j
      · rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)]
        convert hsum using 2
        have h1 : (l ++ [i]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hl, List.nodup_singleton _, fun a ha b hb h => hil (by
            rw [List.mem_singleton] at hb
            rwa [← hb, ← h])⟩
        rw [← List.sum_toFinset v h1]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        rw [List.mem_toFinset, List.mem_append, hls, List.mem_singleton, Finset.mem_erase]
        by_cases hji : j = i
        · simp [hji, hi]
        · simp [hji]

/-- **Steinitz' lemma** (E. Steinitz, J. Reine Angew. Math. 143 (1913), with the constant of
Grinberg and Sevastyanov): finitely many vectors of norm at most `r` with sum zero in a real normed
space of dimension `d` can be ordered such that every partial sum has norm at most `d r`. -/
theorem exists_list_norm_sum_take_le (s : Finset ι) (v : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ r) (hs : ∑ i ∈ s, v i = 0) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ s) ∧
      ∀ j, ‖((l.take j).map v).sum‖ ≤ finrank ℝ E * r := by
  refine exists_list_of_weights v hr s.card s rfl hv fun h => ?_
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · refine ⟨0, fun i _ => ⟨le_rfl, zero_le_one⟩, ?_, by simp⟩
    rw [h0] at h ⊢
    simp [Nat.le_zero.1 h]
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 h0
  have hd : (finrank ℝ E : ℝ) ≤ s.card := Nat.cast_le.2 h
  refine ⟨fun _ => (s.card - finrank ℝ E) / s.card, fun i _ => ⟨div_nonneg (by linarith) hn.le,
    (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])⟩, ?_, ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  · rw [← Finset.smul_sum, hs, smul_zero]

/-- Steinitz' lemma for vectors whose sum need not be zero. -/
theorem exists_list_norm_sum_take_le_add (s : Finset ι) (v : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ r) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ s) ∧
      ∀ j, ‖((l.take j).map v).sum‖ ≤ 2 * finrank ℝ E * r + ‖∑ i ∈ s, v i‖ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨[], List.nodup_nil, by simp, fun j => ?_⟩
    simp only [List.take_nil, List.map_nil, List.sum_nil, norm_zero]
    positivity
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 hne.card_pos
  set V := ∑ i ∈ s, v i with hV
  have hVr : ‖V‖ ≤ s.card * r := by
    refine (norm_sum_le_of_le _ hv).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  let c : E := (s.card : ℝ)⁻¹ • V
  have hc : ‖c‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_le_iff₀ hn]
    exact hVr
  obtain ⟨l, h1, h2, h3⟩ := exists_list_norm_sum_take_le s (fun i => v i - c) (r := 2 * r)
    (by positivity) (fun i hi => (norm_sub_le _ _).trans (by linarith [hv i hi])) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hn.ne', one_smul, ← hV, sub_self])
  refine ⟨l, h1, h2, fun j => ?_⟩
  have hlen : l.length = s.card := by
    rw [← List.toFinset_card_of_nodup h1]
    congr 1
    ext i
    rw [List.mem_toFinset, h2]
  have h4 : ∀ l' : List ι,
      (l'.map v).sum = (l'.map fun i => v i - c).sum + (l'.length : ℝ) • c := by
    intro l'
    induction l' with
    | nil => simp
    | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul]
      abel
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add ((h3 j).trans (le_of_eq (by ring))) ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.2 hn.le), ← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← div_eq_mul_inv, div_le_one hn, ← hlen]
  exact Nat.cast_le.2 (List.length_take_le' _ _)

end TopComb
