module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import TopComb.Expansion.RandomComplex.Basic
public import TopComb.Probability.BernoulliBlocks

/-!
# Numbers of independent blocks in Bernoulli random sets

Let `Y` be a random subset of a finite set `u` that contains each element independently with
probability `p`, which is Mathlib's distribution `setBernoulli u p`.

* `TopComb.Heawood.setBernoulli_real_eq`: probabilities as sums of Bernoulli weights;
* `TopComb.Heawood.setBernoulli_real_card_le`: if `W` is a finite family of disjoint subsets of `u`
  with at most `L` elements each, then the probability that `Y` contains at most `|W| p^L / 4` of
  them is at most `exp (-|W| p^L / 4)`;
* `TopComb.Heawood.tendsto_real_forall_le`: if for each `n` and each of the `n^L` maps
  `τ : [L] → [n]` a random number `N τ` is at most `(n - L) q / 4` with probability at most
  `exp (-(n - L) q / 4)`, and if `n q / log n → ∞`, then for every `m` the probability that all
  numbers `N τ` are at least `m` tends to one.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology TopComb.FiniteSample

namespace TopComb.Heawood

variable {ι κ : Type*}

/-- The probability of an event as a sum of Bernoulli weights over the subsets of `u`. -/
theorem setBernoulli_real_eq [Finite ι] (u : Finset ι) (p : unitInterval) (P : Set ι → Prop) :
    (setBernoulli (u : Set ι) p).real {Y | P Y} =
      bernoulliProb (p : ℝ) u fun S => P (S : Set ι) := by
  classical
  have h1 : (setBernoulli (u : Set ι) p).real {Y | P Y} = (setBernoulli (u : Set ι) p).real
      (⋃ S ∈ u.powerset.filter (fun S : Finset ι => P (S : Set ι)), {(S : Set ι)}) := by
    rw [measureReal_def, measureReal_def, setBernoulli_apply_eq_apply_subsets,
      setBernoulli_apply_eq_apply_subsets _ _ (⋃ S ∈ _, _)]
    congr 2
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_powerset,
      Set.mem_singleton_iff, exists_prop]
    refine and_congr_left fun hY => ⟨fun h => ?_, ?_⟩
    · obtain ⟨S, rfl⟩ := ((Set.toFinite Y).exists_finset_coe)
      exact ⟨S, ⟨by exact_mod_cast hY, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, h⟩, rfl⟩
      exact h
  rw [h1, measureReal_biUnion_finset (fun S _ T _ hST => by
      simpa [Function.onFun, eq_comm] using hST) (fun _ _ => MeasurableSet.singleton _),
    bernoulliProb_eq_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.1 (mem_filter.1 hS).1
  rw [setBernoulli_real_singleton p (Finset.coe_subset.2 hS') u.finite_toSet,
    Set.ncard_coe_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset, card_sdiff_of_subset hS']

open scoped Classical in
/-- **Lower tail for disjoint blocks.** -/
theorem setBernoulli_real_card_le [Finite ι] (u : Finset ι) (p : unitInterval) (W : Finset κ)
    (E : κ → Finset ι) (hE : ∀ i ∈ W, E i ⊆ u) (hd : (W : Set κ).PairwiseDisjoint E) {L : ℕ}
    (hL : ∀ i ∈ W, #(E i) ≤ L) :
    (setBernoulli (u : Set ι) p).real
        {Y | (#(W.filter fun i => (E i : Set ι) ⊆ Y) : ℝ) ≤ #W * (p : ℝ) ^ L / 4} ≤
      Real.exp (-(#W * (p : ℝ) ^ L / 4)) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  set a : ℝ := #W * (p : ℝ) ^ L / 4 with ha
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    have := Real.add_one_le_exp 1
    exact inv_anti₀ (by norm_num) (by linarith)
  let F : κ → Finset ι → ℝ := fun i S => 1 + (Real.exp (-1) - 1) * if E i ⊆ S then 1 else 0
  have hF : ∀ i S, F i S = Real.exp (-if E i ⊆ S then 1 else 0) := fun i S => by
    by_cases h : E i ⊆ S <;> simp [F, h]
  have hmean : ∀ i ∈ W, bernoulliMean (p : ℝ) u (F i) ≤ Real.exp (-((p : ℝ) ^ L / 2)) := by
    intro i hi
    have h1 : bernoulliMean (p : ℝ) u (F i) = 1 + (Real.exp (-1) - 1) * (p : ℝ) ^ #(E i) := by
      have h0 : bernoulliMean (p : ℝ) u (F i) = bernoulliMean (p : ℝ) u (fun _ => 1) +
          bernoulliMean (p : ℝ) u fun S => (Real.exp (-1) - 1) * if E i ⊆ S then 1 else 0 := by
        rw [← bernoulliMean_add]
      rw [h0, bernoulliMean_const, bernoulliMean_const_mul,
        ← bernoulliProb_subset (hE i hi) (p : ℝ), bernoulliProb]
      congr!
    have h2 : (p : ℝ) ^ L ≤ (p : ℝ) ^ #(E i) := pow_le_pow_of_le_one hp0 hp1 (hL i hi)
    have h3 : (0 : ℝ) ≤ (p : ℝ) ^ L := pow_nonneg hp0 _
    rw [h1]
    refine le_trans ?_ (Real.one_sub_le_exp_neg _)
    nlinarith
  rw [setBernoulli_real_eq]
  calc bernoulliProb (p : ℝ) u
        (fun S => (#(W.filter fun i => (E i : Set ι) ⊆ (S : Set ι)) : ℝ) ≤ a)
      ≤ bernoulliMean (p : ℝ) u fun S => Real.exp a * ∏ i ∈ W, F i S := by
        refine bernoulliMean_mono hp0 hp1 fun S _ => ?_
        have hc : (#(W.filter fun i => (E i : Set ι) ⊆ (S : Set ι)) : ℝ) =
            ∑ i ∈ W, if E i ⊆ S then (1 : ℝ) else 0 := by
          simp only [Finset.coe_subset]
          rw [Finset.sum_boole]
        rw [Finset.prod_congr rfl fun i _ => hF i S, ← Real.exp_sum, ← Real.exp_add,
          sum_neg_distrib, ← hc]
        split_ifs with h
        · rw [← sub_eq_add_neg, Real.one_le_exp_iff]
          linarith
        · exact (Real.exp_pos _).le
    _ = Real.exp a * ∏ i ∈ W, bernoulliMean (p : ℝ) u (F i) := by
        rw [bernoulliMean_const_mul, bernoulliMean_prod_of_pairwiseDisjoint (p : ℝ) hE hd]
        intro i _ S
        have h : E i ⊆ S ↔ E i ⊆ S ∩ E i := by simp [subset_inter_iff]
        simp only [F, ← h]
    _ ≤ Real.exp a * ∏ _i ∈ W, Real.exp (-((p : ℝ) ^ L / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine Finset.prod_le_prod₀ (fun i _ => ?_) hmean
        exact bernoulliMean_nonneg hp0 hp1 fun S _ => by rw [hF]; exact (Real.exp_pos _).le
    _ = Real.exp (-a) := by
        rw [prod_const, ← Real.exp_nat_mul, ← Real.exp_add, ha]
        ring_nf

open scoped Classical in
/-- The lower tail for a family of at least `x` blocks. -/
theorem setBernoulli_real_card_le_of_le [Finite ι] (u : Finset ι) (p : unitInterval) (W : Finset κ)
    (E : κ → Finset ι) (hE : ∀ i ∈ W, E i ⊆ u) (hd : (W : Set κ).PairwiseDisjoint E) {L : ℕ}
    (hL : ∀ i ∈ W, #(E i) ≤ L) {x : ℝ} (hx : x ≤ #W) :
    (setBernoulli (u : Set ι) p).real
        {Y | (#(W.filter fun i => (E i : Set ι) ⊆ Y) : ℝ) ≤ x * (p : ℝ) ^ L / 4} ≤
      Real.exp (-(x * (p : ℝ) ^ L / 4)) := by
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ L := pow_nonneg p.2.1 _
  have h1 : x * (p : ℝ) ^ L / 4 ≤ #W * (p : ℝ) ^ L / 4 := by gcongr
  exact (measureReal_mono (fun Y hY => le_trans hY h1) (measure_ne_top _ _)).trans
    ((setBernoulli_real_card_le u p W E hE hd hL).trans (Real.exp_le_exp.2 (neg_le_neg h1)))

/-! ### Asymptotics -/

/-- If `n q / log n → ∞`, then `(n - L) q / 4 ≥ (L + 1) log n` for large `n`. -/
theorem eventually_mul_log_le {q : ℕ → ℝ} (hq0 : ∀ n, 0 ≤ q n)
    (hq : Tendsto (fun n : ℕ => (n : ℝ) * q n / Real.log n) atTop atTop) (L : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ ((n : ℝ) - L) * q n / 4 := by
  filter_upwards [hq.eventually_ge_atTop (8 * C), eventually_ge_atTop (2 * L),
    eventually_ge_atTop 2] with n h1 h2 h3
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast h3)
  rw [le_div_iff₀ hlog] at h1
  have h2' : (2 * L : ℝ) ≤ n := by exact_mod_cast h2
  nlinarith [mul_nonneg (sub_nonneg.2 h2') (hq0 n)]

theorem tendsto_real_of_compl_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {A : ∀ n, Set (Ω n)} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ n in atTop, (μ n).real (A n)ᶜ ≤ e n) :
    Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => 1 - e n)
    (by simpa using tendsto_const_nhds.sub he) tendsto_const_nhds ?_
    (Eventually.of_forall fun n => measureReal_le_one)
  filter_upwards [h] with n hn
  have h1 := measureReal_union_le (μ := μ n) (A n) (A n)ᶜ
  rw [Set.union_compl_self, probReal_univ] at h1
  linarith

/-- Eventually larger events of a sequence with probability tending to one have this property. -/
theorem tendsto_real_mono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {A B : ∀ n, Set (Ω n)}
    (hA : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 1)) (h : ∀ᶠ n in atTop, A n ⊆ B n) :
    Tendsto (fun n => (μ n).real (B n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
    (h.mono fun _ hn => measureReal_mono hn (measure_ne_top _ _))
    (Eventually.of_forall fun _ => measureReal_le_one)

/-- **Union bound over the maps `[L] → [n]`.** -/
theorem tendsto_real_forall_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {L : ℕ}
    (N : ∀ n, (Fin L → Fin n) → Ω n → ℕ) {q : ℕ → ℝ} (hq0 : ∀ n, 0 ≤ q n)
    (hq : Tendsto (fun n : ℕ => (n : ℝ) * q n / Real.log n) atTop atTop)
    (h : ∀ n, L ≤ n → ∀ τ, (μ n).real {ω | (N n τ ω : ℝ) ≤ ((n : ℝ) - L) * q n / 4} ≤
      Real.exp (-(((n : ℝ) - L) * q n / 4))) (m : ℕ) :
    Tendsto (fun n => (μ n).real {ω | ∀ τ, m ≤ N n τ ω}) atTop (𝓝 1) := by
  refine tendsto_real_of_compl_le μ (e := fun n : ℕ => ((n : ℝ))⁻¹)
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
  filter_upwards [eventually_mul_log_le hq0 hq L (L + 1), eventually_mul_log_le hq0 hq L 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (m : ℝ), eventually_ge_atTop (max L 1)] with n h1 h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast (le_max_right L 1).trans h4
  have h5 : (m : ℝ) ≤ ((n : ℝ) - L) * q n / 4 := h3.trans (by simpa using h2)
  calc (μ n).real {ω | ∀ τ, m ≤ N n τ ω}ᶜ
      ≤ (μ n).real (⋃ τ, {ω | (N n τ ω : ℝ) ≤ ((n : ℝ) - L) * q n / 4}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨τ, hτ⟩ := hω
        refine Set.mem_iUnion.2 ⟨τ, le_trans ?_ h5⟩
        exact_mod_cast hτ.le
    _ ≤ ∑ τ : Fin L → Fin n, (μ n).real {ω | (N n τ ω : ℝ) ≤ ((n : ℝ) - L) * q n / 4} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _τ : Fin L → Fin n, Real.exp (-((L + 1) * Real.log n)) :=
        Finset.sum_le_sum fun τ _ => (h n ((le_max_left _ _).trans h4) τ).trans
          (Real.exp_le_exp.2 (neg_le_neg h1))
    _ = (n : ℝ)⁻¹ := by
        have h6 : Real.exp (-((L + 1) * Real.log n)) = ((n : ℝ) ^ (L + 1))⁻¹ := by
          rw [Real.exp_neg, ← Nat.cast_succ, ← Real.log_pow, Real.exp_log (by positivity)]
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h6,
          nsmul_eq_mul, Nat.cast_pow, pow_succ]
        field_simp

end TopComb.Heawood
