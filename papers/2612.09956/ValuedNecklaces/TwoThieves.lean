module

public import ValuedNecklaces.Defs
public import TopComb.Necklace.FairRounding
public import TopComb.Necklace.SampledRounding

/-!
# Two thieves

Theorem 1.3 = 2.1 and Corollaries 2.5 and 2.6 of arXiv:2612.09956: two thieves can split a necklace
with `k` colors, each of which occurs an even number of times, by at most `k + 1` cuts such that the
splitting is fair and envy-free up to the exchange of two beads of one color.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {n k : ℕ}

/-- The largest difference `d(N, v)` of the values of two beads of one color (Section 1.3 of
arXiv:2612.09956). -/
def maxDiff {κ : Type*} (b : Fin n → κ) (v : Fin n → ℝ) : ℝ :=
  ⨆ q : {q : Fin n × Fin n // b q.1 = b q.2}, (v q.1.1 - v q.1.2)

theorem sub_le_maxDiff {κ : Type*} {b : Fin n → κ} (v : Fin n → ℝ) {x y : Fin n} (h : b x = b y) :
    v x - v y ≤ maxDiff b v :=
  le_ciSup (f := fun q : {q : Fin n × Fin n // b q.1 = b q.2} => v q.1.1 - v q.1.2)
    (Set.finite_range _).bddAbove ⟨(x, y), h⟩

/-- `maxDiff` is the largest difference, if there is a bead. -/
theorem isGreatest_maxDiff {κ : Type*} (hn : 0 < n) (b : Fin n → κ) (v : Fin n → ℝ) :
    IsGreatest {d | ∃ x y, b x = b y ∧ d = v x - v y} (maxDiff b v) := by
  have : Nonempty {q : Fin n × Fin n // b q.1 = b q.2} := ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), rfl⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite
      (f := fun q : {q : Fin n × Fin n // b q.1 = b q.2} => v q.1.1 - v q.1.2)
    exact ⟨q.1.1, q.1.2, q.2, hq.symm⟩
  · rintro d ⟨x, y, h, rfl⟩
    exact sub_le_maxDiff v h

/-- **Theorem 2.1** (= Theorem 1.3) of arXiv:2612.09956: let the beads of a nonempty necklace be
colored with `k` colors, each of which occurs an even number of times, and let `v ≥ 0` be the values
of the beads. There is a fair bisection with the bundles `A = bundle p 0` and `B = bundle p 1` with
at most `k + 1` cuts and beads `x ∈ A`, `y ∈ B` of the same color such that
`0 ≤ v(A) - v(B) ≤ v x - v y`. Consequently the bisection is envy-free up to one bead, and
`|v(A) - v(B)|` is at most the largest difference of the values of two beads of one color. -/
theorem theorem_2_1 (hn : 0 < n) (b : Fin n → Fin k) (hb : ∀ c, Even #{m | b m = c})
    (v : Fin n → ℝ) (hv : 0 ≤ v) :
    ∃ p : Fin n → Fin 2, IsFair b p ∧ numCuts p ≤ k + 1 ∧
      (∃ x ∈ bundle p 0, ∃ y ∈ bundle p 1, b x = b y ∧
        0 ≤ ∑ m ∈ bundle p 0, v m - ∑ m ∈ bundle p 1, v m ∧
        ∑ m ∈ bundle p 0, v m - ∑ m ∈ bundle p 1, v m ≤ v x - v y) ∧
      IsEF1 v (bundle p) ∧
      |∑ m ∈ bundle p 0, v m - ∑ m ∈ bundle p 1, v m| ≤ maxDiff b v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, hs, hzero, hcuts⟩ := exists_shares (n := n) (k := k + 1)
    (Fin.cons v fun c m => if b m = c then 1 else 0)
  have hval : ∑ m, s m * v m = 0 := by
    simpa only [Fin.cons_zero, mul_comm] using hzero 0
  have hsum : ∀ c, ∑ m with b m = c, s m = 0 := fun c => by
    simpa only [Fin.cons_succ, ite_mul, one_mul, zero_mul, ← sum_filter] using hzero c.succ
  obtain ⟨A, hA, h⟩ := exists_fair_rounding (b := b) hv hs hsum hval hb
  -- the distribution with the bundles `C` and `Cᶜ`, where `C` is `A` or its complement
  have key : ∀ C : Finset (Fin n), (C = A ∨ C = Aᶜ) →
      (∃ x ∈ C, ∃ y ∉ C, b x = b y ∧ 0 ≤ valueDiff v C ∧ valueDiff v C ≤ v x - v y) →
      ∃ p : Fin n → Fin 2, IsFair b p ∧ numCuts p ≤ k + 1 ∧
      (∃ x ∈ bundle p 0, ∃ y ∈ bundle p 1, b x = b y ∧
        0 ≤ ∑ m ∈ bundle p 0, v m - ∑ m ∈ bundle p 1, v m ∧
        ∑ m ∈ bundle p 0, v m - ∑ m ∈ bundle p 1, v m ≤ v x - v y) ∧
      IsEF1 v (bundle p) ∧
      |∑ m ∈ bundle p 0, v m - ∑ m ∈ bundle p 1, v m| ≤ maxDiff b v := by
    rintro C hC ⟨x, hx, y, hy, hxy, h0, h1⟩
    let p : Fin n → Fin 2 := fun m => if m ∈ C then 0 else 1
    have hp0 : bundle p 0 = C := by ext m; by_cases hm : m ∈ C <;> simp [p, hm]
    have hp1 : bundle p 1 = Cᶜ := by ext m; by_cases hm : m ∈ C <;> simp [p, hm]
    have hfair : ∀ c, 2 * #{m ∈ C | b m = c} = #{m | b m = c} ∧
        2 * #{m ∈ Cᶜ | b m = c} = #{m | b m = c} := fun c => by
      have h2 := hA.fair c
      have h3 := hA.compl.fair c
      rcases hC with rfl | rfl
      · exact ⟨h2, h3⟩
      · rw [compl_compl]; exact ⟨h3, h2⟩
    have hdiff : ∑ m ∈ C, v m - ∑ m ∈ Cᶜ, v m = valueDiff v C := rfl
    have h2 : numCuts p ≤ k + 1 := by
      refine (numCuts_le_numCuts (p' := fun m => decide (m ∈ A)) fun i hi hi' => ?_).trans
        (hcuts _ (fun m hm => decide_eq_true (hA.mem m hm))
          fun m hm => decide_eq_false (hA.notMem m hm))
      have hi'' := decide_eq_decide.1 hi'
      rcases hC with rfl | rfl <;> simp only [p, mem_compl, hi'']
    rw [← hdiff] at h0 h1
    refine ⟨p, fun c i j => ?_, h2, ⟨x, hp0 ▸ hx, y, hp1 ▸ mem_compl.2 hy, hxy, ?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨h3, h4⟩ := hfair c
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hp0, hp1] <;> omega
    · rwa [hp0, hp1]
    · rwa [hp0, hp1]
    · have hlowA : lowValue v C ≤ ∑ m ∈ Cᶜ, v m := by
        have h3 := le_maxValue (v := v) hx
        have h4 := single_le_sum (f := v) (fun m _ => hv m) (mem_compl.2 hy)
        have h5 := hv y
        simp only [Pi.zero_apply] at h5
        rw [lowValue]
        linarith
      have hlow := fun D : Finset (Fin n) => lowValue_le hv D
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hp0, hp1]
      exacts [hlow _, (hlow _).trans (by linarith), hlowA, hlow _]
    · rw [hp0, hp1, abs_of_nonneg h0]
      exact h1.trans (sub_le_maxDiff v hxy)
  rcases h with h | ⟨x, hx, y, hy, h⟩
  · exact key A (Or.inl rfl) h
  · exact key Aᶜ (Or.inr rfl) ⟨x, mem_compl.2 hx, y, fun h' => mem_compl.1 h' hy, h⟩

/-- Conjecture 1.2 of arXiv:2612.09956 for two thieves: there is a fair bisection with at most `k
+ 1` cuts that is envy-free up to one bead. -/
theorem exists_isFair_isEF1_two (b : Fin n → Fin k) (hb : ∀ c, Even #{m | b m = c})
    (v : Fin n → ℝ) (hv : 0 ≤ v) :
    ∃ p : Fin n → Fin 2, IsFair b p ∧ numCuts p ≤ k + 1 ∧ IsEF1 v (bundle p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 0, fun c i j => by simp [bundle, univ_eq_empty], by simp [numCuts],
      fun i j => by simp [lowValue, bundle, univ_eq_empty]⟩
  · obtain ⟨p, h1, h2, -, h3, -⟩ := theorem_2_1 hn b hb v hv
    exact ⟨p, h1, h2, h3⟩

/-- **Corollary 2.5** of arXiv:2612.09956: a sequence of `2 m` nonnegative numbers can be cut in at
most two places so that the pieces can be divided into two sets of `m` terms with sums that are
envy-free up to one term. -/
theorem corollary_2_5 (m : ℕ) (v : Fin (2 * m) → ℝ) (hv : 0 ≤ v) :
    ∃ p : Fin (2 * m) → Fin 2, (∀ i, #(bundle p i) = m) ∧ numCuts p ≤ 2 ∧ IsEF1 v (bundle p) := by
  obtain ⟨p, h1, h2, h3⟩ := exists_isFair_isEF1_two (k := 1) (fun _ => 0)
    (fun c => by simp [Subsingleton.elim (0 : Fin 1) c]) v hv
  refine ⟨p, fun i => ?_, h2, h3⟩
  have h := h1.card_mul 0 i
  simp only [Fintype.card_fin, filter_true, card_univ] at h
  omega

/-- **Corollary 2.6** of arXiv:2612.09956, cut and choose: let the first thief have an additive
valuation `u ≥ 0` of the beads and the second one an arbitrary valuation `w` of sets of beads.
There are a fair bisection with at most `k + 1` cuts and an assignment of the part `i` to the
first and the part `j` to the second thief such that the first thief is envy-free up to one bead
and the second one is envy-free. -/
theorem corollary_2_6 (b : Fin n → Fin k) (hb : ∀ c, Even #{m | b m = c}) (u : Fin n → ℝ)
    (hu : 0 ≤ u) (w : Finset (Fin n) → ℝ) :
    ∃ p : Fin n → Fin 2, IsFair b p ∧ numCuts p ≤ k + 1 ∧
      ∃ i j, i ≠ j ∧ ∑ m ∈ bundle p j, u m - maxValue u (bundle p j) ≤ ∑ m ∈ bundle p i, u m ∧
        w (bundle p i) ≤ w (bundle p j) := by
  obtain ⟨p, h1, h2, h3⟩ := exists_isFair_isEF1_two b hb u hu
  refine ⟨p, h1, h2, ?_⟩
  rcases le_total (w (bundle p 0)) (w (bundle p 1)) with h | h
  · exact ⟨0, 1, by simp, h3 0 1, h⟩
  · exact ⟨1, 0, by simp, h3 1 0, h⟩

end ValuedNecklaces
