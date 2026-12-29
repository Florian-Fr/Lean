module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TopComb.TolerantTverberg.Sharp.Clean

/-!
# Two small corners

Let `g 0, …, g d` be words that are clean on `W`, with the tests `g i v = a i`. If all
`2 ^ (d + 1)` patterns of the tests (corners) occur on `W`, then at least two corners have fewer
than `r ^ (d + 1) J` sites, where `J = Jq d (2 ^ s)`: `exists_two_small_corners`.

If all corners except possibly `e` were large, then every corner except `e` would contain `J`
sites with the same tuple of labels, and `exists_coincidence_not_isClean` could be applied to the
weights `cornerWeight e p` on the corners: the `i`-th bit is `e i` with probability
`p (i + 1) / ‖p‖`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {r d : ℕ}

/-- The product distribution on the corners `Fin (d + 1) → Bool` for which the `i`-th bit is `e i`
with probability `p (i + 1) / ‖p‖`, in the maximum norm. -/
noncomputable def cornerWeight (e : Fin (d + 1) → Bool) (p : Fin (d + 2) → ℝ)
    (c : Fin (d + 1) → Bool) : ℝ :=
  ∏ i, if c i = e i then p i.succ / ‖p‖ else 1 - p i.succ / ‖p‖

private theorem norm_pos_of_mem {p : Fin (d + 2) → ℝ} (hp : p ∈ Simplex (d + 1)) : 0 < ‖p‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have := hp.2
  simp [h] at this

theorem continuousOn_cornerWeight (e : Fin (d + 1) → Bool) :
    ContinuousOn (cornerWeight e) (Simplex (d + 1)) := by
  refine continuousOn_pi.2 fun c => continuousOn_finsetProd _ fun i _ => ?_
  have h : ContinuousOn (fun p : Fin (d + 2) → ℝ => p i.succ / ‖p‖) (Simplex (d + 1)) :=
    (continuous_apply _).continuousOn.div continuous_norm.continuousOn
      fun p hp => (norm_pos_of_mem hp).ne'
  by_cases hc : c i = e i
  · simpa only [hc, ↓reduceIte] using h
  · simp only [hc, ↓reduceIte]
    exact continuousOn_const.sub h

theorem cornerWeight_mem_simplex (e : Fin (d + 1) → Bool) {p : Fin (d + 2) → ℝ}
    (hp : p ∈ Simplex (d + 1)) : cornerWeight e p ∈ simplex (Fin (d + 1) → Bool) := by
  refine ⟨fun c => prod_nonneg fun i _ => ?_, ?_⟩
  · have h1 : p i.succ / ‖p‖ ≤ 1 :=
      (div_le_one (norm_pos_of_mem hp)).2 ((le_abs_self _).trans (norm_le_pi_norm p _))
    split_ifs
    · exact div_nonneg (hp.1 _) (norm_nonneg _)
    · linarith
  · unfold cornerWeight
    rw [← Fintype.prod_sum fun i (b : Bool) =>
      if b = e i then p i.succ / ‖p‖ else 1 - p i.succ / ‖p‖]
    refine prod_eq_one fun i _ => ?_
    cases e i <;> simp

/-- A corner with positive weight has the bit `!e i` if the coordinate `i + 1` vanishes. -/
theorem eq_not_of_cornerWeight_ne_zero {e c : Fin (d + 1) → Bool} {p : Fin (d + 2) → ℝ}
    (h : cornerWeight e p c ≠ 0) {i : Fin (d + 1)} (hi : p i.succ = 0) : c i = !e i := by
  by_contra hc
  refine h (prod_eq_zero (mem_univ i) ?_)
  have : c i = e i := by revert hc; cases c i <;> cases e i <;> simp
  rw [ite_eq_left this, hi, zero_div]

/-- A corner with positive weight has the bit `e i` if the coordinate `i + 1` is a largest one. -/
theorem eq_of_cornerWeight_ne_zero {e c : Fin (d + 1) → Bool} {p : Fin (d + 2) → ℝ}
    (hp : p ∈ Simplex (d + 1)) (h : cornerWeight e p c ≠ 0) {i : Fin (d + 1)}
    (hi : p i.succ = ‖p‖) : c i = e i := by
  by_contra hc
  refine h (prod_eq_zero (mem_univ i) ?_)
  rw [ite_eq_right hc, hi, div_self (norm_pos_of_mem hp).ne', sub_self]

/-- If the corner `e` has positive weight, then the coordinates `1, …, d + 1` do not vanish. -/
theorem ne_zero_of_cornerWeight_self_ne_zero {e : Fin (d + 1) → Bool} {p : Fin (d + 2) → ℝ}
    (h : cornerWeight e p e ≠ 0) (i : Fin (d + 1)) : p i.succ ≠ 0 := fun hi => by
  simpa using eq_not_of_cornerWeight_ne_zero h hi

/-- If `p` vanishes at `0`, then a coordinate `i + 1` is equal to the norm. -/
private theorem exists_succ_eq_norm {p : Fin (d + 2) → ℝ} (hp : p ∈ Simplex (d + 1))
    (h0 : p 0 = 0) : ∃ i : Fin (d + 1), p i.succ = ‖p‖ := by
  obtain ⟨j, hj⟩ := Finite.exists_max p
  have hle : ‖p‖ ≤ p j := (pi_norm_le_iff_of_nonneg (hp.1 j)).2 fun k => by
    rw [Real.norm_of_nonneg (hp.1 k)]
    exact hj k
  have heq : p j = ‖p‖ := le_antisymm ((le_abs_self _).trans (norm_le_pi_norm p j)) hle
  have hj0 : j ≠ 0 := fun h => by
    rw [h, h0] at heq
    exact (norm_pos_of_mem hp).ne heq
  exact ⟨j.pred hj0, by rwa [Fin.succ_pred]⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Two small corners** (Section 5.1 of arXiv:2612.30206). Let the words `g 0, …, g d` be clean on
`W`. If all patterns of the tests `g i v = a i` occur on `W`, then at least two of them occur fewer
than `r ^ (d + 1) J` times, where `J = Jq d (2 ^ s)` and `2 ^ s ≥ r`. -/
theorem exists_two_small_corners {s : ℕ} (hs : r ≤ 2 ^ s) {f : (V → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (simplex V)) (W : Finset V) (g : Fin (d + 1) → V → Fin r)
    (a : Fin (d + 1) → Fin r) (hg : ∀ i, IsClean f (Kq d (2 ^ s)) (g i) W)
    (hne : ∀ e : Fin (d + 1) → Bool, ∃ v ∈ W, ∀ i, decide (g i v = a i) = e i) :
    ∃ e e' : Fin (d + 1) → Bool, e ≠ e' ∧
      #{v ∈ W | ∀ i, decide (g i v = a i) = e i} < r ^ (d + 1) * Jq d (2 ^ s) ∧
      #{v ∈ W | ∀ i, decide (g i v = a i) = e' i} < r ^ (d + 1) * Jq d (2 ^ s) := by
  classical
  by_contra! hcon
  -- all corners except possibly `e` are large
  obtain ⟨e, he⟩ : ∃ e : Fin (d + 1) → Bool, ∀ c, c ≠ e →
      r ^ (d + 1) * Jq d (2 ^ s) ≤ #{v ∈ W | ∀ i, decide (g i v = a i) = c i} := by
    by_cases h : ∃ e : Fin (d + 1) → Bool,
        #{v ∈ W | ∀ i, decide (g i v = a i) = e i} < r ^ (d + 1) * Jq d (2 ^ s)
    · obtain ⟨e, he⟩ := h
      exact ⟨e, fun c hc => hcon e c hc.symm he⟩
    · push Not at h
      exact ⟨fun _ => true, fun c _ => h c⟩
  -- sites with constant labels in every corner
  have hsites : ∀ c : Fin (d + 1) → Bool, ∃ (x : Fin (Jq d (2 ^ s)) → V) (τ : Fin (d + 1) → Fin r),
      (∀ k, x k ∈ W) ∧ (∀ k i, g i (x k) = τ i) ∧ (∀ i, decide (τ i = a i) = c i) ∧
        (c ≠ e → Function.Injective x) := by
    intro c
    by_cases hc : c = e
    · obtain ⟨v, hv, hvc⟩ := hne c
      exact ⟨fun _ => v, fun i => g i v, fun _ => hv, fun _ _ => rfl, hvc, fun h => (h hc).elim⟩
    · have hJ : 0 < Jq d (2 ^ s) := Nat.succ_pos _
      have hr : 0 < r := (a 0).pos
      obtain ⟨τ, -, hτ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := {v ∈ W | ∀ i, decide (g i v = a i) = c i})
        (t := (univ : Finset (Fin (d + 1) → Fin r))) (f := fun v i => g i v)
        (n := Jq d (2 ^ s) - 1) (fun _ _ => mem_univ _) (lt_of_lt_of_le (by
          rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hJ one_pos) (pow_pos hr _)) (he c hc))
      have hτ' := Nat.succ_le_of_lt hτ
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hJ] at hτ'
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hτ'
      have hmem : ∀ k, ((T.equivFinOfCardEq hTc).symm k : V) ∈ T := fun k => coe_mem _
      have h1 : ∀ k, ((T.equivFinOfCardEq hTc).symm k : V) ∈ W ∧
          (∀ i, decide (g i ((T.equivFinOfCardEq hTc).symm k : V) = a i) = c i) ∧
          (fun i => g i ((T.equivFinOfCardEq hTc).symm k : V)) = τ := fun k => by
        have := hT (hmem k)
        simp only [mem_filter] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      refine ⟨fun k => ((T.equivFinOfCardEq hTc).symm k : V), τ, fun k => (h1 k).1,
        fun k i => congrFun (h1 k).2.2 i, fun i => ?_, fun _ =>
          Subtype.val_injective.comp (Equiv.injective _)⟩
      rw [← congrFun (h1 ⟨0, hJ⟩).2.2 i]
      exact (h1 ⟨0, hJ⟩).2.1 i
  choose x τ hxW hxτ hτ hxi using hsites
  obtain ⟨p, hp, hpd, H⟩ := exists_coincidence_not_isClean hs hf
    (fun u : (Fin (d + 1) → Bool) × Fin (Jq d (2 ^ s)) => x u.1 u.2) (cornerWeight e)
    (continuousOn_cornerWeight e) (fun _ h => cornerWeight_mem_simplex e h)
    (K := Kq d (2 ^ s)) (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact (le_max_right _ _).trans (le_max_left _ _))
  -- different corners have different sites
  have hcor : ∀ c c' k k', x c k = x c' k' → c = c' := fun c c' k k' h => funext fun i => by
    rw [← hτ c i, ← hτ c' i, ← hxτ c k i, ← hxτ c' k' i, h]
  -- the constant side does not use `e`
  have key : ∀ (b : Bool) (i : Fin (d + 1)) (t : Fin r),
      (∀ c, cornerWeight e (p b) c ≠ 0 → c ≠ e ∧ τ c i = t) →
      (∀ c, cornerWeight e (p !b) c ≠ 0 → τ c i ≠ t) → False := by
    intro b i t h1 h2
    refine H b (g i) t W (fun u => hxW _ _) (fun c hc k => (hxτ c k i).trans (h1 c hc).2)
      (fun c hc k => by
        change g i (x c k) ≠ t
        rw [hxτ c k i]
        exact h2 c hc) (fun c c' k k' hc hc' h => ?_) (hg i)
    obtain rfl := hcor _ _ _ _ h
    exact hxi c (h1 c hc).1 h
  -- one of the two points vanishes at `0`
  obtain ⟨b, hb⟩ : ∃ b, p b 0 = 0 := by
    by_contra! h
    exact disjoint_left.1 hpd (mem_supp.2 (h true)) (mem_supp.2 (h false))
  have hdis : ∀ j, p b j ≠ 0 → p (!b) j = 0 := fun j hj => by
    by_contra h
    cases b
    · exact disjoint_left.1 hpd (mem_supp.2 h) (mem_supp.2 hj)
    · exact disjoint_left.1 hpd (mem_supp.2 hj) (mem_supp.2 h)
  obtain ⟨i, hi⟩ := exists_succ_eq_norm (hp b) hb
  have hplus : ∀ c, cornerWeight e (p b) c ≠ 0 → c i = e i := fun c hc =>
    eq_of_cornerWeight_ne_zero (hp b) hc hi
  have hminus : ∀ c, cornerWeight e (p !b) c ≠ 0 → c i = !e i := fun c hc =>
    eq_not_of_cornerWeight_ne_zero hc (hdis _ (by rw [hi]; exact (norm_pos_of_mem (hp b)).ne'))
  have hminus' : ∀ c, cornerWeight e (p !b) c ≠ 0 → c ≠ e := fun c hc h => by
    simpa [h] using hminus c hc
  have hbit : ∀ c, (τ c i = a i ↔ c i = true) := fun c => by rw [← hτ c i, decide_eq_true_iff]
  by_cases hbe : cornerWeight e (p b) e = 0
  · have hplus' : ∀ c, cornerWeight e (p b) c ≠ 0 → c ≠ e := fun c hc h => hc (h ▸ hbe)
    cases hei : e i
    · refine key (!b) i (a i) (fun c hc => ⟨hminus' c hc, (hbit c).2 ?_⟩) fun c hc h => ?_
      · rw [hminus c hc, hei]; rfl
      · rw [Bool.not_not] at hc
        rw [hbit, hplus c hc, hei] at h
        exact Bool.false_ne_true h
    · refine key b i (a i) (fun c hc => ⟨hplus' c hc, (hbit c).2 ?_⟩) fun c hc h => ?_
      · rw [hplus c hc, hei]
      · rw [hbit, hminus c hc, hei] at h
        exact Bool.false_ne_true h
  · -- the other side uses only the corner opposite to `e`
    have hopp : ∀ c, cornerWeight e (p !b) c ≠ 0 → c = fun j => !e j := fun c hc => funext fun j =>
      eq_not_of_cornerWeight_ne_zero hc (hdis _ (ne_zero_of_cornerWeight_self_ne_zero hbe j))
    refine key (!b) i (τ (fun j => !e j) i) (fun c hc => ⟨hminus' c hc, by rw [hopp c hc]⟩)
      fun c hc h => ?_
    rw [Bool.not_not] at hc
    have h1 := hτ c i
    rw [h, hτ, hplus c hc] at h1
    simp at h1

end TopComb.TolerantTverberg
