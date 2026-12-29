module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import TopComb.Combinatorics.MarkedReversals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The number of changes of marks in a reversal

Two sequences of `n` elements are reversed by exchanges of neighbours. The marks of the positions
for the second sequence are the opposite of the marks for the first one. Then at least `n` changes
of marks are needed.

Let borders be given, and give the state `false` to each element whose position has the state
`false`. The elements below the lower border at first are finally above the upper border, so their
states change from `false` to `true`, and the elements above the upper border at first have the
opposite change. An exchange of neighbours can give the state `false` only to the element that moves
upwards. So the states of these outer elements need one change of a mark each, and one more for each
exchange with an element of the middle part that exchanges the states. Consider the elements of the
middle part in their current order. If no two of them in mirrored places have constant states, then
the number of the changes of their states is at least their number, and each change comes from a
change of a mark or from an exchange with an outer element. Both estimates give at least `n` changes
of marks. If there are two elements of the middle part in mirrored places with constant states, then
there is a larger border, for one of the two sequences. This happens only finitely often.

## Main results

* `TopComb.MarkedReversals.even_card_changes_iff`: the parity of the number of changes in a sequence
  of truth values.
* `TopComb.MarkedReversals.le_card_of_isMarkedReversal`: **at least `n` marks change**.

## References

* D. Orden, P. Ramos, G. Salazar, *Balanced lines in two-coloured point sets*, arXiv:0905.3380.
* D. Orden, P. Ramos, G. Salazar, *The number of generalized balanced lines*, Discrete Comput. Geom.
  44 (2010), 805–811.
-/

@[expose] public section

open Finset

namespace TopComb.MarkedReversals

variable {n T : ℕ}

/-! ### Changes of a sequence of truth values -/

/-- The number of the changes of a sequence is even if and only if the ends are equal. -/
theorem even_card_changes_iff (f : ℕ → Bool) (T : ℕ) :
    Even #{t ∈ range T | f (t + 1) ≠ f t} ↔ f T = f 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), Nat.even_add_one, ih]
      revert h
      generalize f (T + 1) = a
      generalize f T = b
      generalize f 0 = c
      revert a b c
      decide
    · rw [ih, not_not.1 h]

theorem eq_of_card_changes_eq_zero {f : ℕ → Bool} {T : ℕ}
    (h : #{t ∈ range T | f (t + 1) ≠ f t} = 0) : ∀ t ≤ T, f t = f 0 := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih (by omega)]
    by_contra h1
    exact notMem_empty t (card_eq_zero.1 h ▸ mem_filter.2 ⟨mem_range.2 ht, h1⟩)

/-! ### Elements of a set in increasing order -/

section Nth

variable {A A' : Finset (Fin n)} {m : ℕ}

private theorem image_swap {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
    A.image (Equiv.swap i j) = A := by
  have h1 : ∀ k ∈ A, Equiv.swap i j k ∈ A := fun k hk => by
    rw [Equiv.swap_apply_def]
    split_ifs
    exacts [hj, hi, hk]
  ext k
  rw [mem_image]
  exact ⟨fun ⟨l, hl, h⟩ => h ▸ h1 l hl, fun hk => ⟨_, h1 k hk, Equiv.swap_apply_self _ _ _⟩⟩

/-- The increasing enumeration of a set after the exchange of two neighbours `i`, `j`, at most one
of which belongs to the set. -/
theorem orderEmbOfFin_swap (hA : #A = m) (hA' : #A' = m) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (h : A' = A.image (Equiv.swap i j)) (hn : ¬ (i ∈ A ∧ j ∈ A)) (a : Fin m) :
    A'.orderEmbOfFin hA' a = Equiv.swap i j (A.orderEmbOfFin hA a) := by
  refine (congrFun (orderEmbOfFin_unique hA' (f := fun a => Equiv.swap i j (A.orderEmbOfFin hA a))
    (fun a => ?_) fun a b hab => ?_) a).symm
  · rw [h]
    exact mem_image_of_mem _ (orderEmbOfFin_mem A hA a)
  · have h1 := (A.orderEmbOfFin hA).strictMono hab
    have h2 := orderEmbOfFin_mem A hA a
    have h3 := orderEmbOfFin_mem A hA b
    dsimp only
    generalize A.orderEmbOfFin hA a = u at *
    generalize A.orderEmbOfFin hA b = v at *
    have h4 : ¬ (u = i ∧ v = j) := fun h => hn ⟨h.1 ▸ h2, h.2 ▸ h3⟩
    simp only [Fin.ext_iff] at h4
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    rw [Fin.lt_def] at h1 ⊢
    split_ifs <;> omega

theorem orderEmbOfFin_rev (hA : #A = m) (hA' : #A' = m) (h : A' = A.image Fin.rev) (a : Fin m) :
    A'.orderEmbOfFin hA' a = (A.orderEmbOfFin hA a.rev).rev := by
  refine (congrFun (orderEmbOfFin_unique hA' (f := fun a => (A.orderEmbOfFin hA a.rev).rev)
    (fun a => ?_) fun a b hab => ?_) a).symm
  · rw [h]
    exact mem_image_of_mem _ (orderEmbOfFin_mem A hA _)
  · exact Fin.rev_lt_rev.2 ((A.orderEmbOfFin hA).strictMono (Fin.rev_lt_rev.2 hab))

end Nth

/-! ### Counting the exchanges -/

section Main

variable {σ : ℕ → Equiv.Perm (Fin n)} {D : ℕ → Fin n → Bool} {B : Finset ℕ} {L U : ℕ → ℕ}

/-- The weight of an element: `1` for the elements that start below the lower border, `-1` for the
elements that start above the upper border, and `0` for the elements between the borders. -/
private def weight (l u : ℕ) (r : Fin n) : ℤ :=
  if (r : ℕ) < l then 1 else if n ≤ r + u then -1 else 0

private theorem weight_antitone {l u : ℕ} {r r' : Fin n} (hr : r < r') :
    weight l u r' ≤ weight l u r := by
  rw [Fin.lt_def] at hr
  unfold weight
  split_ifs <;> simp <;> omega

/-- The elements between the borders. -/
private def middle (l u : ℕ) : Finset (Fin n) := {r | weight l u r = 0}

private def ind (b : Bool) : ℤ := if b then 1 else 0

/-- **The change in one step** of the weighted number of the elements of state `true` and of the
states of the elements between the borders. -/
private theorem step_le (h : IsMarkedReversal T σ D B) (hb : IsBorder T D L U) {m : ℕ}
    {t : ℕ} (ht : t < T) {A A' : Finset (Fin n)} (hA : #A = m) (hA' : #A' = m)
    (hAe : A = (middle (L 0) (U 0)).image (σ t))
    (hAe' : A' = (middle (L 0) (U 0)).image (σ (t + 1))) :
    ∑ r, weight (L 0) (U 0) r * ind (state (L (t + 1)) (U (t + 1)) (D (t + 1)) (σ (t + 1) r)) -
      ∑ r, weight (L 0) (U 0) r * ind (state (L t) (U t) (D t) (σ t r)) +
      (#{a | state (L (t + 1)) (U (t + 1)) (D (t + 1)) (A'.orderEmbOfFin hA' a) ≠
        state (L t) (U t) (D t) (A.orderEmbOfFin hA a)} : ℤ) ≤ if t ∈ B then 1 else 0 := by
  classical
  have hs := fun k => hb.state_succ ht (k := k)
  set s := state (L t) (U t) (D t) with hs0
  set s' := state (L (t + 1)) (U (t + 1)) (D (t + 1))
  set w : Fin n → ℤ := weight (L 0) (U 0) with hw
  have hmem {k : Fin n} : k ∈ A ↔ w ((σ t).symm k) = 0 := by
    rw [hAe]
    simp only [mem_image, middle, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨r, h1, h2⟩ => by rw [← h2, Equiv.symm_apply_apply]; exact h1,
      fun h1 => ⟨_, h1, Equiv.apply_symm_apply _ _⟩⟩
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  rcases h.step t ht with ⟨h1, h2 | ⟨hB, k₀, h2⟩⟩ | ⟨h1, i, j, hij, hlt, hD, h2⟩
  · -- nothing changes
    have h3 : s' = s := funext fun k => hs k (by rw [h2])
    obtain rfl : A' = A := by rw [hAe, hAe', h1]
    rw [h1, h3]
    simp only [sub_self, mul_zero, sum_const_zero, ne_eq, not_true_eq_false, filter_false,
      card_empty]
    split_ifs <;> simp
  · -- one mark changes
    have h3 : ∀ k ≠ k₀, s' k = s k := fun k hk => hs k (h2 k hk)
    obtain rfl : A' = A := by rw [hAe, hAe', h1]
    rw [h1, ite_eq_left hB, sum_eq_single ((σ t).symm k₀) (fun r _ hr => by
      rw [h3 _ fun h' => hr (by rw [← h', Equiv.symm_apply_apply]), sub_self, mul_zero])
      fun h' => absurd (mem_univ _) h', Equiv.apply_symm_apply]
    have h4 : #{a | s' (A'.orderEmbOfFin hA' a) ≠ s (A'.orderEmbOfFin hA' a)} ≤
        if k₀ ∈ A' then 1 else 0 := by
      split_ifs with hk
      · refine card_le_one.2 fun a ha b hb => (A'.orderEmbOfFin hA').injective ?_
        have h5 (c) (hc : c ∈ ({a | s' (A'.orderEmbOfFin hA' a) ≠
            s (A'.orderEmbOfFin hA' a)} : Finset (Fin m))) : A'.orderEmbOfFin hA' c = k₀ := by
          by_contra h6
          exact (mem_filter.1 hc).2 (h3 _ h6)
        rw [h5 a ha, h5 b hb]
      · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ => not_not.2 (h3 _ ?_))).le
        exact fun h' => hk (h' ▸ orderEmbOfFin_mem A' hA' a)
    have h5 : ind (s' k₀) - ind (s k₀) ≤ 1 ∧ -1 ≤ ind (s' k₀) - ind (s k₀) := by
      unfold ind
      split_ifs <;> simp
    have h6 : w ((σ t).symm k₀) = 1 ∨ w ((σ t).symm k₀) = -1 ∨ w ((σ t).symm k₀) = 0 := by
      rw [hw]
      unfold weight
      split_ifs <;> simp
    by_cases hk : k₀ ∈ A'
    · rw [ite_eq_left hk] at h4
      rw [hmem.1 hk, zero_mul, zero_add]
      exact_mod_cast h4
    · rw [ite_eq_right hk] at h4
      rw [Nat.le_zero.1 h4]
      rcases h6 with h6 | h6 | h6 <;> rw [h6] <;> push_cast <;> linarith
  · -- two neighbours are exchanged
    have h3 : s' = s := funext fun k => hs k (by rw [h1])
    have hne : i ≠ j := fun h' => by
      rw [h'] at hij
      omega
    have h4 : s j = true → s i = true := hb.state_imp ht hij hD
    have h5 : A' = A.image (Equiv.swap i j) := by
      rw [hAe', hAe, h2, image_image]
      rfl
    have h6 : (σ t).symm i ≠ (σ t).symm j := (σ t).symm.injective.ne hne
    have h7 : w ((σ t).symm j) ≤ w ((σ t).symm i) := weight_antitone hlt
    rw [h3, h2]
    have h9 : ∑ r, w r * (ind (s ((Equiv.swap i j * σ t) r)) - ind (s (σ t r))) =
        (w ((σ t).symm i) - w ((σ t).symm j)) * (ind (s j) - ind (s i)) := by
      rw [sum_eq_add_of_mem ((σ t).symm i) ((σ t).symm j) (mem_univ _) (mem_univ _) h6
        fun r _ hr => ?_]
      · simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        ring
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, sub_self, mul_zero]
        · exact fun h' => hr.1 (by rw [← h', Equiv.symm_apply_apply])
        · exact fun h' => hr.2 (by rw [← h', Equiv.symm_apply_apply])
    rw [h9]
    have hB : (0 : ℤ) ≤ if t ∈ B then 1 else 0 := by split_ifs <;> simp
    refine le_trans ?_ hB
    by_cases hA2 : i ∈ A ∧ j ∈ A
    · obtain rfl : A' = A := by
        rw [h5, image_swap hA2.1 hA2.2]
      rw [hmem.1 hA2.1, hmem.1 hA2.2]
      simp
    · simp only [orderEmbOfFin_swap hA hA' hij h5 hA2]
      by_cases h10 : s i = s j
      · have h11 : ∀ k, s (Equiv.swap i j k) = s k := fun k => by
          rw [Equiv.swap_apply_def]
          split_ifs with h' h'
          exacts [by rw [h', h10], by rw [h', h10], rfl]
        simp [h11, h10]
      · obtain ⟨h12, h13⟩ : s i = true ∧ s j = false := by
          revert h4 h10
          cases s i <;> cases s j <;> simp
        have h14 : (#{a | s (Equiv.swap i j (A.orderEmbOfFin hA a)) ≠ s (A.orderEmbOfFin hA a)} : ℤ)
            ≤ w ((σ t).symm i) - w ((σ t).symm j) := by
          have h15 : #{a | s (Equiv.swap i j (A.orderEmbOfFin hA a)) ≠ s (A.orderEmbOfFin hA a)} ≤
              #(A ∩ {i, j}) := by
            rw [← card_map (A.orderEmbOfFin hA).toEmbedding]
            refine card_le_card fun k hk => ?_
            obtain ⟨a, ha, rfl⟩ := mem_map.1 hk
            refine mem_inter.2 ⟨orderEmbOfFin_mem A hA a, ?_⟩
            by_contra h16
            simp only [mem_insert, mem_singleton, not_or] at h16
            exact (mem_filter.1 ha).2 (congrArg s (Equiv.swap_apply_of_ne_of_ne h16.1 h16.2))
          have h17 : (#(A ∩ {i, j}) : ℤ) ≤ w ((σ t).symm i) - w ((σ t).symm j) := by
            by_cases hi : i ∈ A
            · have hj : j ∉ A := fun hj => hA2 ⟨hi, hj⟩
              have h18 : A ∩ {i, j} = {i} := by
                ext k
                simp only [mem_inter, mem_insert, mem_singleton]
                exact ⟨fun h' => h'.2.resolve_right fun h'' => hj (h'' ▸ h'.1),
                  fun h' => ⟨h' ▸ hi, .inl h'⟩⟩
              rw [h18, card_singleton]
              have h19 := hmem.1 hi
              have h20 : w ((σ t).symm j) ≠ 0 := fun h' => hj (hmem.2 h')
              push_cast
              omega
            · by_cases hj : j ∈ A
              · have h18 : A ∩ {i, j} = {j} := by
                  ext k
                  simp only [mem_inter, mem_insert, mem_singleton]
                  exact ⟨fun h' => h'.2.resolve_left fun h'' => hi (h'' ▸ h'.1),
                    fun h' => ⟨h' ▸ hj, .inr h'⟩⟩
                rw [h18, card_singleton]
                have h19 := hmem.1 hj
                have h20 : w ((σ t).symm i) ≠ 0 := fun h' => hi (hmem.2 h')
                push_cast
                omega
              · have h18 : A ∩ {i, j} = ∅ := by
                  ext k
                  simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
                  rintro ⟨h', rfl | rfl⟩
                  exacts [hi h', hj h']
                rw [h18, card_empty]
                push_cast
                omega
          exact (Nat.cast_le.2 h15).trans h17
        rw [h12, h13]
        simp only [ind, reduceCtorEq, ite_false, ite_true]
        linarith

/-- **Exchanges at a border.** Either there are at least `n` steps with a changed mark, or two
elements between the borders, symmetric with respect to the reversal, never change their state. -/
private theorem le_card_or_exists_constant (h : IsMarkedReversal T σ D B) (hb : IsBorder T D L U) :
    n ≤ #{t ∈ range T | t ∈ B} ∨ ∃ g g' b, IsConstantPair T D L U g g' b := by
  classical
  have h0 := hb.add_le 0 (Nat.zero_le _)
  set m := #(middle (n := n) (L 0) (U 0)) with hm
  let A : ℕ → Finset (Fin n) := fun t => (middle (L 0) (U 0)).image (σ t)
  have hA : ∀ t, #(A t) = m := fun t => card_image_of_injective _ (σ t).injective
  let g : Fin m → ℕ → Fin n := fun a t => (A t).orderEmbOfFin (hA t) a
  let e : Fin m → ℕ → Bool := fun a t => state (L t) (U t) (D t) (g a t)
  let φ : ℕ → ℤ := fun t => ∑ r, weight (L 0) (U 0) r * ind (state (L t) (U t) (D t) (σ t r))
  -- the first and the last step
  have hrev : ∀ k, state (L T) (U T) (D T) k.rev = !state (L 0) (U 0) (D 0) k := fun k => by
    have hk := k.2
    rw [Bool.eq_iff_iff, state_eq_true, h.marks, hb.left_last, hb.right_last, Bool.not_eq_true',
      state_eq_false, Fin.val_rev, Bool.not_eq_false']
    cases D 0 k <;> simp <;> omega
  have hAT : A T = (A 0).image Fin.rev := by
    ext k
    simp only [A, mem_image, h.last, h.zero, Equiv.Perm.one_apply, exists_eq_right]
  have hgT : ∀ a, g a T = (g a.rev 0).rev := orderEmbOfFin_rev (hA 0) (hA T) hAT
  have heT : ∀ a, e a T = !e a.rev 0 := fun a => by
    simp only [e]
    rw [hgT, hrev]
  have hφ : φ T - φ 0 + m = n := by
    have h1 : (m : ℤ) = ∑ r : Fin n, if weight (L 0) (U 0) r = 0 then 1 else 0 := by
      rw [hm, middle, card_filter]
      push_cast
      rfl
    have h2 : (n : ℤ) = ∑ r : Fin n, 1 := by simp
    rw [h1, h2, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [h.last, h.zero, Equiv.Perm.one_apply, hrev]
    have hr := r.2
    by_cases h3 : (r : ℕ) < L 0
    · have h4 : state (L 0) (U 0) (D 0) r = false := state_eq_false.2 ⟨by omega, .inl h3⟩
      simp [h4, h3, ind, weight]
    by_cases h5 : n ≤ r + U 0
    · have h4 : state (L 0) (U 0) (D 0) r = true := state_eq_true.2 (.inl h5)
      simp [h4, h3, h5, ind, weight]
    · simp [h3, h5, weight]
  -- the sum over all steps
  have hsum : φ T - φ 0 + ∑ a, (#{t ∈ range T | e a (t + 1) ≠ e a t} : ℤ) ≤
      #{t ∈ range T | t ∈ B} := by
    have h1 : ∑ a, (#{t ∈ range T | e a (t + 1) ≠ e a t} : ℤ) =
        ∑ t ∈ range T, (#{a | e a (t + 1) ≠ e a t} : ℤ) := by
      simp only [card_filter]
      push_cast
      exact sum_comm
    rw [h1, ← sum_range_sub φ T, ← sum_add_distrib, card_filter]
    push_cast
    exact sum_le_sum fun t ht => step_le h hb (mem_range.1 ht) (hA t) (hA (t + 1)) rfl rfl
  by_cases hcon : ∀ a, #{t ∈ range T | e a (t + 1) ≠ e a t} +
      #{t ∈ range T | e a.rev (t + 1) ≠ e a.rev t} ≠ 0
  · -- every pair of symmetric elements changes its states at least twice
    refine .inl ?_
    have h1 : ∀ a, 2 ≤ #{t ∈ range T | e a (t + 1) ≠ e a t} +
        #{t ∈ range T | e a.rev (t + 1) ≠ e a.rev t} := fun a => by
      have h2 := even_card_changes_iff (e a) T
      have h3 := even_card_changes_iff (e a.rev) T
      rw [heT] at h2 h3
      rw [Fin.rev_rev] at h3
      have h4 : Even #{t ∈ range T | e a (t + 1) ≠ e a t} ↔
          Even #{t ∈ range T | e a.rev (t + 1) ≠ e a.rev t} := by
        rw [h2, h3]
        cases e a 0 <;> cases e a.rev 0 <;> decide
      have h5 := hcon a
      rw [Nat.even_iff, Nat.even_iff] at h4
      omega
    have h2 := sum_le_sum fun a (_ : a ∈ univ) => h1 a
    rw [sum_add_distrib, show ∑ a : Fin m, #{t ∈ range T | e a.rev (t + 1) ≠ e a.rev t} =
      ∑ a, #{t ∈ range T | e a (t + 1) ≠ e a t} from Equiv.sum_comp Fin.revPerm
        fun a => #{t ∈ range T | e a (t + 1) ≠ e a t}, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    have h3 : ((m : ℕ) : ℤ) ≤ ∑ a, (#{t ∈ range T | e a (t + 1) ≠ e a t} : ℤ) := by
      have : m ≤ ∑ a, #{t ∈ range T | e a (t + 1) ≠ e a t} := by omega
      exact_mod_cast this
    omega
  · refine .inr ?_
    push Not at hcon
    obtain ⟨a₀, ha₀⟩ := hcon
    -- the smaller one of the two elements
    obtain ⟨a, ha, h1, h2⟩ : ∃ a : Fin m, a < a.rev ∧
        #{t ∈ range T | e a (t + 1) ≠ e a t} = 0 ∧
        #{t ∈ range T | e a.rev (t + 1) ≠ e a.rev t} = 0 := by
      obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 ha₀
      rcases lt_trichotomy a₀ a₀.rev with h3 | h3 | h3
      · exact ⟨a₀, h3, h1, h2⟩
      · have h4 := heT a₀
        rw [← h3, eq_of_card_changes_eq_zero h1 T le_rfl] at h4
        cases h5 : e a₀ 0 <;> simp [h5] at h4
      · exact ⟨a₀.rev, by rwa [Fin.rev_rev], h2, by rwa [Fin.rev_rev]⟩
    have h3 := eq_of_card_changes_eq_zero h1
    have h4 := eq_of_card_changes_eq_zero h2
    have h5 : e a.rev 0 = !e a 0 := by rw [← h3 T le_rfl, heT, Bool.not_not]
    have h6 : L 0 ≤ g a 0 := by
      have h7 := orderEmbOfFin_mem (A 0) (hA 0) a
      obtain ⟨r, hr, hr'⟩ := mem_image.1 h7
      rw [h.zero, Equiv.Perm.one_apply] at hr'
      have h8 : g a 0 = r := hr'.symm
      by_contra! h9
      rw [h8] at h9
      have h10 := (mem_filter.1 hr).2
      rw [weight, ite_eq_left h9] at h10
      exact one_ne_zero h10
    have hstep : ∀ t < T, ∀ a, (g a (t + 1) = g a t ∨ D (t + 1) = D t) ∧
        (g a (t + 1) : ℕ) ≤ g a t + 1 ∧ (g a t : ℕ) ≤ g a (t + 1) + 1 := fun t ht a => ?_
    · have h7 := hgT a
      have h8 := hgT a.rev
      rw [Fin.rev_rev] at h8
      rw [Fin.ext_iff, Fin.val_rev] at h7 h8
      exact ⟨g a, g a.rev, e a 0, h6, fun t _ => ((A t).orderEmbOfFin (hA t)).strictMono ha, h3,
        fun t ht => (h4 t ht).trans h5, fun t ht => hstep t ht a, fun t ht => hstep t ht a.rev,
        by omega, by omega⟩
    rcases h.step t ht with ⟨h6, -⟩ | ⟨h6, i, j, hij, -, -, h7⟩
    · have h8 : A (t + 1) = A t := by simp only [A, h6]
      have h9 : g a (t + 1) = g a t := by
        simp only [g]
        congr 1
        simp only [h8]
      exact ⟨.inl h9, by rw [h9]; omega⟩
    · refine ⟨.inr h6, ?_⟩
      have h8 : A (t + 1) = (A t).image (Equiv.swap i j) := by
        simp only [A, h7, image_image]
        rfl
      by_cases h10 : i ∈ A t ∧ j ∈ A t
      · have h11 : A (t + 1) = A t := h8.trans (image_swap h10.1 h10.2)
        have h12 : g a (t + 1) = g a t := by
          simp only [g]
          congr 1
          simp only [h11]
        rw [h12]
        omega
      · have h11 : g a (t + 1) = Equiv.swap i j (g a t) :=
          orderEmbOfFin_swap (hA t) (hA (t + 1)) hij h8 h10 a
        rw [h11, Equiv.swap_apply_def]
        split_ifs with h12 h12 <;> (try rw [h12]) <;> omega

/-- **The number of changes in a reversal with marks.** Two sequences of `n` elements each are
reversed by exchanges of neighbours. -/
theorem le_card_of_isMarkedReversal {σ' : ℕ → Equiv.Perm (Fin n)}
    (h : IsMarkedReversal T σ D B) (h' : IsMarkedReversal T σ' (fun t k => !D t k) B) :
    n ≤ #{t ∈ range T | t ∈ B} := by
  -- a counterexample has borders with arbitrarily large sums
  by_contra hn
  have key : ∀ N : ℕ, ∃ (σ σ' : ℕ → Equiv.Perm (Fin n)) (D : ℕ → Fin n → Bool) (L U : ℕ → ℕ),
      IsMarkedReversal T σ D B ∧ IsMarkedReversal T σ' (fun t k => !D t k) B ∧
        IsBorder T D L U ∧ N ≤ ∑ t ∈ range (T + 1), (L t + U t) := by
    intro N
    induction N with
    | zero =>
      refine ⟨σ, σ', D, fun _ => 0, fun _ => 0, h, h', ⟨by simp, fun t _ k h1 h2 => ?_,
        fun t _ k h1 h2 => ?_, rfl, rfl⟩, Nat.zero_le _⟩
      · simp at h2
      · have := k.2
        simp only [max_self, zero_add] at h2
        omega
    | succ N ih =>
      obtain ⟨σ, σ', D, L, U, h, h', hb, hN⟩ := ih
      obtain ⟨g, g', b, hg⟩ := (le_card_or_exists_constant h hb).resolve_left hn
      obtain ⟨L', U', hb', h5, h6⟩ := hg.exists_larger_border hb
      have h7 : N + 1 ≤ ∑ t ∈ range (T + 1), (L' t + U' t) := by
        refine Nat.succ_le_of_lt (hN.trans_lt (sum_lt_sum (fun t ht => ?_) ⟨0, by simp, ?_⟩))
        · exact Nat.add_le_add (h5 t (by simpa [Nat.lt_succ_iff] using ht)).1
            (h5 t (by simpa [Nat.lt_succ_iff] using ht)).2
        · exact Nat.add_lt_add_of_lt_of_le h6 (h5 0 (Nat.zero_le _)).2
      cases b
      · exact ⟨σ, σ', D, L', U', h, h', hb', h7⟩
      · exact ⟨σ', σ, _, L', U', h', by simpa only [Bool.not_not] using h, hb', h7⟩
  obtain ⟨_, _, _, L, U, -, -, hb, hN⟩ := key ((T + 1) * n + 1)
  have h1 := sum_le_sum fun t (ht : t ∈ range (T + 1)) =>
    hb.add_le t (Nat.lt_succ_iff.1 (mem_range.1 ht))
  rw [sum_const, card_range, smul_eq_mul] at h1
  omega

end Main

end TopComb.MarkedReversals
