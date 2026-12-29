module

public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
public import TopComb.Combinatorics.MarkedReversalChanges

/-!
# Balanced exchanges in the reversal of a two-colored sequence

A sequence of `n` red and `n` blue elements is reversed by exchanges of neighbours, one pair in each
step, such that every pair is exchanged once. An exchange of a red and a blue element is balanced if
the numbers of the red and of the blue elements in front of the two elements are equal. Then there
are at least `n` balanced exchanges.

The mark of the position `k` in the sequence of the red elements says whether the red element number
`k` precedes the blue element number `k`. This mark changes only by an exchange of these two
elements, and this exchange is balanced. For the sequence of the blue elements the marks are the
opposite ones. So the result follows from the bound for the number of changes of marks
(`TopComb.MarkedReversals.le_card_of_isMarkedReversal`).

The elements are the pairs `(c, r)` of a color `c` and a number `r`, and their order at the time `t`
is given by heights `h t (c, r)`.

## Main definitions

* `TopComb.MarkedReversals.IsReversal T h a b`: in the step `t` the elements `a t` and `b t` are
  exchanged.
* `TopComb.MarkedReversals.numBelow h c t u`: the number of the elements of the color `c` below `u`.

## Main results

* `TopComb.MarkedReversals.IsReversal.le_card_balanced`: **at least `n` balanced exchanges**.

## References

* J. Pach, R. Pinchasi, *On the number of balanced lines*, Discrete Comput. Geom. 25 (2001),
  611–628.
* D. Orden, P. Ramos, G. Salazar, *Balanced lines in two-coloured point sets*, arXiv:0905.3380.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.MarkedReversals

variable {n T : ℕ} {h : ℕ → Bool × Fin n → ℝ} {a b : ℕ → Bool × Fin n}

/-- **The reversal of a sequence of two colors.** At the time `t` the elements have different
heights `h t u`. At first the elements of each color are in the order of their numbers, and at the
time `T` the order is reversed. In the step from `t` to `t + 1` only the order of `a t` and `b t`
changes, which were in this order at first. -/
structure IsReversal (T : ℕ) (h : ℕ → Bool × Fin n → ℝ) (a b : ℕ → Bool × Fin n) : Prop where
  injective : ∀ t, Function.Injective (h t)
  strictMono : ∀ c, StrictMono fun r => h 0 (c, r)
  last : ∀ u v, h T u < h T v ↔ h 0 v < h 0 u
  first_lt : ∀ t < T, h 0 (a t) < h 0 (b t)
  lt : ∀ t < T, h t (a t) < h t (b t)
  succ_lt : ∀ t < T, h (t + 1) (b t) < h (t + 1) (a t)
  step : ∀ t < T, ∀ u v, ¬ (u = a t ∧ v = b t) → ¬ (u = b t ∧ v = a t) →
    (h (t + 1) u < h (t + 1) v ↔ h t u < h t v)

/-- The number of the elements of the color `c` below the element `u` at the time `t`. -/
def numBelow (h : ℕ → Bool × Fin n → ℝ) (c : Bool) (t : ℕ) (u : Bool × Fin n) : ℕ :=
  #{r | h t (c, r) < h t u}

section Step

variable (H : IsReversal T h a b) {t : ℕ} (ht : t < T) (c : Bool)
include H ht

private theorem ne_of_step : a t ≠ b t := fun h' => (H.lt t ht).ne (congrArg _ h')

private theorem numBelow_succ_of_ne {u : Bool × Fin n} (h1 : u ≠ a t) (h2 : u ≠ b t) :
    numBelow h c (t + 1) u = numBelow h c t u := by
  exact congrArg card (filter_congr fun r _ =>
    H.step t ht _ _ (fun h' => h2 h'.2) fun h' => h1 h'.2)

/-- No element is between the two elements that are exchanged. -/
private theorem lt_iff_of_ne {u : Bool × Fin n} (h1 : u ≠ a t) (h2 : u ≠ b t) :
    h t u < h t (b t) ↔ h t u < h t (a t) := by
  refine ⟨fun h3 => ?_, fun h3 => h3.trans (H.lt t ht)⟩
  by_contra h4
  have h5 : h t (a t) < h t u := (not_lt.1 h4).lt_of_ne ((H.injective t).ne h1.symm)
  have h6 := (H.step t ht _ _ (fun h' => h2 h'.2) fun h' => h1 h'.2).2 h5
  have h7 := (H.step t ht _ _ (fun h' => h1 h'.1) fun h' => h2 h'.1).2 h3
  exact (h6.trans h7).asymm (H.succ_lt t ht)

omit H ht in
/-- One more element of the color of `w` is below `u'` than below `u`. -/
private theorem numBelow_eq_add {t t' : ℕ} {u u' w : Bool × Fin n} (h1 : ¬ h t w < h t u)
    (h2 : h t' w < h t' u') (h3 : ∀ v ≠ w, h t' v < h t' u' ↔ h t v < h t u) :
    numBelow h c t' u' = numBelow h c t u + if w.1 = c then 1 else 0 := by
  unfold numBelow
  split_ifs with hc
  · rw [← card_insert_of_notMem (a := w.2) (by simpa [← hc] using h1)]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hr : r = w.2
    · subst hr
      simp [← hc, h2]
    · rw [h3 _ fun h' => hr (congrArg Prod.snd h')]
      simp [hr]
  · refine congrArg card (filter_congr fun r _ => h3 _ fun h' => hc ?_)
    rw [← h']

private theorem numBelow_succ_left :
    numBelow h c (t + 1) (a t) = numBelow h c t (a t) + if (b t).1 = c then 1 else 0 := by
  refine numBelow_eq_add c (H.lt t ht).asymm (H.succ_lt t ht) fun v hv => ?_
  by_cases h1 : v = a t
  · simp [h1]
  · exact H.step t ht _ _ (fun h' => h1 h'.1) fun h' => hv h'.1

private theorem numBelow_right :
    numBelow h c t (b t) = numBelow h c t (a t) + if (a t).1 = c then 1 else 0 := by
  refine numBelow_eq_add c (lt_irrefl _) (H.lt t ht) fun v hv => ?_
  by_cases h1 : v = b t
  · simp [h1, (H.lt t ht).asymm]
  · exact lt_iff_of_ne H ht hv h1

private theorem numBelow_succ_right : numBelow h c (t + 1) (b t) = numBelow h c t (a t) := by
  refine congrArg card (filter_congr fun r _ => ?_)
  by_cases h1 : (c, r) = a t
  · simp [h1, (H.succ_lt t ht).asymm]
  by_cases h2 : (c, r) = b t
  · simp [h2, (H.lt t ht).asymm]
  rw [H.step t ht _ _ (fun h' => h1 h'.1) fun h' => h2 h'.1, lt_iff_of_ne H ht h1 h2]

end Step

section Positions

variable (hinj : ∀ t, Function.Injective (h t))

/-- The number of the elements of a color below an element of this color is less than `n`. -/
theorem numBelow_lt (h : ℕ → Bool × Fin n → ℝ) (c : Bool) (t : ℕ) (r : Fin n) :
    numBelow h c t (c, r) < n := by
  have h1 : ({s | h t (c, s) < h t (c, r)} : Finset (Fin n)) ⊂ univ :=
    filter_ssubset.2 ⟨r, mem_univ _, lt_irrefl _⟩
  simpa [numBelow] using card_lt_card h1

theorem numBelow_strictMono {c : Bool} {t : ℕ} {r : Fin n} {u : Bool × Fin n}
    (hr : h t (c, r) < h t u) : numBelow h c t (c, r) < numBelow h c t u :=
  card_lt_card ⟨fun _ hs => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2.trans hr⟩,
    fun h' => lt_irrefl _ (mem_filter.1 (h' (mem_filter.2 ⟨mem_univ r, hr⟩))).2⟩

include hinj in
/-- Different elements of a color have different numbers of elements of this color below them. -/
theorem numBelow_injective (c : Bool) (t : ℕ) :
    Function.Injective fun r => (⟨numBelow h c t (c, r), numBelow_lt h c t r⟩ : Fin n) := by
  intro r s hrs
  have h1 := congrArg Fin.val hrs
  by_contra hne
  rcases ((hinj t).ne (a₁ := (c, r)) (a₂ := (c, s))
    fun h' => hne (congrArg Prod.snd h')).lt_or_gt with h2 | h2
  · exact (numBelow_strictMono h2).ne h1
  · exact (numBelow_strictMono h2).ne' h1

/-- The position of an element among the elements of its color. -/
def position (hinj : ∀ t, Function.Injective (h t)) (c : Bool) (t : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (numBelow_injective hinj c t))

theorem position_apply (c : Bool) (t : ℕ) (r : Fin n) :
    (position hinj c t r : ℕ) = numBelow h c t (c, r) := rfl

/-- The mark of the position `k` for the color `c`: whether the element number `k` of the color `c`
is below the element number `k` of the other color. -/
def mark (hinj : ∀ t, Function.Injective (h t)) (c : Bool) (t : ℕ) (k : Fin n) : Bool :=
  decide (numBelow h (!c) t (c, (position hinj c t).symm k) ≤ k)

theorem mark_position (c : Bool) (t : ℕ) (r : Fin n) :
    mark hinj c t (position hinj c t r) =
      decide (numBelow h (!c) t (c, r) ≤ numBelow h c t (c, r)) := by
  rw [mark, Equiv.symm_apply_apply, position_apply]

private theorem mark_of_lt {c : Bool} {t : ℕ} {k : Fin n}
    (hlt : h t (c, (position hinj c t).symm k) < h t (!c, (position hinj (!c) t).symm k)) :
    mark hinj c t k = true ∧ mark hinj (!c) t k = false := by
  have h1 : ∀ c, numBelow h c t (c, (position hinj c t).symm k) = k := fun c => by
    rw [← position_apply hinj, Equiv.apply_symm_apply]
  have h2 := numBelow_strictMono hlt
  rw [h1] at h2
  simp only [mark, decide_eq_true_eq, decide_eq_false_iff_not, not_le, Bool.not_not]
  refine ⟨?_, h2⟩
  conv_rhs => rw [← h1 (!c)]
  exact card_le_card fun _ hs => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2.trans hlt⟩

theorem mark_not (c : Bool) (t : ℕ) (k : Fin n) : mark hinj (!c) t k = !mark hinj c t k := by
  have hne : h t (c, (position hinj c t).symm k) ≠ h t (!c, (position hinj (!c) t).symm k) :=
    (hinj t).ne fun h' => by simpa using congrArg Prod.fst h'
  rcases hne.lt_or_gt with h1 | h1
  · obtain ⟨h2, h3⟩ := mark_of_lt hinj h1
    rw [h2, h3, Bool.not_true]
  · obtain ⟨h2, h3⟩ := mark_of_lt hinj (c := !c) (by rwa [Bool.not_not])
    rw [Bool.not_not] at h3
    rw [h2, h3, Bool.not_false]

end Positions

/-- The times of the balanced exchanges: the two elements have different colors, and the numbers of
the elements of the two colors below them are equal. -/
def balancedTimes (T : ℕ) (h : ℕ → Bool × Fin n → ℝ) (a b : ℕ → Bool × Fin n) : Finset ℕ :=
  {t ∈ range T | (a t).1 ≠ (b t).1 ∧ numBelow h true t (a t) = numBelow h false t (a t)}

private theorem numBelow_eq_of_not {c : Bool} {t : ℕ} {u : Bool × Fin n}
    (h' : numBelow h (!c) t u = numBelow h c t u) :
    numBelow h true t u = numBelow h false t u := by
  cases c
  · exact h'
  · exact h'.symm

/-- If only one element of a color changes the number of the elements of the other color below it,
then the positions do not change, and at most one mark changes. -/
private theorem one_mark {c : Bool} {t : ℕ} {B : Finset ℕ} {σ : ℕ → Equiv.Perm (Fin n)}
    {D : ℕ → Fin n → Bool} (hpos : ∀ t r, (σ t r : ℕ) = numBelow h c t (c, r))
    (hmark : ∀ t r, D t (σ t r) = decide (numBelow h (!c) t (c, r) ≤ numBelow h c t (c, r)))
    (r₀ : Fin n) (h1 : ∀ r ≠ r₀, ∀ c', numBelow h c' (t + 1) (c, r) = numBelow h c' t (c, r))
    (h2 : numBelow h c (t + 1) (c, r₀) = numBelow h c t (c, r₀))
    (h3 : decide (numBelow h (!c) (t + 1) (c, r₀) ≤ numBelow h c (t + 1) (c, r₀)) ≠
      decide (numBelow h (!c) t (c, r₀) ≤ numBelow h c t (c, r₀)) → t ∈ B) :
    σ (t + 1) = σ t ∧
      (D (t + 1) = D t ∨ t ∈ B ∧ ∃ k₀, ∀ k ≠ k₀, D (t + 1) k = D t k) := by
  have h4 : σ (t + 1) = σ t := Equiv.ext fun r => Fin.ext <| by
    rw [hpos, hpos]
    by_cases h5 : r = r₀
    · rw [h5, h2]
    · exact h1 r h5 c
  have h5 : ∀ k ≠ σ t r₀, D (t + 1) k = D t k := fun k hk => by
    obtain ⟨r, rfl⟩ := (σ t).surjective k
    have h6 := hmark (t + 1) r
    rw [h1 r fun h' => hk (h' ▸ rfl), h1 r fun h' => hk (h' ▸ rfl), ← hmark, h4] at h6
    exact h6
  refine ⟨h4, or_iff_not_imp_left.2 fun h6 => ⟨h3 fun h7 => h6 ?_, _, h5⟩⟩
  rw [← hmark, ← hmark, h4] at h7
  funext k
  by_cases h8 : k = σ t r₀
  · rw [h8, h7]
  · exact h5 k h8

/-- **The marks in the reversal of a two-colored sequence.** -/
theorem IsReversal.isMarkedReversal (H : IsReversal T h a b) (c : Bool) :
    IsMarkedReversal T (position H.injective c) (mark H.injective c) (balancedTimes T h a b) := by
  have h0 : position H.injective c 0 = 1 := by
    ext r
    rw [position_apply, Equiv.Perm.one_apply, numBelow]
    simp only [(H.strictMono c).lt_iff_lt]
    rw [filter_gt_eq_Iio, Fin.card_Iio]
  have hT : ∀ r, position H.injective c T r = r.rev := fun r => by
    ext
    rw [position_apply, numBelow, Fin.val_rev]
    simp only [H.last, (H.strictMono c).lt_iff_lt]
    rw [filter_lt_eq_Ioi, Fin.card_Ioi, Nat.sub_sub, Nat.add_comm 1]
  refine ⟨h0, hT, fun k => ?_, fun t ht => ?_⟩
  · have h1 : numBelow h (!c) T (c, k) + numBelow h (!c) 0 (c, k) = n := by
      unfold numBelow
      simp only [H.last]
      rw [← card_union_of_disjoint (disjoint_filter.2 fun r _ h1 h2 => h1.asymm h2), ← filter_or,
        filter_true_of_mem fun r _ => ?_, card_univ, Fintype.card_fin]
      exact ((H.injective 0).ne fun h' => by simpa using congrArg Prod.fst h').lt_or_gt
    have h2 := mark_position H.injective c T k
    have h3 := mark_position H.injective c 0 k
    rw [hT, ← position_apply H.injective, hT, Fin.val_rev] at h2
    rw [← position_apply H.injective, h0, Equiv.Perm.one_apply] at h3
    rw [h2, h3, ← decide_not, decide_eq_decide]
    omega
  · have hab := ne_of_step H ht
    have hu := fun u h1 h2 c => numBelow_succ_of_ne H ht c (u := u) h1 h2
    have hal := fun c => numBelow_succ_left H ht c
    have hbt := fun c => numBelow_right H ht c
    have hbl := fun c => numBelow_succ_right H ht c
    have hmark : ∀ t, ∀ r, mark H.injective c t (position H.injective c t r) =
      decide (numBelow h (!c) t (c, r) ≤ numBelow h c t (c, r)) := mark_position H.injective c
    have hpos : ∀ t r, (position H.injective c t r : ℕ) = numBelow h c t (c, r) :=
      position_apply H.injective c
    have hbal : (a t).1 ≠ (b t).1 → numBelow h (!c) t (a t) = numBelow h c t (a t) →
        t ∈ balancedTimes T h a b := fun h1 h2 =>
      mem_filter.2 ⟨mem_range.2 ht, h1, numBelow_eq_of_not h2⟩
    have hfirst := H.first_lt t ht
    generalize a t = u at *
    generalize b t = v at *
    generalize position H.injective c = σ at *
    generalize mark H.injective c = D at *
    obtain ⟨c₁, r₁⟩ := u
    obtain ⟨c₂, r₂⟩ := v
    dsimp only at hal hbt hbl hbal
    have hal1 := hal c
    have hal2 := hal (!c)
    have hbt1 := hbt c
    have hbt2 := hbt (!c)
    have hbl1 := hbl c
    have hbl2 := hbl (!c)
    have hall : ∀ t (P : Fin n → Prop), (∀ r, P (σ t r)) → ∀ k, P k := fun t P hP k => by
      simpa using hP ((σ t).symm k)
    by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
    · -- two elements of the color are exchanged
      subst h1 h2
      simp only [ite_true, Bool.eq_not_self, ite_false, add_zero] at hal1 hal2 hbt1 hbt2
      have h12 : r₁ < r₂ := (H.strictMono _).lt_iff_lt.1 hfirst
      have hother : ∀ r, r ≠ r₁ → r ≠ r₂ → ∀ c', numBelow h c' (t + 1) (c₂, r) =
          numBelow h c' t (c₂, r) := fun r h3 h4 => hu _ (by simpa using h3) (by simpa using h4)
      have hs1 : σ (t + 1) r₁ = σ t r₂ := Fin.ext (by rw [hpos, hpos, hal1, hbt1])
      have hs2 : σ (t + 1) r₂ = σ t r₁ := Fin.ext (by rw [hpos, hpos, hbl1])
      have hs3 : ∀ r, r ≠ r₁ → r ≠ r₂ → σ (t + 1) r = σ t r := fun r h3 h4 =>
        Fin.ext (by rw [hpos, hpos, hother r h3 h4])
      refine .inr ⟨funext (hall (t + 1) _ fun r => ?_), σ t r₁, σ t r₂, by rw [hpos, hpos, hbt1],
        by simpa using h12, ?_, Equiv.ext fun r => ?_⟩
      · by_cases h3 : r = r₁
        · subst h3
          rw [hmark, hs1, hmark, hal1, hal2, hbt1, hbt2]
        by_cases h4 : r = r₂
        · subst h4
          rw [hmark, hs2, hmark, hbl1, hbl2]
        rw [hmark, hs3 r h3 h4, hmark, hother r h3 h4, hother r h3 h4]
      · rw [hmark, hmark, hbt1, hbt2, decide_eq_true_eq, decide_eq_true_eq]
        omega
      · rw [Equiv.Perm.mul_apply]
        by_cases h3 : r = r₁
        · rw [h3, hs1, Equiv.swap_apply_left]
        by_cases h4 : r = r₂
        · rw [h4, hs2, Equiv.swap_apply_right]
        rw [hs3 r h3 h4, Equiv.swap_apply_of_ne_of_ne ((σ t).injective.ne h3)
          ((σ t).injective.ne h4)]
    · -- the lower element has the color
      subst h1
      have h3 : c₂ = !c₁ := by
        revert h2
        cases c₁ <;> cases c₂ <;> simp
      subst h3
      simp only [ite_true, Bool.not_eq_self, ite_false, add_zero] at hal1 hal2
      refine .inl (one_mark (σ := σ) (D := D) hpos hmark r₁ (fun r h3 => ?_) hal1 fun h3 => ?_)
      · exact hu _ (by simpa using h3) (by simp)
      · refine hbal (by simp) ?_
        rw [hal1, hal2] at h3
        by_contra h4
        exact h3 (decide_eq_decide.2 (by omega))
    · -- the upper element has the color
      subst h2
      have h3 : c₁ = !c₂ := by
        revert h1
        cases c₁ <;> cases c₂ <;> simp
      subst h3
      simp only [ite_true, Bool.not_eq_self, ite_false, add_zero] at hbt1 hbt2
      refine .inl (one_mark (σ := σ) (D := D) hpos hmark r₂ (fun r h3 => ?_)
        (hbl1.trans hbt1.symm) fun h3 => ?_)
      · exact hu _ (by simp) (by simpa using h3)
      · refine hbal (by simp) ?_
        rw [hbl1, hbl2, hbt1, hbt2] at h3
        by_contra h4
        exact h3 (decide_eq_decide.2 (by omega))
    · -- two elements of the other color are exchanged
      have h3 : ∀ r c', numBelow h c' (t + 1) (c, r) = numBelow h c' t (c, r) := fun r =>
        hu _ (fun h' => h1 (congrArg Prod.fst h').symm) fun h' => h2 (congrArg Prod.fst h').symm
      have h4 : σ (t + 1) = σ t := Equiv.ext fun r => Fin.ext (by rw [hpos, hpos, h3])
      refine .inl ⟨h4, .inl (funext (hall (t + 1) _ fun r => ?_))⟩
      rw [hmark, h4, hmark, h3, h3]

/-- **At least `n` balanced exchanges** in the reversal of a sequence of `n` red and `n` blue
elements (J. Pach, R. Pinchasi). -/
theorem IsReversal.le_card_balanced (H : IsReversal T h a b) :
    n ≤ #(balancedTimes T h a b) := by
  have h1 := H.isMarkedReversal false
  have h2 := H.isMarkedReversal true
  have h3 : mark H.injective true = fun t k => !mark H.injective false t k :=
    funext fun t => funext fun k => mark_not H.injective false t k
  rw [h3] at h2
  refine (le_card_of_isMarkedReversal h1 h2).trans (card_le_card fun t ht => (mem_filter.1 ht).2)

end TopComb.MarkedReversals
