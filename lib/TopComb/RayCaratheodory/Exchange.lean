module

public import TopComb.Convex.VeryColorfulCaratheodory

@[expose] public section

/-!
# A complementary exchange

Given a positive basis expansion and alternatives to its vectors, either
an exchange covers zero with the extra point or the same vector admits
a nonnegative expansion using at least one of the alternatives. This is
the exchange used both for descent and for finding a second simplex.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A nonzero nonnegative dependence gives a convex combination for zero. -/
lemma hull_zero {u : κ → ℝ} {b : κ → E} {T : Set E}
    (pos : ∀ i, 0 ≤ u i) (tot : 0 < ∑ i, u i) (sum : ∑ i, u i • b i = 0)
    (mem : ∀ i, b i ∈ T) : (0 : E) ∈ convexHull ℝ T := by
  let D := ∑ i, u i
  have h := (convex_convexHull ℝ T).sum_mem (t := univ) (w := fun i => u i / D) (z := b)
    (fun i _ => div_nonneg (pos i) tot.le) (by rw [← sum_div]; exact div_self tot.ne')
    (fun i _ => subset_convexHull ℝ T (mem i))
  simpa only [div_eq_inv_mul, mul_smul, ← smul_sum, sum, smul_zero] using h

lemma hull_insert {u : κ → ℝ} {r : ℝ} {g : κ → E} {a : E} (pos : ∀ i, 0 ≤ u i)
    (hr : 0 ≤ r) (tot : 0 < r + ∑ i, u i) (sum : ∑ i, u i • g i + r • a = 0) :
    (0 : E) ∈ convexHull ℝ (insert a (Set.range g)) := by
  apply hull_zero (u := fun o : Option κ => o.elim r u) (b := fun o => o.elim a g)
  · rintro (_ | i)
    · exact hr
    · exact pos i
  · simpa [Fintype.sum_option] using tot
  · simpa [Fintype.sum_option, add_comm] using sum
  · rintro (_ | i)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨i, rfl⟩

/-- The two outcomes of the complementary exchange. -/
theorem exchange (B : Basis κ ℝ E) {l : κ → ℝ}
    (hl : ∀ i, 0 < l i) (w : κ → E) (a : E) :
    ∃ g : κ → E, (∀ i, g i = B i ∨ g i = w i) ∧
      ((0 : E) ∈ convexHull ℝ (insert a (Set.range g)) ∨
        ∃ u : κ → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i • g i = ∑ i, l i • B i) ∧
          ∃ i, 0 < u i ∧ g i = w i) := by
  obtain ⟨r, τ, s, t, hr, hτ, hs, ht, one, cancel, dis, eq⟩ :=
    VeryColorful.exists_complementary B hl w a
  let g (i) := if 0 < s i then w i else B i
  have sums : ∑ i, (s i + t i) • g i = ∑ i, t i • B i + ∑ i, s i • w i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 < s i
    · simp [g, h, (mul_eq_zero.mp (dis i)).resolve_left h.ne']
    · simp [g, le_antisymm (not_lt.mp h) (hs i)]
  refine ⟨g, fun i => by unfold g; split <;> simp, ?_⟩
  rcases hτ.eq_or_lt with z | pos
  · left
    refine hull_insert (u := fun i => s i + t i) (fun i => add_nonneg (hs i) (ht i)) hr ?_ ?_
    · rw [sum_add_distrib, ← add_assoc, one]
      exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => ht i)
    · rw [sums, eq, ← z, zero_smul]
  right
  have r0 := (mul_eq_zero.mp cancel).resolve_right pos.ne'
  rw [r0, zero_smul, add_zero, ← sums] at eq
  rw [r0, zero_add] at one
  obtain ⟨i, h⟩ : ∃ i, 0 < s i := by
    by_contra! all
    exact zero_lt_one.not_ge (one ▸ (sum_nonpos fun i _ => all i : ∑ i, s i ≤ 0))
  refine ⟨fun i => (s i + t i) / τ,
    fun i => div_nonneg (add_nonneg (hs i) (ht i)) hτ, ?_, i,
    div_pos (add_pos_of_pos_of_nonneg h (ht i)) pos, ite_eq_left h⟩
  simp only [div_eq_inv_mul, mul_smul, ← smul_sum, eq, inv_smul_smul₀ pos.ne']

end TopComb.RayCaratheodory
