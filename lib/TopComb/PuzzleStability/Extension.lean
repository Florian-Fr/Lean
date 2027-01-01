module

public import TopComb.PuzzleStability.FreeLabels

/-!
# Continuous section after forgetting marked labels

The disjointness inequalities are strict on insertion. The linear
homotopy preserves these inequalities away from its endpoint.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

theorem extend_right (p : Points (n-m)) : Rightmost l (extend l p) := by
  constructor
  · intro i j
    rw [extend_mark]
    rcases labels l j with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [extend_mark]
    rw [extend_free]
    exact (line_above p k).le
  intro i j hij
  rw [extend_mark,extend_mark]
  exact neg_lt_neg (by exact_mod_cast hij : (i.val:ℝ) < j.val)

theorem extend_continuous : Continuous (extend l) := by
  apply continuous_pi
  intro i
  rcases labels l i with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp only [extend_mark]
    unfold rightLine
    refine Continuous.prodMk (continuous_const.add (continuous_finsetSum _ (fun i _ => ?_)))
      continuous_const
    exact (((continuous_apply i).comp continuous_subtype_val).fst).pow 2
  simp only [extend_free]
  exact (continuous_apply j).comp continuous_subtype_val

/-- Place the marked labels in descending order to the right. -/
def insertMarks : C(Points (n-m),MarkedPoints l) where
  toFun p := ⟨⟨_,extend_injective l p⟩,extend_right l p⟩
  continuous_toFun := ((extend_continuous l).subtype_mk _).subtype_mk _

theorem forget_insert (p : Points (n-m)) : forget l (insertMarks l p) = p :=
  Subtype.ext (funext (extend_free l p))

theorem blend_strict (t : I) {u v x y : ℝ} (ha : u < v) (hb : x < y) :
    blend t u x < blend t v y := by
  by_cases h : t.val = 1
  · simpa [blend,h] using hb
  unfold blend
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha
    (sub_pos.mpr (lt_of_le_of_ne t.property.2 h))) (mul_le_mul_of_nonneg_left hb.le t.property.1)

/-- A homotopy fixing all unmarked points. -/
def shift (p : MarkedPoints l) (t : I) :=
  segment t (extend l (forget l p)) p.val.val

theorem shift_right (p : MarkedPoints l) (t : I) : Rightmost l (shift l p t) := by
  have hu := extend_right l (forget l p)
  constructor
  · intro i j
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.1 i j) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (p.property.1 i j) t.property.1)
  exact fun i j hij => blend_strict t (hu.2 i j hij) (p.property.2 i j hij)

theorem shift_free (p : MarkedPoints l) (t : I) (i : Fin (n-m)) :
    shift l p t (remainder l i).val = p.val.val (remainder l i).val := by
  simp only [shift,segment,extend_free,forget,ContinuousMap.coe_mk,blend]
  ext <;> dsimp <;> ring

theorem apart (p : MarkedPoints l) (t : I) (ht : t.val ≠ 1) (i : Fin (n-m)) (j : Fin m) :
    shift l p t (remainder l i).val ≠ shift l p t (l j) := by
  intro he
  have heq := congrArg Prod.fst he
  simp only [shift,segment,extend_free,extend_mark,blend] at heq
  have hc := mul_lt_mul_of_pos_left (line_above (forget l p) i)
    (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht))
  exact (add_lt_add_of_lt_of_le hc
    (mul_le_mul_of_nonneg_left (p.property.1 j (remainder l i).val) t.property.1)).ne heq

end TopComb.PuzzleStability
