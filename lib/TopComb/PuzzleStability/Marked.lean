module

public import TopComb.PuzzleStability.Rightmost

/-!
# Homotopy equivalence of the marked spaces

The equivalence in Proposition 2.12 has the inclusion as forward map.
Both homotopies are restrictions of the unmarked ones.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

/-- Continuous ranks restricted to the ordered locus. -/
def markedPack (hw : n ≤ w) (hh : n ≤ h) : C(MarkedPoints l,MarkedBoard l w h) where
  toFun p := ⟨pack hw hh p.val,motion_marked l 0 p.val p.property⟩
  continuous_toFun := ((pack hw hh).continuous.comp continuous_subtype_val).subtype_mk _

/-- Proposition 2.12, with a possibly empty list of rightmost labels. -/
def markedEquiv (hw : n ≤ w) (hh : n ≤ h) : MarkedBoard l w h ≃ₕ MarkedPoints l where
  toFun := marked l w h
  invFun := markedPack l hw hh
  left_inv := ⟨{
    toFun := fun ⟨t,p⟩ =>
      ⟨⟨_,motion_square hw hh p.val t⟩,motion_marked l t (inclusion n w h p.val) p.property⟩
    continuous_toFun := ((motion_continuous.comp
      (continuous_fst.prodMk ((inclusion n w h).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun p => Subtype.ext (Subtype.ext (motion_one (inclusion n w h p.val))) }⟩
  right_inv := ⟨{
    toFun := fun ⟨t,p⟩ => ⟨⟨_,motion_point t p.val⟩,motion_marked l t p.val p.property⟩
    continuous_toFun := ((motion_continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
        _).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun p => Subtype.ext (Subtype.ext (motion_one p.val)) }⟩

/-- A choice of rightmost labels cannot exceed the height of the board. -/
theorem height_le (p : MarkedBoard l w h) : m ≤ h := by
  by_cases hm : m = 0
  · omega
  let y := fun i => (p.val.val (l i)).2
  have step (i j : Fin m) (hij : i < j) : 1 ≤ y i - y j := by
    have hgap := p.val.property.2 (l i) (l j) (l.injective.ne hij.ne)
    have hx := le_antisymm (p.property.1 j (l i)) (p.property.1 i (l j))
    rw [gap,hx,sub_self,abs_zero,max_eq_right (abs_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr (p.property.2 i j hij).le)] at hgap
    exact hgap
  have upper (i : Fin m) : y i ≤ -(1/2) - i.val := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => simpa using (p.val.property.1 (l ⟨0,hi⟩)).2.2
    | succ k ih =>
      specialize ih (by omega)
      have hu := step ⟨k,by omega⟩ ⟨k+1,hi⟩ (Nat.lt_succ_self k)
      simp only [Nat.cast_add,Nat.cast_one]
      linarith
  let j : Fin m := ⟨m-1,by omega⟩
  have hl : -(h:ℝ)+1/2 ≤ y j := (p.val.property.1 (l j)).2.1
  have he : (j.val : ℝ)+1 = m := by exact_mod_cast (show j.val + 1 = m by change m-1+1 = m; omega)
  exact_mod_cast (show (m:ℝ) ≤ h by linarith [upper j])

end TopComb.PuzzleStability
