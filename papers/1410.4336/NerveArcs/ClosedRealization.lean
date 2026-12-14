module

public import NerveArcs.ClosedArcs

/-!
# Realizing finite cycles by closed arcs

A strictly increasing list of representatives in `[0,1)` identifies endpoint-defined
discrete intervals with closed arcs on `ℝ/ℤ`. Their nerves agree because every nonempty
intersection of closed arcs contains an opening endpoint. This is the realization step
in the finite witness reduction for Proposition 9.2 of arXiv:1410.4336.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex
open TopComb.Nerve.Circular

namespace NerveArcs

/-- A discrete cyclic interval described by its two endpoints, with the singleton convention. -/
theorem mem_cyclicInterval_endpoints {m : ℕ} [NeZero m] (a b x : Fin m) :
    x ∈ cyclicInterval m a (b - a).val ↔
      if a ≤ b then a ≤ x ∧ x ≤ b else a ≤ x ∨ x ≤ b := by
  have ha := a.isLt
  have hb := b.isLt
  have hx := x.isLt
  rw [mem_cyclicInterval_iff_val_sub, val_sub_eq, val_sub_eq]
  simp only [Fin.le_def]
  split_ifs <;> omega

/-- A cyclically ordered real grid preserves the membership of endpoint-defined intervals. -/
theorem mem_closedArc_orderedGrid {m : ℕ} [NeZero m]
    (r : Fin m → ℝ) (hr : StrictMono r) (hb : ∀ q, r q ∈ Ico (0 : ℝ) 1)
    (a b x : Fin m) :
    (r x : UnitAddCircle) ∈ closedArc (r a : UnitAddCircle) (r b : UnitAddCircle) ↔
      x ∈ cyclicInterval m a (b - a).val := by
  rw [mem_closedArc_coe_iff (hb a) (hb b) (hb x), mem_cyclicInterval_endpoints]
  simp only [hr.le_iff_le]

/-- The nerve of endpoint-defined intervals agrees with the nerve of their realizations
on any cyclically ordered real grid. -/
theorem closedArcNerve_orderedGrid_eq {ι : Type*} {m : ℕ} [NeZero m]
    (r : Fin m → ℝ) (hr : StrictMono r) (hb : ∀ q, r q ∈ Ico (0 : ℝ) 1)
    (a b : ι → Fin m) :
    closedArcNerve (fun i => (r (a i) : UnitAddCircle)) (fun i => (r (b i) : UnitAddCircle)) =
      discreteNerve a (fun i => (b i - a i).val) := by
  classical
  apply SetLike.ext
  intro σ
  rw [mem_closedArcNerve, mem_discreteNerve]
  constructor
  · rintro ⟨hne, x, hx⟩
    obtain ⟨j, -, hj⟩ := exists_closedArc_start_mem_intersection hne hx
    exact ⟨hne, a j, fun i hi => (mem_closedArc_orderedGrid r hr hb (a i) (b i) (a j)).mp
      (hj i hi)⟩
  · rintro ⟨hne, x, hx⟩
    exact ⟨hne, (r x : UnitAddCircle), fun i hi =>
      (mem_closedArc_orderedGrid r hr hb (a i) (b i) x).mpr (hx i hi)⟩

/-- The point `i/m` of the circle of circumference one. -/
def cyclePoint (m : ℕ) [NeZero m] (i : Fin m) : UnitAddCircle :=
  ((i.val / m : ℝ) : UnitAddCircle)

theorem cyclePoint_lift_mem {m : ℕ} [NeZero m] (i : Fin m) :
    (i.val / m : ℝ) ∈ Ico (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact ⟨by positivity, (div_lt_one hm).mpr (by exact_mod_cast i.isLt)⟩

theorem cyclePoint_lift_strictMono (m : ℕ) [NeZero m] :
    StrictMono (fun i : Fin m => (i.val / m : ℝ)) := by
  intro i j hij
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast NeZero.pos m)).mpr
    (by exact_mod_cast hij)

theorem cyclePoint_injective (m : ℕ) [NeZero m] : Function.Injective (cyclePoint m) := by
  intro i j hij
  apply (cyclePoint_lift_strictMono m).injective
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using cyclePoint_lift_mem i) (by simpa using cyclePoint_lift_mem j)).mp hij

theorem mem_closedArc_cyclePoint {m : ℕ} [NeZero m] (a b x : Fin m) :
    cyclePoint m x ∈ closedArc (cyclePoint m a) (cyclePoint m b) ↔
      x ∈ cyclicInterval m a (b - a).val :=
  mem_closedArc_orderedGrid _ (cyclePoint_lift_strictMono m) cyclePoint_lift_mem a b x

/-- Equally spaced representatives realize the nerve of a finite family of discrete intervals. -/
theorem closedArcNerve_grid_eq {ι : Type*} {m : ℕ} [NeZero m] (a b : ι → Fin m) :
    closedArcNerve (fun i => cyclePoint m (a i)) (fun i => cyclePoint m (b i)) =
      discreteNerve a (fun i => (b i - a i).val) :=
  closedArcNerve_orderedGrid_eq _ (cyclePoint_lift_strictMono m) cyclePoint_lift_mem a b

end NerveArcs
