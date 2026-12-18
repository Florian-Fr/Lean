module

public import GeodesicComplexity.OctaOptimal
public import GeodesicComplexity.OctaPolynomial
public import GeodesicComplexity.OctaConcat
public import GeodesicComplexity.OctaSegments

@[expose] public section

/-!
# Five planning domains on the regular octahedron

For the upper bound of Theorem 1.1 of arXiv:2508.19362, on any set with fixed coordinate
signs and fixed comparisons of the developed distances one order minimizes throughout.
Lift the successive crossings of the triangle to the corresponding faces and parametrize
the resulting shortest broken line at constant speed. The five polynomial strata suffice
because the signs and comparisons are locally constant on each of them.
-/

noncomputable section

namespace GeodesicComplexity
namespace Octahedron

/-- A zero coordinate belongs to both closed half-spaces. -/
private def half (b : Bool) (z : ℝ) : Prop := if b then z ≤ 0 else 0 ≤ z

private lemma half_mul {b : Bool} {v w : ℝ} (h : half b v) (k : half b w) : 0 ≤ v * w := by
  cases b
  · exact mul_nonneg h k
  · exact mul_nonneg_of_nonpos_of_nonpos h k

/-- The current face differs from the last one in precisely the remaining signs. -/
private def side (s : Fin 3 → Bool) (l : List (Fin 3)) (i : Fin 3) : Bool :=
  if i ∈ l then !(s i) else s i

private lemma chain_of_order {T : Type*} [TopologicalSpace T] (l : List (Fin 3))
    (hn : l.Nodup) (s : Fin 3 → Bool) (x y : T → Surface)
    (cx : Continuous x) (cy : Continuous y)
    (hx : ∀ t j, half (side s l j) (pos (x t) j)) (hy : ∀ t j, half (s j) (pos (y t) j))
    (hp : ∀ t, ∀ j ∈ l, 0 < fold (y t) j) :
    Chain y x (fun t => cost l (x t, y t)) := by
  induction l generalizing x with
  | nil =>
    have hs (t : T) (j : Fin 3) : 0 ≤ pos (x t) j * pos (y t) j :=
      half_mul (by simpa [side] using hx t j) (hy t j)
    have he : (fun t => cost [] (x t, y t)) = fun t => dist (x t) (y t) + 0 := by
      funext t
      rw [dist_fold_same _ _ (hs t), add_zero]
      rfl
    rw [he]
    exact Chain.cons cx hs (Chain.nil cy)
  | cons i l ih =>
    let u (t : T) := firstCross i l (fold (x t)) (fold (y t))
    have spec (t : T) := firstCross_spec hn (fold_nonneg (x t)) (fold_nonneg (y t))
      (hp t) ((sum_fold _).trans (sum_fold _).symm)
    have cu : Continuous u := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (continuousAt_firstCross hn (fold_nonneg (x t)) (fold_nonneg (y t))
        (hp t)).comp (x := t) (f := fun t => (fold (x t), fold (y t)))
          (((continuous_fold.comp cx).prodMk (continuous_fold.comp cy)).continuousAt)
    let b := side s (i :: l)
    let a (t : T) := liftFace (fun j => b j = true) (u t) (spec t).1
      ((spec t).2.1.trans (sum_fold _))
    have ca : Continuous a := by
      apply continuous_of_pos
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
      change Continuous (fun t => if b j = true then -u t j else u t j)
      have h := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp cu
      cases b j <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact h
      · exact h.neg
    have ha (t : T) (j : Fin 3) : half (b j) (pos (a t) j) := by
      change half (b j) (if b j = true then -u t j else u t j)
      cases hb : b j <;> simp [half] <;> exact (spec t).1 j
    have hs (t : T) (j : Fin 3) : 0 ≤ pos (x t) j * pos (a t) j :=
      half_mul (hx t j) (ha t j)
    have ha' (t : T) (j : Fin 3) : half (side s l j) (pos (a t) j) := by
      by_cases e : j = i
      · subst j
        have hz : u t i = 0 := (spec t).2.2.1
        simp [a, pos_liftFace, hz, half]
      · simpa [b, side, e] using ha t j
    have h := ih (List.nodup_cons.mp hn).2 a ca ha'
      (fun t j hj => hp t j (List.mem_cons_of_mem _ hj))
    have he : (fun t => cost (i :: l) (x t, y t)) =
        fun t => dist (x t) (a t) + cost l (a t, y t) := by
      funext t
      rw [dist_fold_same _ _ (hs t)]
      simp only [cost, a, fold_liftFace]
      exact (spec t).2.2.2.symm
    rw [he]
    exact Chain.cons cx hs h

private def lastSign (v w : ℝ) : Bool := decide (w < 0 ∨ (w = 0 ∧ v < 0))

private lemma sign_spec (v w : ℝ) :
    half (lastSign v w) w ∧ half (if v * w < 0 then !(lastSign v w) else lastSign v w) v := by
  rcases lt_trichotomy v 0 with hv | hv | hv <;>
    rcases lt_trichotomy w 0 with hw | hw | hw <;>
    simp [lastSign, half, mul_neg_iff, hv, hw] <;> grind

/-- For any endpoints on the regular octahedron, the intrinsic distance is the minimum
of the developed distances over all orders of the strict sign changes. -/
theorem dist_isLeast_cost (x y : Surface) :
    IsLeast {d : ℝ | ∃ l : List (Fin 3), l.Nodup ∧ (∀ i, i ∈ l ↔ flips x y i) ∧
      d = cost l (x, y)} (dist x y) := by
  have bound (l : List (Fin 3)) (hn : l.Nodup)
      (hl : ∀ i, i ∈ l ↔ flips x y i) : dist x y ≤ cost l (x, y) := by
    let s (i : Fin 3) := lastSign (pos x i) (pos y i)
    have hx (j : Fin 3) : half (side s l j) (pos x j) := by
      simp only [side, hl, flips, s]
      exact (sign_spec _ _).2
    have hp (j : Fin 3) (hj : j ∈ l) : 0 < fold y j := by
      refine abs_pos.mpr fun h => ?_
      have hf : pos x j * pos y j < 0 := (hl j).mp hj
      simp [h] at hf
    have ch := chain_of_order l hn s (fun _ : Unit => x) (fun _ => y)
      continuous_const continuous_const (fun _ => hx)
      (fun _ j => (sign_spec (pos x j) (pos y j)).1) (fun _ => hp)
    exact ch.dist_le ()
  constructor
  · obtain ⟨l, hn, hl, hd⟩ := exists_short_order x y
    exact ⟨l, hn, hl, le_antisymm (bound l hn hl) hd⟩
  · rintro _ ⟨l, hn, hl, rfl⟩
    exact bound l hn hl

/-- A single rule on each set with fixed signs and cost comparisons, including all ties. -/
theorem pattern_planner (z : Surface × Surface) :
    Nonempty (GMPR Surface {q | Pattern allOrders q z}) := by
  obtain ⟨l, hn, hl⟩ := exists_pattern_order z
  let T := {q : Surface × Surface // Pattern allOrders q z}
  let x (t : T) := t.1.1
  let y (t : T) := t.1.2
  let s (i : Fin 3) := lastSign (pos z.1 i) (pos z.2 i)
  have es (t : T) (i : Fin 3) : s i = lastSign (pos (x t) i) (pos (y t) i) := by
    obtain ⟨ha, _, hb, hc⟩ := t.2.1 i
    simp only [s, lastSign, x, y, ha, hb, hc]
  have em (t : T) (i : Fin 3) : i ∈ l ↔ pos (x t) i * pos (y t) i < 0 :=
    (hl t.1 t.2).1 i
  have hs (t : T) (j : Fin 3) : half (side s l j) (pos (x t) j) := by
    simp only [side, es t j, em t j]
    exact (sign_spec _ _).2
  have ht (t : T) (j : Fin 3) : half (s j) (pos (y t) j) := by
    rw [es t j]
    exact (sign_spec _ _).1
  have hp (t : T) (j : Fin 3) (hj : j ∈ l) : 0 < fold (y t) j := by
    refine abs_pos.mpr fun h => ?_
    have hn' := (em t j).mp hj
    simp [h] at hn'
  have h := chain_of_order l hn s x y continuous_subtype_val.fst continuous_subtype_val.snd
    hs ht hp
  obtain ⟨g, cg, eg⟩ := h.paths (fun t => (hl t.1 t.2).2)
  exact ⟨⟨g, cg, eg⟩⟩

end Octahedron

open Octahedron

/-- The upper bound in Theorem 1.1 of arXiv:2508.19362. -/
theorem octahedron_GC_upper : GC Surface ≤ 4 :=
  gc_le_of_patterns allOrders (exists_cost_strata allOrders) pattern_planner

end GeodesicComplexity
