module

public import TopComb.Incidences.ErdosSzekeres
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TopComb.Por.Ramsey

/-!
# Cups without points above them

Let `h` be a function on a finite set `S` of real numbers such that no three points of its graph lie
on a line. A pair `x < y` in `S` is open if no point of the graph between `x` and `y` lies above the
chord from `x` to `y`. If all pairs of a subset are open, then the graph over it is a cup.

If `S` contains sufficiently many numbers such that at most `n` points of the graph lie above the
chord of any two of them, then `S` contains `m` numbers whose pairs are all open. The proof is by
induction on `n`. By Ramsey's theorem for triples one can assume that the given numbers
`p 0 < p 1 < …` form a cup and that, for example, for all `i < j < l` some point between `p i` and
`p j` lies above the chord from `p i` to `p l`. Let `q i` be the point above the chord from `p i` to
`p (i + 1)` for which the slope from `p i` is as large as possible. Then every point above the chord
from `q i` to `q j` lies above the chord from `p i` to `p j`, and `q i` is a further point above
that chord.

## Main results

* `TopComb.ConvexPosition.exists_open_cup`: the statement above.

## References

* Gy. Károlyi, J. Pach, G. Tóth, *A modular version of the Erdős–Szekeres theorem*, Studia Sci.
  Math. Hungar. 38 (2001), 245–259.
* P. Valtr, *A sufficient condition for the existence of large empty convex polygons*, Discrete
  Comput. Geom. 28 (2002), 671–682.
-/

public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The turn of the graph of `h` at three points; it is positive for a left turn. -/
private def turn (h : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  (h c - h b) * (b - a) - (h b - h a) * (c - b)

/-- The points of the graph over `S` above the chord from `x` to `y`. -/
private def above (h : ℝ → ℝ) (S : Finset ℝ) (x y : ℝ) : Finset ℝ := by
  classical exact {z ∈ S | x < z ∧ z < y ∧ turn h x z y < 0}

variable {h : ℝ → ℝ} {S : Finset ℝ} {a b c d x y z : ℝ}

private theorem mem_above : z ∈ above h S x y ↔ z ∈ S ∧ x < z ∧ z < y ∧ turn h x z y < 0 := by
  classical
  unfold above
  simp

/-! ### Four points of the graph -/

section Four

variable (hab : a < b) (hbc : b < c) (hcd : c < d)

private theorem turn_identity_left : (c - a) * turn h a b d =
    (d - a) * turn h a b c + (b - a) * turn h a c d := by
  unfold turn
  ring

private theorem turn_identity_right : (d - b) * turn h a c d =
    (d - a) * turn h b c d + (d - c) * turn h a b d := by
  unfold turn
  ring

include hab hbc hcd

private theorem turn_neg_of_left (h1 : turn h a b d < 0) (h2 : 0 ≤ turn h a c d) :
    turn h a b c < 0 := by
  by_contra! h3
  have h4 := mul_neg_of_pos_of_neg (sub_pos.2 (hab.trans hbc)) h1
  have h5 := mul_nonneg (sub_pos.2 (hab.trans (hbc.trans hcd))).le h3
  have h6 := mul_nonneg (sub_pos.2 hab).le h2
  linarith [turn_identity_left (h := h) (a := a) (b := b) (c := c) (d := d)]

private theorem turn_neg_of_nonneg (h1 : 0 ≤ turn h a b c) (h2 : turn h a b d < 0) :
    turn h a c d < 0 := by
  by_contra! h3
  exact (turn_neg_of_left hab hbc hcd h2 h3).not_ge h1

private theorem turn_neg_of_nonpos (h1 : turn h a b c ≤ 0) (h2 : turn h a c d < 0) :
    turn h a b d < 0 := by
  have h4 := mul_neg_of_pos_of_neg (sub_pos.2 hab) h2
  have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 (hab.trans (hbc.trans hcd))).le h1
  refine neg_of_mul_neg_right (a := c - a) ?_ (sub_pos.2 (hab.trans hbc)).le
  linarith [turn_identity_left (h := h) (a := a) (b := b) (c := c) (d := d)]

private theorem turn_neg_of_right (h1 : 0 ≤ turn h a b d) (h2 : turn h a c d < 0) :
    turn h b c d < 0 := by
  by_contra! h3
  have h4 := mul_neg_of_pos_of_neg (sub_pos.2 (hbc.trans hcd)) h2
  have h5 := mul_nonneg (sub_pos.2 (hab.trans (hbc.trans hcd))).le h3
  have h6 := mul_nonneg (sub_pos.2 hcd).le h1
  linarith [turn_identity_right (h := h) (a := a) (b := b) (c := c) (d := d)]

private theorem turn_neg_of_neg_of_neg (h1 : turn h b c d < 0) (h2 : turn h a b d < 0) :
    turn h a c d < 0 := by
  by_contra! h3
  have h4 := mul_nonneg (sub_pos.2 (hbc.trans hcd)).le h3
  have h5 := mul_neg_of_pos_of_neg (sub_pos.2 (hab.trans (hbc.trans hcd))) h1
  have h6 := mul_neg_of_pos_of_neg (sub_pos.2 hcd) h2
  linarith [turn_identity_right (h := h) (a := a) (b := b) (c := c) (d := d)]

private theorem turn_pos_of_neg (h1 : 0 < turn h a b d) (h2 : turn h b c d < 0) :
    0 < turn h a b c := by
  have h3 : (c - b) * turn h a b d = (d - b) * turn h a b c + (b - a) * turn h b c d := by
    unfold turn
    ring
  have h4 := mul_pos (sub_pos.2 hbc) h1
  have h5 := mul_neg_of_pos_of_neg (sub_pos.2 hab) h2
  exact pos_of_mul_pos_right (a := d - b) (by linarith) (sub_pos.2 (hbc.trans hcd)).le

private theorem turn_pos_of_pos (h1 : turn h a b c < 0) (h2 : 0 < turn h a c d) :
    0 < turn h b c d := by
  have h3 : (c - b) * turn h a c d = (d - c) * turn h a b c + (c - a) * turn h b c d := by
    unfold turn
    ring
  have h4 := mul_pos (sub_pos.2 hbc) h2
  have h5 := mul_neg_of_pos_of_neg (sub_pos.2 hcd) h1
  exact pos_of_mul_pos_right (a := c - a) (by linarith) (sub_pos.2 (hab.trans hbc)).le

end Four

/-- The steepest point above a chord, seen from its left end. -/
private theorem exists_steepest (hne : (above h S x y).Nonempty) :
    ∃ q ∈ above h S x y, ∀ z ∈ above h S x y,
      (z < q → 0 ≤ turn h x z q) ∧ (q < z → turn h x q z ≤ 0) := by
  obtain ⟨q, hq, hmax⟩ := (above h S x y).exists_max_image (fun z => (h z - h x) / (z - x)) hne
  have hxq := (mem_above.1 hq).2.1
  refine ⟨q, hq, fun z hz => ?_⟩
  have hxz := (mem_above.1 hz).2.1
  have h1 := hmax z hz
  rw [div_le_div_iff₀ (sub_pos.2 hxz) (sub_pos.2 hxq)] at h1
  unfold turn
  exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- **The induction step.** The points `q i` of the module docstring. -/
private theorem exists_smaller {M n : ℕ} {p : Fin (M + 2) → ℝ} (hp : StrictMono p)
    (hcup : ∀ i j l, i < j → j < l → 0 < turn h (p i) (p j) (p l))
    (hL : ∀ i j l, i < j → j < l → ∃ z ∈ above h S (p i) (p l), z < p j)
    (hn : ∀ i j, i < j → #(above h S (p i) (p j)) ≤ n + 1) :
    ∃ q : Fin M → ℝ, StrictMono q ∧ (∀ i, q i ∈ S) ∧
      ∀ i j, i < j → #(above h S (q i) (q j)) ≤ n := by
  classical
  have hsub {i j l : Fin (M + 2)} (hij : i < j) (hjl : j < l) {z : ℝ}
      (hz : z ∈ above h S (p i) (p l)) (hzj : z < p j) : z ∈ above h S (p i) (p j) := by
    obtain ⟨h1, h2, h3, h4⟩ := mem_above.1 hz
    exact mem_above.2 ⟨h1, h2, hzj, turn_neg_of_left h2 hzj (hp hjl) h4 (hcup i j l hij hjl).le⟩
  let e (i : Fin M) : Fin (M + 2) := i.castSucc.castSucc
  let e' (i : Fin M) : Fin (M + 2) := i.castSucc.succ
  have he (i) : e i < e' i := Fin.castSucc_lt_succ
  have hee' {i j : Fin M} (hij : i < j) : e' i ≤ e j := by
    simp only [e, e', Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *
    omega
  have hne (i : Fin M) : (above h S (p (e i)) (p (e' i))).Nonempty := by
    have hlast : e' i < i.succ.succ := by
      simp only [e', Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      omega
    obtain ⟨z, hz, hz'⟩ := hL (e i) (e' i) i.succ.succ (he i) hlast
    exact ⟨z, hsub (he i) hlast hz hz'⟩
  choose q hq hqmax using fun i => exists_steepest (hne i)
  have hq1 (i) : p (e i) < q i := (mem_above.1 (hq i)).2.1
  have hq2 (i) : q i < p (e' i) := (mem_above.1 (hq i)).2.2.1
  have hq3 {i j : Fin M} (hij : i < j) : q i < p (e j) :=
    (hq2 i).trans_le (hp.monotone (hee' hij))
  -- `q i` lies above the chord from `p i` to `p j`
  have hqm {i j : Fin M} (hij : i < j) : q i ∈ above h S (p (e i)) (p (e j)) := by
    rcases (hee' hij).eq_or_lt with h0 | h0
    · rw [← h0]
      exact hq i
    obtain ⟨z, hz, hz'⟩ := hL _ _ _ (he i) h0
    obtain ⟨h1, h2, h3, h4⟩ := mem_above.1 hz
    refine mem_above.2 ⟨(mem_above.1 (hq i)).1, hq1 i, hq3 hij, ?_⟩
    obtain ⟨g1, g2⟩ := hqmax i z (hsub (he i) h0 hz hz')
    rcases lt_trichotomy z (q i) with hzq | rfl | hzq
    · exact turn_neg_of_nonneg h2 hzq (hq3 hij) (g1 hzq) h4
    · exact h4
    · exact turn_neg_of_nonpos (hq1 i) hzq h3 (g2 hzq) h4
  refine ⟨q, fun i j hij => (hq3 hij).trans (hq1 j), fun i => (mem_above.1 (hq i)).1,
    fun i j hij => ?_⟩
  have heij : e i < e j := (he i).trans_le (hee' hij)
  suffices H : above h S (q i) (q j) ⊆ (above h S (p (e i)) (p (e j))).erase (q i) by
    have h1 := card_le_card H
    rw [card_erase_of_mem (hqm hij)] at h1
    have h2 := hn _ _ heij
    omega
  intro z hz
  obtain ⟨hzS, h1, h2, h3⟩ := mem_above.1 hz
  have t1 : 0 < turn h (p (e i)) (p (e j)) (q j) :=
    turn_pos_of_neg (hp heij) (hq1 j) (hq2 j) (hcup _ _ _ heij (he j)) (mem_above.1 (hq j)).2.2.2
  have t2 : 0 < turn h (q i) (p (e j)) (q j) :=
    turn_pos_of_pos (hq1 i) (hq3 hij) (hq1 j) (mem_above.1 (hqm hij)).2.2.2 t1
  refine mem_erase.2 ⟨h1.ne', ?_⟩
  rcases lt_trichotomy z (p (e j)) with hzp | rfl | hzp
  · have t3 := turn_neg_of_left h1 hzp (hq1 j) h3 t2.le
    exact mem_above.2 ⟨hzS, (hq1 i).trans h1, hzp,
      turn_neg_of_neg_of_neg (hq1 i) h1 hzp t3 (mem_above.1 (hqm hij)).2.2.2⟩
  · exact (h3.not_gt t2).elim
  · have t3 := turn_neg_of_right (hq3 hij) hzp h2 t2.le h3
    have t4 := turn_neg_of_nonpos hzp h2 (hq2 j) t3.le (mem_above.1 (hq j)).2.2.2
    exact (((hqmax j z (mem_above.2 ⟨hzS, hzp, h2.trans (hq2 j), t4⟩)).1 h2).not_gt t3).elim

private theorem turn_reflect : turn (fun x => h (-x)) a b c = turn h (-c) (-b) (-a) := by
  unfold turn
  ring

private theorem card_above_reflect [DecidableEq ℝ] :
    #(above (fun x => h (-x)) (S.image Neg.neg) x y) = #(above h S (-y) (-x)) := by
  rw [← card_image_of_injective (above h S (-y) (-x)) neg_injective]
  congr 1
  ext z
  simp only [mem_above, mem_image, turn_reflect]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h1, h2, h3⟩
    rw [neg_neg] at h3
    exact ⟨w, ⟨hw, by linarith, by linarith, h3⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h1, h2, h3⟩, rfl⟩
    rw [neg_neg]
    exact ⟨⟨w, hw, rfl⟩, by linarith, by linarith, h3⟩

/-- **Cups without points above them.** For all `n` and `m` there is a number `N` with the following
property. Let `h` be a function on a finite set `S` of real numbers such that no three points of the
graph lie on a line, and let `p 0 < … < p (N - 1)` be elements of `S` such that for all `i < j` at
most `n` points of the graph between `p i` and `p j` lie above the chord from `p i` to `p j`. Then
there are elements `q 0 < … < q (m - 1)` of `S` such that for all `i < j` all points of the graph
between `q i` and `q j` lie below the chord from `q i` to `q j`. -/
theorem exists_open_cup (n m : ℕ) : ∃ N : ℕ, ∀ (h : ℝ → ℝ) (S : Finset ℝ)
    (_ : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      (h y - h x) * (z - y) ≠ (h z - h y) * (y - x))
    (p : Fin N → ℝ), StrictMono p → (∀ i, p i ∈ S) →
    (∀ i j, i < j → {z | z ∈ S ∧ p i < z ∧ z < p j ∧
      IsLeftTurn (fun x => -h x) (p i) z (p j)}.ncard ≤ n) →
    ∃ q : Fin m → ℝ, StrictMono q ∧ (∀ i, q i ∈ S) ∧
      ∀ i j, i < j → ∀ z ∈ S, q i < z → z < q j → IsLeftTurn h (q i) z (q j) := by
  classical
  have hset (h : ℝ → ℝ) (S : Finset ℝ) (x y : ℝ) : {z | z ∈ S ∧ x < z ∧ z < y ∧
      IsLeftTurn (fun x => -h x) x z y}.ncard = #(above h S x y) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [mem_coe, mem_above, Set.mem_ofPred_eq, IsLeftTurn, turn]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  have hturn (h : ℝ → ℝ) (x y z : ℝ) : IsLeftTurn h x y z ↔ 0 < turn h x y z := by
    unfold IsLeftTurn turn
    rw [sub_pos]
  simp only [hset]
  simp only [hturn]
  induction n with
  | zero =>
    refine ⟨m, fun h S hS p hp hpS hn => ⟨p, hp, hpS, fun i j hij z hz h1 h2 => ?_⟩⟩
    have h3 := card_eq_zero.1 (Nat.le_zero.1 (hn i j hij))
    refine lt_of_le_of_ne (not_lt.1 fun h4 => ?_) fun h4 => ?_
    · exact notMem_empty z (h3 ▸ mem_above.2 ⟨hz, h1, h2, h4⟩)
    · refine hS _ (hpS i) z hz _ (hpS j) h1 h2 ?_
      unfold turn at h4
      linarith
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, hN⟩ := ramsey_fin 3 (Fin 4) (M + 2 + 2 * m + (n + 4))
    refine ⟨N, fun h S hS p hp hpS hn => ?_⟩
    obtain ⟨e, c, hc⟩ := hN N le_rfl fun s =>
      if turn h (p (s 0)) (p (s 1)) (p (s 2)) < 0 then 0
      else if ∃ z ∈ above h S (p (s 0)) (p (s 2)), z < p (s 1) then 1
      else if ∃ z ∈ above h S (p (s 0)) (p (s 2)), p (s 1) < z then 2 else 3
    have hpe : StrictMono (p ∘ e) := hp.comp e.strictMono
    have hc' (i j l : Fin (M + 2 + 2 * m + (n + 4))) (hij : i < j) (hjl : j < l) :
        (if turn h (p (e i)) (p (e j)) (p (e l)) < 0 then (0 : Fin 4)
          else if ∃ z ∈ above h S (p (e i)) (p (e l)), z < p (e j) then 1
          else if ∃ z ∈ above h S (p (e i)) (p (e l)), p (e j) < z then 2 else 3) = c :=
      hc (OrderEmbedding.ofStrictMono ![i, j, l] (by
        rw [Fin.strictMono_iff_lt_succ]
        intro k
        fin_cases k
        exacts [hij, hjl]))
    have hpos (i j l : Fin (M + 2 + 2 * m + (n + 4))) (hij : i < j) (hjl : j < l)
        (h1 : ¬ turn h (p (e i)) (p (e j)) (p (e l)) < 0) :
        0 < turn h (p (e i)) (p (e j)) (p (e l)) := by
      refine lt_of_le_of_ne (not_lt.1 h1) fun h4 => ?_
      refine hS _ (hpS (e i)) _ (hpS (e j)) _ (hpS (e l)) (hpe hij) (hpe hjl) ?_
      unfold turn at h4
      linarith
    have hrest : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
      clear hc hc'
      revert c
      decide
    rcases hrest with rfl | rfl | rfl | rfl
    · -- a long cap has many points above its longest chord
      exfalso
      let f : Fin (n + 2) → ℝ := fun i => p (e ⟨i + 1, by omega⟩)
      have hf : Function.Injective f := fun i j hij => by
        have h1 := e.injective (hp.injective hij)
        simpa [Fin.ext_iff] using h1
      have h1 : univ.image f ⊆ above h S (p (e ⟨0, by omega⟩)) (p (e ⟨n + 3, by omega⟩)) := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.1 hz
        have h2 : (⟨0, by omega⟩ : Fin (M + 2 + 2 * m + (n + 4))) < ⟨i + 1, by omega⟩ := by
          simp [Fin.lt_def]
        have h3 : (⟨i + 1, by omega⟩ : Fin (M + 2 + 2 * m + (n + 4))) < ⟨n + 3, by omega⟩ := by
          simp [Fin.lt_def]
        refine mem_above.2 ⟨hpS _, hpe h2, hpe h3, ?_⟩
        by_contra h4
        have h5 := hc' _ _ _ h2 h3
        rw [ite_eq_right h4] at h5
        split_ifs at h5 <;> simp [Fin.ext_iff] at h5
      have h2 := card_le_card h1
      rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at h2
      have h3 := hn (e ⟨0, by omega⟩) (e ⟨n + 3, by omega⟩) (e.strictMono (by simp [Fin.lt_def]))
      omega
    · have key (i j l) (hij : i < j) (hjl : j < l) : 0 < turn h (p (e i)) (p (e j)) (p (e l)) ∧
          ∃ z ∈ above h S (p (e i)) (p (e l)), z < p (e j) := by
        have h5 := hc' i j l hij hjl
        split_ifs at h5 with h1 h2 h3 <;> simp [Fin.ext_iff] at h5
        exact ⟨hpos i j l hij hjl h1, h2⟩
      have hg := Fin.strictMono_castLE (by omega : M + 2 ≤ M + 2 + 2 * m + (n + 4))
      obtain ⟨q, hq, hqS, hqn⟩ := exists_smaller (hpe.comp hg)
        (fun i j l hij hjl => (key _ _ _ (hg hij) (hg hjl)).1)
        (fun i j l hij hjl => (key _ _ _ (hg hij) (hg hjl)).2)
        (fun i j hij => hn _ _ (e.strictMono (hg hij)))
      exact hM h S hS q hq hqS hqn
    · have key (i j l) (hij : i < j) (hjl : j < l) : 0 < turn h (p (e i)) (p (e j)) (p (e l)) ∧
          ∃ z ∈ above h S (p (e i)) (p (e l)), p (e j) < z := by
        have h5 := hc' i j l hij hjl
        split_ifs at h5 with h1 h2 h3 <;> simp [Fin.ext_iff] at h5
        exact ⟨hpos i j l hij hjl h1, h3⟩
      have hg := Fin.strictMono_castLE (by omega : M + 2 ≤ M + 2 + 2 * m + (n + 4))
      have hr : ∀ i j : Fin (M + 2), i < j → Fin.castLE (by omega) j.rev <
          (Fin.castLE (by omega) i.rev : Fin (M + 2 + 2 * m + (n + 4))) := fun i j hij =>
        hg (Fin.rev_lt_rev.2 hij)
      -- the reflected graph
      obtain ⟨q, hq, hqS, hqn⟩ := exists_smaller (h := fun x => h (-x)) (S := S.image Neg.neg)
        (p := fun i : Fin (M + 2) => -p (e (Fin.castLE (by omega) i.rev))) (n := n)
        (fun i j hij => neg_lt_neg (hpe (hr i j hij)))
        (fun i j l hij hjl => by
          rw [turn_reflect]
          simp only [neg_neg]
          exact (key _ _ _ (hr _ _ hjl) (hr _ _ hij)).1)
        (fun i j l hij hjl => by
          obtain ⟨z, hz, hz'⟩ := (key _ _ _ (hr _ _ hjl) (hr _ _ hij)).2
          obtain ⟨h1, h2, h3, h4⟩ := mem_above.1 hz
          refine ⟨-z, mem_above.2 ⟨mem_image_of_mem _ h1, neg_lt_neg h3, neg_lt_neg h2, ?_⟩,
            neg_lt_neg hz'⟩
          rw [turn_reflect]
          simpa only [neg_neg] using h4)
        (fun i j hij => by
          rw [card_above_reflect]
          simp only [neg_neg]
          exact hn _ _ (e.strictMono (hr _ _ hij)))
      refine hM h S hS (fun i => -q i.rev) (fun i j hij => neg_lt_neg (hq (Fin.rev_lt_rev.2 hij)))
        (fun i => ?_) fun i j hij => ?_
      · obtain ⟨z, hz, hz'⟩ := mem_image.1 (hqS i.rev)
        rw [← hz', neg_neg]
        exact hz
      · rw [← card_above_reflect]
        exact hqn _ _ (Fin.rev_lt_rev.2 hij)
    · -- the pairs that are not adjacent are open
      let g : Fin m → Fin (M + 2 + 2 * m + (n + 4)) := fun i => ⟨2 * i, by omega⟩
      have hg : StrictMono g := fun i j hij => by
        simp only [g, Fin.lt_def] at *
        omega
      refine ⟨fun i => p (e (g i)), fun i j hij => hpe (hg hij),
        fun i => hpS _, fun i j hij z hz h1 h2 => ?_⟩
      have h3 : g i < ⟨2 * i + 1, by omega⟩ := by simp [g, Fin.lt_def]
      have h4 : ⟨2 * i + 1, by omega⟩ < g j := by
        simp only [g, Fin.lt_def] at *
        omega
      have h5 := hc' _ _ _ h3 h4
      split_ifs at h5 with t1 t2 t3 <;> simp [Fin.ext_iff] at h5
      have h6 : z ∉ above h S (p (e (g i))) (p (e (g j))) := fun h6 => by
        rcases lt_trichotomy z (p (e ⟨2 * i + 1, by omega⟩)) with h7 | h7 | h7
        · exact t2 ⟨z, h6, h7⟩
        · rw [h7] at h6
          exact t1 (mem_above.1 h6).2.2.2
        · exact t3 ⟨z, h6, h7⟩
      refine lt_of_le_of_ne (not_lt.1 fun h7 => h6 (mem_above.2 ⟨hz, h1, h2, h7⟩)) fun h7 => ?_
      refine hS _ (hpS _) z hz _ (hpS _) h1 h2 ?_
      unfold turn at h7
      linarith

end TopComb.ConvexPosition
