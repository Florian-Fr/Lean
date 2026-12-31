module

public import TopComb.RealPyramid.Recovery

/-!
# Folded coordinates at the actual critical heights

Folding and sorting the two real endpoints returns the heights
associated with the first and last elementary slabs of the label.
This also treats points whose folded coordinates coincide.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

theorem level_mono (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ n) :
    level S i ≤ level S j := by
  rw [level,dite_eq_left ⟨hi,hij.trans hj⟩,level,dite_eq_left ⟨hi.trans_le hij,hj⟩]
  exact S.levels.monotone (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij 1))

theorem height_tick (h : Valid n j) :
    Point.height (S.s n) (tick S j) = level S (Bar.fold n j) := by
  unfold Valid at h
  unfold Point.height tick Bar.fold
  split
  · rename_i hj
    exact min_eq_left (by linarith [level_lt S h.1 hj])
  rw [sub_sub_cancel]
  exact min_eq_right (by
    linarith [level_lt S (j := 2*n+2-j) (by omega) (by omega)])

theorem lifetime_lt {x : Bar} (h : x.Interior n) :
    tick S (x.start n) < tick S (x.stop n) :=
  tick_lt S (valid_ends h).1 (valid_ends h).2 (x.ordered h).2.2.2.2.1

/-- The point on the height scale corresponding to one sweep label. -/
def point (x : Bar) (h : x.Interior n) : Point :=
  ⟨level S x.low,level S x.high,level_mono S (x.ordered h).1
    (x.ordered h).2.1 (x.ordered h).2.2.1⟩

theorem sort_levels {a b : ℕ} (ha : 0 < min a b) (hb : max a b ≤ n) :
    min (level S a) (level S b) = level S (min a b) ∧
      max (level S a) (level S b) = level S (max a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h] at ha
    rw [max_eq_right h] at hb
    rw [min_eq_left h,max_eq_right h,min_eq_left (level_mono S ha h hb),
      max_eq_right (level_mono S ha h hb)]
    exact ⟨rfl,rfl⟩
  rw [min_eq_right h] at ha
  rw [max_eq_left h] at hb
  rw [min_eq_right h,max_eq_left h,min_eq_right (level_mono S ha h hb),
    max_eq_left (level_mono S ha h hb)]
  exact ⟨rfl,rfl⟩

theorem fold_point {x : Bar} (h : x.Interior n) :
    (Point.mk (tick S (x.start n)) (tick S (x.stop n)) (lifetime_lt S h).le).fold (S.s n) =
      point S x h := by
  obtain ⟨ha,hb⟩ := x.fold_endpoints h
  have e := sort_levels S (a := Bar.fold n (x.start n)) (b := Bar.fold n (x.stop n))
    (by rw [ha]; exact (x.ordered h).1) (by rw [hb]; exact (x.ordered h).2.2.1)
  rw [ha,hb] at e
  unfold Point.fold point
  simp only [height_tick S (valid_ends h).1,height_tick S (valid_ends h).2,e.1,e.2]

theorem coords {X : Type u} [TopologicalSpace X] (f : Height X (S.s n)) (hf : ∀ x, 0 ≤ f.val x)
    (k : Type u) [Field k] (p : ℕ) [IsPointwiseFinite (f.extended k p)]
    (a : BarIndex (f.extended k p)) {x : Bar} (h : x.Interior n)
    (ha : barcode (f.extended k p) a = lifetime S x) :
    (f.coords k p hf a).fold (S.s n) = point S x h := by
  have ht := lifetime_lt S h
  have he : f.coords k p hf a =
      Point.mk (tick S (x.start n)) (tick S (x.stop n)) ht.le := by
    unfold Height.coords Point.ends
    simp only [ha,lifetime,csInf_Ico ht,csSup_Ico ht]
  rw [he,fold_point]

end TopComb.RealPyramid
