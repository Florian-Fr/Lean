module

public import TopComb.SquareSnap.Maps

/-!
# An equivariant homotopy equivalence

The map and both homotopies apply the same point map to all
labels, so they commute with every relabeling.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap TopComb.PuzzleStability

namespace TopComb.SquareSnap

variable {n w h : ℕ}

/-- Coordinate path of one tile. -/
def path (w h : ℕ) (t : I) (u : Pt) := (travel t w u.1,travel t h u.2)

theorem path_zero (x : Pt) : path w h 0 x = press w h x := by simp [path,press,travel,blend]

theorem path_one (x : Pt) : path w h 1 x = x := by simp [path,travel,blend]

theorem path_continuous {X : Type} [TopologicalSpace X] {f : X → Pt} {g : X → I}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => path w h (g x) (f x)) := by
  have ht := continuous_subtype_val.comp hg
  have hu : Continuous (fun x => 1 - (g x).val) := continuous_const.sub ht
  exact ((hu.mul (snap_continuous.comp hf.fst)).add (ht.mul hf.fst)).prodMk
    ((hu.mul (snap_continuous.comp hf.snd)).add (ht.mul hf.snd))

/-- The continuous interpolation on the continuous configuration space. -/
def motion (n w h : ℕ) :
    ((inclusion n w h).comp (compress n w h)).Homotopy (ContinuousMap.id _) where
  toFun q := ⟨path w h q.1 ∘ q.2.val,fun i =>
    ⟨travel_bounds _ (q.2.property.1 i).1,travel_bounds _ (q.2.property.1 i).2⟩,
    fun i j hij => by
      obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := q.2.property.1 i
      obtain ⟨⟨e,f⟩,⟨g,k⟩⟩ := q.2.property.1 j
      exact (q.2.property.2 i j hij).imp (travel_step _ a f)
        (Or.imp (travel_step _ e b) (Or.imp (travel_step _ c k) (travel_step _ g d)))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => path_continuous
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) continuous_fst
  map_zero_left _ := Subtype.ext (funext fun _ => path_zero _)
  map_one_left _ := Subtype.ext (funext fun _ => path_one _)

/-- The interpolation restricts to discrete configurations. -/
def discreteMotion (n w h : ℕ) :
    ((compress n w h).comp (inclusion n w h)).Homotopy (ContinuousMap.id _) where
  toFun q := ⟨path w h q.1 ∘ q.2.val,fun i =>
    ⟨travel_bounds _ (q.2.property.1 i).1,travel_bounds _ (q.2.property.1 i).2⟩,
    fun i j hij => by
      obtain ⟨⟨_,b⟩,⟨_,d⟩⟩ := q.2.property.1 i
      obtain ⟨⟨_,f⟩,⟨_,k⟩⟩ := q.2.property.1 j
      exact (q.2.property.2 i j hij).imp (travel_grid _ f)
        (Or.imp (travel_grid _ b) (Or.imp (travel_grid _ k) (travel_grid _ d)))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => path_continuous
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) continuous_fst
  map_zero_left _ := Subtype.ext (funext fun _ => path_zero _)
  map_one_left _ := Subtype.ext (funext fun _ => path_one _)

/-- The forward map is the inclusion. -/
def ordered (n w h : ℕ) : Discrete n w h ≃ₕ Board n w h where
  toFun := inclusion n w h
  invFun := compress n w h
  left_inv := ⟨discreteMotion n w h⟩
  right_inv := ⟨motion n w h⟩

end TopComb.SquareSnap
