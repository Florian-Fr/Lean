module

public import TopComb.SquareSnap.Separation
public import TopComb.PuzzleStability.Segment

/-!
# Continuous maps of configuration spaces

Snap both coordinates of every square. Linear interpolation
preserves square configurations and also preserves the cubical
subspace.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.SquareSnap

variable {n w h : ℕ}

open PuzzleStability unitInterval

/-- The coordinatewise compression. -/
def press (w h : ℕ) (u : Pt) : Pt := (snap w u.1,snap h u.2)

theorem press_continuous : Continuous (press w h) :=
  (snap_continuous.comp continuous_fst).prodMk (snap_continuous.comp continuous_snd)

/-- Compress all the centers to obtain a discrete configuration. -/
def compress (n w h : ℕ) : C(Board n w h, Discrete n w h) where
  toFun p := ⟨press w h ∘ p.val,fun _ => ⟨snap_bounds _,snap_bounds _⟩,fun i j hij => by
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := p.property.1 i
    obtain ⟨⟨e,f⟩,⟨g,k⟩⟩ := p.property.1 j
    exact (p.property.2 i j hij).imp (snap_step a f)
      (Or.imp (snap_step e b) (Or.imp (snap_step c k) (snap_step g d)))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => press_continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)

/-- Interpolate from the compressed coordinate back to the original one. -/
def travel (t : I) (w : ℕ) (x : ℝ) := blend t (snap w x) x

theorem travel_bounds (t : I) {x : ℝ} (h : 0 ≤ x ∧ x ≤ w) :
    0 ≤ travel t w x ∧ travel t w x ≤ w := by
  have ht := sub_nonneg.mpr t.property.2
  unfold travel blend
  refine ⟨add_nonneg (mul_nonneg ht (snap_bounds _).1) (mul_nonneg t.property.1 h.1),?_⟩
  linarith [mul_le_mul_of_nonneg_left (snap_bounds (w := w) x).2 ht,
    mul_le_mul_of_nonneg_left h.2 t.property.1]

theorem travel_step (t : I) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ w) (he : x+1 ≤ y) :
    travel t w x + 1 ≤ travel t w y := by
  have hg := (snap_step hx hy he).le
  unfold travel blend
  linarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left he t.property.1]

theorem travel_grid (t : I) {x y : ℝ} (hy : y ≤ w) (he : GridSep x y) :
    GridSep (travel t w x) (travel t w y) := by
  obtain ⟨i,hi,hj⟩ := he
  obtain ⟨hu,hv⟩ := preserves hy hi hj
  have ht := sub_nonneg.mpr t.property.2
  unfold travel blend
  refine ⟨i,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hi t.property.1,mul_le_mul_of_nonneg_left hu ht]
  linarith [mul_le_mul_of_nonneg_left hj t.property.1,mul_le_mul_of_nonneg_left hv ht]

end TopComb.SquareSnap
