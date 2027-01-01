module

public import TopComb.PairWinding.Separate

/-!
# Independent circular motions on the board

The parameter on the boundary prescribes exactly the difference of
the centers of the two moving squares.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability
open scoped Classical

namespace TopComb.PairWinding

open TopComb.TwoTileBraid

variable {n w h : ℕ}

/-- Boundary of the two-coordinate parameter square. -/
def rim : C(Rim,Disk) where
  toFun z :=
    let h := anchor_box z 1
    (⟨(anchor z 1).1,by simpa using h.1⟩,⟨(anchor z 1).2,by simpa using h.2⟩)
  continuous_toFun := by
    have ha : Continuous fun z : Rim => anchor z 1 := by
      simp [anchor]
      constructor <;> fun_prop
    exact (ha.fst.subtype_mk _).prodMk (ha.snd.subtype_mk _)

/-- Directed difference of two centers. -/
def diff (u v : ℝ × ℝ) : ℂ := ⟨v.1-u.1,v.2-u.2⟩

theorem size_diff (u v : ℝ × ℝ) : size (diff u v) = gap u v := by
  rw [symmetric]
  rfl

theorem diff_continuous {X : Type} [TopologicalSpace X] {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => diff (f x) (g x) := by
  have he : ∀ x, diff (f x) (g x) =
      ((g x).1 - (f x).1 : ℝ) + ((g x).2 - (f x).2 : ℝ) * Complex.I :=
    fun x => (Complex.re_add_im _).symm
  simp only [he]
  fun_prop

variable {a : Pair n} (f : Others a ↪ Outside w h)

theorem track (z : Rim) :
    diff (cells f (rim z) a.val.1) (cells f (rim z) a.val.2) = z.val := by
  rw [initial,final_pos]
  apply Complex.ext <;> simp [first,second,diff,rim,anchor] <;> ring

theorem ordered_gap (z : Rim) (i j : Fin n) (hij : i < j) :
    1 ≤ gap (cells f (rim z) i) (cells f (rim z) j) := by
  let b : Pair n := ⟨(i,j),hij⟩
  change 1 ≤ gap (cells f (rim z) b.val.1) (cells f (rim z) b.val.2)
  by_cases he : b = a
  · rw [he,← size_diff,track,z.property]
  exact other f _ he

/-- A full turn of the selected pair. -/
def turn (hw : 2 ≤ w) (hh : 2 ≤ h) : C(Rim,Squares n w h) where
  toFun z := ⟨cells f (rim z),inside f hw hh (rim z),fun i j hij => by
    rcases lt_or_gt_of_ne hij with hi|hi
    · exact ordered_gap f z i j hi
    rw [symmetric]
    exact ordered_gap f z j i hi⟩
  continuous_toFun := ((continuous_pi (cells_continuous f)).comp rim.continuous).subtype_mk _

end TopComb.PairWinding
