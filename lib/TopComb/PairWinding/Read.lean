module

public import TopComb.PairWinding.Loop

/-!
# Pair directions on the point space

Following one pair around its turn gives the identity on the parameter
boundary. Every other direction extends over the parameter square.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability
open scoped Classical

namespace TopComb.PairWinding

open TopComb.TwoTileBraid

variable {n w h : ℕ}

theorem radial_continuous {X : Type} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    Continuous fun x => radial (f x) (hne x) :=
  (((size_continuous.comp hf).inv₀ (fun x => (size_pos (hne x)).ne')).smul hf).subtype_mk _

/-- Pointwise projection of a nonvanishing continuous displacement. -/
def project {X : Type} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (hne : ∀ x, f x ≠ 0) : C(X,Rim) :=
  ⟨fun x => radial (f x) (hne x),radial_continuous hf hne⟩

/-- The direction of a specified pair in a point configuration. -/
def observe (a : Pair n) : C(Points n,Rim) :=
  project (fun p => diff (p.val a.val.1) (p.val a.val.2))
    (diff_continuous ((continuous_apply _).comp continuous_subtype_val)
      ((continuous_apply _).comp continuous_subtype_val)) (by
    intro p he
    exact a.property.ne (p.property (Prod.ext (sub_eq_zero.mp
      (congrArg Complex.re he : (p.val a.val.2).1 - (p.val a.val.1).1 = 0)).symm
      (sub_eq_zero.mp
      (congrArg Complex.im he : (p.val a.val.2).2 - (p.val a.val.1).2 = 0)).symm)))

variable {a b : Pair n} (f : Others a ↪ Outside w h)

/-- Extension of the observation of any other pair over the disk. -/
def extension (hb : b ≠ a) : C(Disk,Rim) :=
  project (fun t => diff (cells f t b.val.1) (cells f t b.val.2))
    (diff_continuous (cells_continuous f _) (cells_continuous f _)) (by
    intro t he
    have hu := other f t hb
    rw [← size_diff,he] at hu
    norm_num [size] at hu)

variable (hw : 2 ≤ w) (hh : 2 ≤ h)

theorem diagonal :
    (observe a).comp ((inclusion n w h).comp (turn f hw hh)) = ContinuousMap.id Rim := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (size (diff (cells f (rim z) a.val.1) (cells f (rim z) a.val.2)))⁻¹ •
    diff (cells f (rim z) a.val.1) (cells f (rim z) a.val.2) = z.val
  rw [track,z.property,inv_one,one_smul]

theorem off_diagonal (hb : b ≠ a) :
    (observe b).comp ((inclusion n w h).comp (turn f hw hh)) =
      (extension f hb).comp rim := rfl

end TopComb.PairWinding
