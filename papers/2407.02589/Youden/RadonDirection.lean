module

public import Youden.Cross
public import Youden.Radon
public import Youden.Rows
public import TauCeti.Analysis.Normed.Module.Normalize.Measurable

@[expose] public section

/-!
# An affine relation from the normal to the centered sample rows

When the projected rows have full rank, the normal line represents every affine
relation between the original points. Its two open sign sets give the Radon
partition whenever all its coordinates are nonzero.
-/

noncomputable section

namespace Youden

open MeasureTheory Metric Set TauCeti
open scoped InnerProductSpace

/-- The unit normal in the centered sample space. The base point specifies its
value on matrices of deficient rank. -/
def radonDirection (d : ℕ) (e : sphere (0 : Pt (d+1)) 1) (x : Fin (d+2) → Pt d) :
    sphere (0 : Pt (d+1)) 1 := sphereDirection e (cross (centeredRows d x))

theorem radonDirection_spans (d : ℕ) (e : sphere (0 : Pt (d+1)) 1) (x : Fin (d+2) → Pt d)
    (h : cross (centeredRows d x) ≠ 0) :
    let l := fun i => liftRow d (radonDirection d e x).val i
    IsAffRel x l ∧ ∀ l', IsAffRel x l' → ∃ c : ℝ, l'=c • l := by
  let w := centeredRows d x
  let u := (radonDirection d e x).val
  have coeff : ‖cross w‖ • u = cross w := norm_smul_sphereDirection e _
  have nz : ‖cross w‖ ≠ 0 := norm_ne_zero_iff.mpr h
  constructor
  · apply (liftRow_affineRel_iff d x u).2
    intro j
    have orth := inner_cross_row w j
    rw [←coeff,real_inner_smul_left,mul_eq_zero,or_iff_right nz] at orth
    exact orth
  · intro l' hl'
    obtain ⟨v, hv⟩ := exists_liftRow_of_sum_eq_zero l' hl'.1
    have hv' : (fun i => liftRow d v i) = l' := funext hv
    have affine : IsAffRel x (fun i => liftRow d v i) := by rwa [hv']
    have orth := (liftRow_affineRel_iff d x v).1 affine
    have ker : Submodule.span ℝ (range w) ≤ (innerSL ℝ v).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact orth i
    have vm : v ∈ (Submodule.span ℝ (range w))ᗮ :=
      (Submodule.mem_orthogonal' _ _).2 fun _ hz => ker hz
    rw [cross_orthogonal_span ((cross_ne_zero_iff w).1 h)] at vm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.1 vm
    have scaled : (c*‖cross w‖) • u = v := by rw [←smul_smul,coeff,hc]
    refine ⟨c*‖cross w‖,funext fun i => ?_⟩
    rw [← hv i, ← scaled, liftRow_smul]
    rfl

/-- A full-support affine relation spanning all relations implies ordinary
affine general position. A relation on a deleted subfamily extends by zero
at the omitted index, so its scalar multiple on the full family vanishes. -/
theorem genPos_of_span {d : ℕ} {x : Fin (d+2) → Pt d} {l : Fin (d+2) → ℝ}
    (nz : ∀ j, l j ≠ 0) (spans : ∀ w, IsAffRel x w → ∃ c : ℝ, w = c • l) : GenPos x := by
  classical
  intro j
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro w hw hp i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hp
  let w' (a : Fin (d+2)) := if ha : a ≠ j then w ⟨a,ha⟩ else 0
  have atBase : w' j = 0 := by simp [w']
  have atSide (a : {a : Fin (d+2) // a ≠ j}) : w' a.val=w a := by simp [w',a.2]
  have rel : IsAffRel x w' := by
    constructor
    · rw [Fintype.sum_eq_add_sum_subtype_ne w' j, atBase, zero_add]
      simpa only [atSide] using hw
    · rw [Fintype.sum_eq_add_sum_subtype_ne (fun a => w' a • x a) j, atBase, zero_smul, zero_add]
      simpa only [atSide] using hp
  obtain ⟨c,e⟩ := spans w' rel
  have scalar : c * l j = 0 := (congrFun e j).symm.trans atBase
  have cz := (mul_eq_zero.mp scalar).resolve_right (nz j)
  rw [← atSide i, e, cz, zero_smul]
  rfl

/-- Positive coordinates of a direction in the original sample indexing. -/
def directionPositive (d : ℕ) (u : sphere (0 : Pt (d+1)) 1) : Finset (Fin (d+2)) :=
  Finset.univ.filter fun i => 0 < liftRow d u.val i

/-- Negative coordinates of the same direction. -/
def directionNegative (d : ℕ) (u : sphere (0 : Pt (d+1)) 1) : Finset (Fin (d+2)) :=
  Finset.univ.filter fun i => liftRow d u.val i < 0

theorem liftRow_neg (d : ℕ) (v : Pt (d+1)) : liftRow d (-v) = -liftRow d v := by
  simpa only [neg_one_smul] using liftRow_smul d (-1) v

theorem directionPositive_neg (d : ℕ) (u : sphere (0 : Pt (d+1)) 1) :
    directionPositive d (-u) = directionNegative d u := by
  simp [directionPositive, directionNegative, coe_neg_sphere, liftRow_neg, PiLp.neg_apply]

theorem directionNegative_neg (d : ℕ) (u : sphere (0 : Pt (d+1)) 1) :
    directionNegative d (-u) = directionPositive d u := by
  rw [← directionPositive_neg, neg_neg]

theorem directionNegative_eq_compl (d : ℕ) (u : sphere (0 : Pt (d+1)) 1)
    (nz : ∀ i, liftRow d u.val i ≠ 0) : directionNegative d u = (directionPositive d u)ᶜ := by
  ext i
  simp only [directionNegative, directionPositive, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl, not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (nz i)⟩

theorem continuous_liftCoord (d : ℕ) (i : Fin (d+2)) :
    Continuous (fun u : sphere (0 : Pt (d+1)) 1 => liftRow d u.val i) :=
  (EuclideanSpace.proj i).continuous.comp ((continuous_liftRow d).comp continuous_subtype_val)

theorem measurable_directionPositive (d : ℕ) : Measurable (directionPositive d) := by
  apply measurable_finset_iff.mpr
  intro i
  simpa only [directionPositive, Finset.mem_filter, Finset.mem_univ, true_and] using
    measurable_const.lt (continuous_liftCoord d i).measurable

theorem measurable_directionNegative (d : ℕ) : Measurable (directionNegative d) := by
  simpa only [Function.comp_def, directionPositive_neg] using
    (measurable_directionPositive d).comp measurable_neg

end Youden
