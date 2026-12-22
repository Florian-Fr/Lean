module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An odd invariant of unordered tetrahedra

For Remark 5.7 of arXiv:2301.00246, take the three differences of opposite
edge midpoints of an unordered tetrahedron. A reordering permutes these vectors
and changes an even number of signs. Form the product of the three linear
polynomials whose constant terms are the horizontal projections, in complex
coordinates, and whose linear terms are the heights. Its first two coefficients
cannot vanish simultaneously for a nondegenerate tetrahedron. These coefficients
provide four real coordinates which all change sign under the antipodal map.
-/

noncomputable section
namespace GHSpheres.Katz

abbrev FrameSpace := EuclideanSpace ℝ (Fin 3)

namespace FrameData

def d₁ (v : Fin 4 → FrameSpace) := v 0 + v 1 - v 2 - v 3
def d₂ (v : Fin 4 → FrameSpace) := v 0 + v 2 - v 1 - v 3
def d₃ (v : Fin 4 → FrameSpace) := v 0 + v 3 - v 1 - v 2

def xy (x : FrameSpace) : ℂ := x 0 + x 1 * Complex.I

def coeff (x y z : FrameSpace) : ℂ × ℂ :=
  (xy x * xy y * xy z,
   x 2 * xy y * xy z + xy x * y 2 * xy z + xy x * xy y * z 2)

def coord (p : ℂ × ℂ) : Fin 4 → ℝ :=
  ![p.1.re, p.1.im, p.2.re, p.2.im]

end FrameData

open FrameData

/-- The constant and linear coefficients of the product, in real coordinates. -/
def frame (v : Fin 4 → FrameSpace) : Fin 4 → ℝ :=
  coord (coeff (d₁ v) (d₂ v) (d₃ v))

theorem continuous_frame : Continuous frame := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [frame, coord, coeff, xy, d₁, d₂, d₃] <;> fun_prop

private theorem xy_neg (x : FrameSpace) : xy (-x) = -xy x := by
  simp [xy]
  ring

private theorem coeff_neg (x y z : FrameSpace) : coeff (-x) (-y) (-z) = -coeff x y z := by
  apply Prod.ext <;> simp [coeff, xy_neg]; ring

theorem frame_neg (v : Fin 4 → FrameSpace) : frame (-v) = -frame v := by
  have h₁ : d₁ (-v) = -d₁ v := by simp [d₁]; abel
  have h₂ : d₂ (-v) = -d₂ v := by simp [d₂]; abel
  have h₃ : d₃ (-v) = -d₃ v := by simp [d₃]; abel
  rw [frame, frame, h₁, h₂, h₃, coeff_neg]
  ext i
  fin_cases i <;> simp [coord]

private theorem coeff₁ (x y z : FrameSpace) : coeff x z y = coeff x y z := by
  apply Prod.ext <;> simp only [coeff] <;> ring

private theorem coeff₂ (x y z : FrameSpace) : coeff z y x = coeff x y z := by
  apply Prod.ext <;> simp only [coeff] <;> ring

private theorem coeff₃ (x y z : FrameSpace) : coeff y x z = coeff x y z := by
  apply Prod.ext <;> simp only [coeff] <;> ring

private theorem coeff₀ (x y z : FrameSpace) : coeff x (-z) (-y) = coeff x y z := by
  apply Prod.ext <;> simp [coeff, xy_neg] <;> ring

private theorem coeff₄ (x y z : FrameSpace) : coeff (-z) y (-x) = coeff x y z := by
  rw [coeff₃, coeff₀, coeff₃, coeff₂]

private theorem coeff₅ (x y z : FrameSpace) : coeff (-y) (-x) z = coeff x y z := by
  rw [coeff₂, coeff₀, coeff₂, coeff₃]

private theorem frame_swap (v : Fin 4 → FrameSpace) (i j : Fin 4) (h : i < j) :
    frame (v ∘ Equiv.swap i j) = frame v := by
  unfold frame
  apply congrArg coord
  fin_cases i <;> fin_cases j <;> try exact False.elim ((by decide : ¬ _) h)
  · refine Eq.trans ?_ (coeff₀ _ _ _)
    unfold d₁ d₂ d₃
    congr 1 <;> simp [Equiv.swap_apply_def] <;> abel
  · refine Eq.trans ?_ (coeff₄ _ _ _)
    unfold d₁ d₂ d₃
    congr 1 <;> simp [Equiv.swap_apply_def] <;> abel
  · refine Eq.trans ?_ (coeff₅ _ _ _)
    unfold d₁ d₂ d₃
    congr 1 <;> simp [Equiv.swap_apply_def] <;> abel
  · refine Eq.trans ?_ (coeff₃ _ _ _)
    unfold d₁ d₂ d₃
    congr 1; simp [Equiv.swap_apply_def]; abel
  · refine Eq.trans ?_ (coeff₂ _ _ _)
    unfold d₁ d₂ d₃
    congr 1 <;> simp [Equiv.swap_apply_def] <;> abel
  · refine Eq.trans ?_ (coeff₁ _ _ _)
    unfold d₁ d₂ d₃
    congr 1; simp [Equiv.swap_apply_def]; abel

theorem frame_perm (v : Fin 4 → FrameSpace) (e : Equiv.Perm (Fin 4)) :
    frame (v ∘ e) = frame v := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap e i j h ih =>
    change frame ((v ∘ e) ∘ Equiv.swap i j) = _
    rcases lt_or_gt_of_ne h with h | h
    · exact (frame_swap _ _ _ h).trans ih
    · rw [Equiv.swap_comm]
      exact (frame_swap _ _ _ h).trans ih

private def independent (x y z : FrameSpace) : Prop :=
  ∀ a b c : ℝ, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0

private theorem independent_d (v : Fin 4 → FrameSpace) (h : AffineIndependent ℝ v) :
    independent (d₁ v) (d₂ v) (d₃ v) := by
  intro a b c he
  let w : Fin 4 → ℝ := ![a + b + c, a - b - c, b - a - c, c - a - b]
  have hw : ∑ i, w i = 0 := by simp [Fin.sum_univ_four, w]; ring
  have hv : ∑ i, w i • v i = 0 := by
    rw [← he]
    simp [Fin.sum_univ_four, w, d₁, d₂, d₃]
    module
  have h0 (i : Fin 4) := affineIndependent_iff.mp h Finset.univ w hw hv i (Finset.mem_univ _)
  have h1 : a + b + c = 0 := h0 0
  have h2 : a - b - c = 0 := h0 1
  have h3 : b - a - c = 0 := h0 2
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem xy_zero {x : FrameSpace} (h : xy x = 0) :
    x 0 = 0 ∧ x 1 = 0 := by
  simpa [xy] using Complex.ext_iff.mp h

private theorem vertical {x y : FrameSpace} (hx : xy x = 0) (hy : xy y = 0) :
    y 2 • x + (-x 2) • y = 0 := by
  apply PiLp.ext
  intro i
  obtain ⟨h₀, h₁⟩ := xy_zero hx
  obtain ⟨k₀, k₁⟩ := xy_zero hy
  fin_cases i <;> simp_all [smul_eq_mul, mul_comm]

private theorem coeff_of_vertical {x y z : FrameSpace}
    (h : independent x y z) (hx : xy x = 0) : coeff x y z ≠ 0 := by
  have hb : x 2 ≠ 0 := by
    intro hb
    obtain ⟨h₀, h₁⟩ := xy_zero hx
    have he : x = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [h₀, h₁, hb]
    exact one_ne_zero (h 1 0 0 (by simp [he])).1
  have hy : xy y ≠ 0 := by
    intro hy
    have he := h (y 2) (-x 2) 0 (by rw [vertical hx hy]; simp)
    exact hb (neg_eq_zero.mp he.2.1)
  have hz : xy z ≠ 0 := by
    intro hz
    have he := h (z 2) 0 (-x 2) (by simpa using vertical hx hz)
    exact hb (neg_eq_zero.mp he.2.2)
  intro h₀
  simpa [coeff, hx, hb, hy, hz] using congrArg Prod.snd h₀

private theorem coeff_ne_zero {x y z : FrameSpace} (h : independent x y z) :
    coeff x y z ≠ 0 := by
  intro he
  have hp : xy x * xy y * xy z = 0 := congrArg Prod.fst he
  rcases mul_eq_zero.mp hp with hxy | hz
  · rcases mul_eq_zero.mp hxy with hx | hy
    · exact coeff_of_vertical h hx he
    · have hi : independent y x z := by
        intro a b c h'
        have hh := h b a c (by rwa [add_comm (b • x) (a • y)])
        exact ⟨hh.2.1, hh.1, hh.2.2⟩
      exact coeff_of_vertical hi hy ((coeff₃ x y z).trans he)
  · have hi : independent z y x := by
      intro a b c h'
      have hh := h c b a (by rw [← h']; abel)
      exact ⟨hh.2.2, hh.2.1, hh.1⟩
    exact coeff_of_vertical hi hz ((coeff₂ x y z).trans he)

/-- The invariant of an affinely independent quadruple is nonzero. -/
theorem frame_ne_zero (v : Fin 4 → FrameSpace) (h : AffineIndependent ℝ v) :
    frame v ≠ 0 := by
  intro he
  apply coeff_ne_zero (independent_d v h)
  apply Prod.ext
  · exact Complex.ext (congrFun he 0) (congrFun he 1)
  · exact Complex.ext (congrFun he 2) (congrFun he 3)

end GHSpheres.Katz
