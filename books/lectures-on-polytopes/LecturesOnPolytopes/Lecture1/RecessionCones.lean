module

public import LecturesOnPolytopes.Lecture1.Homogenization
public import PaperLib.Optimization.IntegerProgramming.Basic
public import TauCeti.Analysis.Convex.Homogenization

/-!
# Lecture 1: recession cones and homogenizations of polyhedra given by inequalities

G. M. Ziegler, *Lectures on Polytopes*, Section 1.5, pp. 43–45.

`Set.recessionCone ℝ P` is the set of the vectors `y` with `x + t y ∈ P` for all `x ∈ P` and all
`t ≥ 0`, and `Matrix.halfspacePolyhedron A z` is `P(A, z) = {x | A x ≤ z}`. The homogenization
`homog P` consists of the vectors `t (1, x)` with `x ∈ P` and `t > 0` and of the vectors `(0, y)`
with `y` in the recession cone. Propositions 1.12 and 1.14 are stated for nonempty polyhedra.
-/

public section

open Set Matrix

namespace LecturesOnPolytopes

/-- **The recession cone is a convex cone** (p. 44): it contains `0`, it is convex, and it is closed
under multiplication by nonnegative numbers. -/
theorem page_44_recessionCone {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    (∀ y, y ∈ recessionCone ℝ P ↔ ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ P) ∧
      0 ∈ recessionCone ℝ P ∧ Convex ℝ (recessionCone ℝ P : Set E) ∧
      ∀ y ∈ recessionCone ℝ P, ∀ t : ℝ, 0 ≤ t → t • y ∈ recessionCone ℝ P :=
  ⟨fun _ => mem_recessionCone, zero_mem _, PointedCone.convex _, fun _ hy _ ht =>
    (recessionCone ℝ P).smul_mem ht hy⟩

variable {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {z : Fin m → ℝ}

/-- **Proposition 1.12(i)** (p. 44). The recession cone of the nonempty polyhedron `P(A, z)` is the
polyhedron `P(A, 0)`. -/
theorem proposition_1_12_i (hne : (A.halfspacePolyhedron z).Nonempty) :
    (recessionCone ℝ (A.halfspacePolyhedron z) : Set (Fin d → ℝ)) = A.halfspacePolyhedron 0 :=
  recessionCone_halfspacePolyhedron hne

/-- **Proposition 1.14(i)** (p. 45). The homogenization of the nonempty polyhedron `P(A, z)` is the
polyhedron of the vectors `(x₀, x)` with `x₀ ≥ 0` and `A x ≤ x₀ z`. -/
theorem proposition_1_14_i (hne : (A.halfspacePolyhedron z).Nonempty) :
    homog (A.halfspacePolyhedron z) = {p : ℝ × (Fin d → ℝ) | 0 ≤ p.1 ∧ A *ᵥ p.2 ≤ p.1 • z} := by
  have hrec : ∀ y, y ∈ recessionCone ℝ (A.halfspacePolyhedron z) ↔ A *ᵥ y ≤ 0 := fun y => by
    rw [← SetLike.mem_coe, proposition_1_12_i hne]
    rfl
  ext ⟨t, x⟩
  constructor
  · rintro (⟨s, hs, y, hy, h⟩ | ⟨y, hy, h⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have hy' : A *ᵥ y ≤ z := hy
      refine ⟨by simpa using hs.le, ?_⟩
      simpa [mulVec_smul] using smul_le_smul_of_nonneg_left hy' hs.le
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp only at h₁ h₂
      subst h₁ h₂
      exact ⟨le_rfl, by simpa using (hrec _).1 hy⟩
  · rintro ⟨ht, hx⟩
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht
    · exact Or.inr ⟨x, (hrec x).2 (by simpa using hx), rfl⟩
    · refine Or.inl ⟨t, ht, t⁻¹ • x, ?_, ?_⟩
      · change A *ᵥ (t⁻¹ • x) ≤ z
        rw [mulVec_smul, inv_smul_le_iff_of_pos ht]
        exact hx
      · simp [smul_smul, ht.ne']

end LecturesOnPolytopes
