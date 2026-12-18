module

public import GeodesicComplexity.FlatTorus
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Reflections in the sides of an octahedral face

For Section 3.3 of arXiv:2508.19362 use the three ambient coordinates on the positive face.
Reflection in its side opposite vertex `i` negates coordinate `i` and adds its old value to
each of the other two. This preserves distance within each plane of constant coordinate sum.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

/-- Ambient coordinates of a face. -/
abbrev Vec := EuclideanSpace ℝ (Fin 3)

/-- Reflection in the side where coordinate `i` vanishes. -/
def bounce (i : Fin 3) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun j => if j = i then -x i else x j + x i)

/-- The unfolded copy reached by crossing the sides in order `p`. -/
def imagePoint (p : Equiv.Perm (Fin 3)) (y : Vec) : Vec :=
  bounce (p 0) (bounce (p 1) (bounce (p 2) y))

/-- The positive face centre for edge length `2√3`. -/
def centre : Vec := WithLp.toLp 2 (fun _ => Real.sqrt 6 / 3)

lemma bounce_apply (i : Fin 3) (x : Vec) (j : Fin 3) :
    bounce i x j = if j = i then -x i else x j + x i := rfl

lemma sum_bounce (i : Fin 3) (x : Vec) : ∑ j, bounce i x j = ∑ j, x j := by
  fin_cases i <;> norm_num [Fin.sum_univ_three, bounce_apply] <;> ring

lemma bounce_fixed {i : Fin 3} {x : Vec} (h : x i = 0) : bounce i x = x := by
  ext j
  by_cases he : j = i
  · subst j
    simp [bounce_apply, h]
  · simp [bounce_apply, h, he]

lemma bounce_bounce (i : Fin 3) (x : Vec) : bounce i (bounce i x) = x := by
  ext j
  by_cases he : j = i
  · subst j
    simp [bounce_apply]
  · simp [bounce_apply, he]

lemma dist_bounce (i : Fin 3) {x y : Vec} (h : ∑ j, x j = ∑ j, y j) :
    dist (bounce i x) (bounce i y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  fin_cases i <;> norm_num [Fin.sum_univ_three, bounce_apply] at h ⊢
  · linear_combination 2 * (x 0 - y 0) * h
  · linear_combination 2 * (x 1 - y 1) * h
  · linear_combination 2 * (x 2 - y 2) * h

end GeodesicComplexity.Octahedron
