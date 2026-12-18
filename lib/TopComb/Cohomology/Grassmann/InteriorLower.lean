module

public import TopComb.Cohomology.Grassmann.ModTwoCut
public import TopComb.Cohomology.Grassmann.ModTwoHeight
public import TopComb.Cohomology.Grassmann.ProjectiveDetectionModTwo
public import TopComb.Cohomology.Grassmann.IndependentLines
public import TopComb.Cohomology.Grassmann.HeightMono

@[expose] public section

/-!
# Detecting powers of the orientation class

On the open set of independent lines, the orientation of their span has class
the sum of the line classes. A vanishing power there would force the product
with the Vandermonde to vanish on the entire product of projective spaces.
-/

noncomputable section

namespace TopComb.Geometry

open ModTwoAlternant Height
open TopComb.Postnikov (pull)

theorem mono_grassmann_ne_zero_of_alternant {k : ℕ+} {n m : ℕ} (hp :
    (∑ i, (MvPolynomial.X i : Roots k.val)) ^ m ∉ annihilator k.val (n+1)) :
    mono (grassmannOrientationClass k (n+1)) m ≠ 0 := by
  obtain ⟨U, ho, hU, g, hg⟩ := independent_lines k n
  intro hz
  have hh := congrArg (pull g R m) hz
  rw [pull_mono, hg, ← pull_mono, map_zero] at hh
  apply projective_eval_ne_zero _ (mt mem_annihilator.mpr hp)
  exact cut_vandermonde m U ho hU hh

theorem grassmann_orientation_ht_interior_lower {k : ℕ+} {N s : ℕ} (hk : 2 ≤ k.val)
    (hd : k.val + k.val ≤ N) (hlo : 2^s < N) (hhi : N ≤ 2^(s+1)) :
    (interiorHeight k.val N s : WithBot ℕ∞) ≤ grassmannOrientationHeight k N := by
  cases N with
  | zero => omega
  | succ n =>
    rw [le_grassmannOrientationHeight_iff (by omega)]
    exact mono_grassmann_ne_zero_of_alternant
      (sum_X_pow_notMem_annihilator_interior hk hd hlo hhi)

end TopComb.Geometry
