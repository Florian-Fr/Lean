module

public import TopComb.Index.JoinHeight
public import TopComb.Rips.Plateau.Basic

/-!
# The Stiefel–Whitney height of the join with the space of inscribed simplices

For `m ≥ 1` the height of `J_m = S^m ∗ F_m` is `m + 1` plus the height of the space `F_m` of regular
simplices inscribed in `S^m` (`ht_simplexJoin`). This is Proposition 5.1 of S. Lim, F. Mémoli,
Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355, for the
space `X = F_m`; the general statement is `Z2.ht_sphere_quotientJoin`.
-/

@[expose] public section

noncomputable section

open TopComb.Z2 TopComb.Examples TopComb.CriticalSphere TopComb.Discontinuity
  TopComb.AlexandrovSpaces

namespace TopComb.Rips.Plateau

/-- The identity from the unit sphere in the metric of `ℝ^{m+1}` to the unit sphere in the geodesic
metric. -/
def sphereToAngSphere (m : ℕ) : EquivariantMap ℤˣ (Sphere m) (AngSphere (SphereAmbient m)) where
  toContinuousMap := ⟨AngSphere.homeomorph.symm, AngSphere.homeomorph.symm.continuous⟩
  map_smul' g x := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [TauCeti.Sphere.neg_one_smul, neg_one_units_smul]
      rfl

/-- The identity from the unit sphere in the geodesic metric to the unit sphere in the metric of
`ℝ^{m+1}`. -/
def angSphereToSphere (m : ℕ) : EquivariantMap ℤˣ (AngSphere (SphereAmbient m)) (Sphere m) where
  toContinuousMap := ⟨AngSphere.homeomorph, AngSphere.homeomorph.continuous⟩
  map_smul' g x := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [TauCeti.Sphere.neg_one_smul, neg_one_units_smul]
      rfl

/-- **Proposition 5.1 of arXiv:2612.10355 for `F_m`**: `ht J_m = m + 1 + ht F_m` for `m ≥ 1`. -/
theorem ht_simplexJoin {m : ℕ} (hm : 1 ≤ m) :
    ht (SimplexJoin m) = ((m + 1 : ℕ) : WithBot ℕ∞) + ht (SimplexSpace m) := by
  have := isCancelSMul_simplexSpace hm
  exact ht_quotientJoin_of_equivariantMap m (sphereToAngSphere m) (angSphereToSphere m)

/-- `ht F_m ≤ n` implies `ht J_m ≤ m + 1 + n`. -/
theorem heightLE_simplexJoin {m n : ℕ} (hm : 1 ≤ m) (h : HeightLE (SimplexSpace m) n) :
    HeightLE (SimplexJoin m) (m + 1 + n) := by
  have := isCancelSMul_simplexSpace hm
  have := isCancelSMul_simplexJoin hm
  rw [← ht_le_iff, ht_simplexJoin hm, Nat.cast_add]
  exact add_le_add_right (ht_le_iff.mpr h) _

/-- `coind J_m ≤ m + 1 + ht F_m`. -/
theorem coind_simplexJoin_le {m : ℕ} (hm : 1 ≤ m) :
    coind (SimplexJoin m) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) + ht (SimplexSpace m) := by
  have := isCancelSMul_simplexJoin hm
  exact coind_le_ht.trans_eq (ht_simplexJoin hm)

end TopComb.Rips.Plateau
