module

public import TopComb.LensSpace.Sphere
public import TopComb.Index.CyclicSphere

/-!
# The index of the spheres over lens spaces

For units `ℓ₀, …, ℓ_k` of `ℤ/m` the unit sphere of `ℂ^{k+1}` with the action
`a • (zⱼ) = (e^{2πi ℓⱼ a/m} zⱼ)` of `ℤ/m` occurs as `LensSphere m ℓ`, the universal covering of a
lens space, and as `CyclicSphere.diagSphere m ℓ` in the computation of indices. The identity is an
equivariant homeomorphism (`LensSphere.diagSphereHomeomorph`). So the `ℤ/m`-index of
`LensSphere m ℓ` is its dimension `2k + 1` for `m ≥ 2` (`LensSphere.gIndex_eq`), and an equivariant
map between two of these spheres does not lower the dimension
(`LensSphere.le_of_equivariantMap`).
-/

@[expose] public section

noncomputable section

namespace TopComb

open CyclicSphere

variable {m : ℕ} [NeZero m] {k : ℕ}

/-- The character of `ℤ/m` in the definition of `CyclicSphere.diagSphere` is Mathlib's
`ZMod.toCircle`, `j ↦ e^{2πij/m}`. -/
theorem CyclicSphere.chi_ofAdd (j : ZMod m) : chi m (Multiplicative.ofAdd j) = ZMod.toCircle j := by
  apply Circle.ext
  change ((rot m j).toCircle : ℂ) = _
  rw [rot_eq, Real.Angle.toCircle_coe, Circle.coe_exp, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

namespace LensSphere

variable (ℓ : Fin (k + 1) → (ZMod m)ˣ)

/-- **The two forms of the sphere of a free representation of `ℤ/m` agree**: the identity of the
unit sphere of `ℂ^{k+1}` is an equivariant homeomorphism from `LensSphere m ℓ` to
`CyclicSphere.diagSphere m ℓ`. -/
def diagSphereHomeomorph :
    EquivariantHomeomorph (Multiplicative (ZMod m)) (LensSphere m ℓ) (diagSphere m ℓ) where
  toHomeomorph := toSphere ℓ
  map_smul' a x := diagSphere.ext m <| PiLp.ext fun j => by
    rw [diagSphere.val_smul, wsmulFun_apply, wchi, chi_ofAdd]
    exact coord_smul a x j

/-- The homeomorphism keeps the coordinates in `ℂ^{k+1}`. -/
@[simp]
theorem val_diagSphereHomeomorph (x : LensSphere m ℓ) :
    diagSphere.val m (diagSphereHomeomorph ℓ x) = x.coord := rfl

/-- The inverse homeomorphism keeps the coordinates in `ℂ^{k+1}`. -/
@[simp]
theorem coord_diagSphereHomeomorph_symm (z : diagSphere m ℓ) :
    ((diagSphereHomeomorph ℓ).symm z).coord = diagSphere.val m z := rfl

variable [Fact (1 < m)]

/-- **The `ℤ/m`-index of the sphere `S(ℓ₀, …, ℓ_k) ⊆ ℂ^{k+1}`** over a lens space is its dimension
`2k + 1`, for `m ≥ 2`. -/
@[simp]
theorem gIndex_eq :
    GIndex.gIndex (Multiplicative (ZMod m)) (LensSphere m ℓ) = (2 * k + 1 : ℕ) :=
  le_antisymm
    ((GIndex.gIndex_mono (diagSphereHomeomorph ℓ).toEquivariantMap).trans_eq (gIndex_sphereW m ℓ))
    ((gIndex_sphereW m ℓ).symm.trans_le
      (GIndex.gIndex_mono (diagSphereHomeomorph ℓ).symm.toEquivariantMap))

/-- **Borsuk–Ulam for `ℤ/m`**, `m ≥ 2`: an equivariant map from the sphere `S(ℓ₀, …, ℓ_k)` of
`ℂ^{k+1}` to the sphere `S(ℓ'₀, …, ℓ'_n)` of `ℂ^{n+1}` exists only for `k ≤ n`. -/
theorem le_of_equivariantMap {n : ℕ} {ℓ : Fin (k + 1) → (ZMod m)ˣ} {ℓ' : Fin (n + 1) → (ZMod m)ˣ}
    (f : EquivariantMap (Multiplicative (ZMod m)) (LensSphere m ℓ) (LensSphere m ℓ')) : k ≤ n := by
  have h := GIndex.gIndex_mono f
  rw [gIndex_eq, gIndex_eq, Nat.cast_le] at h
  omega

end LensSphere

end TopComb
