module

public import TopBounds.Attr
public import TopComb.Index.Height
public import TopComb.Cohomology.LieGroups.SpinHeight

@[expose] public section

/-!
# Spin groups

The compact spin group `Spin(n)` (`TopComb.Geometry.realCliffordSpinGroupZero n`, in the even
Clifford algebra of `ℝ^n` with a negative definite form) with the free involution `g ↦ -g`,
multiplication by the central element `-1` (`TopComb.Geometry.spinFlip n`), as a ℤ/2-space by the
action `TopComb.Geometry.spinSigns n`. Its orbit space is `SO(n)`: the projection
`Spin(n) → SO(n)` is the principal double cover `TopComb.Geometry.spin_principal n`, with
characteristic class `TopComb.Geometry.spinClass n ∈ H¹(SO(n); 𝔽₂)`.

* `spin.z2.coind`: `coind Spin(d + 1) ≥ d`, by an odd map `S^d → Spin(d + 1)`, `x ↦ x · b` for a
  fixed unit vector `b`; and `ht Spin(n) ≥ 2^{⌈log₂ n⌉} - 1`, from products of two projective test
  maps.
-/

namespace TopBounds.Spin

open TopComb TopComb.Geometry TauCeti _root_.CliffordAlgebra

/-- **`Spin(d + 1)` has ℤ/2-coindex at least `d`**: `x ↦ x · b`, a product of two unit vectors in
the Clifford algebra, is an odd map `S^d → Spin(d + 1)`, so `coind Spin(n) ≥ n - 1`. -/
@[topbounds "spin.z2.coind"]
theorem le_coind (d : ℕ) :
    letI := spinSigns (d + 1)
    (d : WithBot ℕ∞) ≤ Z2.coind (realCliffordSpinGroupZero (d + 1)) :=
  letI := spinSigns (d + 1)
  ((Z2.coindexGE_ofInvolution_iff (spinFlip_involutive (d + 1))).mpr
    (spin_reflection_coindex d)).le_coind

/-- **`Spin(d + 1)` has ℤ/2-coindex at least `d`**, for the involution `g ↦ -g`
(`TopComb.CoindexGE`, an odd map from `S^d`). -/
@[topbounds "spin.z2.coind"]
theorem coindexGE (d : ℕ) :
    CoindexGE (fun g : realCliffordSpinGroupZero (d + 1) => spinSign (d + 1) * g) d :=
  spin_reflection_coindex d

/-- **The height of `Spin(n)`**: for `n ≥ 2`, `ht Spin(n) ≥ 2^{⌈log₂ n⌉} - 1`, that is, the class
of the double cover `Spin(n) → SO(n)` has a nonzero power of degree `2^{⌈log₂ n⌉} - 1` in
`H^*(SO(n); 𝔽₂)`. -/
@[topbounds "spin.z2.coind"]
theorem heightGE (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    letI := spinSigns n
    Z2.HeightGE (realCliffordSpinGroupZero n) (maxPow n - 1) :=
  letI := spinSigns n
  (Z2.heightGE_iff_of_cover (spin_principal n)).mpr
    ⟨⟨1⟩, fun j hj hz => by
      have e := spinClass_eq n
      rw [e] at hz
      exact spin_top_power n hn (Height.persist _ hz (m := maxPow n - 2) (by omega))⟩

/-- **The height of `Spin(n)`**, for the numerical height: `ht Spin(n) ≥ 2^{⌈log₂ n⌉} - 1` for
`n ≥ 2`. -/
@[topbounds "spin.z2.coind"]
theorem le_ht (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    letI := spinSigns n
    ((maxPow n - 1 : ℕ) : WithBot ℕ∞) ≤ Z2.ht (realCliffordSpinGroupZero n) :=
  letI := spinSigns n
  (heightGE n hn).le_ht

/-- **The top power of the Spin class**: for `n ≥ 2`, the class `w ∈ H¹(SO(n); 𝔽₂)` of the double
cover `Spin(n) → SO(n)` has `w^{2^{⌈log₂ n⌉} - 1} ≠ 0` (`Height.power w j` is `w^{j+1}`). The
route of Corollary 28 of arXiv:2609.10402. -/
@[topbounds "spin.z2.coind"]
theorem power_ne_zero (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Height.power (spinClass n) (maxPow n - 2) ≠ 0 :=
  spin_top_power n hn

end TopBounds.Spin
