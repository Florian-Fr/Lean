module

public import TauCeti.Analysis.CayleyDickson.Quaternion
public import TauCeti.Algebra.CayleyDickson.Artin
public import TopComb.CechBorel.CayleyPlane.HopfSpaceLinear
public import TopComb.CechBorel.CayleyPlane.HopfSpaceSymmetry

/-!
# The Cayley projective plane

The Cayley numbers are the pairs `(a, b)` of quaternions with the product
`(a, b)(c, d) = (ac - d̄b, da + bc̄)`. The product of Cayley numbers of norm one is a map
`S⁷ × S⁷ → S⁷`, and the Cayley projective plane `Cay P²` is the mapping cone of its Hopf
construction `S¹⁵ → S⁸`. Its cohomology ring is that of a projective plane `P²(8)`, over every
commutative ring.

* `CayleyPlane`: the space;
* `isCohomologyProjectiveSpace_cayleyPlane`: `Cay P² ∼_R P²(8)`;
* `QuaternionPlane` and `isCohomologyProjectiveSpace_quaternionPlane`: the same for the quaternions.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (pp. 388–389).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech TauCeti
open scoped Quaternion InnerProductSpace

namespace TopComb.KTheory

/-- The Cayley numbers: the pairs of quaternions with `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
abbrev Cayley : Type := DivisionOctonionReal

/-- The product of Cayley numbers. -/
theorem cayley_mk_mul_mk (a b c d : ℍ) : ((⟨a, b⟩ : Cayley) * ⟨c, d⟩ : Cayley) =
    ⟨a * c - star d * b, d * a + b * star c⟩ := rfl

/-- The multiplication of the Cayley numbers, as a homogeneous map. -/
def cayleyMul : BiradialMap Cayley where
  toFun p := p.1 * p.2
  continuous_toFun := continuous_mul
  norm_map' a b := norm_mul a b
  map_smul_left' r _ a b := smul_mul_assoc r a b
  map_smul_right' r _ a b := mul_smul_comm r a b

/-- The multiplication of the quaternions, as a homogeneous map. -/
def quaternionMul : BiradialMap ℍ where
  toFun p := p.1 * p.2
  continuous_toFun := continuous_mul
  norm_map' a b := norm_mul a b
  map_smul_left' r _ a b := smul_mul_assoc r a b
  map_smul_right' r _ a b := mul_smul_comm r a b

/-- **The Cayley projective plane** `Cay P²`: the mapping cone of the Hopf construction
`S¹⁵ → S⁸` of the product of Cayley numbers. -/
abbrev CayleyPlane : Type := HopfSpace cayleyMul

/-- The mapping cone of the Hopf construction `S⁷ → S⁴` of the product of quaternions. -/
abbrev QuaternionPlane : Type := HopfSpace quaternionMul

theorem norm_cayley_one : ‖(1 : Cayley)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, CayleyDickson.norm_sq_eq_normSq, map_one, one_pow]

theorem finrank_cayley : finrank ℝ Cayley = 8 := DivisionOctonionReal.finrank_eq_eight

/-- **The cohomology ring of the Cayley projective plane** (Bredon, *Introduction to Compact
Transformation Groups*, p. 389): `Cay P² ∼_R P²(8)` for every commutative ring `R`, that is,
`Ȟ^*(Cay P²; R) = R[a]/(a³)` with `a` of degree `8`. -/
theorem isCohomologyProjectiveSpace_cayleyPlane (R : Type) [CommRing R] :
    IsCohomologyProjectiveSpace R CayleyPlane 2 8 :=
  HopfSpace.isCohomologyProjectiveSpace_of_linearIsometry cayleyMul finrank_cayley (by norm_num)
    norm_cayley_one norm_cayley_one .id .id one_mul mul_one

/-- `X ∼_R P²(4)` for the mapping cone `X` of the Hopf construction of the product of quaternions,
for every commutative ring `R`. -/
theorem isCohomologyProjectiveSpace_quaternionPlane (R : Type) [CommRing R] :
    IsCohomologyProjectiveSpace R QuaternionPlane 2 4 :=
  HopfSpace.isCohomologyProjectiveSpace_of_linearIsometry quaternionMul
    Quaternion.finrank_eq_four (by norm_num) norm_one norm_one .id .id one_mul mul_one

end TopComb.KTheory
