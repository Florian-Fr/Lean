module

public import TopComb.GroupTheory.ExteriorMultiplicative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Exterior power operations on virtual continuous representations

The signed exterior polynomial has constant term one. As a unit in formal
power series it therefore extends uniquely to differences. Rescaling the
variable by `−1` recovers the usual exterior operations and their addition
formula. Specializing a virtual difference at `−1` requires extra care,
since a denominator can vanish.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Limits Module

namespace TopComb.ExteriorCharacters

variable {k G : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

theorem contPoly_zero (V : ContFDRep k G) : (contPoly V).coeff 0 = 1 := by
  apply character_injective
  ext g
  change evalAt k g ((contPoly V).coeff 0) = evalAt k g 1
  rw [← Polynomial.coeff_map, evalAt_contPoly, Polynomial.coeff_zero_reverse,
    (LinearMap.charpoly_monic _).leadingCoeff, map_one]

/-- Embedding the signed polynomial in the units of the formal series ring. -/
def seriesUnit (V : ContFDRep k G) : (PowerSeries (contRepRing k G))ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff (contPoly V : PowerSeries (contRepRing k G))) by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, contPoly_zero]
      exact isUnit_one)).unit

@[simp] theorem seriesUnit_val (V : ContFDRep k G) :
    (seriesUnit V).val = (contPoly V : PowerSeries (contRepRing k G)) := rfl

/-- The signed total exterior power, regarded as an additive invariant. -/
def invariant :
    SplitK0.AdditiveInvariant (ContFDRep k G) (Additive (PowerSeries (contRepRing k G))ˣ) where
  obj V := Additive.ofMul (seriesUnit V)
  map_iso V W e := by
    apply congrArg Additive.ofMul
    apply Units.ext
    rw [seriesUnit_val, seriesUnit_val, contPoly_congr e]
  map_biprod V W := by
    change _ = Additive.ofMul (seriesUnit V * seriesUnit W)
    apply congrArg Additive.ofMul
    apply Units.ext
    rw [Units.val_mul, seriesUnit_val, seriesUnit_val, seriesUnit_val, contPoly_biprod,
      Polynomial.coe_mul]

/-- The signed series on the Grothendieck group. -/
def signedSeries (x : contRepRing k G) : PowerSeries (contRepRing k G) :=
  ((SplitK0.lift invariant x).toMul).val

@[simp] theorem signedSeries_of (V : ContFDRep k G) :
    signedSeries (SplitK0.of V) = (contPoly V : PowerSeries (contRepRing k G)) := by
  rw [signedSeries, SplitK0.lift_of]
  rfl

theorem signedSeries_add (x y : contRepRing k G) :
    signedSeries (x + y) = signedSeries x * signedSeries y := by
  rw [signedSeries, map_add]
  rfl

/-- The difference formula, with no division in the representation ring. -/
theorem signedSeries_sub (V W : ContFDRep k G) :
    signedSeries (SplitK0.of V - SplitK0.of W) *
      (contPoly W : PowerSeries (contRepRing k G)) = contPoly V := by
  rw [← signedSeries_of, ← signedSeries_add, sub_add_cancel, signedSeries_of]

/-- The usual total exterior power `λ_t` of a virtual representation. -/
def total (x : contRepRing k G) : PowerSeries (contRepRing k G) :=
  PowerSeries.rescale (-1) (signedSeries x)

@[simp] theorem total_zero : total (0 : contRepRing k G) = 1 := by
  rw [total, signedSeries, map_zero]
  exact map_one _

theorem total_add (x y : contRepRing k G) : total (x + y) = total x * total y := by
  rw [total, signedSeries_add, map_mul, total, total]

/-- The exterior operation `λ^i` on the full representation ring. -/
def operation (i : ℕ) (x : contRepRing k G) : contRepRing k G :=
  PowerSeries.coeff i (total x)

private theorem signs (R : Type*) [CommRing R] : (-1 : R) * (-1) = 1 := by simp

@[simp] theorem operation_of (V : ContFDRep k G) (i : ℕ) :
    operation i (SplitK0.of V) = SplitK0.of (contPower V i) := by
  rw [operation, total, PowerSeries.coeff_rescale, signedSeries_of,
    Polynomial.coeff_coe, contPoly_coeff, ← mul_assoc, ← mul_pow]
  rw [signs (contRepRing k G), one_pow, one_mul]

/-- The addition formula for two virtual representations. -/
theorem operation_add (i : ℕ) (x y : contRepRing k G) :
    operation i (x + y) =
      ∑ p ∈ Finset.antidiagonal i, operation p.1 x * operation p.2 y := by
  rw [operation, total_add, PowerSeries.coeff_mul]
  rfl

private theorem constant_of (V : ContFDRep k G) :
    PowerSeries.constantCoeff (total (SplitK0.of V)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, total, PowerSeries.coeff_rescale,
    signedSeries_of, Polynomial.coeff_coe, contPoly_zero, pow_zero, one_mul]

@[simp] theorem total_constant (x : contRepRing k G) :
    PowerSeries.constantCoeff (total x) = 1 := by
  obtain ⟨V, W, rfl⟩ := exists_difference x
  have h := total_add (SplitK0.of V - SplitK0.of W) (SplitK0.of W)
  rw [sub_add_cancel] at h
  have hh := congrArg PowerSeries.constantCoeff h
  rw [map_mul, constant_of, constant_of, mul_one] at hh
  exact hh.symm

@[simp] theorem operation_zero (x : contRepRing k G) : operation 0 x = 1 := by
  rw [operation, PowerSeries.coeff_zero_eq_constantCoeff, total_constant]

private theorem one_of (V : ContFDRep k G) :
    PowerSeries.coeff 1 (total (SplitK0.of V)) = SplitK0.of V := by
  change operation 1 _ = _
  rw [operation_of]
  apply character_injective
  rw [character_of, character_of]
  exact Representation.char_iso (Representation.exteriorPowerOneEquiv V.obj.ρ)

@[simp] theorem operation_one (x : contRepRing k G) : operation 1 x = x := by
  obtain ⟨V, W, rfl⟩ := exists_difference x
  have h := total_add (SplitK0.of V - SplitK0.of W) (SplitK0.of W)
  rw [sub_add_cancel] at h
  have hh := congrArg (PowerSeries.coeff 1) h
  rw [PowerSeries.coeff_one_mul, one_of, one_of, total_constant, total_constant,
    mul_one, mul_one] at hh
  exact eq_sub_iff_add_eq.mpr hh.symm

/-- Exterior powers of the direct sum as an equality of classes. -/
theorem contPower_biprod (V W : ContFDRep k G) (i : ℕ) :
    SplitK0.of (contPower (V ⊞ W) i) =
      ∑ p ∈ Finset.antidiagonal i, SplitK0.of (contPower V p.1) * SplitK0.of (contPower W p.2) := by
  rw [← operation_of, SplitK0.of_biprod, operation_add]
  simp only [operation_of]

end TopComb.ExteriorCharacters
