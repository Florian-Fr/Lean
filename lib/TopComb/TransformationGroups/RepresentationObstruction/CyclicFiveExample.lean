module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TopComb.TransformationGroups.EquivariantJoinMapsFiniteHomotopy

/-!
# An example of representations of the cyclic group of order five

Computations in the ring `ℤ[t]/(1 - t⁵)` for the element `φ = 2 - t² - t³`, which is the difference
of the representations `8 + t² + t³` and `6 + 2t² + 2t³` of `ℤ₅`: it is divisible by `(1 - t)²` but
not by `(1 - t)³`. Hence these are not the representations at two fixed points of an action of `ℤ₅`
on a manifold `M` with `π_i(M) = 0` for `i ≤ 4`. See G. E. Bredon, *Introduction to Compact
Transformation Groups*, Remarks after Corollary VI.10.4 (pp. 358–359).
-/

@[expose] public section

open Polynomial

namespace TopComb.KTheory.CyclicRepRing

/-- `2 - t² - t³ = (1 - t)(2 + 2t + t²)` in `ℤ[t]/(1 - t⁵)`. -/
theorem five_eq_mul : 2 - gen 5 ^ 2 - gen 5 ^ 3 = (1 - gen 5) * (2 + 2 * gen 5 + gen 5 ^ 2) := by
  ring

/-- `2 - t² - t³ = (1 - t)²(1 + 2t + 2t² + t³)` in `ℤ[t]/(1 - t⁵)`. -/
theorem five_eq_sq_mul : 2 - gen 5 ^ 2 - gen 5 ^ 3 =
    (1 - gen 5) ^ 2 * (1 + 2 * gen 5 + 2 * gen 5 ^ 2 + gen 5 ^ 3) := by
  linear_combination (-1 : CyclicRepRing 5) * gen_pow 5

/-- `(1 - t)²(2 - t² - t³) = 1 - 4t + t² + t³ + t⁴` in `ℤ[t]/(1 - t⁵)`. -/
theorem five_sq_mul : (1 - gen 5) ^ 2 * (2 - gen 5 ^ 2 - gen 5 ^ 3) =
    1 - 4 * gen 5 + gen 5 ^ 2 + gen 5 ^ 3 + gen 5 ^ 4 := by
  linear_combination (-1 : CyclicRepRing 5) * gen_pow 5

/-- `(1 - t)³(2 - t² - t³) = -5t + 5t²` in `ℤ[t]/(1 - t⁵)`. -/
theorem five_cube_mul : (1 - gen 5) ^ 3 * (2 - gen 5 ^ 2 - gen 5 ^ 3) =
    -5 * gen 5 + 5 * gen 5 ^ 2 := by
  linear_combination (gen 5 - 2) * gen_pow 5

/-- A unipotent matrix of order five over the field with five elements. -/
def fiveMatrix : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![1, 1, 0; 0, 1, 1; 0, 0, 1]

/-- The element `2 - t² - t³` of `ℤ[t]/(1 - t⁵)` is not divisible by `(1 - t)³`. -/
theorem not_five_cube_dvd : ¬ (1 - gen 5) ^ 3 ∣ 2 - gen 5 ^ 2 - gen 5 ^ 3 := by
  let f : CyclicRepRing 5 →+* Matrix (Fin 3) (Fin 3) (ZMod 5) :=
    Ideal.Quotient.lift _ (aeval (R := ℤ) fiveMatrix : ℤ[X] →ₐ[ℤ] _).toRingHom fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      have h : (aeval (R := ℤ) fiveMatrix) (1 - X ^ 5 : ℤ[X]) = 0 := by
        rw [map_sub, map_one, map_pow, aeval_X]
        decide
      exact (map_mul (aeval (R := ℤ) fiveMatrix) _ b).trans (by rw [h, zero_mul])
  have hf : f (gen 5) = fiveMatrix := aeval_X (R := ℤ) fiveMatrix
  rintro ⟨b, hb⟩
  have h := congrArg f hb
  rw [map_mul, map_pow, map_sub, map_sub, map_sub, map_pow, map_pow, map_one, hf,
    show f 2 = 2 from map_ofNat f 2, show (1 - fiveMatrix) ^ 3 = 0 by decide, zero_mul] at h
  exact absurd h (by decide)

/-- The element `1 - 4t + t² + t³ + t⁴` of `ℤ[t]/(1 - t⁵)` is not divisible by `5`. -/
theorem not_five_dvd :
    ¬ (5 : CyclicRepRing 5) ∣ 1 - 4 * gen 5 + gen 5 ^ 2 + gen 5 ^ 3 + gen 5 ^ 4 := fun h ↦ by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hd : 1 - gen 5 ∣ 2 - gen 5 ^ 2 - gen 5 ^ 3 := ⟨_, five_eq_mul⟩
  refine not_five_cube_dvd ((one_sub_pow_dvd_iff (p := 5) (n := 3) (h := 1) (i := 2)
    ((one_sub_gen_dvd_iff _).1 hd) (by norm_num) (by norm_num)).2 ?_)
  rw [five_sq_mul, pow_one]
  exact_mod_cast h

end TopComb.KTheory.CyclicRepRing

namespace TopComb

open Function CategoryTheory TopComb.KTheory
open scoped Manifold ContDiff

/-- The cohomology of a group with coefficients in the zero module is zero. -/
theorem subsingleton_groupCohomology_of_subsingleton {k G : Type} [CommRing k] [Group G]
    (A : Rep.{0} k G) [h : Subsingleton A] (n : ℕ) : Subsingleton (groupCohomology A n) :=
  ModuleCat.subsingleton_of_isZero
    ((groupCohomology.functor k G n).map_isZero ((Rep.isZero_iff A).2 h))

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G] [Finite G]
  {χ : G →ₜ* Circle}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [SimplyConnectedSpace M] [MulAction G M] [ContinuousConstSMul G M] [ContMDiffSMul J IM ∞ G M]
  {x y : M} (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- If the cyclic group of order five acts smoothly on the simply connected manifold `M` with fixed
points `x` and `y`, and `π_i(M) = 0` for `2 ≤ i ≤ 4`, then the difference of the representations
at `x` and `y` is not `2 - t² - t³`. See G. E. Bredon, *Introduction to Compact Transformation
Groups*, Remarks after Corollary VI.10.4 (pp. 358–359). -/
theorem tangentDifference_ne_of_card_eq_five (hp : Nat.card G = 5) (hχ : Injective χ)
    (hM : ∀ i, 2 ≤ i → i ≤ 4 → Subsingleton (HomotopyGroup (Fin i) M x)) :
    (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) ≠
      2 - CyclicRepRing.gen (Nat.card G) ^ 2 - CyclicRepRing.gen (Nat.card G) ^ 3 := by
  have key : ∀ q, q = 5 → ¬ (1 - CyclicRepRing.gen q) ^ 3 ∣
      2 - CyclicRepRing.gen q ^ 2 - CyclicRepRing.gen q ^ 3 := by
    rintro _ rfl
    exact CyclicRepRing.not_five_cube_dvd
  have h := one_sub_pow_dvd_of_injective J IM hx hy hχ 3 fun i hi ↦ by
    have : Subsingleton (homotopyRep hx i) := hM (i + 2) (by omega) (by omega)
    exact subsingleton_groupCohomology_of_subsingleton _ _
  intro he
  exact key _ hp (he ▸ h)

end TopComb
