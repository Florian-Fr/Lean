module

public import TopComb.CircleSigns.ClassSeries
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-!
# The contribution of a fixed component to the `Â`-genus

Let the circle act on a manifold, `F` a component of the fixed set, `A` its even cohomology with
coefficients in a field `k`, `φ : A → k` the evaluation on the fundamental class. The normal bundle
of `F` is a sum of complex bundles `ν_m` on which the circle acts with weight `m ≠ 0`. The
contribution of `F` to the equivariant `Â`-genus is

`R_F(s) = φ (t ∏_m ∏_j (sᵐ e^{x_j/2} - s⁻ᵐ e^{-x_j/2})⁻¹)`,

the `x_j` the roots of `ν_m`, and `t = Â(F)`. Here `s` is an invertible element of a commutative
`k`-algebra `R`; in the applications `R` is the field `k(s)` or a ring of (Laurent) series.

* `TopComb.CircleSigns.expDiff a`: the series `a e^{x/2} - a⁻¹ e^{-x/2}`;
* `TopComb.CircleSigns.expDiffInv a`: its inverse, if `a - a⁻¹` is invertible;
* `TopComb.CircleSigns.functional φ R`: the extension of `φ` to `R ⊗ A → R`;
* `TopComb.CircleSigns.contribution`: the element `R_F(s)`;
* `map_contribution`: naturality in `R`.
-/

noncomputable section

open PowerSeries TauCeti TensorProduct

namespace TopComb.CircleSigns

universe u

/-! ### The factor of a weight -/

section Factor

variable (k : Type*) [Field k] [CharZero k] {R S : Type*} [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S]

/-- The exponential series `e^{c x}`, `c` in the ground field, with coefficients in `R`. -/
def expSeries (R : Type*) [CommRing R] [Algebra k R] (c : k) : R⟦X⟧ :=
  PowerSeries.map (algebraMap k R) (rescale c (exp k))

/-- The series `a e^{x/2} - a⁻¹ e^{-x/2}` for an invertible element `a`. -/
def expDiff (a : Rˣ) : R⟦X⟧ :=
  C (a : R) * expSeries k R 2⁻¹ - C ((a⁻¹ : Rˣ) : R) * expSeries k R (-2⁻¹)

variable {k}

theorem constantCoeff_expSeries (c : k) : constantCoeff (expSeries k R c) = 1 := by
  rw [expSeries, constCoeff_map, constCoeff_rescale, constantCoeff_exp, map_one]

theorem map_expSeries (θ : R →ₐ[k] S) (c : k) :
    PowerSeries.map (θ : R →+* S) (expSeries k R c) = expSeries k S c := by
  rw [expSeries, ← RingHom.comp_apply, ← PowerSeries.map_comp, θ.comp_algebraMap, expSeries]

theorem constantCoeff_expDiff (a : Rˣ) :
    constantCoeff (expDiff k a) = (a : R) - ((a⁻¹ : Rˣ) : R) := by
  rw [expDiff, map_sub, map_mul, map_mul, constantCoeff_expSeries, constantCoeff_expSeries,
    constantCoeff_C, constantCoeff_C, mul_one, mul_one]

theorem map_expDiff (θ : R →ₐ[k] S) (a : Rˣ) :
    PowerSeries.map (θ : R →+* S) (expDiff k a) = expDiff k (Units.map (θ : R →* S) a) := by
  rw [expDiff, map_sub, map_mul, map_mul, map_expSeries, map_expSeries, map_C, map_C, expDiff,
    ← map_inv]
  rfl

variable (k) in
/-- The series `1 / (a e^{x/2} - a⁻¹ e^{-x/2})`, for `a - a⁻¹` invertible. -/
def expDiffInv (a : Rˣ) : R⟦X⟧ := Ring.inverse (expDiff k a)

theorem isUnit_expDiff {a : Rˣ} (ha : IsUnit ((a : R) - ((a⁻¹ : Rˣ) : R))) :
    IsUnit (expDiff k a) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_expDiff]; exact ha

theorem expDiffInv_mul {a : Rˣ} (ha : IsUnit ((a : R) - ((a⁻¹ : Rˣ) : R))) :
    expDiffInv k a * expDiff k a = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_expDiff ha)

theorem isUnit_constantCoeff_expDiffInv {a : Rˣ} (ha : IsUnit ((a : R) - ((a⁻¹ : Rˣ) : R))) :
    IsUnit (constantCoeff (expDiffInv k a)) :=
  isUnit_iff_constantCoeff.1 (IsUnit.of_mul_eq_one _ (expDiffInv_mul ha))

omit [CharZero k] in
theorem isUnit_sub_inv_map (θ : R →ₐ[k] S) {a : Rˣ}
    (ha : IsUnit ((a : R) - ((a⁻¹ : Rˣ) : R))) :
    IsUnit ((Units.map (θ : R →* S) a : S) - (((Units.map (θ : R →* S) a)⁻¹ : Sˣ) : S)) := by
  have h := ha.map θ
  rw [map_sub] at h
  exact h

theorem map_expDiffInv (θ : R →ₐ[k] S) {a : Rˣ} (ha : IsUnit ((a : R) - ((a⁻¹ : Rˣ) : R))) :
    PowerSeries.map (θ : R →+* S) (expDiffInv k a) =
      expDiffInv k (Units.map (θ : R →* S) a) := by
  have h1 := congrArg (PowerSeries.map (θ : R →+* S)) (expDiffInv_mul (k := k) ha)
  rw [map_mul, map_expDiff, map_one] at h1
  have h2 := expDiffInv_mul (k := k) (isUnit_sub_inv_map θ ha)
  exact (isUnit_expDiff (isUnit_sub_inv_map θ ha)).mul_right_cancel (h1.trans h2.symm)

end Factor

/-! ### The functional with extended scalars -/

section Functional

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (φ : A →ₗ[k] k)

/-- The `R`-linear extension `R ⊗ A → R`, `r ⊗ a ↦ φ(a) r`, of a linear functional `φ`. -/
def functional (R : Type*) [CommRing R] [Algebra k R] : R ⊗[k] A →ₗ[R] R :=
  (AlgebraTensorModule.rid k R R).toLinearMap ∘ₗ φ.baseChange R

@[simp]
theorem functional_tmul {R : Type*} [CommRing R] [Algebra k R] (r : R) (a : A) :
    functional φ R (r ⊗ₜ a) = φ a • r := by
  simp [functional]

/-- Naturality of the extended functional. -/
theorem map_functional {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (θ : R →ₐ[k] S) (x : R ⊗[k] A) :
    θ (functional φ R x) = functional φ S (Algebra.TensorProduct.map θ (AlgHom.id k A) x) := by
  induction x with
  | tmul r a => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Functional

/-! ### The contribution -/

section Contribution

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]

/-- The structure of a `ℚ`-algebra on an algebra over a field of characteristic zero. -/
@[reducible]
def ratAlgebra (k : Type*) [Field k] [CharZero k] (D : Type*) [CommRing D] [Algebra k D] :
    Algebra ℚ D :=
  ((algebraMap k D).comp (algebraMap ℚ k)).toAlgebra

variable (A) in
/-- The inclusion `R → R ⊗ A`. -/
abbrev scalarHom (R : Type u) [CommRing R] [Algebra k R] : R →+* R ⊗[k] A :=
  (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A)

variable (A) in
/-- The inclusion `A → R ⊗ A`. -/
abbrev extendHom (R : Type u) [CommRing R] [Algebra k R] : A →+* R ⊗[k] A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)

/-- The value `∏ f(x_j)` of a class with characteristic series `f` over `R`, `x_j` the roots of a
polynomial over `A`, as an element of `R ⊗ A`. -/
def extendedValue {R : Type u} [CommRing R] [Algebra k R] (f : R⟦X⟧) (P : Polynomial A) :
    R ⊗[k] A :=
  let _ : Algebra ℚ (R ⊗[k] A) := ratAlgebra k _
  classValue (PowerSeries.map (scalarHom A R) f) (P.map (extendHom A R))

theorem map_extendedValue {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (θ : R →ₐ[k] S) {f : R⟦X⟧} (hf : IsUnit (constantCoeff f)) {P : Polynomial A}
    (hP : P.Monic) (hn : LowerNilpotent P) :
    Algebra.TensorProduct.map θ (AlgHom.id k A) (extendedValue f P) =
      extendedValue (PowerSeries.map (θ : R →+* S) f) P := by
  let _ : Algebra ℚ (R ⊗[k] A) := ratAlgebra k _
  let _ : Algebra ℚ (S ⊗[k] A) := ratAlgebra k _
  have h := map_classValue
    (Algebra.TensorProduct.map θ (AlgHom.id k A) : R ⊗[k] A →ₐ[k] S ⊗[k] A).toRingHom
    (f := PowerSeries.map (scalarHom A R) f) (by rw [constCoeff_map]; exact hf.map _)
    (hP.map (extendHom A R)) (hn.map _)
  refine h.trans ?_
  rw [extendedValue]
  congr 1
  refine (Polynomial.map_map _ _ P).trans (congrArg (Polynomial.map · P) ?_)
  ext x
  simp

theorem extendedValue_C_mul {R : Type u} [CommRing R] [Algebra k R] {c : R} (hc : IsUnit c)
    (f : R⟦X⟧) {P : Polynomial A} (hP : P.Monic) :
    extendedValue (k := k) (C c * f) P = (c ^ P.natDegree) • extendedValue (k := k) f P := by
  let _ : Algebra ℚ (R ⊗[k] A) := ratAlgebra k _
  nontriviality R ⊗[k] A
  rw [extendedValue, map_mul, map_C, classValue_C_mul (hc.map _), hP.natDegree_map, ← map_pow,
    Algebra.smul_def]
  rfl

variable {ι : Type*} [Fintype ι]

/-- **The contribution** `R_F(s) = φ (t ∏_i ∏_j (s^{m_i} e^{x_{ij}/2} - s^{-m_i} e^{-x_{ij}/2})⁻¹)`
of a component of the fixed set; `x_{ij}` are the roots of the polynomials `P_i`. -/
def contribution (φ : A →ₗ[k] k) (t : A) (m : ι → ℤ) (P : ι → Polynomial A) {R : Type u}
    [CommRing R] [Algebra k R] (s : Rˣ) : R :=
  functional φ R ((1 ⊗ₜ t) * ∏ i, extendedValue (expDiffInv k (s ^ m i)) (P i))

/-- **Naturality of the contribution** in the ring of scalars. -/
theorem map_contribution (φ : A →ₗ[k] k) (t : A) {m : ι → ℤ} {P : ι → Polynomial A}
    (hP : ∀ i, (P i).Monic) (hn : ∀ i, LowerNilpotent (P i)) {R S : Type u} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (θ : R →ₐ[k] S) {s : Rˣ}
    (hs : ∀ i, IsUnit (((s ^ m i : Rˣ) : R) - (((s ^ m i)⁻¹ : Rˣ) : R))) :
    θ (contribution φ t m P s) = contribution φ t m P (Units.map (θ : R →* S) s) := by
  rw [contribution, map_functional, map_mul, map_prod, contribution]
  congr 2
  · simp
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_extendedValue θ (isUnit_constantCoeff_expDiffInv (hs i)) (hP i) (hn i),
      map_expDiffInv θ (hs i), map_zpow]

end Contribution

end TopComb.CircleSigns
