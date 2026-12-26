module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TopComb.Arrangement.Poincare.LowerIntervals
public import TopComb.Arrangement.Regions
public import TopComb.Arrangement.Zaslavsky.Graphic

/-!
# The Poincaré polynomial of the complement of a complex hyperplane arrangement

Let `M` be the complement of finitely many linear hyperplanes in a complex vector space `V` of
dimension `n`. The Betti numbers of `M` are, up to signs, the coefficients of the characteristic
polynomial of the arrangement: `b_i(M) = (-1) ^ i [t ^ (n - i)] χ(t)`. In terms of the Poincaré
polynomials this is the formula `χ(t) = t ^ n π(M, -1 / t)`.

## Main results

* `bettiNumber_hyperplaneComplement_eq_sum`: **the `i`-th Betti number of `M` is the sum of the
  numbers `|μ(⊥, x)|` over the elements `x` of codimension `i` of the intersection lattice**, over
  every field of coefficients.
* `AffineArrangement.bettiNumber_eq_coeff_charPoly`: **the Betti numbers of `M` are the absolute
  values of the coefficients of the characteristic polynomial** (P. Orlik and L. Solomon).
* `AffineArrangement.bettiNumber_complexify_eq_coeff_charPoly`: the same for the complexification of
  a real arrangement and the characteristic polynomial of the real arrangement.
* `bettiNumber_braidArrangement_eq_coeff`: **the Betti numbers of the space of `d` different points
  in the plane** are the absolute values of the coefficients of `t (t - 1) ⋯ (t - d + 1)`
  (V. I. Arnold).

The proof evaluates the Goresky–MacPherson formula
`TopComb.bettiNumber_arrangementComplement_eq` with the homology of the lower intervals of
geometric lattices.

## References

* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math.
  56 (1980), 167–189.
* V. I. Arnold, *The cohomology ring of the colored braid group*, Math. Notes 5 (1969), 138–140.
* M. Goresky, R. MacPherson, *Stratified Morse theory*, Springer, 1988.
-/

@[expose] public section

open Module IncidenceAlgebra TauCeti Polynomial

namespace TopComb

section Complex

variable {ι V : Type} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] {A : ι → Submodule ℂ V}

/-- **The Betti numbers of the complement of a complex hyperplane arrangement**: the `i`-th Betti
number is the sum of the numbers `|μ(⊥, x)|` over the elements `x` of height `i` of the intersection
lattice, that is, over the intersections of codimension `i`. -/
theorem bettiNumber_hyperplaneComplement_eq_sum (F : Type) [Field F] (hA : ∀ i, IsCoatom (A i))
    [Fintype (IntersectionLattice A)] [DecidableEq (IntersectionLattice A)]
    [LocallyFiniteOrder (IntersectionLattice A)] (i : ℕ) :
    bettiNumber F (arrangementComplement A) i =
      ∑ x : IntersectionLattice A, if Order.height x = i then (mu ℤ ⊥ x).natAbs else 0 := by
  classical
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have := isAtomistic_intersectionLattice hA
  have := isUpperModularLattice_intersectionLattice hA
  rw [bettiNumber_arrangementComplement_eq A F (fun j => (hA j).1) i,
    Fintype.sum_eq_add_sum_subtype_ne _ (⊥ : IntersectionLattice A)]
  congr 1
  · rw [mu_self, Order.height_bot]
    by_cases hi : i = 0
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right fun h => hi (by exact_mod_cast h.symm)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hh := height_intersectionLattice hA x.1
    have hr : realCodim A x.1 = 2 * finrank ℂ (V ⧸ x.1.toSubmodule) := by
      rw [← Complex.finrank_real_complex, finrank_mul_finrank]
      rfl
    rw [hh, lowerIntervalBetti, finrank_augCellHomology_Ioo F x.2 hh, hr]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · norm_cast
      omega
    · norm_cast at h
      omega

end Complex

namespace AffineArrangement

/-- **The Orlik–Solomon formula for the Betti numbers.** For the hyperplanes `ker (l m)`, `l m ≠ 0`,
in a complex vector space of dimension `i + j`, the `i`-th Betti number of the complement is the
coefficient of `t ^ j` in the characteristic polynomial, multiplied by `(-1) ^ i`. -/
theorem bettiNumber_eq_coeff_charPoly {ι V : Type} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {l : ι → V →ₗ[ℂ] ℂ} (hl : ∀ i, l i ≠ 0) (F : Type) [Field F] {i j : ℕ}
    (hij : i + j = finrank ℂ V) :
    (bettiNumber F (arrangementComplement fun i => LinearMap.ker (l i)) i : ℤ) =
      (-1) ^ i * (charPoly (centralForms l)).coeff j := by
  classical
  have := Fintype.ofFinite (IntersectionLattice fun i => LinearMap.ker (l i))
  let _ : LocallyFiniteOrder (IntersectionLattice fun i => LinearMap.ker (l i)) :=
    Fintype.toLocallyFiniteOrder
  rw [coeff_charPoly_centralForms hl hij,
    bettiNumber_hyperplaneComplement_eq_sum F (isCoatom_ker hl)]
  push_cast
  rfl

/-- The Betti numbers of the complement of an arrangement of complex hyperplanes vanish in the
degrees greater than the dimension of the space. -/
theorem bettiNumber_eq_zero_of_finrank_lt {ι V : Type} [Finite ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {A : ι → Submodule ℂ V} (hA : ∀ i, IsCoatom (A i)) (F : Type) [Field F] {i : ℕ}
    (hi : finrank ℂ V < i) : bettiNumber F (arrangementComplement A) i = 0 := by
  classical
  have := Fintype.ofFinite (IntersectionLattice A)
  let _ : LocallyFiniteOrder (IntersectionLattice A) := Fintype.toLocallyFiniteOrder
  rw [bettiNumber_hyperplaneComplement_eq_sum F hA]
  refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => ?_
  rw [height_intersectionLattice hA x] at h
  have h1 : finrank ℂ (V ⧸ x.toSubmodule) = i := by exact_mod_cast h
  have h2 := x.toSubmodule.finrank_quotient_add_finrank
  omega

section Complexify

variable {ι κ : Type} [Fintype κ]

/-- The extension of a real linear form on `ℝ ^ κ` to a complex linear form on `ℂ ^ κ`. -/
noncomputable def complexForm (l : (κ → ℝ) →ₗ[ℝ] ℝ) : (κ → ℂ) →ₗ[ℂ] ℂ where
  toFun z := l (fun k => (z k).re) + l (fun k => (z k).im) * Complex.I
  map_add' z w := by
    have h1 : (fun k => ((z + w) k).re) = (fun k => (z k).re) + fun k => (w k).re := rfl
    have h2 : (fun k => ((z + w) k).im) = (fun k => (z k).im) + fun k => (w k).im := rfl
    rw [h1, h2, map_add, map_add]
    push_cast
    ring
  map_smul' c z := by
    have h1 : (fun k => ((c • z) k).re) = c.re • (fun k => (z k).re) - c.im • fun k => (z k).im :=
      funext fun k => Complex.mul_re _ _
    have h2 : (fun k => ((c • z) k).im) = c.re • (fun k => (z k).im) + c.im • fun k => (z k).re :=
      funext fun k => Complex.mul_im _ _
    rw [h1, h2, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, RingHom.id_apply]
    apply Complex.ext <;> simp

omit [Fintype κ] in
/-- The kernel of the extension of a real form is the complexification of its kernel. -/
theorem ker_complexForm (l : (κ → ℝ) →ₗ[ℝ] ℝ) :
    LinearMap.ker (complexForm l) = complexify (LinearMap.ker l) := by
  ext z
  rw [LinearMap.mem_ker, mem_complexify, LinearMap.mem_ker, LinearMap.mem_ker, Complex.ext_iff]
  simp [complexForm]

omit [Fintype κ] in
theorem complexForm_ne_zero {l : (κ → ℝ) →ₗ[ℝ] ℝ} (hl : l ≠ 0) : complexForm l ≠ 0 := by
  intro h
  refine hl (LinearMap.ext fun x => ?_)
  have h1 : (fun k => (x k : ℂ)) ∈ LinearMap.ker (complexForm l) := by
    rw [h]
    exact LinearMap.zero_apply _
  rw [ker_complexForm] at h1
  exact h1.1

/-- **The Betti numbers of the complement of a complexified real arrangement** in dimension `i + j`:
the `i`-th Betti number is the coefficient of `t ^ j` in the characteristic polynomial of the real
arrangement, multiplied by `(-1) ^ i`. By Zaslavsky's theorem the sum of these numbers is the number
of regions of the real arrangement. -/
theorem bettiNumber_complexify_eq_coeff_charPoly [Fintype ι] {l : ι → (κ → ℝ) →ₗ[ℝ] ℝ}
    (hl : ∀ i, l i ≠ 0) (F : Type) [Field F] {i j : ℕ} (hij : i + j = Fintype.card κ) :
    (bettiNumber F (arrangementComplement fun i => complexify (LinearMap.ker (l i))) i : ℤ) =
      (-1) ^ i * (charPoly (centralForms l)).coeff j := by
  classical
  have hA : ∀ i, IsCoatom (complexify (LinearMap.ker (l i))) := fun i => by
    rw [← ker_complexForm]
    exact isCoatom_ker (l := fun _ : Unit => complexForm (l i))
      (fun _ => complexForm_ne_zero (hl i)) ()
  have := Fintype.ofFinite (IntersectionLattice fun i => LinearMap.ker (l i))
  let _ : LocallyFiniteOrder (IntersectionLattice fun i => LinearMap.ker (l i)) :=
    Fintype.toLocallyFiniteOrder
  have := Fintype.ofFinite (IntersectionLattice fun i => complexify (LinearMap.ker (l i)))
  let _ : LocallyFiniteOrder (IntersectionLattice fun i => complexify (LinearMap.ker (l i))) :=
    Fintype.toLocallyFiniteOrder
  rw [coeff_charPoly_centralForms hl (hij.trans (finrank_fintype_fun_eq_card ℝ).symm),
    bettiNumber_hyperplaneComplement_eq_sum F hA]
  push_cast
  let e := intersectionLatticeComplexifyIso fun i => LinearMap.ker (l i)
  refine (Fintype.sum_equiv e.toEquiv _ _ fun x => ?_).symm
  have h1 : mu ℤ ⊥ (e x) = mu ℤ ⊥ x := by
    rw [← map_bot e]
    exact mu_eq_mu_of_orderEmbedding e.toOrderEmbedding fun q _ => e.surjective q
  change _ = if Order.height (e x) = i then |mu ℤ ⊥ (e x)| else 0
  rw [Order.height_orderIso, h1]

end Complexify

end AffineArrangement

/-- **The Betti numbers of the complement of the complex braid arrangement** (V. I. Arnold), the
space of `d` different points of the plane: for `i + j = d` the `i`-th Betti number is the
coefficient of `t ^ j` in `t (t - 1) ⋯ (t - d + 1)`, multiplied by `(-1) ^ i`. -/
theorem bettiNumber_braidArrangement_eq_coeff (F : Type) [Field F] {i j d : ℕ} (hij : i + j = d) :
    (bettiNumber F (arrangementComplement (braidArrangement ℂ (Fin d))) i : ℤ) =
      (-1) ^ i * (descPochhammer ℤ d).coeff j := by
  let l : {p : Fin d × Fin d // p.1 < p.2} → (Fin d → ℂ) →ₗ[ℂ] ℂ := fun p =>
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) p.1.1 - LinearMap.proj p.1.2
  have hker : (fun p => LinearMap.ker (l p)) = braidArrangement ℂ (Fin d) := by
    funext p
    ext x
    exact sub_eq_zero
  have hl : ∀ p, l p ≠ 0 := fun p h => by
    have h1 := (isCoatom_braidArrangement ℂ (Fin d) p).1
    rw [← hker] at h1
    exact h1 ((congrArg LinearMap.ker h).trans LinearMap.ker_zero)
  have h := AffineArrangement.bettiNumber_eq_coeff_charPoly hl F (i := i) (j := j)
    (by rw [hij, finrank_fin_fun])
  rw [hker] at h
  rw [h]
  have h2 := AffineArrangement.charPoly_braidForm (K := ℂ) (W := Fin d)
  rw [Fintype.card_fin] at h2
  rw [← h2]
  rfl

end TopComb
