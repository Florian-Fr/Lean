module

public import TopComb.DavisComplex.Spherical
public import TauCeti.GroupTheory.Coxeter.Poincare
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Finite.List

/-!
# The growth series of a Coxeter group

Let `cs : CoxeterSystem M W` be a Coxeter system with finitely many simple reflections, and let
`W(t) = ∑ t ^ ℓ(w)` be its growth series. For a spherical set `T` let `W_T(t)` be the growth
polynomial of `W_T` and `m T` its degree, the length of the longest element of `W_T`.

* `TopComb.DavisComplex.growthSeries`: the growth series.
* `TopComb.DavisComplex.sum_mul_growthSeries`: **the formula of R. Steinberg**
  `1 / W(t) = ∑ (-1) ^ |T| t ^ (m T) / W_T(t)`, where the sum runs over the spherical sets `T`,
  in the ring of formal power series.
* `TopComb.DavisComplex.exists_polynomial_mul_growthSeries`: the growth series is a rational
  function.
* `TopComb.DavisComplex.eval_inv_eq_sum_mul`: if the rational function `P / Q` represents `W(t)`,
  then `1 / W(x⁻¹) = ∑ (-1) ^ |T| / W_T(x)`, in the form `Q(x⁻¹) = (∑ (-1) ^ |T| / W_T(x)) P(x⁻¹)`.
* `TopComb.DavisComplex.eulerCharacteristic`: the number `χ(W) = ∑ (-1) ^ |T| / |W_T|`, and
  `1 / W(1) = χ(W)` (`TopComb.DavisComplex.eval_one_eq_eulerCharacteristic_mul`).

The proof counts the elements `w` of length `n` by the sets `T` of descents of `w`: these are the
products of a shortest coset representative of `W_T` and the longest element of `W_T`, and all sets
of descents are spherical.

## References

* R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968).
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open TopComb.Coxeter Finset

namespace TopComb.DavisComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

include cs in
/-- A Coxeter group with finitely many simple reflections has only finitely many elements of a given
length. -/
theorem finite_length_eq [Finite B] (n : ℕ) : {w : W | cs.length w = n}.Finite := by
  refine ((List.finite_length_le B n).image cs.wordProd).subset fun w hw => ?_
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  exact ⟨ω, (hω.eq.symm.trans hw).le, rfl⟩

/-- The generating function of the lengths of the elements of a subset `A` of a Coxeter group. -/
noncomputable def lengthSeries (A : Set W) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ({w | w ∈ A ∧ cs.length w = n}.ncard : ℤ)

/-- **The growth series** `∑ t ^ ℓ(w)` of a Coxeter group. -/
noncomputable def growthSeries : PowerSeries ℤ := lengthSeries cs Set.univ

theorem coeff_growthSeries (n : ℕ) :
    PowerSeries.coeff n (growthSeries cs) = ({w : W | cs.length w = n}.ncard : ℤ) := by
  simp [growthSeries, lengthSeries]

/-- If the multiplication is a bijection of `A × C` with `D` and lengths add, then the generating
functions multiply. -/
theorem lengthSeries_mul [Finite B] {A C D : Set W}
    (hmem : ∀ u ∈ A, ∀ v ∈ C, u * v ∈ D ∧ cs.length (u * v) = cs.length u + cs.length v)
    (hinj : ∀ u ∈ A, ∀ v ∈ C, ∀ u' ∈ A, ∀ v' ∈ C, u * v = u' * v' → u = u' ∧ v = v')
    (hsurj : ∀ w ∈ D, ∃ u ∈ A, ∃ v ∈ C, w = u * v) :
    lengthSeries cs D = lengthSeries cs A * lengthSeries cs C := by
  classical
  ext n
  have hf (X : Set W) (k : ℕ) : {w | w ∈ X ∧ cs.length w = k}.Finite :=
    (finite_length_eq cs k).subset fun _ h => h.2
  rw [PowerSeries.coeff_mul]
  simp only [lengthSeries, PowerSeries.coeff_mk]
  norm_cast
  simp only [Set.ncard_eq_toFinset_card _ (hf _ _), ← card_product]
  rw [← card_sigma]
  symm
  refine card_bij (fun p _ => p.2.1 * p.2.2) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, u, v⟩ hp
    simp only [mem_sigma, mem_antidiagonal, mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨hab, ⟨hu, hu'⟩, hv, hv'⟩ := hp
    have := hmem u hu v hv
    exact ⟨this.1, by omega⟩
  · rintro ⟨⟨a, b⟩, u, v⟩ hp ⟨⟨a', b'⟩, u', v'⟩ hp' h
    simp only [mem_sigma, mem_antidiagonal, mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp hp'
    obtain ⟨hab, ⟨hu, rfl⟩, hv, rfl⟩ := hp
    obtain ⟨hab', ⟨hu', rfl⟩, hv', rfl⟩ := hp'
    obtain ⟨rfl, rfl⟩ := hinj u hu v hv u' hu' v' hv' h
    rfl
  · intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hsurj w hw.1
    refine ⟨⟨(cs.length u, cs.length v), u, v⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_antidiagonal, mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, and_true]
    exact ⟨(hmem u hu v hv).2 ▸ hw.2, hu, hv⟩

theorem lengthSeries_singleton (v : W) :
    lengthSeries cs {v} = PowerSeries.X ^ cs.length v := by
  ext n
  rw [lengthSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  split_ifs with h
  · rw [show {w | w ∈ ({v} : Set W) ∧ cs.length w = n} = {v} by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      rintro rfl
      exact h.symm]
    simp
  · rw [show {w | w ∈ ({v} : Set W) ∧ cs.length w = n} = ∅ by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl h'
      exact h h'.symm]
    simp

variable {cs}

variable (cs) in
open scoped Classical in
/-- The growth polynomial `W_T(t) = ∑ t ^ ℓ(w)`, `w ∈ W_T`, of a spherical set `T`. For sets that
are not spherical it is defined to be `0`. -/
noncomputable def growthPolynomial (T : Set B) : Polynomial ℤ :=
  if _ : Finite (cs.parabolic T) then TauCeti.poincarePolynomial (parabolicSystem cs T) else 0

theorem growthPolynomial_eq {T : Set B} [Finite (cs.parabolic T)] :
    growthPolynomial cs T = TauCeti.poincarePolynomial (parabolicSystem cs T) := dite_eq_left ‹_›

theorem IsSpherical.lengthSeries_parabolic {T : Set B} (hT : IsSpherical cs T) :
    lengthSeries cs (cs.parabolic T : Set W) = (growthPolynomial cs T : PowerSeries ℤ) := by
  have : Finite (cs.parabolic T) := hT
  ext n
  rw [Polynomial.coeff_coe, growthPolynomial_eq, TauCeti.coeff_poincarePolynomial, lengthSeries,
    PowerSeries.coeff_mk, ← Nat.card_coe_set_eq]
  congr 1
  refine Nat.card_congr ⟨fun w => ⟨⟨w.1, w.2.1⟩, ?_⟩, fun w => ⟨w.1.1, w.1.2, ?_⟩, fun _ => rfl,
    fun _ => rfl⟩
  · rw [length_parabolicSystem]
    exact w.2.2
  · rw [← length_parabolicSystem]
    exact w.2

theorem IsSpherical.eval_one_polynomial {T : Set B} (hT : IsSpherical cs T) :
    (growthPolynomial cs T).eval 1 = (Nat.card (cs.parabolic T) : ℤ) := by
  have : Finite (cs.parabolic T) := hT
  rw [growthPolynomial_eq, TauCeti.eval_one_poincarePolynomial]

theorem IsSpherical.coeff_zero_polynomial {T : Set B} (hT : IsSpherical cs T) :
    (growthPolynomial cs T).coeff 0 = 1 := by
  have : Finite (cs.parabolic T) := hT
  rw [growthPolynomial_eq, TauCeti.coeff_poincarePolynomial_zero]

/-- The number `m T`: the degree of the growth polynomial, which is the length of the longest
element of `W_T`. -/
theorem IsSpherical.natDegree_polynomial {T : Set B} (hT : IsSpherical cs T) {v : W}
    (hv : v ∈ cs.parabolic T)
    (hmax : ∀ u ∈ cs.parabolic T, cs.length (v * u) + cs.length u = cs.length v) :
    (growthPolynomial cs T).natDegree = cs.length v := by
  have : Finite (cs.parabolic T) := hT
  rw [growthPolynomial_eq]
  refine (TauCeti.natDegree_poincarePolynomial (parabolicSystem cs T)).unique
    ⟨⟨⟨v, hv⟩, length_parabolicSystem cs T _⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  rw [length_parabolicSystem]
  have := hmax u u.2
  omega

/-- The elements `w` such that all elements of the spherical set `T` are descents of `w` have the
generating function `t ^ (m T) W(t) / W_T(t)`. -/
theorem IsSpherical.lengthSeries_descents_mul [Finite B] {T : Set B} (hT : IsSpherical cs T) :
    lengthSeries cs {w | T ⊆ descentSet cs w} * (growthPolynomial cs T : PowerSeries ℤ) =
      PowerSeries.X ^ (growthPolynomial cs T).natDegree * growthSeries cs := by
  obtain ⟨v, hv, hvT, hmax⟩ := hT.exists_longest
  have hvv : v * v = 1 := by
    have := hmax v hv
    exact cs.length_eq_zero_iff.mp (by omega)
  let A : Set W := {u | cs.IsMinimalCosetRep T u}
  have huniq {u u' x x' : W} (hu : u ∈ A) (hx : x ∈ cs.parabolic T) (hu' : u' ∈ A)
      (hx' : x' ∈ cs.parabolic T) (h : u * x = u' * x') : u = u' ∧ x = x' := by
    obtain ⟨p, -, hp⟩ := cs.existsUnique_isMinimalCosetRep_mul T (u * x)
    have := (hp (u, x) ⟨hu, hx, rfl⟩).trans (hp (u', x') ⟨hu', hx', h⟩).symm
    exact Prod.mk.inj this
  have h₁ : growthSeries cs = lengthSeries cs A * (growthPolynomial cs T : PowerSeries ℤ) := by
    rw [← hT.lengthSeries_parabolic]
    refine lengthSeries_mul cs (fun u hu x hx =>
      ⟨Set.mem_univ _, cs.length_mul_of_isMinimalCosetRep hu hx⟩)
      (fun u hu x hx u' hu' x' hx' h => huniq hu hx hu' hx' h) fun w _ => ?_
    obtain ⟨⟨u, x⟩, ⟨hu, hx, hw⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul T w
    exact ⟨u, hu, x, hx, hw⟩
  have h₂ : lengthSeries cs {w | T ⊆ descentSet cs w} =
      lengthSeries cs A * PowerSeries.X ^ cs.length v := by
    rw [← lengthSeries_singleton]
    refine lengthSeries_mul cs ?_ ?_ ?_
    · rintro u hu _ rfl
      refine ⟨fun i hi => ?_, cs.length_mul_of_isMinimalCosetRep hu hv⟩
      have h := hvT hi
      rw [mem_descentSet, CoxeterSystem.IsRightDescent] at h ⊢
      rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu hv,
        cs.length_mul_of_isMinimalCosetRep hu (mul_mem hv (cs.simple_mem_parabolic hi))]
      omega
    · rintro u hu _ rfl u' hu' _ rfl h
      exact ⟨mul_right_cancel h, rfl⟩
    · intro w hw
      obtain ⟨⟨u, x⟩, ⟨hu, hx, rfl⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul T w
      refine ⟨u, hu, v, rfl, ?_⟩
      rw [eq_of_subset_descentSet cs hv hx hvT fun i hi => by_contra fun h =>
        cs.not_isRightDescent_mul_of_isMinimalCosetRep hu hx (cs.simple_mem_parabolic hi) h (hw hi)]
  rw [h₂, h₁, hT.natDegree_polynomial hv hmax]
  ring

variable (cs)

/-- The finite set of the spherical sets of a Coxeter system with finitely many simple reflections.
-/
noncomputable def sphericalSets [Finite B] : Finset (Finset B) :=
  (Set.toFinite {T : Finset B | IsSpherical cs (T : Set B)}).toFinset

@[simp]
theorem mem_sphericalSets [Finite B] {T : Finset B} :
    T ∈ sphericalSets cs ↔ IsSpherical cs (T : Set B) := by
  simp [sphericalSets]

/-- The alternating sum of the generating functions of the sets `{w | T ⊆ D(w)}` over all spherical
sets `T` is `1`. -/
theorem sum_lengthSeries_descents [Finite B] :
    ∑ T ∈ sphericalSets cs,
      (-1 : PowerSeries ℤ) ^ T.card * lengthSeries cs {w | (T : Set B) ⊆ descentSet cs w} = 1 := by
  classical
  ext n
  have hf := finite_length_eq cs n
  have hc (T : Finset B) : (({w | (T : Set B) ⊆ descentSet cs w ∧ cs.length w = n}.ncard : ℕ) : ℤ) =
      ∑ w ∈ hf.toFinset, if (T : Set B) ⊆ descentSet cs w then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset]
    congr 2
    ext w
    simp [and_comm]
  have hcoeff (T : Finset B) (φ : PowerSeries ℤ) :
      PowerSeries.coeff n ((-1 : PowerSeries ℤ) ^ T.card * φ) =
        (-1) ^ T.card * PowerSeries.coeff n φ := by
    rcases neg_one_pow_eq_or (PowerSeries ℤ) T.card with h | h <;>
      rcases Nat.even_or_odd T.card with h' | h' <;> simp [h'.neg_one_pow]
  rw [map_sum]
  simp only [hcoeff, lengthSeries, PowerSeries.coeff_mk, Set.mem_ofPred_eq, hc, mul_sum]
  rw [sum_comm]
  have key (w : W) : (∑ T ∈ sphericalSets cs,
      (-1 : ℤ) ^ T.card * if (T : Set B) ⊆ descentSet cs w then 1 else 0) =
        if w = 1 then 1 else 0 := by
    have hD := finite_descentSet cs w
    have h₁ : (∑ T ∈ sphericalSets cs,
        (-1 : ℤ) ^ T.card * if (T : Set B) ⊆ descentSet cs w then 1 else 0) =
          ∑ T ∈ hD.toFinset.powerset, (-1 : ℤ) ^ T.card := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [mem_filter, mem_sphericalSets, mem_powerset, Set.Finite.subset_toFinset]
      exact and_iff_right_of_imp fun h => (isSpherical_descentSet cs w).mono h
    rw [h₁, Finset.sum_powerset_neg_one_pow_card]
    simp [descentSet_eq_empty_iff]
  rw [Finset.sum_congr rfl fun w _ => key w, PowerSeries.coeff_one, Finset.sum_ite_eq']
  simp [eq_comm]

/-- **The formula for the growth series of a Coxeter group** (R. Steinberg, *Endomorphisms of linear
algebraic groups*, 1968): `(∑ (-1) ^ |T| t ^ (m T) / W_T(t)) W(t) = 1`, in the ring of formal power
series with rational coefficients. The sum runs over the spherical sets `T`, and `m T` is the degree
of the polynomial `W_T(t)`, that is, the length of the longest element of `W_T`. -/
theorem sum_mul_growthSeries [Finite B] :
    (∑ T ∈ sphericalSets cs, (-1) ^ T.card *
      PowerSeries.X ^ (growthPolynomial cs T).natDegree *
        ((growthPolynomial cs T : PowerSeries ℤ).map (Int.castRingHom ℚ))⁻¹) *
      (growthSeries cs).map (Int.castRingHom ℚ) = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (sum_lengthSeries_descents cs)
  rw [map_one, map_sum] at h
  rw [Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun T hT => ?_) h
  have hT' := (mem_sphericalSets cs).mp hT
  have h₁ := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hT'.lengthSeries_descents_mul
  have h₀ : PowerSeries.constantCoeff
      ((growthPolynomial cs T : PowerSeries ℤ).map (Int.castRingHom ℚ)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      Polynomial.coeff_coe, hT'.coeff_zero_polynomial]
    simp
  simp only [map_mul, map_pow, map_neg, map_one, PowerSeries.map_X] at h₁ ⊢
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [mul_comm _⁻¹, ← mul_assoc, ← h₁, mul_assoc, PowerSeries.mul_inv_cancel _ h₀, mul_one]

/-- **The growth series of a Coxeter group is a rational function**: there is a polynomial `N` with
`N(0) = 1` and `N(t) W(t) = ∏ W_T(t)`, where the product runs over the spherical sets `T`. -/
theorem exists_polynomial_mul_growthSeries [Finite B] :
    ∃ N : Polynomial ℤ, N.coeff 0 = 1 ∧ (N : PowerSeries ℤ) * growthSeries cs =
      ((∏ T ∈ sphericalSets cs, growthPolynomial cs T : Polynomial ℤ) : PowerSeries ℤ) ∧
      ∀ {K : Type*} [Field K] (x : K),
        (∀ T ∈ sphericalSets cs, (growthPolynomial cs T).eval₂ (Int.castRingHom K) x ≠ 0) →
        N.eval₂ (Int.castRingHom K) x =
          (∏ T ∈ sphericalSets cs, (growthPolynomial cs T).eval₂ (Int.castRingHom K) x) *
          ∑ T ∈ sphericalSets cs, (-1) ^ T.card * x ^ (growthPolynomial cs T).natDegree /
            (growthPolynomial cs T).eval₂ (Int.castRingHom K) x := by
  classical
  let N : Polynomial ℤ := ∑ T ∈ sphericalSets cs, (-1) ^ T.card *
    Polynomial.X ^ (growthPolynomial cs T).natDegree *
      ∏ S ∈ (sphericalSets cs).erase T, growthPolynomial cs S
  have hN : (N : PowerSeries ℤ) * growthSeries cs =
      ((∏ T ∈ sphericalSets cs, growthPolynomial cs T : Polynomial ℤ) : PowerSeries ℤ) := by
    have h := congrArg (fun φ => ((∏ T ∈ sphericalSets cs, growthPolynomial cs T : Polynomial ℤ) :
      PowerSeries ℤ) * φ) (sum_lengthSeries_descents cs)
    rw [mul_one, Finset.mul_sum] at h
    refine Eq.trans ?_ h
    simp only [N, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    have h₁ := ((mem_sphericalSets cs).mp hT).lengthSeries_descents_mul
    rw [← Finset.mul_prod_erase _ _ hT]
    simp only [map_mul, map_pow, map_neg, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X]
    linear_combination (-(-1) ^ T.card *
      ((∏ S ∈ (sphericalSets cs).erase T, growthPolynomial cs S : Polynomial ℤ) :
        PowerSeries ℤ)) * h₁
  refine ⟨N, ?_, hN, ?_⟩
  · have h := congrArg PowerSeries.constantCoeff hN
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_zero_prod, Finset.prod_eq_one fun T hT =>
        ((mem_sphericalSets cs).mp hT).coeff_zero_polynomial, coeff_growthSeries] at h
    have h₁ : {w : W | cs.length w = 0} = {1} := by
      ext w
      simp [cs.length_eq_zero_iff]
    rw [h₁] at h
    simpa using h
  · intro K _ x hx
    simp only [N]
    rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← Finset.mul_prod_erase _ _ hT, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
      Polynomial.eval₂_finsetProd]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one,
      Polynomial.eval₂_X]
    field_simp [hx T hT]

theorem eval₂_growthPolynomial {T : Set B} [Fintype (cs.parabolic T)] {R : Type*} [CommRing R]
    (x : R) : (growthPolynomial cs T).eval₂ (Int.castRingHom R) x =
      ∑ w : cs.parabolic T, x ^ cs.length w.1 := by
  rw [growthPolynomial_eq, TauCeti.poincarePolynomial_eq_sum, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [Polynomial.eval₂_X_pow, length_parabolicSystem]

/-- **The growth polynomial of a finite Coxeter group is symmetric**:
`x ^ (m T) W_T(x⁻¹) = W_T(x)`. -/
theorem pow_mul_eval₂_inv {T : Set B} (hT : IsSpherical cs T) {K : Type*} [Field K] {x : K}
    (hx : x ≠ 0) : x ^ (growthPolynomial cs T).natDegree *
      (growthPolynomial cs T).eval₂ (Int.castRingHom K) x⁻¹ =
        (growthPolynomial cs T).eval₂ (Int.castRingHom K) x := by
  have : Finite (cs.parabolic T) := hT
  have := Fintype.ofFinite (cs.parabolic T)
  obtain ⟨v, hv, -, hmax⟩ := hT.exists_longest
  rw [eval₂_growthPolynomial, eval₂_growthPolynomial, hT.natDegree_polynomial hv hmax,
    Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨v, hv⟩ : cs.parabolic T)) _ _ fun w => ?_
  rw [Equiv.coe_mulLeft, Subgroup.coe_mul]
  have h := hmax w.1 w.2
  rw [← h, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

/-- **The reciprocity formula for the growth series.** Let the rational function `P / Q` over a
field represent the growth series, that is, `Q(t) W(t) = P(t)`. Then `1 / W(x⁻¹) = ∑ (-1) ^ |T| /
W_T(x)`, where the sum runs over the spherical sets `T`, for every `x ≠ 0` that is no zero of a
polynomial `W_T`. This is stated without a denominator as `Q(x⁻¹) = (∑ (-1) ^ |T| / W_T(x)) P(x⁻¹)`.
-/
theorem eval_inv_eq_sum_mul [Finite B] {K : Type*} [Field K] {P Q : Polynomial K}
    (h : (Q : PowerSeries K) * (growthSeries cs).map (Int.castRingHom K) = P) {x : K} (hx : x ≠ 0)
    (hx' : ∀ T ∈ sphericalSets cs, (growthPolynomial cs T).eval₂ (Int.castRingHom K) x ≠ 0) :
    Q.eval x⁻¹ = (∑ T ∈ sphericalSets cs,
      (-1) ^ T.card / (growthPolynomial cs T).eval₂ (Int.castRingHom K) x) * P.eval x⁻¹ := by
  obtain ⟨N, -, hN, hN'⟩ := exists_polynomial_mul_growthSeries cs
  have hsym (T) (hT : T ∈ sphericalSets cs) :=
    pow_mul_eval₂_inv cs ((mem_sphericalSets cs).mp hT) hx
  have hy (T) (hT : T ∈ sphericalSets cs) :
      (growthPolynomial cs T).eval₂ (Int.castRingHom K) x⁻¹ ≠ 0 := fun h0 =>
    hx' T hT (by rw [← hsym T hT, h0, mul_zero])
  have h₁ := hN' x⁻¹ hy
  have h₂ : N.map (Int.castRingHom K) * P =
      Q * (∏ T ∈ sphericalSets cs, growthPolynomial cs T).map (Int.castRingHom K) := by
    refine Polynomial.coe_injective K ?_
    have := congrArg (PowerSeries.map (Int.castRingHom K)) hN
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at this
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← this, ← h]
    ring
  have h₃ := congrArg (Polynomial.eval x⁻¹) h₂
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, h₁,
    Polynomial.eval₂_finsetProd] at h₃
  have h₄ : ∏ T ∈ sphericalSets cs, (growthPolynomial cs T).eval₂ (Int.castRingHom K) x⁻¹ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hy
  have h₅ : ∑ T ∈ sphericalSets cs, (-1) ^ T.card * x⁻¹ ^ (growthPolynomial cs T).natDegree /
      (growthPolynomial cs T).eval₂ (Int.castRingHom K) x⁻¹ = ∑ T ∈ sphericalSets cs,
        (-1) ^ T.card / (growthPolynomial cs T).eval₂ (Int.castRingHom K) x := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← hsym T hT]
    have := hy T hT
    generalize (growthPolynomial cs T).eval₂ (Int.castRingHom K) x⁻¹ = e at this ⊢
    field_simp
    rw [← mul_pow, one_div_mul_cancel hx, one_pow]
  rw [h₅, mul_assoc, mul_comm (Q.eval x⁻¹)] at h₃
  exact (mul_left_cancel₀ h₄ h₃).symm

/-- **The Euler characteristic of a Coxeter group**: `χ(W) = ∑ (-1) ^ |T| / |W_T|`, where the sum
runs over the spherical sets `T`. -/
noncomputable def eulerCharacteristic [Finite B] : ℚ :=
  ∑ T ∈ sphericalSets cs, (-1) ^ T.card / (Nat.card (cs.parabolic (T : Set B)) : ℚ)

/-- **The Euler characteristic and the growth series**: `1 / W(1) = χ(W)` for the rational function
`P / Q` that represents the growth series. -/
theorem eval_one_eq_eulerCharacteristic_mul [Finite B] {P Q : Polynomial ℚ}
    (h : (Q : PowerSeries ℚ) * (growthSeries cs).map (Int.castRingHom ℚ) = P) :
    Q.eval 1 = eulerCharacteristic cs * P.eval 1 := by
  have h₀ (T) (hT : T ∈ sphericalSets cs) : (growthPolynomial cs T).eval₂ (Int.castRingHom ℚ) 1 =
      Nat.card (cs.parabolic (T : Set B)) := by
    have := congrArg (Int.castRingHom ℚ) ((mem_sphericalSets cs).mp hT).eval_one_polynomial
    rw [Polynomial.eval₂_at_one, this]
    simp
  have h₁ := eval_inv_eq_sum_mul cs h one_ne_zero fun T hT => by
    have : Finite (cs.parabolic (T : Set B)) := (mem_sphericalSets cs).mp hT
    rw [h₀ T hT]
    exact_mod_cast Nat.card_pos.ne'
  rw [inv_one] at h₁
  rw [h₁, eulerCharacteristic]
  congr 1
  exact Finset.sum_congr rfl fun T hT => by rw [h₀ T hT]

/-- For a finite Coxeter group `χ(W) = 1 / |W|`. -/
theorem eulerCharacteristic_of_finite [Finite B] [Finite W] :
    eulerCharacteristic cs = 1 / Nat.card W := by
  have h : (growthPolynomial cs Set.univ : PowerSeries ℤ) = growthSeries cs := by
    rw [← ((isSpherical_univ_iff cs).mpr ‹_›).lengthSeries_parabolic, cs.parabolic_univ]
    rfl
  have h₁ := eval_one_eq_eulerCharacteristic_mul cs (Q := 1)
    (P := (growthPolynomial cs Set.univ).map (Int.castRingHom ℚ)) (by
      rw [← h, ← Polynomial.polynomial_map_coe, Polynomial.coe_one, one_mul])
  rw [Polynomial.eval_one, Polynomial.eval_map, Polynomial.eval₂_at_one,
    ((isSpherical_univ_iff cs).mpr ‹_›).eval_one_polynomial, cs.parabolic_univ] at h₁
  have h₂ : Nat.card (⊤ : Subgroup W) = Nat.card W := Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [h₂] at h₁
  have h₃ : (Nat.card W : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [eq_div_iff h₃, h₁]
  simp

end TopComb.DavisComplex
