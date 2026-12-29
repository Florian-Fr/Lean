module

public import TopComb.SimonProductTverberg.PrimeCriterion
public import TopComb.SimonProductTverberg.OddCoefficients
public import TopComb.SimonProductTverberg.GroupedConsequences

@[expose] public section

/-! # Odd-prime rectangular Tverberg theorems
Fourier transformation of the real reduced regular representation, followed by the
product character obstruction.
-/

noncomputable section

set_option maxHeartbeats 1500000

open Finset MvPolynomial TopComb.Volovikov

namespace TopComb.SimonProductTverberg

variable {p k d : ℕ} [Fact p.Prime]

local notation "Fp" => ZMod p
local notation "Gₚ" => PrimeGroup p k

private theorem primeGroup_pow : ∀ g : Gₚ, g ^ p = 1 := by
  intro g
  funext i
  apply Multiplicative.toAdd.injective
  change p • Multiplicative.toAdd (g i) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem primeCharacter_injective : Function.Injective (primeCharacter (p := p) (k := k)) := by
  intro a b hab
  funext i
  have h := congrArg (fun χ => Multiplicative.toAdd
    (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : Fp))))) hab
  rw [primeCharacter_apply, primeCharacter_apply] at h
  have hsingle (c : Fin k → Fp) : (∑ j, c j * Multiplicative.toAdd
      ((Pi.mulSingle i (Multiplicative.ofAdd (1 : Fp)) : Gₚ) j)) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.mulSingle, Function.update_of_ne hji]
    · simp
  rwa [hsingle, hsingle] at h

theorem primeCharacter_surjective : Function.Surjective (primeCharacter (p := p) (k := k)) := by
  classical
  let _ : Fintype (Gₚ →* PrimeCyclic p) := Fintype.ofFinite _
  by_contra h
  have hlt := Fintype.card_lt_of_injective_not_surjective
    (primeCharacter (p := p) (k := k)) primeCharacter_injective h
  have hEq : Fintype.card (Gₚ →* PrimeCyclic p) = Fintype.card (Fin k → Fp) := calc
    _ = Nat.card (Gₚ →* PrimeCyclic p) := Nat.card_eq_fintype_card.symm
    _ = Nat.card Gₚ := Volovikov.card_hom_eq (primeGroup_pow (p := p) (k := k))
    _ = Fintype.card Gₚ := Nat.card_eq_fintype_card
    _ = _ := by simp [PrimeGroup, PrimeCyclic]
  rw [hEq] at hlt
  exact Nat.lt_irrefl _ hlt

/-- The Fourier coefficients of a real array on the finite elementary abelian group. -/
def primeFourier (y : Gₚ → ℝ) (χ : Gₚ →* PrimeCyclic p) : ℂ :=
  ∑ b, (y b : ℂ) * ZMod.stdAddChar (Multiplicative.toAdd (χ b))

theorem primeFourier_neg (y : Gₚ → ℝ) (a : Fin k → Fp) :
    primeFourier y (primeCharacter (-a)) =
      starRingEnd ℂ (primeFourier y (primeCharacter a)) := by
  unfold primeFourier
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  have he : Multiplicative.toAdd (primeCharacter (-a) b) =
      -Multiplicative.toAdd (primeCharacter a b) := by
    rw [primeCharacter_apply, primeCharacter_apply, ← sum_neg_distrib]
    simp [neg_mul]
  rw [he, map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_conj]

theorem primeFourier_zero (y : Gₚ → ℝ) :
    primeFourier y (primeCharacter (0 : Fin k → Fp)) = (∑ b, y b : ℝ) := by
  simp [primeFourier, primeCharacter_apply]

theorem primeFourier_translate (y : Gₚ → ℝ) (χ : Gₚ →* PrimeCyclic p) (g : Gₚ) :
    primeFourier (fun b => y (g⁻¹*b)) χ =
      ζ p ^ (Multiplicative.toAdd (χ g)).val * primeFourier y χ := by
  rw [primeFourier, primeFourier, mul_sum, ζ_pow_val]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun b => ?_
  have he : ZMod.stdAddChar (Multiplicative.toAdd (χ b)) =
      ZMod.stdAddChar (Multiplicative.toAdd (χ g)) *
        ZMod.stdAddChar (Multiplicative.toAdd (χ (g⁻¹*b))) := by
    rw [← AddChar.map_add_eq_mul, ← toAdd_mul, ← map_mul, mul_inv_cancel_left]
  change (y (g⁻¹*b) : ℂ) * _ = _ * ((y (g⁻¹*b) : ℂ) * _)
  rw [he]
  simp only [Equiv.coe_mulLeft]
  ring

theorem eq_zero_of_primeFourier (hp : p ≠ 2) {y : Gₚ → ℝ}
    (hsum : ∑ b, y b = 0)
    (h : ∀ a : OddReps p k, primeFourier y (primeCharacter a.val) = 0) : y = 0 := by
  let _ : Fintype (Gₚ →* PrimeCyclic p) := Fintype.ofFinite _
  have hAll (a : Fin k → Fp) : primeFourier y (primeCharacter a) = 0 := by
    by_cases ha : a = 0
    · rw [ha, primeFourier_zero, hsum]; simp
    · obtain hr | hr := oddRep_or_neg ((Fact.out : p.Prime).odd_of_ne_two hp) a ha
      · exact h ⟨a, hr⟩
      · have hz := h ⟨-a, hr⟩
        rw [primeFourier_neg] at hz
        exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hz
  have hc : ∀ χ : Gₚ →* PrimeCyclic p, primeFourier y χ = 0 := by
    intro χ
    obtain ⟨a, rfl⟩ := primeCharacter_surjective χ
    exact hAll a
  have hzero := Volovikov.eq_zero_of_forall_sum_eq_zero
    (fun _ hg => exists_hom_ne_one (primeGroup_pow (p := p) (k := k)) hg)
    (f := fun g => (y g : ℂ)) hc
  funext b
  exact Complex.ofReal_injective (congrFun hzero b)

variable {m : Fin k → ℕ}

/-- The odd-prime coefficient criterion implies the regular-grid zero theorem needed for
Simon's configuration space reduction. -/
theorem primeGridZeros_of_odd_coeff (hp : p ≠ 2)
    (hc : (oddEulerPolynomial p k ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0) :
    PrimeGridZeros p m d := by
  classical
  intro F hF hsum heq
  let J := Fin d × OddReps p k
  let E := (Fintype.equivFin J).symm
  let N := Fintype.card J
  let a (j : Fin N) := (E j).2.val
  let φ (j : Fin N) (x : ∀ i, PrimeDomain p (m i)) :=
    primeFourier (F x (E j).1) (primeCharacter (a j))
  have hP : (∏ j, ∑ i, C (a j i) * MvPolynomial.X i) = oddEulerPolynomial p k ^ d := by
    rw [Fintype.prod_equiv E
      (fun j : Fin N => ∑ i, C (a j i) * MvPolynomial.X i)
      (fun j : J => ∑ i, C (j.2.val i) * MvPolynomial.X i) (fun j => rfl)]
    rw [Fintype.prod_prod_type]
    simp [oddEulerPolynomial, prod_const]
  have hh : (∏ j, ∑ i, C (a j i) * MvPolynomial.X i).IsHomogeneous N := by
    simpa using IsHomogeneous.prod (univ : Finset (Fin N))
      (fun j => ∑ i, C (a j i) * MvPolynomial.X i) (fun _ => 1)
      (fun j _ => IsHomogeneous.sum _ _ _ fun i _ =>
        by simpa using (isHomogeneous_C (Fin k) (a j i)).mul (isHomogeneous_X Fp i))
  have hcoeff : (∏ j, ∑ i, C (a j i) * MvPolynomial.X i).coeff
      (Finsupp.equivFunOnFinite.symm m) ≠ 0 := by rw [hP]; exact hc
  have hdeg := hh.degree_eq_sum_deg_support (mem_support_iff.mpr hcoeff)
  change N = (Finsupp.equivFunOnFinite.symm m).sum (fun _ n => n) at hdeg
  rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
  have hφ (j : Fin N) : Continuous (φ j) := by
    unfold φ primeFourier
    refine continuous_finsetSum _ fun b _ => ?_
    exact (Complex.continuous_ofReal.comp ((continuous_apply b).comp
      ((continuous_apply (E j).1).comp hF))).mul continuous_const
  have hφeq (j : Fin N) (g : Gₚ) x : φ j (g • x) =
      ζ p ^ (Multiplicative.toAdd (primeCharacter (a j) g)).val * φ j x := by
    unfold φ
    rw [show F (g • x) (E j).1 = fun b => F x (E j).1 (g⁻¹*b) from funext (heq g x (E j).1)]
    exact primeFourier_translate _ _ _
  obtain ⟨x, hx⟩ := prime_character_zero m hp a (by simpa using hdeg) hcoeff φ hφ hφeq
  refine ⟨x, funext fun l => eq_zero_of_primeFourier hp (hsum x l) fun c => ?_⟩
  have h1 := hx (E.symm (l,c))
  simpa [φ, a] using h1

/-- Odd-prime part of Theorem 1.3. The equivalence enumerates an arbitrary partition of
the character-coordinate indices, and the factor dimensions have the printed formula. -/
theorem admissible_grouped_odd_geometric (hp : p ≠ 2)
    {ell : ℕ} {r n : Fin k → ℕ} (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)
    (hn : ∀ j, n j + 1 =
      (∑ t : Fin (r j), 2 * (d * ((p-1)/2) * p^(e ⟨j,t⟩).val)) + p ^ r j) :
    Admissible (fun j => PrimeGroup p (r j)) d n :=
  admissible_grouped_prime_of_zeros e
    (primeGridZeros_of_odd_coeff hp (oddEuler_pow_geometric_coeff (Fact.out : p.Prime) d)) hn

end TopComb.SimonProductTverberg
