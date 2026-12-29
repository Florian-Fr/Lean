module

public import SymRestr.FlagCount.Generic

/-!
# The integration formula for all homogeneous polynomials

Lemma 2.2(ii) is stated for all homogeneous polynomials `P` of degree `s (n - s - 1)` in the
classes `x₁, …, x_s`. Both sides are linear in `P`, and the products of linear forms with integral
coefficients span the space of these polynomials. For such a product the left side is the signed
number of zeros of a section of a sum of line bundles, and there is a section with nondegenerate
zeros by `SymRestr.exists_nondegenerate_stiefel`. So the integral over `Fl_{n,s}` is determined by
these numbers.

* `SymRestr.lemma_2_2_ii_cast`: the formula for signed counts with rational coefficients;
* `SymRestr.lemma_2_2_ii_linear`: a linear functional has the signed counts as its values on the
  products of linear forms if and only if it is given by the formula of Lemma 2.2(ii) on all
  homogeneous polynomials of degree `s (n - s - 1)`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace SymRestr

variable {s n : ℕ} {ι : Type*} [Fintype ι]

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-- Lemma 2.2(ii) as a signed count, with rational coefficients. -/
theorem lemma_2_2_ii_cast (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    {w : ι → Fin s → ℤ} {F : (Fin s → 𝔼 n) → ι → ℂ} (hF : IsStiefelEquivariant w F)
    (hd : ∀ z ∈ stiefelFrames s n, ContDiffAt ℝ 1 F z)
    (h0 : ∀ z ∈ stiefelFrames s n, F z = 0 → IsStiefelNondegenerateZero F z)
    {R : Finset (Fin s → 𝔼 n)} (hR : IsStiefelTransversal F R) {m : Fin s →₀ ℕ}
    (hm : ∀ j, m j = n - 2) : ((∑ z ∈ R, stiefelSign F z : ℤ) : ℚ) =
      2 ^ s * ((∏ l, ∑ j, C (w l j : ℚ) * X j) * ∏ i, ∏ j ∈ Finset.Ioi i, (X j ^ 2 - X i ^ 2) :
        MvPolynomial (Fin s) ℚ).coeff m := by
  rw [(lemma_2_2_ii hn hcard hF hd h0).2 R hR m hm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  congr 1
  rw [← eq_intCast (Int.castRingHom ℚ), ← coeff_map]
  simp

/-- A monomial of degree `L` is a product of `L` variables. -/
theorem exists_prod_X_eq {L : ℕ} {u : Fin s →₀ ℕ} (hu : ∑ j, u j = L) :
    ∃ f : Fin L → Fin s, (∏ l, X (f l) : MvPolynomial (Fin s) ℚ) = monomial u 1 := by
  subst hu
  let e : Fin (∑ j, u j) ≃ Σ j, Fin (u j) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun l ↦ (e l).1, ?_⟩
  rw [e.prod_comp fun p : Σ j, Fin (u j) ↦ (X p.1 : MvPolynomial (Fin s) ℚ), Fintype.prod_sigma,
    monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp

/-- **Lemma 2.2(ii)** for all homogeneous polynomials. A linear functional `Λ` on
`ℚ[x₁, …, x_s]` satisfies

`Λ(P) = 2ˢ [x₁^{n-2} ⋯ x_s^{n-2}] P(x) ∏_{i<j} (x_j² - x_i²)`

for all homogeneous polynomials `P` of degree `s (n - s - 1)` if and only if for all weights
`w_l ∈ ℤˢ`, `1 ≤ l ≤ s (n - s - 1)`, the number `Λ(∏_l ⟨w_l, x⟩)` is the signed number of zero
orbits of every continuously differentiable equivariant map `F : V_{2s}(ℝⁿ) → ⨁_l ℂ_{w_l}` with
nondegenerate zeros. The integral over `Fl_{n,s}` has the second property, because `∏_l ⟨w_l, x⟩` is
the Euler class of the sum of line bundles of which `F` is a section. -/
theorem lemma_2_2_ii_linear (hn : s + 1 ≤ n) (Λ : MvPolynomial (Fin s) ℚ →ₗ[ℚ] ℚ)
    {m : Fin s →₀ ℕ} (hm : ∀ j, m j = n - 2) :
    (∀ (w : Fin (s * (n - s - 1)) → Fin s → ℤ)
        (F : (Fin s → 𝔼 n) → Fin (s * (n - s - 1)) → ℂ) (R : Finset (Fin s → 𝔼 n)),
        IsStiefelEquivariant w F → (∀ z ∈ stiefelFrames s n, ContDiffAt ℝ 1 F z) →
        (∀ z ∈ stiefelFrames s n, F z = 0 → IsStiefelNondegenerateZero F z) →
        IsStiefelTransversal F R →
        Λ (∏ l, ∑ j, C (w l j : ℚ) * X j) = ((∑ z ∈ R, stiefelSign F z : ℤ) : ℚ)) ↔
      ∀ P : MvPolynomial (Fin s) ℚ, P.IsHomogeneous (s * (n - s - 1)) →
        Λ P = 2 ^ s * (P * ∏ i, ∏ j ∈ Finset.Ioi i, (X j ^ 2 - X i ^ 2)).coeff m := by
  have hcard : Fintype.card (Fin (s * (n - s - 1))) = s * (n - s - 1) := Fintype.card_fin _
  constructor
  · intro h P hP
    have key (u : Fin s →₀ ℕ) (hu : ∑ j, u j = s * (n - s - 1)) : Λ (monomial u 1) = 2 ^ s *
        (monomial u 1 * ∏ i, ∏ j ∈ Finset.Ioi i, (X j ^ 2 - X i ^ 2)).coeff m := by
      obtain ⟨f, hf⟩ := exists_prod_X_eq hu
      let w (l : Fin (s * (n - s - 1))) : Fin s → ℤ := Pi.single (f l) 1
      obtain ⟨F, hF, hFd, hF0⟩ := exists_nondegenerate_stiefel hn hcard w
      have hFd' (z) (_ : z ∈ stiefelFrames s n) : ContDiffAt ℝ 1 F z := hFd.contDiffAt
      obtain ⟨R, hR⟩ := (lemma_2_2_ii hn hcard hF hFd' hF0).1
      have h1 := (h w F R hF hFd' hF0 hR).trans (lemma_2_2_ii_cast hn hcard hF hFd' hF0 hR hm)
      have h2 : (∏ l, ∑ j, C (w l j : ℚ) * X j : MvPolynomial (Fin s) ℚ) = monomial u 1 := by
        rw [← hf]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_eq_single (f l) (fun j _ hj ↦ by simp [w, hj]) (by simp)]
        simp [w]
      rwa [h2] at h1
    conv_lhs => rw [P.as_sum, map_sum]
    conv_rhs => rw [P.as_sum, Finset.sum_mul, coeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' : ∑ j, u j = s * (n - s - 1) := by
      rw [← hP (mem_support_iff.1 hu), ← Finsupp.degree_eq_sum]
      exact DFunLike.congr_fun Finsupp.degree_eq_weight_one u
    have h1 : monomial u (P.coeff u) = P.coeff u • monomial u (1 : ℚ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul, key u hu', smul_mul_assoc, coeff_smul, smul_eq_mul, smul_eq_mul]
    ring
  · intro h w F R hF hFd hF0 hR
    rw [lemma_2_2_ii_cast hn hcard hF hFd hF0 hR hm]
    refine h _ ?_
    have h1 := IsHomogeneous.prod Finset.univ
      (fun l ↦ (∑ j, C (w l j : ℚ) * X j : MvPolynomial (Fin s) ℚ)) (fun _ ↦ 1) fun l _ ↦
        IsHomogeneous.sum _ _ _ fun j _ ↦ by
          simpa using (isHomogeneous_C (Fin s) (w l j : ℚ)).mul (isHomogeneous_X ℚ j)
    simpa using h1

end SymRestr
