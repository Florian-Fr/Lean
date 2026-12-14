module

public import TopComb.KTheory.RealProjective

@[expose] public section

/-!
# Odd families of invertible matrices: `q ∈ {1, 2, 4, 8}`

Adams, *Vector fields on spheres* (1962); Atiyah, *K-Theory*, §2.7; Adams–Atiyah. An odd
continuous family `M : S^{2k+1} → GL_a(ℂ)` gives `a ([L_ℂ] − 1) = 0` in `K(ℝP^{2k+1})`
(`TopComb.Adams.OddGL.natCast_mul_rpLineC_sub_one`), and `[L_ℂ] − 1` has additive order `2ᵏ`
there, so `2ᵏ ∣ a`. For an odd family `S^{q−1} → GL_q(ℝ)` with `q = 2k + 2` even, the
complexified family gives `2^{q/2 − 1} ∣ q`, which leaves `q ∈ {2, 4, 8}`; for odd `q`, Hopf's
theorem leaves `q = 1`.

* `TopComb.Adams.two_pow_dvd_of_oddGL_complex`: an odd family `S^{2k+1} → GL_a(ℂ)` forces
  `2ᵏ ∣ a`;
* `TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL`: **an odd continuous family
  `S^{q−1} → GL_q(ℝ)` exists only for `q ∈ {1, 2, 4, 8}`**;
* `TopComb.Adams.eq_one_or_two_or_four_or_eight_of_bilinear`: a bilinear map
  `ℝ^q × ℝ^q → ℝ^q` without zero divisors exists only for `q ∈ {1, 2, 4, 8}` (Bott–Milnor,
  Kervaire);
* `TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame`: `n` tangent vector fields on `Sⁿ`
  that are odd (`v(−u) = −v(u)`) and pointwise linearly independent exist only for
  `n ∈ {0, 1, 3, 7}` (with `q = n + 1`: frames of `ℝP^{q−1}` force `q ∈ {1, 2, 4, 8}`).
-/

noncomputable section

namespace TopComb.Adams

open TopComb.KTheory

/-- An odd continuous family `S^{2k+1} → GL_a(ℂ)` forces `2ᵏ ∣ a` (Adams, *Vector fields on
spheres* (1962); Atiyah, *K-Theory*, §2.7). -/
theorem two_pow_dvd_of_oddGL_complex {k a : ℕ} (M : OddGL ℂ (2 * k + 1) a) : 2 ^ k ∣ a := by
  have h : ((a : ℤ) : K (TauCeti.RealProjectiveSpace (2 * k + 1))) *
      ((rpLineC (2 * k + 1)).toK - 1) = 0 := by
    rw [Int.cast_natCast]
    exact M.natCast_mul_rpLineC_sub_one
  exact_mod_cast two_pow_dvd_of_intCast_mul_rpLineC_sub_one k a h

/-- **Odd families of invertible matrices.** If `M : S^{q−1} → GL_q(ℝ)` is continuous and odd,
then `q ∈ {1, 2, 4, 8}` (Adams, *On the non-existence of elements of Hopf invariant one* (1960)
and *Vector fields on spheres* (1962); the proof with complex K-theory of Atiyah, *K-Theory*,
§2.7, and Adams–Atiyah, *K-theory and the Hopf invariant* (1966)). -/
theorem eq_one_or_two_or_four_or_eight_of_oddGL {q : ℕ} (hq : 0 < q) (M : OddGL ℝ (q - 1) q) :
    q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 :=
  eq_one_or_two_or_four_or_eight_of_oddGL_of_dvd hq M fun he =>
    two_pow_dvd_of_oddGL_complex (M.toComplexOdd hq he)

/-- **Real division algebras** (Bott–Milnor, Kervaire, via Adams). A bilinear map
`ℝ^q × ℝ^q → ℝ^q` with `μ x y = 0 → x = 0 ∨ y = 0` exists only for `q ∈ {1, 2, 4, 8}`. -/
theorem eq_one_or_two_or_four_or_eight_of_bilinear {q : ℕ} (hq : 0 < q)
    (μ : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hμ : ∀ x y, μ x y = 0 → x = 0 ∨ y = 0) : q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 :=
  eq_one_or_two_or_four_or_eight_of_oddGL hq (OddGL.ofBilinear hq μ hμ)

/-- **Odd tangent frames.** `n` tangent vector fields on `Sⁿ` that are odd and pointwise linearly
independent exist only for `n ∈ {0, 1, 3, 7}` (Adams, *Vector fields on spheres* (1962)). -/
theorem eq_zero_or_one_or_three_or_seven_of_frame {n : ℕ}
    {v : Fin n → C(Examples.Sphere n, EuclideanSpace ℝ (Fin (n + 1)))}
    (htan : ∀ i u, inner ℝ (v i u) u.1 = 0) (hodd : ∀ i u, v i (-u) = -v i u)
    (hind : ∀ u, LinearIndependent ℝ fun i => v i u) : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  have h := eq_one_or_two_or_four_or_eight_of_oddGL (Nat.succ_pos n)
    (OddGL.ofFrame htan hodd hind)
  omega

end TopComb.Adams
