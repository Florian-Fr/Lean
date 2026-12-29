# Proofs that differ from the manuscript

- **Lemma 2.1(i), Theorem A (upper bound).** The equivariant map is extended from the Stiefel
  manifold to a product of spheres, and the orthogonality relations contribute the factor
  `∏ xᵢ ∏ (xᵢ² - xⱼ²)`. The cohomology of the flag manifold is not used
  (`SymRestr.exists_zero_torus_isometries`).
- **Lemma 2.2(i).** The statement is about the ideal `(x₁ⁿ, …, xₛⁿ)`, and the proof compares leading
  monomials (`SymRestr.mul_stiefelProd_not_mem`).
- **Lemma 2.1(ii).** The tuples with a symmetric restriction are covered by finitely many smooth
  images of spaces of smaller dimension. Transversality is not used
  (`SymRestr.isOpen_dense_no_restriction`).
- **Lemma 2.2(ii), (2.2).** Signed numbers of zeros replace the integrals, and the formula follows
  from a count of zeros on a product of spheres by the Brouwer degree. The push-forward along
  bundles of quadrics is not used (`SymRestr.lemma_2_2_ii`).
- **Theorem of Klartag and Novikov.** The map is extended to a product of spheres, with the factor
  `∏ (uᵢ + uⱼ)` over `𝔽₂`. The cohomology of the manifold of tuples of lines is not used
  (`SymRestr.exists_zero_signs`).
- **Theorem B(i), (ii), Remark 3.3 (upper bounds).** The factor `x² - y²` counts as one more factor
  of the alternating product in Lemma 3.1. No difference of two coefficients occurs
  (`SymRestr.two_planes_not_mem`).
- **Theorem B(iii).** The constant term is up to sign the sum of the squares of the coefficients of
  `∏_{i<j} (xᵢ² - xⱼ²)ᵃ`. No average over the torus is used (`SymRestr.coeff_vandermonde_ne_zero`).
- **Theorem C, upper bound for odd `m`.** The coefficient is up to sign and a power of two the sum
  of the squares of the coefficients of `∏_{i<j} (xᵢ + xⱼ)^{(m+1)/2} (xᵢ - xⱼ)`. The theorem of
  Debarre and Manivel is not used (`SymRestr.quadratic_not_mem`).
- **Theorem C, upper bound for even `m`.** A coefficient of `∏_{i<j} (xᵢ + xⱼ)^{m+1} (xᵢ - xⱼ)` is
  positive by a special case of the Littlewood–Richardson rule. The theorem of Debarre and Manivel
  is not used (`SymRestr.quadratic_even_not_mem`).
- **Proposition 4.2.** The coefficient is computed modulo `(x¹⁰, y¹⁰)`. The projection to
  `OG(2, 10)` is not used (`SymRestr.quartic_not_mem`).
- **Theorem D, formula.** It is derived from the weight multiplicities (3.1) for the coefficient
  (`SymRestr.theorem_D_formula`).
- **Theorem D, signed number.** The zeros of equations for pairs of orthogonal planes are counted by
  the Brouwer degree, and every subspace gives four zeros with the same sign. The Euler class of the
  bundle over the Grassmannian is not used (`SymRestr.signed_count_subspaces`).
- **Theorem E, number of subspaces.** Orthonormal frames of flags in the subspaces are counted by
  the Brouwer degree, and all signs are positive. The top Chern class and the finiteness theorem in
  the literature are not used (`SymRestr.finite_ncard_eq_coeff`).
- **Lemma 5.1.** The integral over the torus is computed for the coefficient. The flag manifold is
  not used (`SymRestr.lemma_5_1`).
- **Theorem E, decay (5.3).** The sum over all `ℓ` of the products of two probabilities is computed
  exactly. This gives the constant `2/(π² k)` for all degrees, without the cases `d ≥ 4k` and
  `d < 4k` (`SymRestr.theorem_E_asymptotic`).
- **Regular polygons.** Three consecutive vertices suffice for the conclusion that the ellipse is a
  circle (`SymRestr.eq_zero_of_three_values`).
- **Proposition 6.3.** The measure of a cap is bounded by the volume of the cone over it in the unit
  ball, with a comparison of slices. Surface integrals over graphs are not used
  (`SymRestr.two_mul_volume_capCone_le`).
- **Lemma 6.2.** The measure on the sphere is the image of the volume of the ball. The two integrals
  of the kernel are estimated by comparison with product sets (`SymRestr.lemma_6_2`).
- **Theorem F, normalization.** Any linear map that carries the ball to the ellipsoid of maximal
  volume replaces the positive definite `Aᵢ`. Two choices differ by an isometry, so no square root
  is needed (`SymRestr.exists_body_forms`).
- **Theorem F, invariant norms.** The supremum of `‖gy‖_K` over the group, times `1 - ε/4`, replaces
  the Haar average (`SymRestr.exists_body_forms`).
