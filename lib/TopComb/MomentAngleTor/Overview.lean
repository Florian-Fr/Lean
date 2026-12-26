module

public import TopComb.MomentAngleTor.HochsterDecomposition
public import TopComb.MomentAngleTor.Presentation

/-!
# Moment-angle complexes and `Tor`

Let `K` be a simplicial complex on a finite linearly ordered set `ι`, let `R` be a commutative ring,
let `R[K]` be the face ring (Stanley–Reisner ring) of `K`, and let `Z_K` be the moment-angle complex
(`momentAngleComplex K`). The names below are in the namespace `TopComb.MomentAngleTor`.

## The Koszul algebra of the face ring

* `FaceKoszul R K` is the algebra `Λ[u i] ⊗ R[K]`, as functions on the finite sets with values in
  the face ring, and `faceKoszulDG R K` is its structure of a differential algebra: a derivation `d`
  with `d (u i) = v i` (`faceKoszulDG_d_koszulU`) and the sign of the degree.
* The algebra is graded commutative: `ext_mul_comm`.
* `DGData.Cohomology` is the cohomology ring of a differential algebra. The parts for the weights
  of the monomials are `koszulPart R K w k`: `w` is the degree `monomialDegree`, with `u i` of
  degree `1` and `v i` of degree `2`, the multidegree `fullExp`, or the number `exteriorDegree` of
  the exterior generators. The products respect the parts (`mul_mem_koszulPart`), and the cohomology
  is the direct sum of the parts (`isInternal_koszulPart`).
* `torEquivKoszulPart`: the part for `i` exterior generators is `Tor_i(R[K], R)` over the polynomial
  ring `R[v i : i ∈ ι]`. The product of `Tor(R[K], R)` is by definition the product of the Koszul
  algebra.
* `faceModelDG R K` is the finite quotient `R*(K)` by the elements `v i ^ 2` and `u i * v i`
  (`ker_faceReduction`), and the quotient map induces an isomorphism of the cohomology rings
  (`faceReductionEquiv`).

## The theorem of Baskakov, Buchstaber and Panov

* `koszulCohomologyEquiv R K`: **the cohomology ring of `Z_K` is the cohomology ring of the Koszul
  algebra of the face ring**, for every commutative ring `R`, as an isomorphism of `R`-algebras.
* It maps the part of degree `n` onto the cohomology of degree `n` (`map_koszulPart_degree`), and
  the part of a squarefree multidegree `J` onto the part of the set `J`
  (`map_koszulPart_multidegree`).
* `faceModelCohomologyEquiv R K`: the version for the finite algebra `R*(K)`.

The proof uses singular cochains of the space `ℂ^ι` with the letters `u i`, `v i = d (u i)`. The
products of the letters in different orders are homotopic by the cup-one products
(`LetterSystem.exists_homotopy_of_perm`), and the resulting additive map from the finite algebra to
the cochains is multiplicative up to coboundaries.

## Products

* `koszulStrandClass R K J j` is the map from the simplicial cocycles of the full subcomplex `K_J`
  on the faces with `j` vertices to the cohomology of the Koszul algebra. The cocycle `φ` is mapped
  to the class of the sum of the `± φ ρ • u (J ∖ ρ) * v ρ` (`koszulStrandClass_eq_cls`). This gives
  the part of the multidegree `J` as the reduced cohomology of `K_J` (`koszulStrandEquiv`), and the
  parts of the multidegrees with an entry at least two are zero (`koszulPart_fullExp_eq_bot`).
* `torEquivStrandSum`: `Tor_i(R[K], R)` is the product of the reduced cohomology groups of the `K_J`
  in the degrees `|J| - i - 1`, the formula of Hochster over a commutative ring.
* `koszulStrandClass_mul`: for disjoint sets `I` and `J` the product is the class of the cochain
  `joinCochain I J p q φ ψ` on the join of `K_I` and `K_J`, restricted to `K_{I ∪ J}`, with the sign
  `joinSign R I J q`, which depends only on `I`, `J` and the number `q` of the vertices of the faces
  for the second factor. `strandClass_mul` is the same statement in the cohomology ring of `Z_K`.
* `koszulStrandClass_mul_of_not_disjoint`: for intersecting sets the products are zero.

## Vanishing products

* `forall_tor_mul_eq_zero_iff`: the products of the groups `Tor_i(R[K], R)`, `i > 0`, vanish if and
  only if the products of the classes of positive degree of `Z_K` vanish.
* `forall_tor_mul_eq_zero_iff_join`: over a field, this holds if and only if the restrictions from
  the joins of `K_I` and `K_J` to `K_{I ∪ J}` are zero in reduced cohomology.
* `exists_tor_mul_ne_zero_polygon`: polygons with at least four vertices have a nonzero product.

The examples below are about a missing edge, the triangle and the square.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapters 3 and 4.
* I. V. Baskakov, V. M. Buchstaber, T. E. Panov, *Algebras of cellular cochains, and torus actions*,
  2004.
-/

public section

open TopComb.FaceRing TopComb.PolyhedralProducts TopComb.MomentAngleRing Finset TauCeti
  PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

/-- **A missing edge.** If `{a, b}` is not a face of `K`, then `u a * v b` is a cocycle of the
Koszul algebra, since `v a * v b = 0` in the face ring. For the complex of the two points `a` and
`b`, where `Z_K` is the sphere `S³`, it represents a class of degree `3`. -/
example {ι : Type} [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R]
    (K : PreAbstractSimplicialComplex ι) {a b : ι} (hab : a ≠ b) (h : {a, b} ∉ K) :
    (faceKoszulDG R K).d (koszulU R K a * koszulV R K b) = 0 := by
  have hb : (faceKoszulDG R K).d (koszulV R K b) = 0 := by
    rw [← faceKoszulDG_d_koszulU, DGData.d_d]
  rw [DGData.d_mul, faceKoszulDG_d_koszulU, hb, mul_zero, add_zero, koszulV, koszulV,
    extSingle_mul_extSingle (disjoint_empty_left _), ← map_mul]
  have h₀ : Finsupp.single a 1 + Finsupp.single b 1 = faceExp {a, b} := by
    ext i
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, faceExp_apply]
    by_cases h₁ : a = i
    · subst h₁
      simp [hab.symm]
    · by_cases h₂ : b = i
      · subst h₂
        simp [h₁]
      · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  have h₁ : MvPolynomial.stanleyReisnerMk R K.faceIdeal
      (MvPolynomial.X a * MvPolynomial.X b) = 0 := by
    have h₂ : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial ι R) =
        MvPolynomial.monomial (faceExp {a, b}) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, h₀]
    refine mk_eq_zero_iff_coeff.mpr fun m hm => ?_
    rw [h₂, MvPolynomial.coeff_monomial]
    refine ite_eq_right fun h₃ => ?_
    rw [← h₃, support_faceExp] at hm
    exact hm.elim (fun h => insert_ne_empty a {b} h) h
  rw [h₁, mul_zero]
  exact TwistedAlgebra.ext fun β => ite_self _

/-- **The square.** The face ring of the square has elements of positive degree in `Tor` with a
nonzero product, over every field. -/
example (F : Type) [Field F] :
    ∃ i j, 0 < i ∧ 0 < j ∧ ∃ x ∈ koszulPart F (polygon 1) exteriorDegree i,
      ∃ y ∈ koszulPart F (polygon 1) exteriorDegree j, x * y ≠ 0 :=
  exists_tor_mul_ne_zero_polygon F one_pos

/-- **The triangle.** The face ring of the boundary of the triangle is the quotient of the
polynomial ring by one element. All products of positive degree in `Tor` vanish, with integral
coefficients. -/
example {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (x y : (faceKoszulDG ℤ (polygon 0)).Cohomology)
    (hx : x ∈ koszulPart ℤ (polygon 0) exteriorDegree i)
    (hy : y ∈ koszulPart ℤ (polygon 0) exteriorDegree j) : x * y = 0 :=
  (forall_tor_mul_eq_zero_iff ℤ (polygon 0)).mpr
    (fun _ _ hp hq y z => mul_eq_zero_triangle hp hq y z) i j hi hj x hx y hy

end TopComb.MomentAngleTor
