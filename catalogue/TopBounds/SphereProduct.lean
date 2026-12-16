module

public import TopBounds.Attr
public import TopComb.Index.Products.Hopf
public import TopComb.Index.Spaces
public import TopComb.Index.Products.Ideal
public import TopComb.Index.Products.Regular
public import TopComb.Index.FadellHusseini.Spheres

@[expose] public section

/-!
# Products of spheres

Borsuk–Ulam theorems for `(ℤ/2)^k` acting on a product `S^{n₀} × ⋯ × S^{n_{k-1}}` of spheres
(`TopComb.Examples.Sphere n`, the unit sphere of `ℝ^{n+1}`), generator `i` acting antipodally on
factor `i`:

* `products.z2k.criterion`: every equivariant map to a sum of one-dimensional representations
  `ℝ^N`, `N = ∑ αᵢ` with `α ≤ n`, has a zero when the number of choice functions
  (`TopComb.choiceCount α χ`, the coefficient of `u^α` in `∏ⱼ ∑_{i ∈ χ j} uᵢ`) is odd: the criterion
  of Fadell and Husseini for the ideal `⟨u₀^{n₀+1}, …, u_{k-1}^{n_{k-1}+1}⟩`, in the form of
  E. A. Ramos (Discrete Comput. Geom. 15, 1996). Also for free ℤ/2-spaces of given exact
  Stiefel–Whitney heights.
* `products.z2k.hopf`: Hopf's theorem (maps `∏ S^{nᵢ} → ℝ^{∑ nᵢ}` odd in each variable have a
  zero when the `nᵢ` have pairwise disjoint binary digits), its form for free ℤ/2-spaces of given
  heights and for a configuration space `Conf₂ X × S^q`, and Ramos's mixed lemma.
* `products.z2k.fh`: the Fadell–Husseini criterion in ideal form. In
  `H^*(B(ℤ/2)^k; 𝔽₂) = 𝔽₂[u₀, …, u_{k-1}]`, if the Euler class `∏ⱼ ∑_{i ∈ χ j} uᵢ` of a sum of
  one-dimensional representations is not in `⟨u₀^{n₀+1}, …, u_{k-1}^{n_{k-1}+1}⟩`, every
  equivariant map `∏ S^{nᵢ} → ⊕ V_{χ_j}` has a zero; with `j` copies of the reduced regular
  representation `U_k` the Euler class is `D_k^j`, `D_k` the product of the nonzero linear forms
  (the top Dickson polynomial). The index ideal is `TopComb.FadellHusseini.index`, the ideal of
  the polynomials `p` with `p(π^* u) = 0` on the Borel construction, and it equals
  `⟨u₀^{n₀+1}, …, u_{k-1}^{n_{k-1}+1}⟩` (`index_spheres`).
* `products.z2.diagonal`: `S^m × S^n` with the diagonal action `(x, y) ↦ (-x, -y)` has
  `ind = coind = ht = min(m, n)`, by the projections and the restriction to the smaller sphere.

Equivariance is stated coordinatewise: `Function.update x i (-x i)` is the action of generator `i`.
-/

namespace TopBounds.SphereProduct

open TopComb TopComb.Examples TopComb.Products

/-! ### The criterion -/

/-- **Borsuk–Ulam for products of spheres with character targets.** Let generator `i` of
`(ℤ/2)^k` act antipodally on the factor `S^{nᵢ}` of `∏ S^{nᵢ}`, let `χ : Fin N → Finset (Fin k)`
with `N = ∑ nᵢ`, and suppose the number of choice functions `choiceCount n χ` (the coefficient of
`u^n` in `∏ⱼ ∑_{i ∈ χ j} uᵢ`) is odd. Then every continuous `F : ∏ S^{nᵢ} → ℝ^N` whose coordinate
`j` changes sign under generator `i` exactly when `i ∈ χ j` has a zero. E. A. Ramos (Discrete
Comput. Geom. 15, 1996); Theorem 2.5 of arXiv:1902.00935 computes the obstruction by the same
recursion. -/
@[topbounds "products.z2k.criterion"]
theorem exists_zero {k N : ℕ} (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (hN : N = ∑ i, n i) (hodd : Odd (choiceCount n χ))
    (F : (∀ i, Sphere (n i)) → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 :=
  exists_zero_sphere n χ hN hodd F hF heq

/-- **Borsuk–Ulam for products of spheres, fewer coordinates.** As `exists_zero`, for a target of
dimension `N = ∑ αᵢ` with `α ≤ n`, when the number of choice functions `choiceCount α χ` is
odd. -/
@[topbounds "products.z2k.criterion"]
theorem exists_zero_le {k N : ℕ} (n α : Fin k → ℕ) (hα : α ≤ n)
    (χ : Fin N → Finset (Fin k)) (hN : N = ∑ i, α i) (hodd : Odd (choiceCount α χ))
    (F : (∀ i, Sphere (n i)) → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 :=
  exists_zero_sphere_le n α hα χ hN hodd F hF heq

/-- **Borsuk–Ulam for products of free ℤ/2-spaces of given heights.** Let `pᵢ : Eᵢ → Bᵢ` be
principal double covers whose classes `w₁(pᵢ)` have exact cup-heights `hᵢ`
(`w₁^{hᵢ} ≠ 0 = w₁^{hᵢ+1}`), let `χ : Fin N → Finset (Fin k)` with `N = ∑ hᵢ`, and suppose
`choiceCount h χ` is odd. Then every continuous `F : ∏ Eᵢ → ℝ^N` whose coordinate `j` changes sign
under the deck transformation of factor `i` exactly when `i ∈ χ j` has a zero. -/
@[topbounds "products.z2k.criterion"]
theorem exists_zero_of_heights {k N : ℕ} {E B : Fin k → Type}
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)] [∀ i, MulAction ℤˣ (E i)]
    {p : ∀ i, C(E i, B i)} (hp : ∀ i, IsQuotientCoveringMap (p i) ℤˣ) (h : Fin k → ℕ)
    (htop : ∀ i, Height.mono (Height.DoubleCover.w₁ (hp i)) (h i) ≠ 0)
    (hvan : ∀ i, Height.mono (Height.DoubleCover.w₁ (hp i)) (h i + 1) = 0)
    (χ : Fin N → Finset (Fin k)) (hN : N = ∑ i, h i) (hodd : Odd (choiceCount h χ))
    (F : (∀ i, E i) → Fin N → ℝ) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i ((-1 : ℤˣ) • x i)) j =
      (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 :=
  Products.exists_zero_of_heights hp h htop hvan χ hN hodd F hF heq

/-! ### Hopf's theorem and Ramos's mixed lemma -/

/-- **Hopf's theorem.** If `m` and `q` share no binary digit `1`, every continuous map
`S^m × S^q → ℝ^{m+q}` that is odd in each variable has a zero. H. Hopf, *Ein topologischer
Beitrag zur reellen Algebra*, Comment. Math. Helv. 13 (1941); Lemma 6 of arXiv:2109.05985. -/
@[topbounds "products.z2k.hopf"]
theorem hopf {m q : ℕ} (hbits : DisjointBits m q)
    (F : Sphere m × Sphere q → EuclideanSpace ℝ (Fin (m + q))) (hF : Continuous F)
    (hl : ∀ x y, F (-x, y) = -F (x, y)) (hr : ∀ x y, F (x, -y) = -F (x, y)) : ∃ z, F z = 0 :=
  TopComb.hopf hbits F hF hl hr

/-- **Hopf's theorem for three factors.** If `m`, `p`, `q` have pairwise disjoint binary digits,
every continuous map `S^m × S^p × S^q → ℝ^{m+p+q}` that is odd in each variable has a zero
(the three-factor Hopf lemma in the proof of Theorem 3 of arXiv:2109.05985). -/
@[topbounds "products.z2k.hopf"]
theorem hopf3 {m p q : ℕ} (hmp : DisjointBits m p) (hmq : DisjointBits m q)
    (hpq : DisjointBits p q)
    (F : Sphere m × Sphere p × Sphere q → EuclideanSpace ℝ (Fin (m + p + q))) (hF : Continuous F)
    (h₁ : ∀ x y z, F (-x, y, z) = -F (x, y, z)) (h₂ : ∀ x y z, F (x, -y, z) = -F (x, y, z))
    (h₃ : ∀ x y z, F (x, y, -z) = -F (x, y, z)) : ∃ w, F w = 0 :=
  TopComb.hopf3 hmp hmq hpq F hF h₁ h₂ h₃

/-- **Hopf's theorem for several factors.** If `n₀, …, n_{k-1}` have pairwise disjoint binary
digits, every continuous map `∏ S^{nᵢ} → ℝ^{∑ nᵢ}` that is odd in each variable has a zero. -/
@[topbounds "products.z2k.hopf"]
theorem hopf_multi {k : ℕ} (n : Fin k → ℕ)
    (hbits : Pairwise fun i j => DisjointBits (n i) (n j))
    (F : (∀ i, Sphere (n i)) → EuclideanSpace ℝ (Fin (∑ i, n i))) (hF : Continuous F)
    (hodd : ∀ x i, F (Function.update x i (-x i)) = -F x) : ∃ x, F x = 0 :=
  TopComb.hopf_multi n hbits F hF hodd

/-- **Hopf's theorem for free ℤ/2-spaces of given heights.** Let `pᵢ : Eᵢ → Bᵢ` be principal double
covers whose classes `w₁(pᵢ)` have exact cup-heights `hᵢ` with pairwise disjoint binary digits.
Then every continuous map `∏ Eᵢ → ℝ^{∑ hᵢ}` that is odd under each deck transformation has a
zero. Proposition 3.2 of F. Frick, M. Harrison, *Spaces of embeddings: nonsingular bilinear maps,
chirality, and their generalizations*, arXiv:2010.11996. -/
@[topbounds "products.z2k.hopf"]
theorem hopf_heights {k : ℕ} {E B : Fin k → Type}
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (B i)] [∀ i, MulAction ℤˣ (E i)]
    {p : ∀ i, C(E i, B i)} (hp : ∀ i, IsQuotientCoveringMap (p i) ℤˣ) (h : Fin k → ℕ)
    (htop : ∀ i, Height.mono (Height.DoubleCover.w₁ (hp i)) (h i) ≠ 0)
    (hvan : ∀ i, Height.mono (Height.DoubleCover.w₁ (hp i)) (h i + 1) = 0)
    (hbits : Pairwise fun i j => DisjointBits (h i) (h j))
    (F : (∀ i, E i) → Fin (∑ i, h i) → ℝ) (hF : Continuous F)
    (hodd : ∀ x i, F (Function.update x i ((-1 : ℤˣ) • x i)) = -F x) : ∃ x, F x = 0 :=
  TopComb.hopf_heights hp h htop hvan hbits F hF hodd

/-- **Ramos's mixed lemma.** Let `p + q = a + b + c` with `b ≤ p`, `c ≤ q`, and let `p - b` and
`q - c` have disjoint binary digits. Every continuous map `F : S^p × S^q → ℝ^a × ℝ^b × ℝ^c` that is
odd in both variables on `ℝ^a`, odd in the first and even in the second variable on `ℝ^b`, and
even in the first and odd in the second variable on `ℝ^c` has a zero. Lemma 3.3 of
arXiv:2010.11996, after E. A. Ramos (Discrete Comput. Geom. 15, 1996). -/
@[topbounds "products.z2k.hopf"]
theorem ramos_mixed {p q a b c : ℕ} (hdim : p + q = a + b + c) (hb : b ≤ p) (hc : c ≤ q)
    (hbits : DisjointBits (p - b) (q - c))
    (F : Sphere p × Sphere q →
      EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) × EuclideanSpace ℝ (Fin c))
    (hF : Continuous F)
    (h₁ : ∀ x y, F (-x, y) = (-(F (x, y)).1, -(F (x, y)).2.1, (F (x, y)).2.2))
    (h₂ : ∀ x y, F (x, -y) = (-(F (x, y)).1, (F (x, y)).2.1, -(F (x, y)).2.2)) :
    ∃ z, F z = 0 :=
  TopComb.ramos_mixed hdim hb hc hbits F hF h₁ h₂

/-- **Hopf's theorem on a configuration space.** If `m` and `q` share no binary digit `1` and there
is a continuous map `e : S^m → Conf₂ X` with `e (-x) = swap (e x)`, every continuous map
`Conf₂ X × S^q → ℝ^{m+q}` that is odd under the swap and in the sphere variable has a zero.
Corollary 7 of arXiv:2109.05985. -/
@[topbounds "products.z2k.hopf"]
theorem hopf_conf₂ {X : Type*} [TopologicalSpace X] {m q : ℕ} (hbits : DisjointBits m q)
    (e : Sphere m → Conf₂ X) (he : Continuous e) (hswap : ∀ x, e (-x) = Conf₂.swap (e x))
    (F : Conf₂ X × Sphere q → EuclideanSpace ℝ (Fin (m + q))) (hF : Continuous F)
    (hl : ∀ a y, F (Conf₂.swap a, y) = -F (a, y)) (hr : ∀ a y, F (a, -y) = -F (a, y)) :
    ∃ z, F z = 0 :=
  TopComb.hopf_conf₂ hbits e he hswap F hF hl hr

/-! ### The diagonal action -/

/-- **The product of two antipodal spheres with the diagonal action has index `min(m, n)`**: the
projection to the smaller sphere is odd, and `x ↦ (x, x)` on the smaller sphere (after restricting
the larger one to an equator) is odd. -/
@[topbounds "products.z2.diagonal"]
theorem ind_prod (m n : ℕ) : Z2.ind (Sphere m × Sphere n) = (min m n : ℕ) :=
  Z2.ind_eq_of_indexLE_of_coindexGE (Z2.indexLE_sphere_prod m n) (Z2.coindexGE_sphere_prod m n)

/-- **The product of two antipodal spheres with the diagonal action has coindex `min(m, n)`.** -/
@[topbounds "products.z2.diagonal"]
theorem coind_prod (m n : ℕ) : Z2.coind (Sphere m × Sphere n) = (min m n : ℕ) :=
  Z2.coind_eq_of_indexLE_of_coindexGE (Z2.indexLE_sphere_prod m n) (Z2.coindexGE_sphere_prod m n)

/-- **The product of two antipodal spheres with the diagonal action has Stiefel–Whitney height
`min(m, n)`.** -/
@[topbounds "products.z2.diagonal"]
theorem ht_prod (m n : ℕ) : Z2.ht (Sphere m × Sphere n) = (min m n : ℕ) :=
  Z2.ht_eq_of_indexLE_of_coindexGE (Z2.indexLE_sphere_prod m n) (Z2.coindexGE_sphere_prod m n)

/-! ### The Fadell–Husseini criterion in ideal form -/

/-- **The Fadell–Husseini index of a product of spheres**: with generator `i` of `(ℤ/2)^k`
acting antipodally on the factor `S^{nᵢ}`, the ideal of the polynomials `p ∈ 𝔽₂[u₀, …, u_{k-1}]`
with `p(π^* u) = 0` in `H^*((∏ S^{nᵢ})_G; 𝔽₂)` is `⟨u₀^{n₀+1}, …, u_{k-1}^{n_{k-1}+1}⟩`.
E. Fadell, S. Husseini (Ergodic Theory Dynam. Systems 8*, 1988). Here `uᵢ = (B prᵢ)^* e`, `e` the
generator of `H¹(B(ℤ/2); 𝔽₂)`. -/
@[topbounds "products.z2k.fh"]
theorem index_spheres {k : ℕ} (n : Fin k → ℕ) :
    FadellHusseini.index (k := k) (∀ i, Sphere (n i)) =
      Ideal.span (Set.range fun i =>
        (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ (n i + 1)) :=
  FadellHusseini.index_spheres n

/-- **The Fadell–Husseini criterion for products of spheres**: if the Euler class
`∏ⱼ ∑_{i ∈ χ j} uᵢ` of the representation `⊕ⱼ V_{χ j}` does not lie in the ideal
`⟨u₀^{n₀+1}, …, u_{k-1}^{n_{k-1}+1}⟩` of `𝔽₂[u₀, …, u_{k-1}]` (the Fadell–Husseini index of
`∏ S^{nᵢ}`), every continuous `(ℤ/2)^k`-map `∏ S^{nᵢ} → ⊕ⱼ V_{χ j}` has a zero. E. Fadell,
S. Husseini (Ergodic Theory Dynam. Systems 8*, 1988); Theorem 4.1 of P. Mani-Levitska,
S. Vrećica, R. Živaljević, arXiv:math/0310377, for equal dimensions. -/
@[topbounds "products.z2k.fh"]
theorem exists_zero_of_not_mem_span {k : ℕ} {ι : Type*} [Fintype ι] (n : Fin k → ℕ)
    (χ : ι → Finset (Fin k))
    (hFH : (∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (n i + 1)))
    (F : (∀ i, Sphere (n i)) → ι → ℝ) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 :=
  Products.exists_zero_of_not_mem_span n χ hFH F hF heq

/-- **The criterion with copies of the reduced regular representation**: if
`D_k^j · ∏ₘ ∑_{i ∈ ψ m} uᵢ ∉ ⟨u₀^{n₀+1}, …, u_{k-1}^{n_{k-1}+1}⟩`, where `D_k` is the product of
the nonzero linear forms in `u₀, …, u_{k-1}` (the Euler class of `U_k`), every equivariant map
`∏ S^{nᵢ} → U_k^{⊕j} ⊕ ⊕ₘ V_{ψ m}` has a zero. Here `U_k` is the sum-zero part of
`ℝ^{(ℤ/2)^k}`, on which the generator `eᵢ` acts by translation. -/
@[topbounds "products.z2k.fh"]
theorem exists_zero_regular {k j M : ℕ} (n : Fin k → ℕ) (ψ : Fin M → Finset (Fin k))
    (hFH : (Dickson.nonzeroForms k ^ j * ∏ m, ∑ i ∈ ψ m, MvPolynomial.X i) ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (n i + 1)))
    (F : (∀ i, Sphere (n i)) → Fin j → (Fin k → ZMod 2) → ℝ)
    (G : (∀ i, Sphere (n i)) → Fin M → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1))
    (hGeq : ∀ x i m, G (Function.update x i (-x i)) m = (if i ∈ ψ m then -1 else 1) * G x m) :
    ∃ x, F x = 0 ∧ G x = 0 :=
  Products.exists_zero_regular n ψ hFH F G hF hG hsum hFeq hGeq

/-- **Maps `(S^d)^k → U_k^{⊕j}` have zeros when `D_k^j ∉ ⟨u₀^{d+1}, …, u_{k-1}^{d+1}⟩`**
(`Dickson.AdmissibleOdd k j d`: some monomial `u^a`, `a ≤ d`, has coefficient `1` in `D_k^j`), the
topological part of the bound `Δ(j, k) ≤ d` for equipartitions of `j` measures by `k` hyperplanes in
`ℝ^d` (Theorem 4.1 of arXiv:math/0310377). -/
@[topbounds "products.z2k.fh"]
theorem exists_zero_regular_of_admissibleOdd {k j d : ℕ} (h : Dickson.AdmissibleOdd k j d)
    (F : (Fin k → Sphere d) → Fin j → (Fin k → ZMod 2) → ℝ) (hF : Continuous F)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1)) :
    ∃ x, F x = 0 :=
  Products.exists_zero_regular_of_admissibleOdd h F hF hsum hFeq

end TopBounds.SphereProduct
