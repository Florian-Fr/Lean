module

public import TopComb.WreathSquare.ElementaryAbelianComplement
public import TopComb.WreathSquare.ElementaryAbelianImage
public import TopComb.WreathSquare.HomologyBasis
public import TopComb.WreathSquare.TowerIdeals

/-!
# The cohomology of `Pe(ℝ^d,2^m)/𝒮_{2^m}` (Section 3)

For finite `d = k + 1 ≥ 2` the space `(X × X) ×_{ℤ/2} S^{d-1}` is `WreathSquare X k`. Its cohomology
contains the classes `(v ⊗ v) ⊗ f^j = P(v) f^j`, `(u ⊗ v) ⊗ 1 = T(u × v)` and
`(u ⊗ v) ⊗ z_{d-1} = T'(u × v)`, which are `powerOp k v`, `transferProd X k` and
`transferSphere X k`; `f = firstClass X k` is the class of the double cover. The cohomology of a
space is `HRing X = H*(X; 𝔽₂)`, and `cls n a` is the class `a` of degree `n` as an element of it.

* Theorems 3.6 and 3.7, Corollaries 3.8 and 3.9 for finite `d` and spaces `X` with finite
  dimensional groups `H^p(X; 𝔽₂)`. The elements of a basis are indexed by a linearly ordered set
  `I`, and there is one element `(u ⊗ v) ⊗ 1` for each set `{u, v}` with `u ≠ v`: `Pairs I` is the
  set of pairs `i < j`.
* Lemma 3.10 and Theorem 3.11 for finite `d`: the decomposition `H* = A ⊕ I`. The subspace `I` is a
  module over `A`; for `m ≥ 2` it is not an ideal, see `theorem_3_11_not_ideal`.
* Theorem 3.11 for `d = ∞` with an ideal `I`, and the results (44), (45), (53) on the restriction to
  the elementary abelian group `E_m`.
-/

@[expose] public section

noncomputable section

open Module TopComb TopComb.Height TopComb.Examples TopComb.WreathSquare TopComb.WreathTower
open TopComb.InvariantTheory TopComb.InvariantTheory.ModTwo
open TopComb.WreathSquare.IsSwapSequence (Pairs)
open TopComb.Postnikov (pull)

namespace ConfigurationSpacesModTwo

section Bases

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- **Theorem 3.6.** Let `d = k + 1 ≥ 2`, let `X` be a space with finite dimensional groups
`H^p(X; 𝔽₂)` and let `v_i ∈ H^{d_i}(X; 𝔽₂)`, `i ∈ I`, be a homogeneous basis of `H*(X; 𝔽₂)`. The
cohomology `H*((X × X) ×_{ℤ/2} S^{d-1}; 𝔽₂)` has the basis of
(1) the classes `(v_i ⊗ v_i) ⊗ f^j`, `0 ≤ j ≤ d - 1`, of degree `2 d_i + j`,
(2) the classes `(v_i ⊗ v_j) ⊗ 1`, `i < j`, of degree `d_i + d_j`, and
(3) the classes `(v_i ⊗ v_j) ⊗ z_{d-1}`, `i < j`, of degree `d_i + d_j + d - 1`. -/
theorem theorem_3_6 (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) {I : Type*} [LinearOrder I]
    {δ : I → ℕ} {v : ∀ i, H X (δ i)} (b : Basis I F (HRing X)) (hb : ∀ i, b i = cls (δ i) (v i)) :
    ∃ B : Basis ((I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) F (HRing (WreathSquare X k)),
      (∀ i j, B (.inl (i, j)) =
        cls (2 * δ i) (powerOp k (v i)) * cls 1 (firstClass X k) ^ (j : ℕ)) ∧
      (∀ q, B (.inr (q, 0)) = transferProd X k (crossRing (b q.1.1) (b q.1.2))) ∧
      (∀ q, B (.inr (q, 1)) = transferSphere X k (crossRing (b q.1.1) (b q.1.2))) ∧
      (∀ i j, ∃ a, B (.inl (i, j)) = cls (2 * δ i + j) a) ∧
      ∀ q e, ∃ a, B (.inr (q, e)) = cls (δ q.1.1 + δ q.1.2 + e * k) a :=
  ⟨powerBasis hk hX b hb, powerBasis_inl hk hX b hb,
    fun q ↦ by rw [powerBasis_inr, hb, hb], fun q ↦ by rw [powerBasis_inr, hb, hb],
    fun i j ↦ exists_powerBasis_eq_cls hk hX b hb (.inl (i, j)),
    fun q e ↦ exists_powerBasis_eq_cls hk hX b hb (.inr (q, e))⟩

/-- **Theorem 3.7.** Let `d = k + 1 ≥ 2`, let `X` be a space with finite dimensional groups
`H^p(X; 𝔽₂)` and let `u_i ∈ H_{d_i}(X; 𝔽₂)`, `i ∈ I`, be a homogeneous basis of `H_*(X; 𝔽₂)`. The
homology `H_*((X × X) ×_{ℤ/2} S^{d-1}; 𝔽₂)` has the basis of the classes `(u_i ⊗ u_i) ⊗ f_j`,
`0 ≤ j ≤ d - 1`, `(u_i ⊗ u_j) ⊗ 1` and `(u_i ⊗ u_j) ⊗ h_{d-1}`, `i < j`; the last two are the images
of `u_i × u_j` under the inclusion of a fibre and of `u_i × u_j × [S^{d-1}]` under the double cover.
In the text the index `j` in the first family begins with `1`. -/
theorem theorem_3_7 (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) (s : Sphere k) {I : Type*}
    [LinearOrder I] {δ : I → ℕ} {u : ∀ i, HomologyGroup X (δ i)} (b : Basis I F (HomologySum X))
    (hb : ∀ i, b i = hcls (δ i) (u i)) :
    ∃ B : Basis ((I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) F (HomologySum (WreathSquare X k)),
      (∀ i j, B (.inl (i, j)) = squareClass k j (u i)) ∧
      (∀ q, B (.inr (q, 0)) = fibreHomology X s (crossSum (b q.1.1) (b q.1.2))) ∧
      (∀ q, B (.inr (q, 1)) = sphereHomology X k (crossSum (b q.1.1) (b q.1.2))) ∧
      (∀ i j, ∃ a, B (.inl (i, j)) = hcls (2 * δ i + j) a) ∧
      ∀ q e, ∃ a, B (.inr (q, e)) = hcls (δ q.1.1 + δ q.1.2 + e * k) a :=
  ⟨homologyBasis hk hX s b hb, homologyBasis_inl hk hX s b hb, homologyBasis_inr_zero hk hX s b hb,
    homologyBasis_inr_one hk hX s b hb,
    fun i j ↦ exists_homologyBasis_eq_hcls hk hX s b hb (.inl (i, j)),
    fun q e ↦ exists_homologyBasis_eq_hcls hk hX s b hb (.inr (q, e))⟩

/-- **Corollary 3.8**, for finite `d = k + 1` and a space `X` with finite dimensional groups
`H^p(X; 𝔽₂)`. If `g : X → Y` is injective in mod-2 cohomology, then so is the map `(g × g) ×_{ℤ/2}
id : (X × X) ×_{ℤ/2} S^{d-1} → (Y × Y) ×_{ℤ/2} S^{d-1}`. -/
theorem corollary_3_8 (hX : ∀ p, Module.Finite F (H X p)) (g : C(X, Y))
    (hg : ∀ p, Function.Injective (pull g R p)) (k n : ℕ) :
    Function.Injective (pull (WreathSquare.map (k := k) g) R n) :=
  pull_map_injective hX g hg k n

/-- **Corollary 3.9**, for finite `d = k + 1` and a space `X` with finite dimensional groups
`H^p(X; 𝔽₂)`. If `g : X → Y` is surjective in mod-2 homology, then so is the map `(g × g) ×_{ℤ/2} id
: (X × X) ×_{ℤ/2} S^{d-1} → (Y × Y) ×_{ℤ/2} S^{d-1}`. -/
theorem corollary_3_9 (hX : ∀ p, Module.Finite F (H X p)) (g : C(X, Y))
    (hg : ∀ p, Function.Surjective (pushHomology g p)) (k n : ℕ) :
    Function.Surjective (pushHomology (WreathSquare.map (k := k) g) n) :=
  surjective_pushHomology_map hX g hg k n

end Bases

/-! ### Theorem 3.11 for finite `d` -/

section Finite

variable {k : ℕ}

/-- **The classes (39) and (40)**: `V_{m+1,1}` is the class `f` of the last double cover, and
`V_{m+1,r+1} = P(V_{m,r})`; the class `V_{m,r}` has degree `2^{r-1}`. Here `gen k m r` is
`V_{m,r+1}`. -/
theorem generators_3_10 (k m : ℕ) (r : Fin m) :
    (gen k (m + 1) 0 : HRing (WreathSquare (WreathTower k m) k)) =
        cls 1 (firstClass (WreathTower k m) k) ∧
      gen k m r = cls (2 ^ (r : ℕ)) (generator k m r) ∧
      (gen k (m + 1) r.succ : HRing (WreathSquare (WreathTower k m) k)) =
        cls (2 * 2 ^ (r : ℕ)) (powerOp k (generator k m r)) :=
  ⟨gen_zero k m, rfl, gen_succ k m r⟩

/-- **Lemma 3.10 and Theorem 3.11 for finite `d = k + 1 ≥ 2`.** Let `A` be the subalgebra of
`H*(Pe(ℝ^d,2^m)/𝒮_{2^m}; 𝔽₂)` generated by `V_{m,1}, …, V_{m,m}`, and let `I` be the span of the
elements of the additive basis that are not monomials in these classes. Then
`A ≅ 𝔽₂[V_{m,1}, …, V_{m,m}]/(V_{m,1}^d, …, V_{m,m}^d)`, the cohomology is `A ⊕ I`, and `A I ⊆ I`;
moreover `x y ∈ I` for `x ∈ I` and all classes `y` if `deg x + deg y < d - 1`.

In the text `I` is an ideal. For finite `d` this holds for `m ≤ 1`; see `theorem_3_11_not_ideal` for
`m ≥ 2`, and `theorem_3_11_infinite` for `d = ∞`. -/
theorem theorem_3_11 (hk : 1 ≤ k) (m : ℕ) :
    (∃ φ : TruncatedPolynomialRing F (Fin m) (k + 1) ≃ₐ[F] monomialSubalgebra k m,
      ∀ r, (φ (TruncatedPolynomialRing.gen F (k + 1) r) : HRing (WreathTower k m)) = gen k m r) ∧
    IsCompl (monomialSubalgebra k m).toSubmodule (complement hk m) ∧
    (∀ a ∈ monomialSubalgebra k m, ∀ x ∈ complement hk m, a * x ∈ complement hk m) ∧
    ∀ {p q : ℕ}, p + q < k → ∀ (x : H (WreathTower k m) p) (y : H (WreathTower k m) q),
      cls p x ∈ complement hk m → cls p x * cls q y ∈ complement hk m :=
  ⟨⟨monomialSubalgebraEquiv hk m, monomialSubalgebraEquiv_gen hk m⟩, isCompl_complement hk m,
    fun _ ha _ hx ↦ mul_mem_complement hk m ha hx,
    fun h _ y hx ↦ cls_mul_mem_complement hk m h hx y⟩

/-- **Theorem 3.11 for finite `d` and `m ≤ 1`**: the classes `V_{m,r}` generate the cohomology, so
`I = 0`. -/
theorem theorem_3_11_of_le_one (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ 1) : monomialSubalgebra k m = ⊤ :=
  monomialSubalgebra_eq_top hk m hm

/-- **For finite `d = k + 1 ≥ 2` and `m ≥ 2` no ideal is a complement of `A`** in
`H*(Pe(ℝ^d,2^m)/𝒮_{2^m}; 𝔽₂)`; the number `m` is written as `m + 2`. In particular the subspace `I`
of `theorem_3_11` is not an ideal. -/
theorem theorem_3_11_not_ideal (hk : 1 ≤ k) (m : ℕ) :
    ¬ ∃ J : Ideal (HRing (WreathTower k (m + 2))),
      IsCompl (monomialSubalgebra k (m + 2)).toSubmodule (J.restrictScalars F) :=
  not_exists_ideal_isCompl hk m

end Finite

/-! ### Theorem 3.11 for `d = ∞` and the restriction to `E_m` -/

/-- **Lemma 3.10 and Theorem 3.11 for `d = ∞`, and (43).** The classes `V_{m,1}, …, V_{m,m}` of
`H*(𝒮_{2^m}; 𝔽₂) = H*(Pe(ℝ^∞,2^m)/𝒮_{2^m}; 𝔽₂)` generate a polynomial ring, and the cohomology is
the direct sum of this subalgebra and an ideal, the kernel of the restriction to `E_m`. -/
theorem theorem_3_11_infinite (m : ℕ) :
    AlgebraicIndependent F (infiniteGen m) ∧
    ∃ J : Ideal (HRing (InfiniteWreathTower m)),
      J = RingHom.ker (elementaryRestriction m) ∧
      IsCompl (Algebra.adjoin F (Set.range (infiniteGen m))).toSubmodule (J.restrictScalars F) :=
  ⟨algebraicIndependent_infiniteGen m, _, rfl, isCompl_ker_elementaryRestriction m⟩

/-- **The restriction to `E_m`.** Under the isomorphisms of `H*(Pe(ℝ^∞,2^m)/𝒮_{2^m}; 𝔽₂)` with
`H*(𝒮_{2^m}; 𝔽₂)` and of `H*((ℝP^∞)^m; 𝔽₂)` with `H*(E_m; 𝔽₂)`, the map that defines
`elementaryRestriction` is the restriction along the inclusion `E_m ⊆ 𝒮_{2^m}`. -/
theorem restriction_3_5_1 (m n : ℕ) (x : H (TauCeti.classifyingSpace (IteratedWreath m)) n) :
    pull (toTower m) R n
        (GroupCohomologyTwo.freeModelEquiv (isQuotientCoveringMap_infiniteOrbitProj m) n x) =
      GroupCohomologyTwo.freeModelEquiv (isQuotientCoveringMap_elementaryProj m) n
        (GroupCohomologyTwo.groupRes (elementaryHom m) n x) :=
  pull_toTower_freeModelEquiv m n x

/-- **The inclusion (44).** Let `I` be the span of the elements of the additive basis that are not
monomials in the classes `V_{m,r}`. The elements of `I` restrict to zero on `E_m`. Here a class of
degree `n` of `Pe(ℝ^∞,2^m)/𝒮_{2^m}` is given by its restriction to `Pe(ℝ^d,2^m)/𝒮_{2^m}` for
`d = k + 1 > n + 1`, where these restrictions are isomorphisms.

The text derives (44) from `V_{m,1} I = 0`, which holds for `m ≤ 2`; compare
`exists_mul_ne_zero_3_5_1`. -/
theorem equation_44 {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {n : ℕ} (hn : n < k)
    (x : H (InfiniteWreathTower m) n)
    (hx : cls n (pull (toInfinite k m) R n x) ∈ complement hk m) :
    elementaryRestriction m (cls n x) = 0 :=
  elementaryRestriction_eq_zero_of_mem_complement hk m hn x hx

/-- For `m ≥ 3` there is a class `x` in the kernel of the restriction to `E_m` with `V_{m,1} x ≠ 0`.
-/
theorem exists_mul_ne_zero_3_5_1 {m : ℕ} (hm : 3 ≤ m) :
    ∃ x : HRing (InfiniteWreathTower m), elementaryRestriction m x = 0 ∧
      infiniteGen m ⟨0, by omega⟩ * x ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  exact exists_infiniteGen_zero_mul_ne_zero (by omega)

/-- **The formula (45).** The restriction of `V_{m,r}` to `E_m` is the polynomial
`h_r = ∏ (λ_m y_m + ⋯ + λ_{m-r+2} y_{m-r+2} + y_{m-r+1})`, the product over all coefficients
`λ_i ∈ 𝔽₂`, and the image of the restriction `H*(𝒮_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂) = 𝔽₂[y_1, …, y_m]` is
the ring of invariants of the group `L_m(𝔽₂)` of lower triangular matrices with ones on the
diagonal. -/
theorem equation_45 (m : ℕ) :
    (∀ r, elementaryRestriction m (infiniteGen m r) = flagProduct m r) ∧
      (elementaryRestriction m).range = invariants (lowerUnitriangular (Fin m) (ZMod 2)) :=
  ⟨elementaryRestriction_infiniteGen m, range_elementaryRestriction m⟩

/-- **The first equation of (53)**, with `V_{m,1} ⋯ V_{m,m}` in the place of `D_{m,0}`: the product
`V_{m,1} ⋯ V_{m,m}` annihilates all classes that restrict to zero on `E_m`. -/
theorem equation_53 (m : ℕ) {x : HRing (InfiniteWreathTower m)}
    (hx : elementaryRestriction m x = 0) : (∏ r, infiniteGen m r) * x = 0 :=
  prod_infiniteGen_mul_eq_zero m hx

/-- **Lemma 3.13, (52)**, for the ideal of `H*(𝒮_{2^m}; 𝔽₂)` generated by `V_{m,1} ⋯ V_{m,m}`: it
lies in the subalgebra `𝔽₂[V_{m,1}, …, V_{m,m}]`. In the text the generator is the class
`D_{m,0} = V_{m,1} ⋯ V_{m,m}`, the restriction of `w_{m,0}`; the lemma with these classes is
`lemma_3_13_ideal` in `Section3Symmetric.lean`. -/
theorem lemma_3_13 (m : ℕ) (x : HRing (InfiniteWreathTower m)) :
    (∏ r, infiniteGen m r) * x ∈ Algebra.adjoin F (Set.range (infiniteGen m)) :=
  prod_infiniteGen_mul_mem_adjoin m x

end ConfigurationSpacesModTwo
