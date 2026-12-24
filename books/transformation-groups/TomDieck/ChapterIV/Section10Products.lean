module

public import TopComb.KTheory.EquivariantProducts.GradedSplitting
public import TopComb.KTheory.EquivariantProducts.PointRing
public import TopComb.KTheory.EquivariantProducts.StableTransfer

/-!
# Chapter IV, Section 10. The graded ring `K_G^*(X)` and Corollary (10.21) for graded rings

T. tom Dieck, *Transformation Groups*, (10.21), p. 291, states a splitting of the localizations of
the rings `K_G(X)`. For a finite group `G` and compact Hausdorff `G`-spaces this file has the
products between the groups `K_G^m(X, A)` of different degrees `m ∈ ℤ`, the graded ring `K_G^*(X)`,
and the splitting as an isomorphism of graded rings. The last section compares the two transfer maps
`K̃_G^m(S⁺ ∧ X) → K̃_G^m(X)` for a finite `G`-set `S`.

* `K_G^m(X, A) = integralK m P` for a pair `P = (X, A)`, as in
  `TomDieck.definition_IV_10_21_integral`, and `K̃_G(Y) = reducedContinuousK Y` for a pointed
  `G`-space `Y`. The group `K̃_G^{-n}(Y)` is `K̃_G(Sⁿ ∧ Y)`.
* `A.smash B` is the smash product `A ∧ B`, `smashQuot A B` is the quotient map `A × B → A ∧ B`, and
  `prodK G A B a b` is the external product of classes in `K_G(A × B)`, the product of the pullbacks
  of `a` and `b`.
* `P.pairProd Q` is the pair `(X × Y, X × B ∪ A × Y)` for `P = (X, A)` and `Q = (Y, B)`.
* `integralKBott P hP m : K_G^{m+2}(X, A) ≅ K_G^m(X, A)` is the periodicity isomorphism and
  `integralKBoundary P hP m : K_G^m(A) → K_G^{m+1}(X, A)` is the connecting homomorphism.
* `K_G^*(X)` is the direct sum `⨁ m, GradedK (ofSpace X) m` of the groups `K_G^m(X)`, and
  `integralKOne G X ∈ K_G^0(X)` is the class of the trivial line bundle.
* The sign `(-1)^n`, `n ∈ ℤ`, is `n.negOnePow`.

The connecting homomorphisms are defined with the cone coordinate as the last coordinate of the
sphere `Sⁿ⁺¹`. For this reason they are linear for products from the left, `δ(y · a) = y · δ(a)`,
and there is a sign for products from the right, `δ(a · y) = (-1)ⁿ δ(a) · y` for `y` of degree `n`.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), 129–151.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TauCeti TopComb TopComb.BurnsideRing TopComb.PointedGSpace
open TopComb.GTopPair TopComb.EquivariantThom TopComb.EquivariantStable DirectSum
open scoped LaurentPolynomial

universe u

/-! ### External products -/

section Reduced

variable {G : Type u} [Group G] [Finite G] {X Y : PointedGSpace.{u} G} (hX : IsCompactT2 X)
  (hY : IsCompactT2 Y)

include hX hY in
/-- For **IV(10.21)**: **the external product** `K̃_G(X) × K̃_G(Y) → K̃_G(X ∧ Y)` of pointed compact
Hausdorff `G`-spaces. The product of `a` and `b` is the unique element whose pullback to
`K_G(X × Y)` is the product of the pullbacks of `a` and `b`; it is bilinear over `R(G)`. -/
theorem reduced_product_IV_10_21 (a : reducedContinuousK X) (b : reducedContinuousK Y) :
    ∃! c : reducedContinuousK (X.smash Y),
      pullContinuousK (smashQuot X Y) (continuous_smashQuot X Y) c.1 = prodK G X Y a.1 b.1 :=
  ⟨smashK hX hY a b, pull_smashK hX hY a b, fun _ hc ↦
    pull_smashQuot_injective hX hY (hc.trans (pull_smashK hX hY a b).symm)⟩

variable {m n k : ℕ} (h : m + n = k)

/-- For **IV(10.21)**: the products `K̃_G^{-m}(X) × K̃_G^{-n}(Y) → K̃_G^{-m-n}(X ∧ Y)`, `m, n ≥ 0`.
They are the external products of `Sᵐ ∧ X` and `Sⁿ ∧ Y`, followed by the pullback along the map
`Sᵐ⁺ⁿ ∧ (X ∧ Y) → (Sᵐ ∧ X) ∧ (Sⁿ ∧ Y)`, `(s, t) ∧ (x ∧ y) ↦ (s ∧ x) ∧ (t ∧ y)`; the first `m`
coordinates of `ℝᵐ⁺ⁿ` are those of `s`. -/
theorem reduced_product_IV_10_21_degrees :
    (∀ x y, degreeMul h hX hY x y = reducedKMap (shuffleHom h X Y)
      (smashK (hX.suspension m) (hY.suspension n) x y)) ∧
    ∀ (s : OnePoint (TrivialRep G m)) (t : OnePoint (TrivialRep G n)) (x : X) (y : Y),
      (shuffleHom h X Y).1 (Smash.mk (sphereAdd (joinCoord G h) (s, t)) (smk x y)) =
        smk (A := (suspension (TrivialRep G m)).obj X) (B := (suspension (TrivialRep G n)).obj Y)
          (Smash.mk s x) (Smash.mk t y) :=
  ⟨fun _ _ ↦ rfl, fun s t x y ↦ shuffleHom_mk h X Y s t x y⟩

/-- For **IV(10.21)**: **the products and the Thom isomorphisms**. For a complex representation `V`
let `Φ_V : K̃_G^m(X) → K̃_G^m(S^V ∧ X)` be the product with the Bott class `b_V`. Then
`Φ_V(x) · y = Φ_V(x · y)` and `x · Φ_V(y) = Φ_V(x · y)` for all degrees in `ℤ`, for the
homeomorphisms `S^V ∧ (X ∧ Y) ≅ (S^V ∧ X) ∧ Y` and `S^V ∧ (X ∧ Y) ≅ X ∧ (S^V ∧ Y)`. There are no
signs. -/
theorem reduced_product_IV_10_21_thom {m n k : ℤ} (h : m + n = k) (V : ComplexRep G)
    (x : suspensionK m.natAbs X) (y : suspensionK n.natAbs Y) :
    suspensionKMap k.natAbs (thomAssoc V X Y) (integralMul h (isCompactT2_complexSuspension V hX)
        hY (complexDegreeThom V m.natAbs hX x) y) =
      complexDegreeThom V k.natAbs (hX.smash hY) (integralMul h hX hY x y) ∧
    suspensionKMap k.natAbs (thomExchange V X Y) (integralMul h hX
        (isCompactT2_complexSuspension V hY) x (complexDegreeThom V n.natAbs hY y)) =
      complexDegreeThom V k.natAbs (hX.smash hY) (integralMul h hX hY x y) :=
  ⟨complexDegreeThom_integralMul_left h hX hY V x y,
    complexDegreeThom_integralMul_right h hX hY V x y⟩

end Reduced

section Pairs

variable {G : Type u} [Group G] [TopologicalSpace G] [Finite G] {m n k : ℤ} (h : m + n = k)
  {P Q : GTopPair G} [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier)) [CompactSpace Q.carrier] [T2Space Q.carrier]
  (hQ : IsClosed (Q.sub : Set Q.carrier))

/-- For **IV(10.21)**: **the external products**
`K_G^m(X, A) × K_G^n(Y, B) → K_G^{m+n}(X × Y, X × B ∪ A × Y)`, `m, n ∈ ℤ`, bilinear over `R(G)`. -/
def product_IV_10_21_integral : integralK m P →ₗ[repRing ℂ G] integralK n Q →ₗ[repRing ℂ G]
    integralK k (P.pairProd Q) :=
  integralKMul h hP hQ

/-- For **IV(10.21)**: the external products are the products of the pointed spaces `X/A` and `Y/B`,
for the homeomorphism `(X × Y)/(X × B ∪ A × Y) ≅ X/A ∧ Y/B`; in the degrees `-a`, `-b` with
`a, b ≥ 0` these are the products of `TomDieck.reduced_product_IV_10_21_degrees`. -/
theorem product_IV_10_21_integral_reduced :
    (∀ x y, product_IV_10_21_integral h hP hQ x y = suspensionKMap k.natAbs (prodQuot P Q)
      (integralMul h (isCompactT2_quotSpace P hP) (isCompactT2_quotSpace Q hQ) x y)) ∧
    ∀ {a b c : ℕ} (h : -(a : ℤ) + -(b : ℤ) = -(c : ℤ))
      (h' : (-(a : ℤ)).natAbs + (-(b : ℤ)).natAbs = (-(c : ℤ)).natAbs),
      integralMul h (isCompactT2_quotSpace P hP) (isCompactT2_quotSpace Q hQ) =
        degreeMul h' (isCompactT2_quotSpace P hP) (isCompactT2_quotSpace Q hQ) :=
  ⟨fun _ _ ↦ rfl, fun h h' ↦ integralMul_natCast _ _ h h'⟩

/-- For **IV(10.21)**: the external products are natural for maps of pairs. -/
theorem product_IV_10_21_integral_natural {P' Q' : GTopPair G} [CompactSpace P'.carrier]
    [T2Space P'.carrier] (hP' : IsClosed (P'.sub : Set P'.carrier)) [CompactSpace Q'.carrier]
    [T2Space Q'.carrier] (hQ' : IsClosed (Q'.sub : Set Q'.carrier)) (f : P ⟶ P') (g : Q ⟶ Q')
    (x : integralK m P') (y : integralK n Q') :
    integralKMap k (pairProdMap f g) (product_IV_10_21_integral h hP' hQ' x y) =
      product_IV_10_21_integral h hP hQ (integralKMap m f x) (integralKMap n g y) :=
  integralKMap_integralKMul h hP hQ hP' hQ' f g x y

/-- For **IV(10.21)**: the external products are associative. -/
theorem product_IV_10_21_integral_assoc {R : GTopPair G} [CompactSpace R.carrier]
    [T2Space R.carrier] (hR : IsClosed (R.sub : Set R.carrier)) {p a b q : ℤ} (h₁ : m + n = a)
    (h₂ : a + p = q) (h₃ : n + p = b) (h₄ : m + b = q) (x : integralK m P) (y : integralK n Q)
    (z : integralK p R) :
    integralKMap q (pairProdAssoc P Q R) (product_IV_10_21_integral h₂ (isClosed_pairProd hP hQ) hR
        (product_IV_10_21_integral h₁ hP hQ x y) z) =
      product_IV_10_21_integral h₄ hP (isClosed_pairProd hQ hR) x
        (product_IV_10_21_integral h₃ hQ hR y z) :=
  integralKMul_assoc hP hQ hR h₁ h₂ h₃ h₄ x y z

/-- For **IV(10.21)**: the external products are graded commutative,
`τ^*(y · x) = (-1)^{mn} x · y` for `x` of degree `m`, `y` of degree `n` and the exchange
`τ : X × Y → Y × X`. -/
theorem product_IV_10_21_integral_comm (h' : n + m = k) (x : integralK m P) (y : integralK n Q) :
    integralKMap k (pairProdSwap P Q) (product_IV_10_21_integral h' hQ hP y x) =
      ((m * n).negOnePow : ℤ) • product_IV_10_21_integral h hP hQ x y :=
  integralKMul_comm h hP hQ h' x y

/-- For **IV(10.21)**: the external products commute with the periodicity isomorphisms `β`,
`β(x) · y = β(x · y)` and `x · β(y) = β(x · y)`. -/
theorem product_IV_10_21_integral_periodicity :
    (∀ (h' : m + 2 + n = k + 2) (x : integralK (m + 2) P) (y : integralK n Q),
      product_IV_10_21_integral h hP hQ (integralKBott P hP m x) y =
        integralKBott (P.pairProd Q) (isClosed_pairProd hP hQ) k
          (product_IV_10_21_integral h' hP hQ x y)) ∧
    ∀ (h' : m + (n + 2) = k + 2) (x : integralK m P) (y : integralK (n + 2) Q),
      product_IV_10_21_integral h hP hQ x (integralKBott Q hQ n y) =
        integralKBott (P.pairProd Q) (isClosed_pairProd hP hQ) k
          (product_IV_10_21_integral h' hP hQ x y) :=
  ⟨fun h' x y ↦ integralKBott_integralKMul_left h hP hQ h' x y,
    fun h' x y ↦ integralKBott_integralKMul_right h hP hQ h' x y⟩

/-- For **IV(10.21)**: **the external products and the connecting homomorphisms** `δ` of the pairs
`(X, A)`, `(Y × X, Y × A)` and `(X × Y, A × Y)`. For `a ∈ K_G^n(A)` and `y ∈ K_G^m(Y)`,
`δ(y · a) = y · δ(a)`, and for `a ∈ K_G^m(A)` and `y ∈ K_G^n(Y)`, `δ(a · y) = (-1)ⁿ δ(a) · y`. -/
theorem product_IV_10_21_integral_boundary [CompactSpace P.sub] (Y : Type u) [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] [CompactSpace Y] [T2Space Y] :
    (∀ (h' : m + (n + 1) = k + 1) (y : integralK m (ofSpace Y : GTopPair G))
      (a : integralK n (ofSpace P.sub : GTopPair G)),
      integralKBoundary ((ofSpace Y).pairProd P) (isClosed_pairProd isClosed_empty hP) k
          (integralKMap k (subProdRight P Y)
            (product_IV_10_21_integral h isClosed_empty isClosed_empty y a)) =
        product_IV_10_21_integral h' isClosed_empty hP y (integralKBoundary P hP n a)) ∧
    ∀ (h' : m + 1 + n = k + 1) (a : integralK m (ofSpace P.sub : GTopPair G))
      (y : integralK n (ofSpace Y : GTopPair G)),
      integralKBoundary (P.pairProd (ofSpace Y)) (isClosed_pairProd hP isClosed_empty) k
          (integralKMap k (subProdLeft P Y)
            (product_IV_10_21_integral h isClosed_empty isClosed_empty a y)) =
        (n.negOnePow : ℤ) •
          product_IV_10_21_integral h' hP isClosed_empty (integralKBoundary P hP m a) y :=
  ⟨fun h' y a ↦ integralKBoundary_integralKMul_right h P hP Y h' y a,
    fun h' a y ↦ integralKBoundary_integralKMul_left h P hP Y h' a y⟩

/-! ### Internal products -/

/-- For **IV(10.21)**: **the internal products** `K_G^m(X) × K_G^n(X, A) → K_G^{m+n}(X, A)`, the
pullbacks of the external products along the diagonal `(X, A) → (X × X, X × A)`. -/
def internal_product_IV_10_21 : integralK m (ofSpace P.carrier : GTopPair G) →ₗ[repRing ℂ G]
    integralK n P →ₗ[repRing ℂ G] integralK k P :=
  integralKCup h hP

theorem internal_product_IV_10_21_apply (x : integralK m (ofSpace P.carrier : GTopPair G))
    (y : integralK n P) : internal_product_IV_10_21 h hP x y =
      integralKMap k (diagPair P) (product_IV_10_21_integral h isClosed_empty hP x y) := rfl

/-- For **IV(10.21)**: **the connecting homomorphism is linear over `K_G^*(X)`**,
`δ(x|_A · a) = x · δ(a)` for `x ∈ K_G^m(X)` and `a ∈ K_G^n(A)`. -/
theorem internal_product_IV_10_21_boundary [CompactSpace P.sub] (h' : m + (n + 1) = k + 1)
    (x : integralK m (ofSpace P.carrier : GTopPair G))
    (a : integralK n (ofSpace P.sub : GTopPair G)) :
    integralKBoundary P hP k (internal_product_IV_10_21 (P := ofSpace P.sub) h isClosed_empty
        (integralKMap m P.fromSub x) a) =
      internal_product_IV_10_21 h' hP x (integralKBoundary P hP n a) :=
  integralKBoundary_cup h hP h' x a

/-- For **IV(10.21)**: **`K_G^*(X, A)` is a graded module over the graded ring `K_G^*(X)`** by the
internal products. -/
theorem graded_module_IV_10_21 (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
    (hP : IsClosed (P.sub : Set P.carrier)) :
    ∃ _ : DirectSum.Gmodule (GradedK (ofSpace P.carrier : GTopPair G)) (GradedK P),
      ∀ (m n : ℤ) (x : GradedK (ofSpace P.carrier : GTopPair G) m) (y : GradedK P n),
        of (GradedK (ofSpace P.carrier : GTopPair G)) m x • of (GradedK P) n y =
          of (GradedK P) (m + n) (internal_product_IV_10_21 rfl hP x y) :=
  ⟨gradedKModule P hP, fun _ _ x y ↦ gradedKModule_of_smul_of P hP x y⟩

end Pairs

/-! ### The graded ring -/

section Ring

variable {G : Type u} [Group G] [TopologicalSpace G] [Finite G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [CompactSpace X] [T2Space X]

/-- For **IV(10.21)**: **the graded ring `K_G^*(X)`**. The product of homogeneous elements is the
internal product, the unit is the class of the trivial line bundle, and the ring is graded
commutative, `y · x = (-1)^{mn} x · y` for `x` of degree `m` and `y` of degree `n`. -/
theorem graded_ring_IV_10_21 :
    (∀ {m n k : ℤ} (h : m + n = k) (x : integralK m (ofSpace X : GTopPair G))
      (y : integralK n (ofSpace X : GTopPair G)),
      of (GradedK (ofSpace X : GTopPair G)) m x * of _ n y =
        of _ k (internal_product_IV_10_21 (P := ofSpace X) h isClosed_empty x y)) ∧
    (1 : ⨁ m, GradedK (ofSpace X : GTopPair G) m) = of _ 0 (integralKOne G X) ∧
    ∀ {m n : ℤ} (x : GradedK (ofSpace X : GTopPair G) m) (y : GradedK (ofSpace X : GTopPair G) n),
      of (GradedK (ofSpace X : GTopPair G)) n y * of _ m x =
        ((m * n).negOnePow : ℤ) • (of (GradedK (ofSpace X : GTopPair G)) m x * of _ n y) :=
  ⟨fun h x y ↦ gradedK_of_mul_of_eq h x y, rfl, fun x y ↦ gradedK_comm x y⟩

/-- For **IV(10.21)**: **the part of degree zero is the ring `K_G(X)`** of equivariant bundles. The
isomorphism `K_G(X) ≅ K_G^0(X)` defines an injective homomorphism of `R(G)`-algebras
`K_G(X) → K_G^*(X)`, whose image consists of the elements of degree zero. -/
theorem graded_ring_IV_10_21_zero :
    ∃ i : ContinuousK G X →ₐ[repRing ℂ G] ⨁ m, GradedK (ofSpace X : GTopPair G) m,
      (∀ a, i a = of (GradedK (ofSpace X : GTopPair G)) 0 ((degreeZeroEquiv X).symm a)) ∧
        Function.Injective i ∧
          ∀ z, z ∈ Set.range i ↔ ∃ y, of (GradedK (ofSpace X : GTopPair G)) 0 y = z :=
  ⟨gradedKZeroHom, gradedKZeroHom_apply, gradedKZeroHom_injective, fun z ↦
    (Submodule.ext_iff.1 (range_gradedKZeroHom (G := G) (X := X)) z)⟩

/-- For **IV(10.21)**: **the pullback along a `G`-map `f : X → Y` is a homomorphism of graded
rings** `f^* : K_G^*(Y) → K_G^*(X)`, and the pullbacks are functorial. -/
theorem graded_ring_IV_10_21_pullback {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [CompactSpace Y] [T2Space Y] (f : EquivariantMap G X Y) :
    (∀ (m : ℤ) (y : GradedK (ofSpace Y : GTopPair G) m),
      gradedKMap f (of _ m y) = of _ m (integralKMap m (ofMap f) y)) ∧
    gradedKMap (.id G X) = AlgHom.id (repRing ℂ G) (⨁ m, GradedK (ofSpace X : GTopPair G) m) ∧
    ∀ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [CompactSpace Z]
      [T2Space Z] (g : EquivariantMap G Y Z),
      gradedKMap (g.comp f) = (gradedKMap f).comp (gradedKMap g) :=
  ⟨gradedKMap_of f, gradedKMap_id, gradedKMap_comp f⟩

/-- For **IV(10.21)**: **the Bott class `b ∈ K_G^{-2}(X)` is a unit of `K_G^*(X)`**, the image of
`1` under periodicity. Its inverse has degree `2`, it is central, and the multiplication by `b` is
the periodicity isomorphism `K_G^{m+2}(X) ≅ K_G^m(X)`. -/
theorem graded_ring_IV_10_21_bott :
    ∃ b : (⨁ m, GradedK (ofSpace X : GTopPair G) m)ˣ,
      (∃ y : GradedK (ofSpace X : GTopPair G) (-2), of _ (-2) y = b.val) ∧
      (∃ y : GradedK (ofSpace X : GTopPair G) 2, of _ 2 y = b⁻¹.val) ∧
      (∀ z, Commute b.val z) ∧
      ∀ (m : ℤ) (x : integralK (m + 2) (ofSpace X : GTopPair G)),
        of (GradedK (ofSpace X : GTopPair G)) (m + 2) x * b.val =
          of _ m (integralKBott (ofSpace X) isClosed_empty m x) :=
  ⟨gradedKBottUnit G X, ⟨_, rfl⟩, ⟨_, rfl⟩, gradedKBott_commute, gradedK_of_mul_bott⟩

end Ring

/-! ### The point -/

section Point

variable (G : Type u) [Group G] [TopologicalSpace G] [Finite G]

/-- For **IV(10.21)**: **the graded ring of the point** is the ring `R(G)[b, b⁻¹]` of Laurent
polynomials over the representation ring, for the Bott class `b` of degree `-2`. -/
theorem point_ring_IV_10_21 :
    ∃ e : (repRing ℂ G)[T;T⁻¹] ≃ₐ[repRing ℂ G]
        ⨁ m, GradedK (ofSpace PUnit.{u + 1} : GTopPair G) m,
      ∀ (k : ℤ) (r : repRing ℂ G),
        e (.single k r) = r • (gradedKBottUnit G PUnit.{u + 1} ^ k).val :=
  ⟨pointLaurentEquiv G, pointLaurentEquiv_single⟩

/-- For **IV(10.21)**: `K_G^m(pt) = 0` for odd `m`, and `K_G^{-2k}(pt)` is for each `k ∈ ℤ` a free
`R(G)`-module of rank one with the basis `b^k`. -/
theorem point_ring_IV_10_21_degrees :
    (∀ m : ℤ, Odd m → Subsingleton (integralK m (ofSpace PUnit.{u + 1} : GTopPair G))) ∧
      ∀ k : ℤ, ∃ e : repRing ℂ G ≃ₗ[repRing ℂ G]
          integralK (-2 * k) (ofSpace PUnit.{u + 1} : GTopPair G),
        ∀ r, r • (gradedKBottUnit G PUnit.{u + 1} ^ k).val =
          of (GradedK (ofSpace PUnit.{u + 1} : GTopPair G)) (-2 * k) (e r) :=
  ⟨fun _ ↦ subsingleton_integralK_point, exists_equiv_smul_bott_zpow⟩

end Point

/-! ### Corollary (10.21) -/

section Corollary

variable {G : Type u} [Group G] [TopologicalSpace G] [Finite G] (p : ℕ) [Fact p.Prime]

/-- For **IV(10.21)**: **the localizations of `K_G^*(X)` are graded rings**. For a multiplicative
subset `S` of `A(G)`, whose elements act with degree zero, the homogeneous component of degree `m`
of `S⁻¹K_G^*(X)` is the image of the injective homomorphism `S⁻¹K_G^m(X) → S⁻¹K_G^*(X)`. -/
theorem localization_IV_10_21_graded (S : Submonoid (BurnsideRing G)) (X : Type u)
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X] [T2Space X] :
    Nonempty (GradedRing (localizedGrading S (GradedK (ofSpace X : GTopPair G)))) ∧
    ∀ m : ℤ, Function.Injective (localizedComponent S (GradedK (ofSpace X : GTopPair G)) m) ∧
      (∀ (y : GradedK (ofSpace X : GTopPair G) m) (s : S),
        localizedComponent S (GradedK (ofSpace X : GTopPair G)) m (LocalizedModule.mk y s) =
          LocalizedModule.mk (of _ m y) s) ∧
      ∀ z, z ∈ localizedGrading S (GradedK (ofSpace X : GTopPair G)) m ↔
        ∃ y, localizedComponent S (GradedK (ofSpace X : GTopPair G)) m y = z :=
  ⟨⟨inferInstance⟩, fun m ↦ ⟨localizedComponent_injective S _ m, localizedComponent_mk S _ m,
    fun _ ↦ Iff.rfl⟩⟩

/-- **Corollary (10.21)**, p. 291, **for graded rings**. Let `G` be a finite group, `p` a prime
number and `X` a compact Hausdorff `G`-space. The canonical map from `K_G^*(X)_(p)` to the product
of the localizations `K_G^*(X)_q`, `q = q(S, p)`, over the `p`-regular Cartan classes `(S) ∈ C(p)`
is an isomorphism of rings. By `TomDieck.corollary_IV_10_21_graded_components` it respects the
gradings. -/
def corollary_IV_10_21_graded (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [CompactSpace X] [T2Space X] :
    LocalizedModule (pSubmonoid G p) (⨁ m, GradedK (ofSpace X : GTopPair G) m) ≃+*
      ∀ i : RegularCartanClass G p, LocalizedModule (primeIdeal i.val.out p).primeCompl
        (⨁ m, GradedK (ofSpace X : GTopPair G) m) :=
  gradedKCartanEquiv p X

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X]
  [T2Space X]

/-- For **Corollary (10.21)**: the isomorphism of graded rings is the canonical map
`y/d ↦ (y/d)_{(S)}`. -/
theorem corollary_IV_10_21_graded_mk (y : ⨁ m, GradedK (ofSpace X : GTopPair G) m)
    (d : pSubmonoid G p) (i : RegularCartanClass G p) :
    corollary_IV_10_21_graded p X (LocalizedModule.mk y d) i = LocalizedModule.mk y
      (⟨d, pSubmonoid_le_primeCompl i.val.out d.2⟩ : (primeIdeal i.val.out p).primeCompl) :=
  gradedKCartanEquiv_mk p X y d i

/-- For **Corollary (10.21)**: **the isomorphism respects the gradings**. An element is homogeneous
of degree `m` if and only if all its components are homogeneous of degree `m`, and on the
homogeneous elements the isomorphism is the splitting of `K_G^m(X)` of
`TomDieck.corollary_IV_10_21_integral`. -/
theorem corollary_IV_10_21_graded_components (m : ℤ) :
    (∀ x, x ∈ localizedGrading (pSubmonoid G p) (GradedK (ofSpace X : GTopPair G)) m ↔
      ∀ i : RegularCartanClass G p, corollary_IV_10_21_graded p X x i ∈
        localizedGrading (primeIdeal i.val.out p).primeCompl
          (GradedK (ofSpace X : GTopPair G)) m) ∧
    ∀ (y : LocalizedModule (pSubmonoid G p) (GradedK (ofSpace X : GTopPair G) m))
      (i : RegularCartanClass G p),
      corollary_IV_10_21_graded p X
          (localizedComponent _ (GradedK (ofSpace X : GTopPair G)) m y) i =
        localizedComponent _ (GradedK (ofSpace X : GTopPair G)) m
          (integralKCartanEquiv p m (ofSpace X) y i) :=
  ⟨gradedKCartanEquiv_mem_grading_iff p m, gradedKCartanEquiv_component p m⟩

/-- For **Corollary (10.21)**: **the isomorphism of graded rings is natural in `X`**. -/
theorem corollary_IV_10_21_graded_natural {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [CompactSpace Y] [T2Space Y] (f : EquivariantMap G X Y)
    (y : LocalizedModule (pSubmonoid G p) (⨁ m, GradedK (ofSpace Y : GTopPair G) m))
    (i : RegularCartanClass G p) :
    corollary_IV_10_21_graded p X (localizedGradedKMap _ f y) i =
      localizedGradedKMap _ f (corollary_IV_10_21_graded p Y y i) :=
  gradedKCartanEquiv_natural p f y i

end Corollary

/-! ### The transfer -/

section Transfer

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- For **II.(9.16)**, Exercise 5, p. 168, and **IV, Section 10**, p. 291: **the transfer of
equivariant K-theory as a stable theory is the transfer of bundles**. Let `S` be a finite `G`-set
and `X` a pointed compact Hausdorff `G`-space. Let `tr : K̃_G^m(S⁺ ∧ X) → K̃_G^m(pt⁺ ∧ X)` be the
homomorphism which is defined by the collapse maps of an embedding of `S` in a representation, for
the stable theory `TomDieck.stable_theory_IV_10`. With `n = |m|`, the pullback of `tr(z)` to
`K_G(Sⁿ × X)` is the image of the pullback of `z` to `K_G(S × (Sⁿ × X))` under the homomorphism
which sends a bundle `E` to the bundle with the fibres `⨁ₛ E_{(s, p)}`, and this property
determines `tr(z)`.
(`S'` is a copy of `S` in the lowest universe.) -/
theorem transfer_IV_10_bundles (a : repRing ℂ G × ℤ) {S : Type u} [MulAction G S] [Finite S]
    {S' : Type} [MulAction G S'] [Finite S'] [TopologicalSpace S'] [DiscreteTopology S']
    {e : S' →[G] S} (he : Function.Bijective e) (X : (compactT2.{u, u} G).FullSubcategory)
    (z : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj (setSmash S X.obj)))
    (y : reducedContinuousK
      ((suspension (TrivialRep G a.2.natAbs)).obj (setSmash PUnit.{u + 1} X.obj))) :
    (((stableK (compactT2 G) fun _ h ↦ h).extension isTransferStable_compactT2.suspension
        a).transfer isTransferStable_compactT2
          (⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩ : S →[G] PUnit.{u + 1}) X).unop.hom z = y ↔
      pullContinuousK (setPoint a.2.natAbs X.obj PUnit.unit fun _ ↦ rfl)
          (continuous_setPoint a.2.natAbs X.obj PUnit.unit fun _ ↦ rfl) y.1 =
        pushK (OnePoint (TrivialRep G a.2.natAbs) × X.obj) S' (pullContinuousK
          (setFamily a.2.natAbs X.obj e) (continuous_setFamily a.2.natAbs X.obj e) z.1) := by
  have h := pull_transfer_stableK (fun _ h ↦ h) isTransferStable_compactT2 a
    (⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩ : S →[G] PUnit.{u + 1}) (X := X) he.injective
    (t := PUnit.unit) (fun _ ↦ rfl) (fun s ↦ ⟨fun _ ↦ he.surjective s, fun _ ↦ rfl⟩) z
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ pull_setPoint_injective _ X.property _ (h.trans h1.symm)⟩
  rw [← h1]
  exact h

end Transfer

end TomDieck
