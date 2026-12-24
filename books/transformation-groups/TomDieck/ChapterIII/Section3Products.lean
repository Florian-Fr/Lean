module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.SignedProducts

/-!
# Chapter III, Section 3. The module structure over the stable cohomotopy of a space

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, pp. 193–194, for a
finite group `G`: an equivariant cohomology theory `h^*` as a module over the theory `k^*` of stable
equivariant cohomotopy. The pairings `h(X, A) ⊗ k(X) → h(X, A)` and
`h(X, B) ⊗ k(X, A) → h(X, A ∪ B)` are defined by the diagonal of `X`.

Conventions.

* The ring `SpaceCohomotopy G X` is the sum of the groups of the stable maps `z : S^U ∧ X⁺ → S^V`
  for `U = U₀ ⊕ ℝᵐ`, `V = V₀ ⊕ ℝⁿ` with complex representations `U₀`, `V₀`. The groups of two pairs
  with the same class `U - V ∈ R(G) × ℤ` are identified. An element of the group of `(U, V)` has the
  degree `V - U` in the cohomological grading. The product `x y` is the composite of
  `u ∧ p ↦ y(u ∧ p) ∧ p` with `x`; for the one-point space it is the composition of stable maps.
* `h` is a stable cohomology theory (II §6) with values graded by any abelian group `A`, on a full
  subcategory `C` of the category of pointed `G`-spaces which is closed under suspensions, mapping
  cones, homeomorphisms and products with finite `G`-sets.
* The product `m · x` with `m ∈ h^*(X)` is written on the right; the scalars are elements of the
  opposite ring. For a homology theory the product is the cap product, written on the left.
* The groups `h^*(X, A)` are the groups of the mapping cone of `A⁺ → X⁺`. In the relative products
  the pairs `(X, A)` are represented by the quotients `X/A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.GTopPair

open scoped OnePoint DirectSum

universe u v w

namespace TomDieck

variable {G : Type u} [Group G] [Finite G]

section Ring

variable {X X' : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X']
  [MulAction G X']

/-- **The graded ring of the stable cohomotopy of a `G`-space**, p. 193. The groups of the stable
maps `S^U ∧ X⁺ → S^V` generate the additive group; the elements of `(U, V)` depend only on the class
of `U - V`, up to the canonical isomorphisms; the product of `y : S^A ∧ X⁺ → S^B` and
`x : S^B ∧ X⁺ → S^D` is the composite of `x` with the map `S^A ∧ X⁺ → S^B ∧ X⁺` which is given by
`y` and the diagonal of `X`; and the degrees add. -/
theorem display_III_3_space_cohomotopy_ring :
    (∀ (P Q : DegreePair G) (h : P.degree = Q.degree) (z : SpaceCohomotopy.Maps X P),
        SpaceCohomotopy.ofPair Q (DegreePair.transition _ _ h z) = SpaceCohomotopy.ofPair P z) ∧
      (∀ p : SpaceCohomotopy G X → Prop,
        (∀ (P : DegreePair G) (z : SpaceCohomotopy.Maps X P), p (SpaceCohomotopy.ofPair P z)) →
          (∀ x y, p x → p y → p (x + y)) → ∀ x, p x) ∧
      (∀ (A B D : GradedRep G) (x : SpaceCohomotopy.Maps X (B, D))
          (y : SpaceCohomotopy.Maps X (A, B)),
        SpaceCohomotopy.ofPair (B, D) x * SpaceCohomotopy.ofPair (A, B) y =
          SpaceCohomotopy.ofPair (A, D) (StableClasses.compose x
            (DegreePair.cap (DiagonalMap.self (addBasepoint X)).toMap (A, B) y))) ∧
      ∀ (P Q : DegreePair G) (x : SpaceCohomotopy.Maps X P) (y : SpaceCohomotopy.Maps X Q),
        ∃ (R : DegreePair G) (z : SpaceCohomotopy.Maps X R), R.degree = P.degree + Q.degree ∧
          SpaceCohomotopy.ofPair P x * SpaceCohomotopy.ofPair Q y = SpaceCohomotopy.ofPair R z :=
  ⟨fun _ _ h z ↦ SpaceCohomotopy.ofPair_transition h z,
    fun _ h h' x ↦ SpaceCohomotopy.induction_on x h h',
    fun _ _ _ x y ↦ SpaceCohomotopy.ofPair_mul x y,
    fun P Q x y ↦ SpaceCohomotopy.exists_ofPair_mul P Q x y⟩

/-- **The induced ring homomorphisms**, p. 193. A `G`-map `f : X' → X` induces a homomorphism of
rings, given by the composition of stable maps with `f`; the map to a point induces a homomorphism
from the ring of the stable cohomotopy of a point, which is an isomorphism for the one-point
space. -/
theorem display_III_3_space_cohomotopy_restriction (f : EquivariantMap G X' X) :
    ∃ (r : SpaceCohomotopy G X →+* SpaceCohomotopy G X')
      (e : CohomotopyRing G →+* SpaceCohomotopy G X)
      (e' : CohomotopyRing G →+* SpaceCohomotopy G X'),
      (∀ (P : DegreePair G) (z : SpaceCohomotopy.Maps X P), r (SpaceCohomotopy.ofPair P z) =
        SpaceCohomotopy.ofPair P (ClassSum.pairPull (plusHom f) P z)) ∧
      (∀ (P : DegreePair G) (z : CohomotopyRing.Maps P), e (CohomotopyRing.ofPair P z) =
        SpaceCohomotopy.ofPair P (ClassSum.pairPull (counit X) P z)) ∧
      (∀ x, r (e x) = e' x) ∧
      Function.Bijective (SpaceCohomotopy.ofPoint G PUnit.{u + 1}) :=
  ⟨SpaceCohomotopy.restrict f, SpaceCohomotopy.ofPoint G X, SpaceCohomotopy.ofPoint G X',
    SpaceCohomotopy.restrict_ofPair f, SpaceCohomotopy.ofPoint_ofPair,
    SpaceCohomotopy.restrict_ofPoint f, SpaceCohomotopy.bijective_ofPoint⟩

end Ring

section Theories

variable [TopologicalSpace G] [DiscreteTopology G] {C : ObjectProperty (PointedGSpace.{u} G)}
  [C.IsClosedUnderIsomorphisms] (hC : IsTransferStable C) {A : Type v} [AddCommGroup A]
  [DecidableEq A]

omit [TopologicalSpace G] [DiscreteTopology G] [C.IsClosedUnderIsomorphisms] [DecidableEq A] in
theorem degree_shift_eq (T : StableCohomologyTheory.{u, u, w} C A) (P : DegreePair G) (a : A) :
    a - T.degreeHom P.degree = a + (T.ρ (P.2.rep.repClass - P.1.rep.repClass) +
      T.ι (P.2.n - P.1.n)) := by
  rw [sub_eq_add_neg, ← map_neg, DegreePair.degree, neg_sub]
  rfl

/-- **The module structure of `h^*(X)` over the stable cohomotopy of `X`**, p. 193. The sum of the
groups `h^a(X)` is a module over the ring `ω(X)`; in particular the pairing is biadditive and
associative, and `1` acts as the identity. The product with an element of the group of `(U, V)`
raises the degree by `V - U`. The product with the element of a map `f : S^U ∧ X⁺ → S^V` satisfies
`σ^U(m · f) = k^* σ^V(m)` for the map `k : S^U ∧ X⁺ → S^V ∧ X⁺`, `k(u ∧ p) = f(u ∧ p) ∧ p`. The
induced map of a `G`-map `f : X → X'` satisfies `f^*(m · x) = f^*(m) · f^*(x)`. For the elements
which come from a point the product is that of the module structure over the stable cohomotopy of a
point. -/
theorem display_III_3_space_cohomotopy_module (T : StableCohomologyTheory.{u, u, w} C A) :
    ∃ M : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X)),
        Module (SpaceCohomotopy G X)ᵐᵒᵖ (T.Total ⟨addBasepoint X, hX⟩),
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (P : DegreePair G) (z : SpaceCohomotopy.Maps X P) (a : A)
          (m : (T.h a).obj (.op ⟨addBasepoint X, hX⟩)),
        ∃ y : (T.h (a + (T.ρ (P.2.rep.repClass - P.1.rep.repClass) +
            T.ι (P.2.n - P.1.n)))).obj (.op ⟨addBasepoint X, hX⟩),
          (M X hX).smul (.op (SpaceCohomotopy.ofPair P z))
            (.of (fun a ↦ (T.h a).obj (.op ⟨addBasepoint X, hX⟩)) a m) =
              .of (fun a ↦ (T.h a).obj (.op ⟨addBasepoint X, hX⟩)) _ y) ∧
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (U V : ComplexRep G) (f : PointedEquivariantMap G (RepSuspension G U (addBasepoint X :
            PointedGSpace.{u} G).smul_pt) (OnePoint V) Smash.base ∞),
        ∃ k : hC.suspension.obj U ⟨addBasepoint X, hX⟩ ⟶ hC.suspension.obj V ⟨addBasepoint X, hX⟩,
          (∀ (u : OnePoint U) (p : AddBasepoint X),
            (map k.hom).1 (Smash.mk u p) = Smash.mk (f.1 (Smash.mk u p)) p) ∧
          ∀ m : T.Total ⟨addBasepoint X, hX⟩,
            T.susp hC.suspension U _ ((M X hX).smul (.op (ClassSum.ofMap f)) m) =
              T.res k (T.susp hC.suspension V _ m)) ∧
      (∀ (X X' : Type u) [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G X']
          (hX : C (addBasepoint X)) (hX' : C (addBasepoint X')) (f : EquivariantMap G X X')
          (x : SpaceCohomotopy G X') (m : T.Total ⟨addBasepoint X', hX'⟩),
        T.res (X := ⟨addBasepoint X, hX⟩) (Y := ⟨addBasepoint X', hX'⟩)
            (ObjectProperty.homMk (plusHom f)) ((M X' hX').smul (.op x) m) =
          (M X hX).smul (.op (SpaceCohomotopy.restrict f x))
            (T.res (ObjectProperty.homMk (plusHom f)) m)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (r : CohomotopyRing G) (m : T.Total ⟨addBasepoint X, hX⟩),
        (M X hX).smul (.op (SpaceCohomotopy.ofPoint G X r)) m =
          (T.cohomotopyModule hC ⟨addBasepoint X, hX⟩).smul (.op r) m := by
  refine ⟨fun X _ _ hX ↦ T.spaceModule hC (Y := ⟨addBasepoint X, hX⟩) (.self _),
    fun X _ _ hX P z a m ↦ ?_, fun X _ _ hX U V f ↦ ⟨ObjectProperty.homMk (graphMap f),
      fun u p ↦ graphMap_mk f u p, fun m ↦ T.susp_capProduct_ofMap hC
        (fun u p ↦ ⟨p, p, rfl, graphMap_mk f u p⟩) m⟩,
    fun X X' _ _ _ _ hX hX' f x m ↦ T.res_spaceModule_smul hC (fun p ↦ ⟨p, rfl, rfl⟩) x m,
    fun X _ _ hX r m ↦ T.spaceModule_ofPoint hC _ r m⟩
  have h := T.capProduct_ofPair hC (Y := ⟨addBasepoint X, hX⟩) (Y' := ⟨addBasepoint X, hX⟩)
    (DiagonalMap.self (addBasepoint X)).toMap P z a m
  rwa [degree_shift_eq] at h

/-- **The module structure of `h^*(X, A)` over the stable cohomotopy of `X`**, p. 193. For each pair
`(X, A)` the sum of the groups `h^a(X, A)` is a module over `ω(X)`; the product with an element of
the group of `(U, V)` raises the degree by `V - U`. The products are compatible with the maps of
pairs and with the exact sequence of the pair: the map `h^a(X, A) → h^a(X)` is linear, the
restriction `h^a(X) → h^a(A)` satisfies `(m · x)|A = m|A · x|A`, and
`δ(m · x|A) = (-1)ⁿ δ(m) · x` for `x` of degree `(b, n) ∈ R(G) × ℤ`. For the elements which come
from a point the product is that of the module structure over the stable cohomotopy of a point. -/
theorem display_III_3_space_cohomotopy_module_pair (T : StableCohomologyTheory.{u, u, w} C A) :
    ∃ (M : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X)),
        Module (SpaceCohomotopy G X)ᵐᵒᵖ (T.Total ⟨addBasepoint X, hX⟩))
      (R : ∀ (P : GTopPair G) (hP : IsPairIn C P),
        Module (SpaceCohomotopy G P.carrier)ᵐᵒᵖ (T.Total (pairObj hC hP))),
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (D : DegreePair G)
          (z : SpaceCohomotopy.Maps P.carrier D) (a : A) (m : (T.h a).obj (.op (pairObj hC hP))),
        ∃ y : (T.h (a + (T.ρ (D.2.rep.repClass - D.1.rep.repClass) +
            T.ι (D.2.n - D.1.n)))).obj (.op (pairObj hC hP)),
          (R P hP).smul (.op (SpaceCohomotopy.ofPair D z))
            (.of (fun a ↦ (T.h a).obj (.op (pairObj hC hP))) a m) =
              .of (fun a ↦ (T.h a).obj (.op (pairObj hC hP))) _ y) ∧
      (∀ (P Q : GTopPair G) (hP : IsPairIn C P) (hQ : IsPairIn C Q) (f : P ⟶ Q)
          (x : SpaceCohomotopy G Q.carrier) (m : T.Total (pairObj hC hQ)),
        T.res (pairObjMap hC hP hQ f) ((R Q hQ).smul (.op x) m) =
          (R P hP).smul (.op (SpaceCohomotopy.restrict f.toMap x))
            (T.res (pairObjMap hC hP hQ f) m)) ∧
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (x : SpaceCohomotopy G P.carrier)
          (m : T.Total (pairObj hC hP)),
        T.res (X := ⟨addBasepoint P.carrier, hP.space⟩)
            (ObjectProperty.homMk (coneIncl P.plusIncl)) ((R P hP).smul (.op x) m) =
          (M P.carrier hP.space).smul (.op x)
            (T.res (ObjectProperty.homMk (coneIncl P.plusIncl)) m)) ∧
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (x : SpaceCohomotopy G P.carrier)
          (m : T.Total ⟨addBasepoint P.carrier, hP.space⟩),
        T.res (X := pairSubObj hP) (ObjectProperty.homMk (plusHom (inclMap P.sub)))
            ((M P.carrier hP.space).smul (.op x) m) =
          (M P.sub hP.sub).smul (.op (SpaceCohomotopy.restrict (inclMap P.sub) x))
            (T.res (ObjectProperty.homMk (plusHom (inclMap P.sub))) m)) ∧
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (D : DegreePair G)
          (z : SpaceCohomotopy.Maps P.carrier D) (m : T.Total (pairSubObj hP)),
        T.pairDelta hC hP ((M P.sub hP.sub).smul
            (.op (SpaceCohomotopy.restrict (inclMap P.sub) (SpaceCohomotopy.ofPair D z))) m) =
          ((-1 : ℤ) ^ (D.1.n + D.2.n)) • (R P hP).smul (.op (SpaceCohomotopy.ofPair D z))
            (T.pairDelta hC hP m)) ∧
      ∀ (P : GTopPair G) (hP : IsPairIn C P) (r : CohomotopyRing G) (m : T.Total (pairObj hC hP)),
        (R P hP).smul (.op (SpaceCohomotopy.ofPoint G P.carrier r)) m =
          (T.cohomotopyModule hC (pairObj hC hP)).smul (.op r) m := by
  refine ⟨fun X _ _ hX ↦ T.spaceModule hC (Y := ⟨addBasepoint X, hX⟩) (.self _),
    fun P hP ↦ T.spaceModule hC (Y := pairObj hC hP) P.coneDiagonal,
    fun P hP D z a m ↦ ?_,
    fun P Q hP hQ f x m ↦ T.res_spaceModule_smul hC (Y := pairObj hC hP) (Y' := pairObj hC hQ)
      (coneDiagonal_compatible f) x m,
    fun P hP x m ↦ T.res_spaceModule_smul_id hC (Y := ⟨addBasepoint P.carrier, hP.space⟩)
      (Y' := pairObj hC hP) (β := ObjectProperty.homMk (coneIncl P.plusIncl))
        P.coneIncl_compatible (.op x) m,
    fun P hP x m ↦ T.res_spaceModule_smul hC (fun p ↦ ⟨p, rfl, rfl⟩) x m,
    fun P hP D z m ↦ ?_,
    fun P hP r m ↦ T.spaceModule_ofPoint hC (Y := pairObj hC hP) _ r m⟩
  · have h := T.capProduct_ofPair hC (Y := pairObj hC hP) (Y' := pairObj hC hP)
      P.coneDiagonal.toMap D z a m
    rwa [degree_shift_eq] at h
  · have h1 := T.pairDelta_smul hC hP (SpaceCohomotopy.ofPair D z) m
    have h2 := T.res_capProduct hC (Y := pairSubObj hP) (Y₁ := pairSubObj hP)
      (Y' := pairSubObj hP) (Y₁' := pairSubObj hP)
      (θ := (DiagonalMap.self (addBasepoint P.sub)).toMap) (θ₁ := P.subDiagonal.toMap)
      (α := P.plusIncl) (β := 𝟙 _) (β' := 𝟙 _) (fun a ↦ ⟨a, a, rfl, rfl⟩)
      (SpaceCohomotopy.ofPair D z) m
    rw [T.res_id, T.res_id] at h2
    refine (congrArg (T.pairDelta hC hP) h2.symm).trans (h1.trans ?_)
    rw [SpaceCohomotopy.sign_ofPair, DegreePair.sign_eq]
    exact DFunLike.congr_fun (map_zsmul (T.capProduct hC (Y := pairObj hC hP)
      (Y' := pairObj hC hP) P.coneDiagonal.toMap) _ _) (T.pairDelta hC hP m)

/-- **The relative products** `h^a(X, B) × ω^b(X, A) → h^{a+b}(X, A ∪ B)`, p. 193, for the
quotients of a `G`-space `X` by `G`-subspaces; `ω(X, A)` is the sum of the groups of the stable maps
`S^U ∧ X/A → S^V`. The products are defined for each `G`-subspace `E ⊆ A ∪ B` in place of `A ∪ B`,
by the map `X/E → X/A ∧ X/B`, `[p] ↦ [p] ∧ [p]`. They are biadditive; the product with an element of
the group of `(U, V)` raises the degree by `V - U`; if `f : S^U ∧ X/A → S^V` is a map, then
`σ^U(m · f) = k^* σ^V(m)` for each map `k` with `k(u ∧ [p]) = f(u ∧ [p]) ∧ [p]`; they are natural;
and they are associative, with the product of `x ∈ ω(X, B)` and `y ∈ ω(X, A)` given by the
composition of stable maps. -/
theorem display_III_3_space_cohomotopy_relative_products
    (T : StableCohomologyTheory.{u, u, w} C A) :
    ∃ μ : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
        (A₁ B E : SubMulAction G X) (_ : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
        (hE : C (quotientSpace E)), ClassSum (quotientSpace A₁) (pointedZeroSphere G) →+
          T.Total ⟨quotientSpace B, hB⟩ →+ T.Total ⟨quotientSpace E, hE⟩,
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          (A₁ B E : SubMulAction G X) (h : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
          (hE : C (quotientSpace E)) (P : DegreePair G)
          (z : P.Classes (quotientSpace A₁) (pointedZeroSphere G)) (a : A)
          (m : (T.h a).obj (.op ⟨quotientSpace B, hB⟩)),
        ∃ y : (T.h (a + (T.ρ (P.2.rep.repClass - P.1.rep.repClass) +
            T.ι (P.2.n - P.1.n)))).obj (.op ⟨quotientSpace E, hE⟩),
          μ X A₁ B E h hB hE (degreeClass P z)
            (.of (fun a ↦ (T.h a).obj (.op ⟨quotientSpace B, hB⟩)) a m) =
              .of (fun a ↦ (T.h a).obj (.op ⟨quotientSpace E, hE⟩)) _ y) ∧
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          (A₁ B E : SubMulAction G X) (h : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
          (hE : C (quotientSpace E)) (U V : ComplexRep G)
          (f : PointedEquivariantMap G (RepSuspension G U (quotientSpace A₁).smul_pt) (OnePoint V)
            Smash.base ∞)
          (k : hC.suspension.obj U ⟨quotientSpace E, hE⟩ ⟶
            hC.suspension.obj V ⟨quotientSpace B, hB⟩),
        (∀ (u : OnePoint U) (p : X), (map k.hom).1 (Smash.mk u (Collapse.mk E p)) =
            Smash.mk (f.1 (Smash.mk u (Collapse.mk A₁ p))) (Collapse.mk B p)) →
          ∀ m : T.Total ⟨quotientSpace B, hB⟩,
            T.susp hC.suspension U _ (μ X A₁ B E h hB hE (ClassSum.ofMap f) m) =
              T.res k (T.susp hC.suspension V _ m)) ∧
      (∀ (X X' : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
          (A₁ B E : SubMulAction G X) (h : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
          (hE : C (quotientSpace E)) (A₁' B' E' : SubMulAction G X')
          (h' : (E' : Set X') ⊆ A₁' ∪ B') (hB' : C (quotientSpace B')) (hE' : C (quotientSpace E'))
          (fA : (⟨X, A₁⟩ : GTopPair G) ⟶ ⟨X', A₁'⟩) (fB : (⟨X, B⟩ : GTopPair G) ⟶ ⟨X', B'⟩)
          (fE : (⟨X, E⟩ : GTopPair G) ⟶ ⟨X', E'⟩),
        (∀ p, fA.toMap p = fE.toMap p) → (∀ p, fB.toMap p = fE.toMap p) →
          ∀ (x : ClassSum (quotientSpace A₁') (pointedZeroSphere G))
              (m : T.Total ⟨quotientSpace B', hB'⟩),
            T.res (X := ⟨quotientSpace E, hE⟩) (ObjectProperty.homMk (quotSpaceMap fE))
                (μ X' A₁' B' E' h' hB' hE' x m) =
              μ X A₁ B E h hB hE (ClassSum.pull (quotSpaceMap fA) x)
                (T.res (ObjectProperty.homMk (quotSpaceMap fB)) m)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          (A₁ B D E F E' : SubMulAction G X) (h₁ : (E : Set X) ⊆ A₁ ∪ B) (h₂ : (F : Set X) ⊆ B ∪ D)
          (h₃ : (E' : Set X) ⊆ E ∪ D) (h₄ : (E' : Set X) ⊆ A₁ ∪ F) (hD : C (quotientSpace D))
          (hF : C (quotientSpace F)) (hE' : C (quotientSpace E'))
          (x : ClassSum (quotientSpace B) (pointedZeroSphere G))
          (y : ClassSum (quotientSpace A₁) (pointedZeroSphere G))
          (m : T.Total ⟨quotientSpace D, hD⟩),
        μ X A₁ F E' h₄ hF hE' y (μ X B D F h₂ hD hF x m) =
          μ X E D E' h₃ hD hE' (ClassSum.comp x (ClassSum.capSum (quotientDiagonal h₁) y)) m := by
  refine ⟨fun X _ _ _ A₁ B E h hB hE ↦ T.capProduct hC (Y := ⟨quotientSpace E, hE⟩)
      (Y' := ⟨quotientSpace B, hB⟩) (quotientDiagonal h), ?_, ?_, ?_, ?_⟩
  · intro X _ _ _ A₁ B E h hB hE P z a m
    have h := T.capProduct_ofPair hC (Y := ⟨quotientSpace E, hE⟩) (Y' := ⟨quotientSpace B, hB⟩)
      (quotientDiagonal h) P z a m
    rwa [degree_shift_eq] at h
  · intro X _ _ _ A₁ B E h hB hE U V f k hk m
    refine T.susp_capProduct_ofMap hC (Y := ⟨quotientSpace E, hE⟩)
      (Y' := ⟨quotientSpace B, hB⟩) (θ := quotientDiagonal h) (k := k) (fun u p ↦ ?_) m
    induction p using Collapse.induction with
    | hmk p => exact ⟨Collapse.mk A₁ p, Collapse.mk B p, rfl, hk u p⟩
    | hpt =>
      refine ⟨Collapse.pt _, Collapse.pt _, (quotientDiagonal h).2.trans (Smash.mk_left _).symm, ?_⟩
      refine (congrArg (map k.hom).1 (Smash.mk_right u)).trans ((map k.hom).2.trans ?_)
      exact (Smash.mk_right _).symm
  · intro X X' _ _ _ _ _ _ A₁ B E h hB hE A₁' B' E' h' hB' hE' fA fB fE h1 h2 x m
    refine T.res_capProduct hC (Y := ⟨quotientSpace E, hE⟩) (Y' := ⟨quotientSpace B, hB⟩)
      (Y₁ := ⟨quotientSpace E', hE'⟩) (Y₁' := ⟨quotientSpace B', hB'⟩)
      (β := ObjectProperty.homMk (quotSpaceMap fE)) (β' := ObjectProperty.homMk (quotSpaceMap fB))
      (θ := quotientDiagonal h) (θ₁ := quotientDiagonal h') (fun p ↦ ?_) x m
    induction p using Collapse.induction with
    | hmk p =>
      exact ⟨Collapse.mk A₁ p, Collapse.mk B p, rfl,
        congrArg₂ Smash.mk (congrArg (Collapse.mk A₁') (h1 p).symm)
          (congrArg (Collapse.mk B') (h2 p).symm)⟩
    | hpt => exact ⟨Collapse.pt _, Collapse.pt _, (Smash.mk_left _).symm, (Smash.mk_left _).symm⟩
  · intro X _ _ _ A₁ B D E F E' h₁ h₂ h₃ h₄ hD hF hE' x y m
    refine (T.capProduct_comp hC (Y := ⟨quotientSpace E', hE'⟩) (Y₁ := ⟨quotientSpace F, hF⟩)
      (Y' := ⟨quotientSpace D, hD⟩) (θ := quotientDiagonal h₃) (δ := quotientDiagonal h₁)
      (θ₁ := quotientDiagonal h₄) (θ₂ := quotientDiagonal h₂) (fun p ↦ ?_) x y m).symm
    induction p using Collapse.induction with
    | hmk p => exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩
    | hpt =>
      exact ⟨Collapse.pt _, Collapse.pt _, Collapse.pt _, Collapse.pt _, Collapse.pt _,
        (Smash.mk_left _).symm, (Smash.mk_left _).symm, (Smash.mk_left _).symm,
          (Smash.mk_left _).symm⟩

/-- **The cap products for homology theories**, p. 193–194. The sum of the groups `h_a(X)` is a
module over the ring `ω(X)`; the product with an element of the group of `(U, V)` changes the degree
by `U - V`; the projection formula `x · f_*(m) = f_*(f^*(x) · m)` holds for `G`-maps `f`; and for
the elements which come from a point the product is that of the module structure over the stable
cohomotopy of a point. -/
theorem display_III_3_space_cohomotopy_module_homology (T : StableHomologyTheory.{u, u, w} C A) :
    ∃ M : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X)),
        Module (SpaceCohomotopy G X) (T.Total ⟨addBasepoint X, hX⟩),
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (P : DegreePair G) (z : SpaceCohomotopy.Maps X P) (a : A)
          (m : (T.h a).obj ⟨addBasepoint X, hX⟩),
        ∃ y : (T.h (a + (T.ρ (P.1.rep.repClass - P.2.rep.repClass) +
            T.ι (P.1.n - P.2.n)))).obj ⟨addBasepoint X, hX⟩,
          (M X hX).smul (SpaceCohomotopy.ofPair P z)
            (.of (fun a ↦ (T.h a).obj ⟨addBasepoint X, hX⟩) a m) =
              .of (fun a ↦ (T.h a).obj ⟨addBasepoint X, hX⟩) _ y) ∧
      (∀ (X X' : Type u) [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G X']
          (hX : C (addBasepoint X)) (hX' : C (addBasepoint X')) (f : EquivariantMap G X X')
          (x : SpaceCohomotopy G X') (m : T.Total ⟨addBasepoint X, hX⟩),
        (M X' hX').smul x (T.push (ObjectProperty.homMk (plusHom f)) m) =
          T.push (X := ⟨addBasepoint X, hX⟩) (Y := ⟨addBasepoint X', hX'⟩)
            (ObjectProperty.homMk (plusHom f)) ((M X hX).smul (SpaceCohomotopy.restrict f x) m)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (r : CohomotopyRing G) (m : T.Total ⟨addBasepoint X, hX⟩),
        (M X hX).smul (SpaceCohomotopy.ofPoint G X r) m =
          (T.cohomotopyModule hC ⟨addBasepoint X, hX⟩).smul r m :=
  ⟨fun X _ _ hX ↦ T.spaceModule hC (Y := ⟨addBasepoint X, hX⟩) (.self _),
    fun X _ _ hX P z a m ↦ T.capProduct_ofPair hC (Y := ⟨addBasepoint X, hX⟩)
      (Y' := ⟨addBasepoint X, hX⟩) (DiagonalMap.self (addBasepoint X)).toMap P z a m,
    fun X X' _ _ _ _ hX hX' _ x m ↦ T.capProduct_push hC (Y := ⟨addBasepoint X, hX⟩)
      (Y' := ⟨addBasepoint X, hX⟩) (Y₁ := ⟨addBasepoint X', hX'⟩) (Y₁' := ⟨addBasepoint X', hX'⟩)
        (fun p ↦ ⟨p, p, rfl, rfl⟩) x m,
    fun _ _ _ _ r m ↦ T.spaceModule_ofPoint hC _ r m⟩

/-- **Compatibility with the suspension isomorphism `h^*(X) ≅ h^*(S¹ ∧ X)` in all degrees**,
p. 193–194. For the element `r` of a stable map `S^{V ⊕ ℝᵐ} → S^{W ⊕ ℝⁿ}` one has
`σ(x · r) = (-1)^{m+n} σ(x) · r` in the cohomology theories and `σ(r · x) = (-1)^{m+n} r · σ(x)` in
the homology theories. The map with the value `(-1)ⁿ r` on the elements `r` of the degree
`(b, n) ∈ R(G) × ℤ` is an automorphism `τ` of the ring, and `σ(x · r) = σ(x) · τ(r)` for all `r`. -/
theorem display_III_3_cohomotopy_module_line_sign (T : StableCohomologyTheory.{u, u, w} C A)
    (T' : StableHomologyTheory.{u, u, w} C A) (X : C.FullSubcategory) :
    (∀ (P : DegreePair G) (z : CohomotopyRing.Maps P) (x : T.Total X),
      T.lineShift hC X ((T.cohomotopyModule hC X).smul (.op (CohomotopyRing.ofPair P z)) x) =
        ((-1 : ℤ) ^ (P.1.n + P.2.n)) • (T.cohomotopyModule hC (hC.lineObj X)).smul
          (.op (CohomotopyRing.ofPair P z)) (T.lineShift hC X x)) ∧
      (∀ (P : DegreePair G) (z : CohomotopyRing.Maps P) (x : T'.Total X),
        T'.lineSusp hC.line X ((T'.cohomotopyModule hC X).smul (CohomotopyRing.ofPair P z) x) =
          ((-1 : ℤ) ^ (P.1.n + P.2.n)) • (T'.cohomotopyModule hC (hC.lineObj X)).smul
            (CohomotopyRing.ofPair P z) (T'.lineSusp hC.line X x)) ∧
      ∃ τ : CohomotopyRing G →+* CohomotopyRing G, (∀ r, τ (τ r) = r) ∧
        (∀ (b : repRing ℂ G × ℤ) (z : CohomotopyRing.Maps (pairOf b)),
          τ (CohomotopyRing.ofDegree b z) =
            ((Int.negOnePow b.2 : ℤˣ) : ℤ) • CohomotopyRing.ofDegree b z) ∧
        ∀ (r : CohomotopyRing G) (x : T.Total X),
          T.lineShift hC X ((T.cohomotopyModule hC X).smul (.op r) x) =
            (T.cohomotopyModule hC (hC.lineObj X)).smul (.op (τ r)) (T.lineShift hC X x) := by
  refine ⟨fun P z x ↦ ?_, fun P z x ↦ ?_, CohomotopyRing.sign, ClassSum.sign_sign,
    CohomotopyRing.sign_ofDegree, fun r x ↦ T.lineShift_smul_sign hC X r x⟩
  · refine (T.lineShift_smul_sign hC X (CohomotopyRing.ofPair P z) x).trans ?_
    rw [CohomotopyRing.sign_ofPair, DegreePair.sign_eq, MulOpposite.op_smul]
    let := T.cohomotopyModule hC (hC.lineObj X)
    exact smul_assoc ((-1 : ℤ) ^ (P.1.n + P.2.n)) (MulOpposite.op (CohomotopyRing.ofPair P z))
      (T.lineShift hC X x)
  · refine (T'.lineSusp_smul_sign hC X (CohomotopyRing.ofPair P z) x).trans ?_
    rw [CohomotopyRing.sign_ofPair, DegreePair.sign_eq]
    let := T'.cohomotopyModule hC (hC.lineObj X)
    exact smul_assoc ((-1 : ℤ) ^ (P.1.n + P.2.n)) (CohomotopyRing.ofPair P z)
      (T'.lineSusp hC.line X x)

end Theories

end TomDieck
