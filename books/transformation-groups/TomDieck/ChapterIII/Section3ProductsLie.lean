module

public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.FiniteComparison
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SpecialCases
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TheoryPairs

/-!
# Chapter III, Section 3. Modules over stable cohomotopy for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, pp. 193–194, for
compact Lie groups of any dimension: an equivariant cohomology theory `h^*` as a module over the
theory `k^*` of stable equivariant cohomotopy, in all degrees.

Conventions.

* The representations are the continuous complex representations of `G`; they form the class
  `AdmissibleReps.continuous G`, and `R(G)` is its Grothendieck group, written `RepGroup`. For a
  finite group with the discrete topology each representation is continuous, and the rings below are
  the rings of `TomDieck.ChapterIII.Section3Modules` and `TomDieck.ChapterIII.Section3Products`
  (`display_III_3_cohomotopy_ring_finite_lie`). The names of the maps and groups are those of these
  two files.
* The ring `CohomotopyRingOver (continuous G)` is the sum of the groups of the stable maps
  `z : S^U → S^V` for `U = U₀ ⊕ ℝᵐ`, `V = V₀ ⊕ ℝⁿ` with continuous complex representations `U₀`,
  `V₀`. The groups of two pairs with the same class `U - V ∈ R(G) × ℤ` are identified. The product
  is the composition. An element of the group of `(U, V)` has the degree `V - U` in the
  cohomological grading.
* The ring `SpaceCohomotopyOver (continuous G) X` is the sum of the groups of the stable maps
  `z : S^U ∧ X⁺ → S^V`, and `x y` is the composite of `u ∧ p ↦ y(u ∧ p) ∧ p` with `x`.
* `h` is a stable cohomology or homology theory of (II.6.8) for the continuous representations, with
  values graded by any abelian group `A`, on a full subcategory `C` of the category of pointed
  `G`-spaces which contains the point and is closed under homeomorphisms, mapping cones, the wedge
  `X ∨ X`, and suspensions with `S¹` and with the continuous complex representations
  (`IsGradedActionStable`). All pointed `G`-spaces form such a class.
* The product `m · x` with `m ∈ h^*(X)` is written on the right; the scalars are elements of the
  opposite ring. For a homology theory the product is written on the left.
* The groups `h^*(X, A)` are the groups of the mapping cone of `A⁺ → X⁺`. In the relative products
  the pairs `(X, A)` are represented by the quotients `X/A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.AdmissibleReps

open TopComb.CohomotopyRingOver TopComb.GTopPair

open scoped OnePoint DirectSum TopComb.StableClassesOver

universe u v w

namespace TomDieck

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The graded ring of stable cohomotopy**, p. 194. The groups of the stable maps `S^U → S^V`
generate the additive group; the elements of `(U, V)` depend only on the class of `U - V`, up to the
canonical isomorphisms; the product of composable stable maps is the composite, `1` is the class of
the identity of any `S^U`, and the degrees add. For maps of spheres the product is the
composition. -/
theorem display_III_3_cohomotopy_ring_lie :
    (∀ (P Q : DegreePairOver (continuous G)) (h : P.degree = Q.degree) (z : Maps P),
        ofPair Q (DegreePairOver.transition _ _ h z) = ofPair P z) ∧
      (∀ (p : CohomotopyRingOver (continuous G) → Prop),
        (∀ (P : DegreePairOver (continuous G)) (z : Maps P), p (ofPair P z)) →
        (∀ x y, p x → p y → p (x + y)) → ∀ x, p x) ∧
      (∀ (A B D : GradedRepOver (continuous G)) (x : Maps (B, D)) (y : Maps (A, B)),
        ofPair (B, D) x * ofPair (A, B) y = ofPair (A, D) (x ⊚ₛ y)) ∧
      (∀ A : GradedRepOver (continuous G),
        1 = ofPair (A, A) (StableClassesOver.one (continuous G) _)) ∧
      (∀ (a b : (continuous G).RepGroup × ℤ) (x : Maps (StableOver.pairOf a))
          (y : Maps (StableOver.pairOf b)),
        ∃ z : Maps (StableOver.pairOf (a + b)), CohomotopyRingOver.ofDegree a x *
          CohomotopyRingOver.ofDegree b y = CohomotopyRingOver.ofDegree (a + b) z) ∧
      ∀ (U V W : ComplexRep G) (hU : U ∈ continuous G) (hV : V ∈ continuous G)
          (hW : W ∈ continuous G) (k : SphereMap V W) (f : SphereMap U V),
        ofSphereMap hU hW (k.comp f) = ofSphereMap hV hW k * ofSphereMap hU hV f :=
  ⟨fun _ _ h z ↦ ofPair_transition h z, fun _ h h' x ↦ induction_on x h h',
    fun _ _ _ x y ↦ ofPair_mul x y, fun A ↦ one_eq A, fun a b x y ↦ ofDegree_mul a b x y,
    fun _ _ _ hU hV hW k f ↦ ofSphereMap_comp hU hV hW k f⟩

section Theories

variable {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsGradedActionStable (continuous G) C) {A : Type v} [AddCommGroup A] [DecidableEq A]

/-- **The module structure of `h^*(X)` over the graded ring of stable cohomotopy**, p. 194, for all
degrees. For each pointed `G`-space `X` of `C` the sum of the groups `h^a(X)` is a module over the
ring; in particular the product is additive in the stable map, for all degrees. The product with an
element of the group of `(U, V)` raises the degree by `V - U`, and the product with the element of a
map `f : S^V → S^W` satisfies `σ^V(x · f) = (f ∧ id)^* σ^W(x)`. The induced maps and the suspension
isomorphisms of the complex representations are linear. -/
theorem display_III_3_cohomotopy_module_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) :
    ∃ M : ∀ X : C.FullSubcategory, Module (CohomotopyRingOver (continuous G))ᵐᵒᵖ (T.Total X),
      (∀ (X : C.FullSubcategory) (P : DegreePairOver (continuous G)) (z : Maps P) (a : A)
        (x : (T.h a).obj (.op X)),
        ∃ y : (T.h (a + (T.ρ (classOf P.2.mem - classOf P.1.mem) +
            T.ι (P.2.n - P.1.n)))).obj (.op X),
          (M X).smul (.op (ofPair P z)) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
            .of (fun a ↦ (T.h a).obj (.op X)) _ y) ∧
      (∀ (X : C.FullSubcategory) (V W : ComplexRep G) (hV : V ∈ continuous G)
          (hW : W ∈ continuous G) (f : SphereMap V W) (x : T.Total X),
        T.repShift hC hV X ((M X).smul (.op (ofSphereMap hV hW f)) x) =
          T.res (hC.sphereHom hV hW f X)
            (T.repShift hC hW X x)) ∧
      (∀ (X Y : C.FullSubcategory) (f : X ⟶ Y) r (y : T.Total Y),
        T.res f ((M Y).smul r y) = (M X).smul r (T.res f y)) ∧
      ∀ (V : ComplexRep G) (hV : V ∈ continuous G) (X : C.FullSubcategory) r (x : T.Total X),
        T.repShift hC hV X ((M X).smul r x) =
          (M (hC.suspension.repObj hV X)).smul r (T.repShift hC hV X x) := by
  refine ⟨T.cohomotopyModule hC, fun X P z a x ↦ ?_,
    fun X _ _ hV hW f x ↦ T.repShift_smul_ofSphereMap hC hV hW f X x,
    fun _ _ f r y ↦ T.res_smul hC f r y, fun _ hV X r x ↦ T.repShift_smul hC hV X r x⟩
  have h := T.smul_ofPair hC P z X a x
  have h1 : a - T.degreeHom P.degree = a + (T.ρ (classOf P.2.mem - classOf P.1.mem) +
      T.ι (P.2.n - P.1.n)) := by
    rw [sub_eq_add_neg, ← map_neg, DegreePairOver.degree, neg_sub]
    rfl
  rwa [h1] at h

/-- **The special cases of the module structure**, p. 194: the multiplication with the Euler class
of `V` is the product with the element of the inclusion `S⁰ → S^V`; the product with the element of
a map `f : S^V → S^W` is the operator of `f` of `display_III_3_cohomotopy_action_lie`; and in the
degree `0` the product is that of the module structure over the ring `ω₀ᴳ` of
`display_III_3_localized_module_lie`. In the first two statements `C` is closed under the
suspensions with all complex representations, as in the statements on Euler classes in
`TomDieck.ChapterIII.Section3Lie`. -/
theorem display_III_3_cohomotopy_module_special_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) (X : C.FullSubcategory)
    (V W : ComplexRep G) (hV : V ∈ continuous G) (hW : W ∈ continuous G) :
    (∀ (hC' : IsSuspensionStable C) (f : SphereMap (.zero G) V), f.1 ((0 : ComplexRep.zero G) :
        OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V) → ∀ x : T.Total X,
      (T.cohomotopyModule hC X).smul (.op (ofSphereMap zero_mem hV f)) x = T.euler hC' hV X x) ∧
      (∀ (hC' : IsSuspensionStable C) (f : SphereMap V W) (x : T.Total X),
        (T.cohomotopyModule hC X).smul (.op (ofSphereMap hV hW f)) x =
          T.sphereOp hC' hV hW f X x) ∧
      ∀ (f : SphereMap V V) (a : A) (x : (T.h a).obj (.op X)),
        (T.cohomotopyModule hC X).smul (.op (ofSphereMap hV hV f))
          (.of (fun a ↦ (T.h a).obj (.op X)) a x) = .of (fun a ↦ (T.h a).obj (.op X)) a
            ((T.stemModule hC.toIsActionStable a X).smul (stemClassOver hV f) x) :=
  ⟨fun hC' f hf x ↦ T.smul_eq_euler hC hV hC' f hf X x,
    fun hC' f x ↦ T.smul_ofSphereMap hC hV hW hC' f X x,
    fun f a x ↦ T.smul_ofSphereMap_stem hC hV f X a x⟩

/-- **The module structure for homology theories**, p. 194. The product with an element of the group
of `(U, V)` changes the degree by `U - V`, and `σ^W(f · x) = (f ∧ id)_* σ^V(x)` for a map
`f : S^V → S^W`. -/
theorem display_III_3_cohomotopy_module_homology_lie
    (T : StableHomologyTheoryOver.{u, u, w} (continuous G) C A) :
    ∃ M : ∀ X : C.FullSubcategory, Module (CohomotopyRingOver (continuous G)) (T.Total X),
      (∀ (X : C.FullSubcategory) (P : DegreePairOver (continuous G)) (z : Maps P) (a : A)
        (x : (T.h a).obj X),
        ∃ y : (T.h (a + (T.ρ (classOf P.1.mem - classOf P.2.mem) +
            T.ι (P.1.n - P.2.n)))).obj X,
          (M X).smul (ofPair P z) (.of (fun a ↦ (T.h a).obj X) a x) =
            .of (fun a ↦ (T.h a).obj X) _ y) ∧
      (∀ (X : C.FullSubcategory) (V W : ComplexRep G) (hV : V ∈ continuous G)
          (hW : W ∈ continuous G) (f : SphereMap V W) (x : T.Total X),
        T.repShift hC hW X ((M X).smul (ofSphereMap hV hW f) x) =
          T.push (hC.sphereHom hV hW f X)
            (T.repShift hC hV X x)) ∧
      (∀ (X Y : C.FullSubcategory) (f : X ⟶ Y) r (x : T.Total X),
        T.push f ((M X).smul r x) = (M Y).smul r (T.push f x)) ∧
      ∀ (V : ComplexRep G) (hV : V ∈ continuous G) (X : C.FullSubcategory) r (x : T.Total X),
        T.repShift hC hV X ((M X).smul r x) =
          (M (hC.suspension.repObj hV X)).smul r (T.repShift hC hV X x) :=
  ⟨T.cohomotopyModule hC, fun X P z a x ↦ T.smul_ofPair hC P z X a x,
    fun X _ _ hV hW f x ↦ T.repShift_smul_ofSphereMap hC hV hW f X x,
    fun _ _ f r y ↦ T.push_smul hC f r y,
    fun _ hV X r x ↦ T.repShift_smul hC hV X r x⟩

/-- **Integral degrees**, p. 193–194. The elements of the stable maps `S^{V ⊕ ℝᵐ} → S^{V ⊕ ℝⁿ}` form
a subring, over which `h^*(X)` is a module by restriction; the product with such an element raises
the degree by the integer `n - m`. -/
theorem display_III_3_cohomotopy_module_integral_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A)
    (X : C.FullSubcategory) (V : ComplexRep G) (hV : V ∈ continuous G) (m n : ℕ)
    (z : Maps ((⟨⟨V, m⟩, hV⟩, ⟨⟨V, n⟩, hV⟩) : DegreePairOver (continuous G))) :
    ofPair _ z ∈ integralSubring (continuous G) ∧
      ∀ (a : A) (x : (T.h a).obj (.op X)), ∃ y : (T.h (a + T.ι (n - m))).obj (.op X),
        (T.cohomotopyModule hC X).smul (.op (ofPair _ z)) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
          .of (fun a ↦ (T.h a).obj (.op X)) _ y := by
  refine ⟨ofPair_mem_integralSubring (sub_self _) z, fun a x ↦ ?_⟩
  have h := T.smul_ofPair hC _ z X a x
  have h1 : a - T.degreeHom (DegreePairOver.degree
      ((⟨⟨V, m⟩, hV⟩, ⟨⟨V, n⟩, hV⟩) : DegreePairOver (continuous G))) =
      a + T.ι (n - m) := by
    rw [sub_eq_add_neg, ← map_neg, DegreePairOver.degree, neg_sub]
    refine congrArg (a + ·) ?_
    change T.ρ (classOf hV - classOf hV) + T.ι (n - m) = _
    rw [sub_self, map_zero, zero_add]
  rwa [h1] at h

/-- **Compatibility with the suspension isomorphism `h^*(X) ≅ h^*(S¹ ∧ X)`**, and therefore with the
boundary maps of the exact sequences, for the elements of degrees in `R(G)`: each such element is
represented by a stable map `S^V → S^W` of complex representations, and the product with it commutes
with the suspension isomorphism. -/
theorem display_III_3_cohomotopy_module_line_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A)
    (X : C.FullSubcategory) (V W : ComplexRep G) (hV : V ∈ continuous G)
          (hW : W ∈ continuous G)
    (z : Maps ((⟨⟨V, 0⟩, hV⟩, ⟨⟨W, 0⟩, hW⟩) : DegreePairOver (continuous G)))
    (x : T.Total X) :
    T.lineShift hC X ((T.cohomotopyModule hC X).smul (.op (ofPair _ z)) x) =
      (T.cohomotopyModule hC (hC.lineObj X)).smul (.op (ofPair _ z)) (T.lineShift hC X x) := by
  refine (T.lineShift_smul_sign hC X _ x).trans ?_
  rw [CohomotopyRingOver.sign_ofPair, DegreePairOver.sign_eq]
  exact congrArg (fun r ↦ (T.cohomotopyModule hC (hC.lineObj X)).smul (.op r) (T.lineShift hC X x))
    (one_smul ℤ _)

end Theories

section Ring

variable {X X' : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X']
  [MulAction G X']

/-- **The graded ring of the stable cohomotopy of a `G`-space**, p. 193. The groups of the stable
maps `S^U ∧ X⁺ → S^V` generate the additive group; the elements of `(U, V)` depend only on the class
of `U - V`, up to the canonical isomorphisms; the product of `y : S^A ∧ X⁺ → S^B` and
`x : S^B ∧ X⁺ → S^D` is the composite of `x` with the map `S^A ∧ X⁺ → S^B ∧ X⁺` which is given by
`y` and the diagonal of `X`; and the degrees add. -/
theorem display_III_3_space_cohomotopy_ring_lie :
    (∀ (P Q : DegreePairOver (continuous G)) (h : P.degree = Q.degree)
      (z : SpaceCohomotopyOver.Maps X P),
        SpaceCohomotopyOver.ofPair Q (DegreePairOver.transition _ _ h z) =
          SpaceCohomotopyOver.ofPair P z) ∧
      (∀ p : SpaceCohomotopyOver (continuous G) X → Prop,
        (∀ (P : DegreePairOver (continuous G)) (z : SpaceCohomotopyOver.Maps X P),
          p (SpaceCohomotopyOver.ofPair P z)) →
          (∀ x y, p x → p y → p (x + y)) → ∀ x, p x) ∧
      (∀ (A B D : GradedRepOver (continuous G)) (x : SpaceCohomotopyOver.Maps X (B, D))
          (y : SpaceCohomotopyOver.Maps X (A, B)),
        SpaceCohomotopyOver.ofPair (B, D) x * SpaceCohomotopyOver.ofPair (A, B) y =
          SpaceCohomotopyOver.ofPair (A, D)
            (x ⊚ₛ (DegreePairOver.cap (DiagonalMap.self (addBasepoint X)).toMap (A, B) y))) ∧
      ∀ (P Q : DegreePairOver (continuous G)) (x : SpaceCohomotopyOver.Maps X P)
        (y : SpaceCohomotopyOver.Maps X Q),
        ∃ (R : DegreePairOver (continuous G)) (z : SpaceCohomotopyOver.Maps X R),
          R.degree = P.degree + Q.degree ∧ SpaceCohomotopyOver.ofPair P x *
            SpaceCohomotopyOver.ofPair Q y =
              SpaceCohomotopyOver.ofPair R z :=
  ⟨fun _ _ h z ↦ SpaceCohomotopyOver.ofPair_transition h z,
    fun _ h h' x ↦ SpaceCohomotopyOver.induction_on x h h',
    fun _ _ _ x y ↦ SpaceCohomotopyOver.ofPair_mul x y,
    fun P Q x y ↦ SpaceCohomotopyOver.exists_ofPair_mul P Q x y⟩

/-- **The induced ring homomorphisms**, p. 193. A `G`-map `f : X' → X` induces a homomorphism of
rings, given by the composition of stable maps with `f`; the map to a point induces a homomorphism
from the ring of the stable cohomotopy of a point, which is an isomorphism for the one-point
space. -/
theorem display_III_3_space_cohomotopy_restriction_lie (f : EquivariantMap G X' X) :
    ∃ (r : SpaceCohomotopyOver (continuous G) X →+* SpaceCohomotopyOver (continuous G) X')
      (e : CohomotopyRingOver (continuous G) →+* SpaceCohomotopyOver (continuous G) X)
      (e' : CohomotopyRingOver (continuous G) →+* SpaceCohomotopyOver (continuous G) X'),
      (∀ (P : DegreePairOver (continuous G)) (z : SpaceCohomotopyOver.Maps X P),
        r (SpaceCohomotopyOver.ofPair P z) =
        SpaceCohomotopyOver.ofPair P (ClassSumOver.pairPull (plusHom f) P z)) ∧
      (∀ (P : DegreePairOver (continuous G)) (z : CohomotopyRingOver.Maps P),
        e (CohomotopyRingOver.ofPair P z) =
        SpaceCohomotopyOver.ofPair P (ClassSumOver.pairPull (counit X) P z)) ∧
      (∀ x, r (e x) = e' x) ∧
      Function.Bijective (SpaceCohomotopyOver.ofPoint (continuous G) PUnit.{u + 1}) :=
  ⟨SpaceCohomotopyOver.restrict f, SpaceCohomotopyOver.ofPoint (continuous G) X,
    SpaceCohomotopyOver.ofPoint (continuous G) X',
    SpaceCohomotopyOver.restrict_ofPair f, SpaceCohomotopyOver.ofPoint_ofPair,
    SpaceCohomotopyOver.restrict_ofPoint f, SpaceCohomotopyOver.bijective_ofPoint⟩

end Ring

section Theories

variable {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsGradedActionStable (continuous G) C) {A : Type v} [AddCommGroup A] [DecidableEq A]

omit [C.IsClosedUnderIsomorphisms] [DecidableEq A] in
theorem degree_shift_eq_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A)
    (P : DegreePairOver (continuous G)) (a : A) :
    a - T.degreeHom P.degree = a + (T.ρ (classOf P.2.mem - classOf P.1.mem) +
      T.ι (P.2.n - P.1.n)) := by
  rw [sub_eq_add_neg, ← map_neg, DegreePairOver.degree, neg_sub]
  rfl

/-- **The module structure of `h^*(X)` over the stable cohomotopy of `X`**, p. 193. The sum of the
groups `h^a(X)` is a module over the ring `ω(X)`; in particular the pairing is biadditive and
associative, and `1` acts as the identity. The product with an element of the group of `(U, V)`
raises the degree by `V - U`. The product with the element of a map `f : S^U ∧ X⁺ → S^V` satisfies
`σ^U(m · f) = k^* σ^V(m)` for the map `k : S^U ∧ X⁺ → S^V ∧ X⁺`, `k(u ∧ p) = f(u ∧ p) ∧ p`. The
induced map of a `G`-map `f : X → X'` satisfies `f^*(m · x) = f^*(m) · f^*(x)`. For the elements
which come from a point the product is that of the module structure over the stable cohomotopy of a
point. -/
theorem display_III_3_space_cohomotopy_module_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) :
    ∃ M : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X)),
        Module (SpaceCohomotopyOver (continuous G) X)ᵐᵒᵖ (T.Total ⟨addBasepoint X, hX⟩),
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (P : DegreePairOver (continuous G)) (z : SpaceCohomotopyOver.Maps X P) (a : A)
          (m : (T.h a).obj (.op ⟨addBasepoint X, hX⟩)),
        ∃ y : (T.h (a + (T.ρ (classOf P.2.mem - classOf P.1.mem) +
            T.ι (P.2.n - P.1.n)))).obj (.op ⟨addBasepoint X, hX⟩),
          (M X hX).smul (.op (SpaceCohomotopyOver.ofPair P z))
            (.of (fun a ↦ (T.h a).obj (.op ⟨addBasepoint X, hX⟩)) a m) =
              .of (fun a ↦ (T.h a).obj (.op ⟨addBasepoint X, hX⟩)) _ y) ∧
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (U V : ComplexRep G) (hU : U ∈ continuous G) (hV : V ∈ continuous G)
          (f : PointedEquivariantMap G (RepSuspension G U (addBasepoint X :
            PointedGSpace.{u} G).smul_pt) (OnePoint V) Smash.base ∞),
        ∃ k : hC.suspension.repObj hU ⟨addBasepoint X, hX⟩ ⟶
            hC.suspension.repObj hV ⟨addBasepoint X, hX⟩,
          (∀ (u : OnePoint U) (p : AddBasepoint X),
            (map k.hom).1 (Smash.mk u p) = Smash.mk (f.1 (Smash.mk u p)) p) ∧
          ∀ m : T.Total ⟨addBasepoint X, hX⟩,
            T.repShift hC hU _ ((M X hX).smul (.op (ClassSumOver.ofMap hU hV f)) m) =
              T.res k (T.repShift hC hV _ m)) ∧
      (∀ (X X' : Type u) [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G X']
          (hX : C (addBasepoint X)) (hX' : C (addBasepoint X')) (f : EquivariantMap G X X')
          (x : SpaceCohomotopyOver (continuous G) X') (m : T.Total ⟨addBasepoint X', hX'⟩),
        T.res (X := ⟨addBasepoint X, hX⟩) (Y := ⟨addBasepoint X', hX'⟩)
            (ObjectProperty.homMk (plusHom f)) ((M X' hX').smul (.op x) m) =
          (M X hX).smul (.op (SpaceCohomotopyOver.restrict f x))
            (T.res (ObjectProperty.homMk (plusHom f)) m)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (r : CohomotopyRingOver (continuous G)) (m : T.Total ⟨addBasepoint X, hX⟩),
        (M X hX).smul (.op (SpaceCohomotopyOver.ofPoint (continuous G) X r)) m =
          (T.cohomotopyModule hC ⟨addBasepoint X, hX⟩).smul (.op r) m := by
  refine ⟨fun X _ _ hX ↦ T.spaceModule hC (Y := ⟨addBasepoint X, hX⟩) (.self _),
    fun X _ _ hX P z a m ↦ ?_, fun X _ _ hX U V hU hV f ↦ ⟨ObjectProperty.homMk (graphMap f),
      fun u p ↦ graphMap_mk f u p, fun m ↦ T.repShift_capProduct_ofMap hC hU hV
        (fun u p ↦ ⟨p, p, rfl, graphMap_mk f u p⟩) m⟩,
    fun X X' _ _ _ _ hX hX' f x m ↦ T.res_spaceModule_smul hC (fun p ↦ ⟨p, rfl, rfl⟩) x m,
    fun X _ _ hX r m ↦ T.spaceModule_ofPoint hC _ r m⟩
  have h := T.capProduct_ofPair hC (Y := ⟨addBasepoint X, hX⟩) (Y' := ⟨addBasepoint X, hX⟩)
    (DiagonalMap.self (addBasepoint X)).toMap P z a m
  rwa [degree_shift_eq_lie] at h

/-- **The module structure of `h^*(X, A)` over the stable cohomotopy of `X`**, p. 193. For each pair
`(X, A)` the sum of the groups `h^a(X, A)` is a module over `ω(X)`; the product with an element of
the group of `(U, V)` raises the degree by `V - U`. The products are compatible with the maps of
pairs and with the exact sequence of the pair: the map `h^a(X, A) → h^a(X)` is linear, the
restriction `h^a(X) → h^a(A)` satisfies `(m · x)|A = m|A · x|A`, and
`δ(m · x|A) = (-1)ⁿ δ(m) · x` for `x` of degree `(b, n) ∈ R(G) × ℤ`. For the elements which come
from a point the product is that of the module structure over the stable cohomotopy of a point. -/
theorem display_III_3_space_cohomotopy_module_pair_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) :
    ∃ (M : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X)),
        Module (SpaceCohomotopyOver (continuous G) X)ᵐᵒᵖ (T.Total ⟨addBasepoint X, hX⟩))
      (R : ∀ (P : GTopPair G) (hP : IsPairIn C P),
        Module (SpaceCohomotopyOver (continuous G) P.carrier)ᵐᵒᵖ (T.Total (hC.pairObj hP))),
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (D : DegreePairOver (continuous G))
          (z : SpaceCohomotopyOver.Maps P.carrier D) (a : A)
          (m : (T.h a).obj (.op (hC.pairObj hP))),
        ∃ y : (T.h (a + (T.ρ (classOf D.2.mem - classOf D.1.mem) +
            T.ι (D.2.n - D.1.n)))).obj (.op (hC.pairObj hP)),
          (R P hP).smul (.op (SpaceCohomotopyOver.ofPair D z))
            (.of (fun a ↦ (T.h a).obj (.op (hC.pairObj hP))) a m) =
              .of (fun a ↦ (T.h a).obj (.op (hC.pairObj hP))) _ y) ∧
      (∀ (P Q : GTopPair G) (hP : IsPairIn C P) (hQ : IsPairIn C Q) (f : P ⟶ Q)
          (x : SpaceCohomotopyOver (continuous G) Q.carrier) (m : T.Total (hC.pairObj hQ)),
        T.res (hC.pairObjMap hP hQ f) ((R Q hQ).smul (.op x) m) =
          (R P hP).smul (.op (SpaceCohomotopyOver.restrict f.toMap x))
            (T.res (hC.pairObjMap hP hQ f) m)) ∧
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (x : SpaceCohomotopyOver (continuous G) P.carrier)
          (m : T.Total (hC.pairObj hP)),
        T.res (X := ⟨addBasepoint P.carrier, hP.space⟩)
            (ObjectProperty.homMk (coneIncl P.plusIncl)) ((R P hP).smul (.op x) m) =
          (M P.carrier hP.space).smul (.op x)
            (T.res (ObjectProperty.homMk (coneIncl P.plusIncl)) m)) ∧
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (x : SpaceCohomotopyOver (continuous G) P.carrier)
          (m : T.Total ⟨addBasepoint P.carrier, hP.space⟩),
        T.res (X := hP.subObj) (ObjectProperty.homMk (plusHom (inclMap P.sub)))
            ((M P.carrier hP.space).smul (.op x) m) =
          (M P.sub hP.sub).smul (.op (SpaceCohomotopyOver.restrict (inclMap P.sub) x))
            (T.res (ObjectProperty.homMk (plusHom (inclMap P.sub))) m)) ∧
      (∀ (P : GTopPair G) (hP : IsPairIn C P) (D : DegreePairOver (continuous G))
          (z : SpaceCohomotopyOver.Maps P.carrier D) (m : T.Total hP.subObj),
        T.pairDelta hC hP ((M P.sub hP.sub).smul
            (.op (SpaceCohomotopyOver.restrict (inclMap P.sub)
              (SpaceCohomotopyOver.ofPair D z))) m) =
          ((-1 : ℤ) ^ (D.1.n + D.2.n)) • (R P hP).smul (.op (SpaceCohomotopyOver.ofPair D z))
            (T.pairDelta hC hP m)) ∧
      ∀ (P : GTopPair G) (hP : IsPairIn C P) (r : CohomotopyRingOver (continuous G))
        (m : T.Total (hC.pairObj hP)),
        (R P hP).smul (.op (SpaceCohomotopyOver.ofPoint (continuous G) P.carrier r)) m =
          (T.cohomotopyModule hC (hC.pairObj hP)).smul (.op r) m := by
  refine ⟨fun X _ _ hX ↦ T.spaceModule hC (Y := ⟨addBasepoint X, hX⟩) (.self _),
    fun P hP ↦ T.spaceModule hC (Y := hC.pairObj hP) P.coneDiagonal,
    fun P hP D z a m ↦ ?_,
    fun P Q hP hQ f x m ↦ T.res_spaceModule_smul hC (Y := hC.pairObj hP) (Y' := hC.pairObj hQ)
      (coneDiagonal_compatible f) x m,
    fun P hP x m ↦ T.res_spaceModule_smul_id hC (Y := ⟨addBasepoint P.carrier, hP.space⟩)
      (Y' := hC.pairObj hP) (β := ObjectProperty.homMk (coneIncl P.plusIncl))
        P.coneIncl_compatible (.op x) m,
    fun P hP x m ↦ T.res_spaceModule_smul hC (fun p ↦ ⟨p, rfl, rfl⟩) x m,
    fun P hP D z m ↦ ?_,
    fun P hP r m ↦ T.spaceModule_ofPoint hC (Y := hC.pairObj hP) _ r m⟩
  · have h := T.capProduct_ofPair hC (Y := hC.pairObj hP) (Y' := hC.pairObj hP)
      P.coneDiagonal.toMap D z a m
    rwa [degree_shift_eq_lie] at h
  · have h1 := T.pairDelta_smul hC hP (SpaceCohomotopyOver.ofPair D z) m
    have h2 := T.spaceModule_subDiagonal hC hP (SpaceCohomotopyOver.ofPair D z) m
    refine (congrArg (T.pairDelta hC hP) h2).trans (h1.trans ?_)
    rw [SpaceCohomotopyOver.sign_ofPair, DegreePairOver.sign_eq]
    exact DFunLike.congr_fun (map_zsmul (T.capProduct hC (Y := hC.pairObj hP)
      (Y' := hC.pairObj hP) P.coneDiagonal.toMap) _ _) (T.pairDelta hC hP m)

omit [C.IsClosedUnderIsomorphisms] in
/-- **The exact sequence of a pair**, p. 193: the sums of the groups form an exact sequence
`h^*(X, A) → h^*(X) → h^*(A) → h^*(X, A) → h^*(X)`. Its terms are modules over `ω(X)` by
`display_III_3_space_cohomotopy_module_pair_lie`; the first two homomorphisms are linear, and `δ`,
which raises the degree by `1`, is linear up to the sign `(-1)ⁿ` for the elements of degree
`(b, n)`. The homomorphism `δ` is natural. -/
theorem display_III_3_space_cohomotopy_exact_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) :
    (∀ (P : GTopPair G) (hP : IsPairIn C P),
      Function.Exact (T.res (hC.pairIncl hP)) (T.res hP.inclHom) ∧
        Function.Exact (T.res hP.inclHom) (T.pairDelta hC hP) ∧
        Function.Exact (T.pairDelta hC hP) (T.res (hC.pairIncl hP)) ∧
        ∀ (a : A) (m : (T.h a).obj (.op hP.subObj)),
          ∃ y : (T.h (a + T.ι 1)).obj (.op (hC.pairObj hP)),
            T.pairDelta hC hP (.of (fun a ↦ (T.h a).obj (.op hP.subObj)) a m) =
              .of (fun a ↦ (T.h a).obj (.op (hC.pairObj hP))) _ y) ∧
      ∀ (P Q : GTopPair G) (hP : IsPairIn C P) (hQ : IsPairIn C Q) (f : P ⟶ Q)
        (m : T.Total hQ.subObj),
        T.res (hC.pairObjMap hP hQ f) (T.pairDelta hC hQ m) =
          T.pairDelta hC hP (T.res (X := hP.subObj) (Y := hQ.subObj)
            (ObjectProperty.homMk (plusHom (subMap f))) m) :=
  ⟨fun _ hP ↦ ⟨T.exact_res_res hC hP, T.exact_res_pairDelta hC hP, T.exact_pairDelta_res hC hP,
    fun a m ↦ ⟨_, T.pairDelta_of hC hP a m⟩⟩,
    fun _ _ hP hQ f m ↦ T.pairDelta_naturality hC hP hQ f m⟩

/-- **The relative products** `h^a(X, B) × ω^b(X, A) → h^{a+b}(X, A ∪ B)`, p. 193, for the
quotients of a `G`-space `X` by `G`-subspaces; `ω(X, A)` is the sum of the groups of the stable maps
`S^U ∧ X/A → S^V`. The products are defined for each `G`-subspace `E ⊆ A ∪ B` in place of `A ∪ B`,
by the map `X/E → X/A ∧ X/B`, `[p] ↦ [p] ∧ [p]`. They are biadditive; the product with an element of
the group of `(U, V)` raises the degree by `V - U`; if `f : S^U ∧ X/A → S^V` is a map, then
`σ^U(m · f) = k^* σ^V(m)` for each map `k` with `k(u ∧ [p]) = f(u ∧ [p]) ∧ [p]`; they are natural;
and they are associative, with the product of `x ∈ ω(X, B)` and `y ∈ ω(X, A)` given by the
composition of stable maps. -/
theorem display_III_3_space_cohomotopy_relative_products_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) :
    ∃ μ : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
        (A₁ B E : SubMulAction G X) (_ : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
        (hE : C (quotientSpace E)),
        ClassSumOver (continuous G) (quotientSpace A₁) (pointedZeroSphere G) →+
          T.Total ⟨quotientSpace B, hB⟩ →+ T.Total ⟨quotientSpace E, hE⟩,
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          (A₁ B E : SubMulAction G X) (h : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
          (hE : C (quotientSpace E)) (P : DegreePairOver (continuous G))
          (z : P.Classes (quotientSpace A₁) (pointedZeroSphere G)) (a : A)
          (m : (T.h a).obj (.op ⟨quotientSpace B, hB⟩)),
        ∃ y : (T.h (a + (T.ρ (classOf P.2.mem - classOf P.1.mem) +
            T.ι (P.2.n - P.1.n)))).obj (.op ⟨quotientSpace E, hE⟩),
          μ X A₁ B E h hB hE (ClassSumOver.degreeClass P z)
            (.of (fun a ↦ (T.h a).obj (.op ⟨quotientSpace B, hB⟩)) a m) =
              .of (fun a ↦ (T.h a).obj (.op ⟨quotientSpace E, hE⟩)) _ y) ∧
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          (A₁ B E : SubMulAction G X) (h : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
          (hE : C (quotientSpace E)) (U V : ComplexRep G) (hU : U ∈ continuous G)
          (hV : V ∈ continuous G)
          (f : PointedEquivariantMap G (RepSuspension G U (quotientSpace A₁).smul_pt) (OnePoint V)
            Smash.base ∞)
          (k : hC.suspension.repObj hU ⟨quotientSpace E, hE⟩ ⟶
            hC.suspension.repObj hV ⟨quotientSpace B, hB⟩),
        (∀ (u : OnePoint U) (p : X), (map k.hom).1 (Smash.mk u (Collapse.mk E p)) =
            Smash.mk (f.1 (Smash.mk u (Collapse.mk A₁ p))) (Collapse.mk B p)) →
          ∀ m : T.Total ⟨quotientSpace B, hB⟩,
            T.repShift hC hU _ (μ X A₁ B E h hB hE (ClassSumOver.ofMap hU hV f) m) =
              T.res k (T.repShift hC hV _ m)) ∧
      (∀ (X X' : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
          (A₁ B E : SubMulAction G X) (h : (E : Set X) ⊆ A₁ ∪ B) (hB : C (quotientSpace B))
          (hE : C (quotientSpace E)) (A₁' B' E' : SubMulAction G X')
          (h' : (E' : Set X') ⊆ A₁' ∪ B') (hB' : C (quotientSpace B')) (hE' : C (quotientSpace E'))
          (fA : (⟨X, A₁⟩ : GTopPair G) ⟶ ⟨X', A₁'⟩) (fB : (⟨X, B⟩ : GTopPair G) ⟶ ⟨X', B'⟩)
          (fE : (⟨X, E⟩ : GTopPair G) ⟶ ⟨X', E'⟩),
        (∀ p, fA.toMap p = fE.toMap p) → (∀ p, fB.toMap p = fE.toMap p) →
          ∀ (x : ClassSumOver (continuous G) (quotientSpace A₁') (pointedZeroSphere G))
              (m : T.Total ⟨quotientSpace B', hB'⟩),
            T.res (X := ⟨quotientSpace E, hE⟩) (ObjectProperty.homMk (quotSpaceMap fE))
                (μ X' A₁' B' E' h' hB' hE' x m) =
              μ X A₁ B E h hB hE (ClassSumOver.pull (quotSpaceMap fA) x)
                (T.res (ObjectProperty.homMk (quotSpaceMap fB)) m)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
          (A₁ B D E F E' : SubMulAction G X) (h₁ : (E : Set X) ⊆ A₁ ∪ B) (h₂ : (F : Set X) ⊆ B ∪ D)
          (h₃ : (E' : Set X) ⊆ E ∪ D) (h₄ : (E' : Set X) ⊆ A₁ ∪ F) (hD : C (quotientSpace D))
          (hF : C (quotientSpace F)) (hE' : C (quotientSpace E'))
          (x : ClassSumOver (continuous G) (quotientSpace B) (pointedZeroSphere G))
          (y : ClassSumOver (continuous G) (quotientSpace A₁) (pointedZeroSphere G))
          (m : T.Total ⟨quotientSpace D, hD⟩),
        μ X A₁ F E' h₄ hF hE' y (μ X B D F h₂ hD hF x m) =
          μ X E D E' h₃ hD hE'
            (ClassSumOver.comp x (ClassSumOver.capSum (quotientDiagonal h₁) y)) m := by
  refine ⟨fun X _ _ _ A₁ B E h hB hE ↦ T.capProduct hC (Y := ⟨quotientSpace E, hE⟩)
      (Y' := ⟨quotientSpace B, hB⟩) (quotientDiagonal h), ?_, ?_, ?_, ?_⟩
  · intro X _ _ _ A₁ B E h hB hE P z a m
    have h := T.capProduct_ofPair hC (Y := ⟨quotientSpace E, hE⟩) (Y' := ⟨quotientSpace B, hB⟩)
      (quotientDiagonal h) P z a m
    rwa [degree_shift_eq_lie] at h
  · intro X _ _ _ A₁ B E h hB hE U V hU hV f k hk m
    refine T.repShift_capProduct_ofMap hC hU hV (Y := ⟨quotientSpace E, hE⟩)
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
theorem display_III_3_space_cohomotopy_module_homology_lie
    (T : StableHomologyTheoryOver.{u, u, w} (continuous G) C A) :
    ∃ M : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X)),
        Module (SpaceCohomotopyOver (continuous G) X) (T.Total ⟨addBasepoint X, hX⟩),
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (P : DegreePairOver (continuous G)) (z : SpaceCohomotopyOver.Maps X P) (a : A)
          (m : (T.h a).obj ⟨addBasepoint X, hX⟩),
        ∃ y : (T.h (a + (T.ρ (classOf P.1.mem - classOf P.2.mem) +
            T.ι (P.1.n - P.2.n)))).obj ⟨addBasepoint X, hX⟩,
          (M X hX).smul (SpaceCohomotopyOver.ofPair P z)
            (.of (fun a ↦ (T.h a).obj ⟨addBasepoint X, hX⟩) a m) =
              .of (fun a ↦ (T.h a).obj ⟨addBasepoint X, hX⟩) _ y) ∧
      (∀ (X X' : Type u) [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G X']
          (hX : C (addBasepoint X)) (hX' : C (addBasepoint X')) (f : EquivariantMap G X X')
          (x : SpaceCohomotopyOver (continuous G) X') (m : T.Total ⟨addBasepoint X, hX⟩),
        (M X' hX').smul x (T.push (ObjectProperty.homMk (plusHom f)) m) =
          T.push (X := ⟨addBasepoint X, hX⟩) (Y := ⟨addBasepoint X', hX'⟩)
            (ObjectProperty.homMk (plusHom f))
              ((M X hX).smul (SpaceCohomotopyOver.restrict f x) m)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
          (r : CohomotopyRingOver (continuous G)) (m : T.Total ⟨addBasepoint X, hX⟩),
        (M X hX).smul (SpaceCohomotopyOver.ofPoint (continuous G) X r) m =
          (T.cohomotopyModule hC ⟨addBasepoint X, hX⟩).smul r m :=
  ⟨fun X _ _ hX ↦ T.spaceModule hC (Y := ⟨addBasepoint X, hX⟩) (.self _),
    fun X _ _ hX P z a m ↦ T.capProduct_ofPair hC (Y := ⟨addBasepoint X, hX⟩)
      (Y' := ⟨addBasepoint X, hX⟩) (DiagonalMap.self (addBasepoint X)).toMap P z a m,
    fun X X' _ _ _ _ hX hX' _ x m ↦ T.capProduct_push hC (Y := ⟨addBasepoint X, hX⟩)
      (Y' := ⟨addBasepoint X, hX⟩) (Y₁ := ⟨addBasepoint X', hX'⟩) (Y₁' := ⟨addBasepoint X', hX'⟩)
        (fun p ↦ ⟨p, p, rfl, rfl⟩) x m,
    fun _ _ _ _ r m ↦ T.spaceModule_ofPoint hC _ r m⟩

/-- **The cap products of a pair**, p. 193–194. For a homology theory the sum of the groups
`h_a(X, A)` is a module over the ring `ω(X)`, by the diagonal of the mapping cone of `A⁺ → X⁺`. The
product with an element of the group of `(U, V)` changes the degree by `U - V`. The sequence
`h_*(X, A) → h_*(A) → h_*(X) → h_*(X, A) → h_*(A)` is exact; the homomorphism
`h_*(X) → h_*(X, A)` is linear, and `∂(x · m) = (-1)ⁿ x|A · ∂(m)` for `x` of degree
  `(b, n) ∈ R(G) × ℤ`. -/
theorem display_III_3_space_cohomotopy_module_homology_pair_lie
    (T : StableHomologyTheoryOver.{u, u, w} (continuous G) C A) (P : GTopPair G)
    (hP : IsPairIn C P) :
    (∀ (D : DegreePairOver (continuous G)) (z : SpaceCohomotopyOver.Maps P.carrier D) (a : A)
        (m : (T.h a).obj (hC.pairObj hP)),
      ∃ y : (T.h (a + (T.ρ (classOf D.1.mem - classOf D.2.mem) +
          T.ι (D.1.n - D.2.n)))).obj (hC.pairObj hP),
        (T.spaceModule hC (Y := hC.pairObj hP) P.coneDiagonal).smul (SpaceCohomotopyOver.ofPair D z)
          (.of (fun a ↦ (T.h a).obj (hC.pairObj hP)) a m) =
            .of (fun a ↦ (T.h a).obj (hC.pairObj hP)) _ y) ∧
      (Function.Exact (T.push hP.inclHom) (T.push (hC.pairIncl hP)) ∧
        Function.Exact (T.push (hC.pairIncl hP)) (T.pairConnecting hC hP) ∧
        Function.Exact (T.pairConnecting hC hP) (T.push hP.inclHom)) ∧
      (∀ (x : SpaceCohomotopyOver (continuous G) P.carrier) (m : T.Total hP.spaceObj),
        T.push (hC.pairIncl hP) ((T.spaceModule hC (Y := hP.spaceObj) (.self _)).smul x m) =
          (T.spaceModule hC (Y := hC.pairObj hP) P.coneDiagonal).smul x
            (T.push (hC.pairIncl hP) m)) ∧
      ∀ (D : DegreePairOver (continuous G)) (z : SpaceCohomotopyOver.Maps P.carrier D)
          (m : T.Total (hC.pairObj hP)),
        T.pairConnecting hC hP ((T.spaceModule hC (Y := hC.pairObj hP) P.coneDiagonal).smul
            (SpaceCohomotopyOver.ofPair D z) m) =
          ((-1 : ℤ) ^ (D.1.n + D.2.n)) • (T.spaceModule hC (Y := hP.subObj) (.self _)).smul
            (SpaceCohomotopyOver.restrict (inclMap P.sub) (SpaceCohomotopyOver.ofPair D z))
              (T.pairConnecting hC hP m) := by
  refine ⟨fun D z a m ↦ T.capProduct_ofPair hC (Y := hC.pairObj hP) (Y' := hC.pairObj hP)
      P.coneDiagonal.toMap D z a m,
    ⟨T.exact_push_push hC hP, T.exact_push_pairConnecting hC hP, T.exact_pairConnecting_push hC hP⟩,
    fun x m ↦ (T.push_spaceModule_smul hC (Y := hP.spaceObj) (Y' := hC.pairObj hP)
      (β := hC.pairIncl hP) P.coneIncl_compatible x m).symm, fun D z m ↦ ?_⟩
  refine (T.pairConnecting_smul hC hP (SpaceCohomotopyOver.ofPair D z) m).trans ?_
  rw [SpaceCohomotopyOver.sign_ofPair, DegreePairOver.sign_eq]
  refine (DFunLike.congr_fun (map_zsmul (T.capProduct hC (Y := hP.subObj) (Y' := hP.subObj)
    P.subDiagonal.toMap) _ _) (T.pairConnecting hC hP m)).trans ?_
  exact congrArg (((-1 : ℤ) ^ (D.1.n + D.2.n)) • ·)
    (T.spaceModule_subDiagonal hC hP (SpaceCohomotopyOver.ofPair D z)
      (T.pairConnecting hC hP m)).symm

/-- **Compatibility with the suspension isomorphism `h^*(X) ≅ h^*(S¹ ∧ X)` in all degrees**,
p. 193–194. For the element `r` of a stable map `S^{V ⊕ ℝᵐ} → S^{W ⊕ ℝⁿ}` one has
`σ(x · r) = (-1)^{m+n} σ(x) · r` in the cohomology theories and `σ(r · x) = (-1)^{m+n} r · σ(x)` in
the homology theories. The map with the value `(-1)ⁿ r` on the elements `r` of the degree
`(b, n) ∈ R(G) × ℤ` is an automorphism `τ` of the ring, and `σ(x · r) = σ(x) · τ(r)` for all `r`. -/
theorem display_III_3_cohomotopy_module_line_sign_lie
    (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A)
    (T' : StableHomologyTheoryOver.{u, u, w} (continuous G) C A) (X : C.FullSubcategory) :
    (∀ (P : DegreePairOver (continuous G)) (z : CohomotopyRingOver.Maps P) (x : T.Total X),
      T.lineShift hC X ((T.cohomotopyModule hC X).smul (.op (CohomotopyRingOver.ofPair P z)) x) =
        ((-1 : ℤ) ^ (P.1.n + P.2.n)) • (T.cohomotopyModule hC (hC.lineObj X)).smul
          (.op (CohomotopyRingOver.ofPair P z)) (T.lineShift hC X x)) ∧
      (∀ (P : DegreePairOver (continuous G)) (z : CohomotopyRingOver.Maps P) (x : T'.Total X),
        T'.lineShift hC X ((T'.cohomotopyModule hC X).smul (CohomotopyRingOver.ofPair P z) x) =
          ((-1 : ℤ) ^ (P.1.n + P.2.n)) • (T'.cohomotopyModule hC (hC.lineObj X)).smul
            (CohomotopyRingOver.ofPair P z) (T'.lineShift hC X x)) ∧
      ∃ τ : CohomotopyRingOver (continuous G) →+* CohomotopyRingOver (continuous G),
        (∀ r, τ (τ r) = r) ∧
        (∀ (b : (continuous G).RepGroup × ℤ) (z : CohomotopyRingOver.Maps (StableOver.pairOf b)),
          τ (CohomotopyRingOver.ofDegree b z) =
            ((Int.negOnePow b.2 : ℤˣ) : ℤ) • CohomotopyRingOver.ofDegree b z) ∧
        ∀ (r : CohomotopyRingOver (continuous G)) (x : T.Total X),
          T.lineShift hC X ((T.cohomotopyModule hC X).smul (.op r) x) =
            (T.cohomotopyModule hC (hC.lineObj X)).smul (.op (τ r)) (T.lineShift hC X x) := by
  refine ⟨fun P z x ↦ ?_, fun P z x ↦ ?_, CohomotopyRingOver.sign, ClassSumOver.sign_sign,
    CohomotopyRingOver.sign_ofDegree, fun r x ↦ T.lineShift_smul_sign hC X r x⟩
  · refine (T.lineShift_smul_sign hC X (CohomotopyRingOver.ofPair P z) x).trans ?_
    rw [CohomotopyRingOver.sign_ofPair, DegreePairOver.sign_eq, MulOpposite.op_smul]
    let := T.cohomotopyModule hC (hC.lineObj X)
    exact smul_assoc ((-1 : ℤ) ^ (P.1.n + P.2.n)) (MulOpposite.op (CohomotopyRingOver.ofPair P z))
      (T.lineShift hC X x)
  · refine (T'.lineShift_smul_sign hC X (CohomotopyRingOver.ofPair P z) x).trans ?_
    rw [CohomotopyRingOver.sign_ofPair, DegreePairOver.sign_eq]
    let := T'.cohomotopyModule hC (hC.lineObj X)
    exact smul_assoc ((-1 : ℤ) ^ (P.1.n + P.2.n)) (CohomotopyRingOver.ofPair P z)
      (T'.lineShift hC X x)

end Theories

/-! ### Finite groups -/

/-- **The rings of a finite group**, p. 193–194. For a finite group with the discrete topology each
representation is continuous, and the graded rings of the stable cohomotopy of a point and of a
`G`-space `X` are the rings of `display_III_3_cohomotopy_ring` and
`display_III_3_space_cohomotopy_ring`. The isomorphisms map the element of a stable map to its
element, and they are compatible with the restriction homomorphisms and with the homomorphism from
the ring of a point. -/
theorem display_III_3_cohomotopy_ring_finite_lie [DiscreteTopology G] [Finite G] :
    ∃ (e : CohomotopyRingOver (continuous G) ≃+* CohomotopyRing G)
      (E : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X],
        SpaceCohomotopyOver (continuous G) X ≃+* SpaceCohomotopy G X),
      (∀ (P : DegreePairOver (continuous G)) (z : Maps P), e (ofPair P z) =
        CohomotopyRing.ofPair P.toPair (StableClassesOver.toStableClasses _ _ _ z)) ∧
      (∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (P : DegreePairOver (continuous G))
          (z : SpaceCohomotopyOver.Maps X P), E X (SpaceCohomotopyOver.ofPair P z) =
        SpaceCohomotopy.ofPair P.toPair (StableClassesOver.toStableClasses _ _ _ z)) ∧
      (∀ (X X' : Type u) [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G X']
          (f : EquivariantMap G X' X) (x : SpaceCohomotopyOver (continuous G) X),
        E X' (SpaceCohomotopyOver.restrict f x) = SpaceCohomotopy.restrict f (E X x)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] (r : CohomotopyRingOver (continuous G)),
        E X (SpaceCohomotopyOver.ofPoint (continuous G) X r) = SpaceCohomotopy.ofPoint G X (e r) :=
  ⟨CohomotopyRingOver.finiteEquiv G, fun X _ _ ↦ SpaceCohomotopyOver.finiteEquiv G X,
    fun P z ↦ toCohomotopyRing_ofPair P z,
    fun _ _ _ P z ↦ SpaceCohomotopyOver.toSpaceCohomotopy_ofPair P z,
    fun _ _ _ _ _ _ f x ↦ SpaceCohomotopyOver.toSpaceCohomotopy_restrict f x,
    fun _ _ _ r ↦ SpaceCohomotopyOver.toSpaceCohomotopy_ofPoint r⟩

end TomDieck
