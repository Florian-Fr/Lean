module

public import TopComb.EquivariantHomotopy.CohomotopyModules.ActionDegrees

/-!
# Chapter III, Section 3. The module structure over stable cohomotopy

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, pp. 193–194, for a
finite group `G`: the action of stable equivariant cohomotopy on an equivariant cohomology theory
`h^*`, as a module structure over a graded ring.

Conventions.

* The graded ring is the stable cohomotopy of a point: the ring `CohomotopyRing G` is the sum of the
  groups of the stable maps `z : S^U → S^V` for `U = U₀ ⊕ ℝᵐ`, `V = V₀ ⊕ ℝⁿ` with complex
  representations `U₀`, `V₀`. The groups of two pairs with the same class `U - V ∈ R(G) × ℤ` are
  identified. The product is the composition of stable maps. An element of the group of `(U, V)` has
  the degree `V - U` in the cohomological grading.
* `h` is a stable cohomology theory (II §6) with values graded by any abelian group `A`, on a full
  subcategory `C` of the category of pointed `G`-spaces which is closed under suspensions, mapping
  cones, homeomorphisms and products with finite `G`-sets. The degrees `V₀ ∈ R(G)` and `n ∈ ℤ` act
  on `A` through the homomorphisms `ρ` and `ι` of the theory.
* The product `x · z` with `x ∈ h^*(X)` is written on the right; the scalars are elements of the
  opposite ring. For a homology theory the product is written on the left.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.CohomotopyRing

open scoped OnePoint DirectSum

universe u v w

namespace TomDieck

variable {G : Type u} [Group G] [Finite G]

/-- **The graded ring of stable cohomotopy**, p. 194. The groups of the stable maps `S^U → S^V`
generate the additive group; the elements of `(U, V)` depend only on the class of `U - V`, up to the
canonical isomorphisms; the product of composable stable maps is the composite, `1` is the class of
the identity of any `S^U`, and the degrees add. For maps of spheres the product is the
composition. -/
theorem display_III_3_cohomotopy_ring :
    (∀ (P Q : DegreePair G) (h : P.degree = Q.degree) (z : Maps P),
        ofPair Q (DegreePair.transition _ _ h z) = ofPair P z) ∧
      (∀ (p : CohomotopyRing G → Prop), (∀ (P : DegreePair G) (z : Maps P), p (ofPair P z)) →
        (∀ x y, p x → p y → p (x + y)) → ∀ x, p x) ∧
      (∀ (A B D : GradedRep G) (x : Maps (B, D)) (y : Maps (A, B)),
        ofPair (B, D) x * ofPair (A, B) y = ofPair (A, D) (StableClasses.compose x y)) ∧
      (∀ A : GradedRep G, 1 = ofPair (A, A) (StableClasses.classOfMap _ _ (.id G _))) ∧
      (∀ (a b : repRing ℂ G × ℤ) (x : Maps (pairOf a)) (y : Maps (pairOf b)),
        ∃ z : Maps (pairOf (a + b)), CohomotopyRing.ofDegree a x * CohomotopyRing.ofDegree b y =
            CohomotopyRing.ofDegree (a + b) z) ∧
      ∀ (U V W : ComplexRep G) (k : SphereMap V W) (f : SphereMap U V),
        ofSphereMap (k.comp f) = ofSphereMap k * ofSphereMap f :=
  ⟨fun _ _ h z ↦ ofPair_transition h z, fun _ h h' x ↦ induction_on x h h',
    fun _ _ _ x y ↦ ofPair_mul x y, fun A ↦ one_eq A, fun a b x y ↦ ofDegree_mul a b x y,
    fun _ _ _ k f ↦ ofSphereMap_comp k f⟩

section Theories

variable [TopologicalSpace G] [DiscreteTopology G] {C : ObjectProperty (PointedGSpace.{u} G)}
  [C.IsClosedUnderIsomorphisms] (hC : IsTransferStable C) {A : Type v} [AddCommGroup A]
  [DecidableEq A]

/-- **The module structure of `h^*(X)` over the graded ring of stable cohomotopy**, p. 194, for all
degrees. For each pointed `G`-space `X` of `C` the sum of the groups `h^a(X)` is a module over the
ring; in particular the product is additive in the stable map, for all degrees. The product with an
element of the group of `(U, V)` raises the degree by `V - U`, and the product with the element of a
map `f : S^V → S^W` satisfies `σ^V(x · f) = (f ∧ id)^* σ^W(x)`. The induced maps and the suspension
isomorphisms of the complex representations are linear. -/
theorem display_III_3_cohomotopy_module (T : StableCohomologyTheory.{u, u, w} C A) :
    ∃ M : ∀ X : C.FullSubcategory, Module (CohomotopyRing G)ᵐᵒᵖ (T.Total X),
      (∀ (X : C.FullSubcategory) (P : DegreePair G) (z : Maps P) (a : A) (x : (T.h a).obj (.op X)),
        ∃ y : (T.h (a + (T.ρ (P.2.rep.repClass - P.1.rep.repClass) +
            T.ι (P.2.n - P.1.n)))).obj (.op X),
          (M X).smul (.op (ofPair P z)) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
            .of (fun a ↦ (T.h a).obj (.op X)) _ y) ∧
      (∀ (X : C.FullSubcategory) (V W : ComplexRep G) (f : SphereMap V W) (x : T.Total X),
        T.susp hC.suspension V X ((M X).smul (.op (ofSphereMap f)) x) =
          T.res (StableCohomologyTheory.sphereMapHom hC.suspension f X)
            (T.susp hC.suspension W X x)) ∧
      (∀ (X Y : C.FullSubcategory) (f : X ⟶ Y) r (y : T.Total Y),
        T.res f ((M Y).smul r y) = (M X).smul r (T.res f y)) ∧
      ∀ (V : ComplexRep G) (X : C.FullSubcategory) r (x : T.Total X),
        T.susp hC.suspension V X ((M X).smul r x) =
          (M (hC.suspension.obj V X)).smul r (T.susp hC.suspension V X x) := by
  refine ⟨T.cohomotopyModule hC, fun X P z a x ↦ ?_,
    fun X _ _ f x ↦ T.susp_smul_ofSphereMap hC f X x,
    fun _ _ f r y ↦ T.res_smul hC f r y, fun V X r x ↦ T.susp_smul hC V X r x⟩
  have h := T.smul_ofPair hC P z X a x
  have h1 : a - T.degreeHom P.degree = a + (T.ρ (P.2.rep.repClass - P.1.rep.repClass) +
      T.ι (P.2.n - P.1.n)) := by
    rw [sub_eq_add_neg, ← map_neg, DegreePair.degree, neg_sub]
    rfl
  rwa [h1] at h

/-- **The special cases of the module structure**, p. 194: the multiplication with the Euler class
of `V` is the product with the element of the inclusion `S⁰ → S^V`; the product with the element of
a map `f : S^V → S^W` is the operator of `f` of `display_III_3_cohomotopy_action`; and in the degree
`0` the product is that of the module structure over the ring `ω₀ᴳ`. -/
theorem display_III_3_cohomotopy_module_special (T : StableCohomologyTheory.{u, u, w} C A)
    (X : C.FullSubcategory) (V W : ComplexRep G) :
    (∀ (f : SphereMap (.zero G) V), f.1 ((0 : ComplexRep.zero G) :
        OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V) → ∀ x : T.Total X,
      (T.cohomotopyModule hC X).smul (.op (ofSphereMap f)) x = T.euler hC.suspension V X x) ∧
      (∀ (f : SphereMap V W) (x : T.Total X),
        (T.cohomotopyModule hC X).smul (.op (ofSphereMap f)) x = T.sphereOp hC.suspension f X x) ∧
      ∀ (f : SphereMap V V) (a : A) (x : (T.h a).obj (.op X)),
        (T.cohomotopyModule hC X).smul (.op (ofSphereMap f))
          (.of (fun a ↦ (T.h a).obj (.op X)) a x) = .of (fun a ↦ (T.h a).obj (.op X)) a
            ((T.stemModule hC a X).smul (stemClass f : StableStem G) x) :=
  ⟨fun f hf x ↦ T.smul_eq_euler hC f hf X x, fun f x ↦ T.smul_ofSphereMap hC f X x,
    fun f a x ↦ T.smul_ofSphereMap_stem hC f X a x⟩

/-- **The module structure for homology theories**, p. 194. The product with an element of the group
of `(U, V)` changes the degree by `U - V`, and `σ^W(f · x) = (f ∧ id)_* σ^V(x)` for a map
`f : S^V → S^W`. -/
theorem display_III_3_cohomotopy_module_homology (T : StableHomologyTheory.{u, u, w} C A) :
    ∃ M : ∀ X : C.FullSubcategory, Module (CohomotopyRing G) (T.Total X),
      (∀ (X : C.FullSubcategory) (P : DegreePair G) (z : Maps P) (a : A) (x : (T.h a).obj X),
        ∃ y : (T.h (a + (T.ρ (P.1.rep.repClass - P.2.rep.repClass) +
            T.ι (P.1.n - P.2.n)))).obj X,
          (M X).smul (ofPair P z) (.of (fun a ↦ (T.h a).obj X) a x) =
            .of (fun a ↦ (T.h a).obj X) _ y) ∧
      (∀ (X : C.FullSubcategory) (V W : ComplexRep G) (f : SphereMap V W) (x : T.Total X),
        T.susp hC.suspension W X ((M X).smul (ofSphereMap f) x) =
          T.push (StableCohomologyTheory.sphereMapHom hC.suspension f X)
            (T.susp hC.suspension V X x)) ∧
      (∀ (X Y : C.FullSubcategory) (f : X ⟶ Y) r (x : T.Total X),
        T.push f ((M X).smul r x) = (M Y).smul r (T.push f x)) ∧
      ∀ (V : ComplexRep G) (X : C.FullSubcategory) r (x : T.Total X),
        T.susp hC.suspension V X ((M X).smul r x) =
          (M (hC.suspension.obj V X)).smul r (T.susp hC.suspension V X x) :=
  ⟨T.cohomotopyModule hC, fun X P z a x ↦ T.smul_ofPair hC P z X a x,
    fun X _ _ f x ↦ T.susp_smul_ofSphereMap hC f X x, fun _ _ f r y ↦ T.push_smul hC f r y,
    fun V X r x ↦ T.susp_smul hC V X r x⟩

/-- **Integral degrees**, p. 193–194. The elements of the stable maps `S^{V ⊕ ℝᵐ} → S^{V ⊕ ℝⁿ}` form
a subring, over which `h^*(X)` is a module by restriction; the product with such an element raises
the degree by the integer `n - m`. -/
theorem display_III_3_cohomotopy_module_integral (T : StableCohomologyTheory.{u, u, w} C A)
    (X : C.FullSubcategory) (V : ComplexRep G) (m n : ℕ)
    (z : Maps ((⟨V, m⟩, ⟨V, n⟩) : DegreePair G)) :
    ofPair _ z ∈ integralSubring G ∧
      ∀ (a : A) (x : (T.h a).obj (.op X)), ∃ y : (T.h (a + T.ι (n - m))).obj (.op X),
        (T.cohomotopyModule hC X).smul (.op (ofPair _ z)) (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
          .of (fun a ↦ (T.h a).obj (.op X)) _ y := by
  refine ⟨ofPair_mem_integralSubring (sub_self _) z, fun a x ↦ ?_⟩
  have h := T.smul_ofPair hC _ z X a x
  have h1 : a - T.degreeHom (DegreePair.degree ((⟨V, m⟩, ⟨V, n⟩) : DegreePair G)) =
      a + T.ι (n - m) := by
    rw [sub_eq_add_neg, ← map_neg, DegreePair.degree, neg_sub]
    refine congrArg (a + ·) ?_
    change T.ρ (V.repClass - V.repClass) + T.ι (n - m) = _
    rw [sub_self, map_zero, zero_add]
  rwa [h1] at h

/-- **Compatibility with the suspension isomorphism `h^*(X) ≅ h^*(S¹ ∧ X)`**, and therefore with the
boundary maps of the exact sequences, for the elements of degrees in `R(G)`: each such element is
represented by a stable map `S^V → S^W` of complex representations, and the product with it commutes
with the suspension isomorphism. -/
theorem display_III_3_cohomotopy_module_line (T : StableCohomologyTheory.{u, u, w} C A)
    (X : C.FullSubcategory) (V W : ComplexRep G) (z : Maps ((⟨V, 0⟩, ⟨W, 0⟩) : DegreePair G))
    (x : T.Total X) :
    T.lineShift hC X ((T.cohomotopyModule hC X).smul (.op (ofPair _ z)) x) =
      (T.cohomotopyModule hC (hC.lineObj X)).smul (.op (ofPair _ z)) (T.lineShift hC X x) :=
  T.lineShift_smul hC z X x

end Theories

end TomDieck
