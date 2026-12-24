module

public import TomDieck.ChapterIII.Section3Families
public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomologyTriangle
public import TopComb.EquivariantHomotopy.StableCohomotopy.LocalizedAction

/-!
# Chapter III, Section 3. Stable cohomotopy and the localization; (3.12) for cohomology

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, pp. 194–195, for a
finite group `G`.

* p. 194: the action of stable equivariant cohomotopy on the groups `h^*(X)` and on their
  localizations, and the multiplication with an Euler class as a special case.
* (3.12), p. 195: the exact triangle for the map `h^*(X) → S⁻¹h^*(X)`, whose third term is a direct
  limit over Gysin homomorphisms.

Conventions.

* A theory `h` is a stable cohomology theory on a full subcategory `C` of the category of pointed
  `G`-spaces. For the action `C` is closed under suspensions, mapping cones and products with finite
  `G`-sets; for the triangle `C` is also closed under the products `F⁺ ∧ X` which occur
  (`IsFamilyStable`). All pointed `G`-spaces form such a category.
* The action is stated for the operators of pointed `G`-maps `f : S^V → S^W` with complex
  representations `V`, `W`; the operator has the degree `W - V` and depends only on the homotopy
  class of `f`. For the degree `0` it is stated for the ring `ω₀ᴳ`.
* The sequence `V₀, V₁, …` in (3.12) consists of representations of the class `S` with
  `V_{i+1} ≅ V_i ⊕ W_i`, such that each `U ∈ S` is a direct summand of some `V_i`; such a sequence
  exists by `cofinal_III_3_11_exists`. For a pointed `G`-space `X` the group `h^*(S(V) × X)` of the
  book is the group `h^*(S(V)⁺ ∧ X)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.StableCohomologyTheory

open scoped OnePoint

universe u w

namespace TomDieck

variable {G : Type u} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A]

/-! ### The action of stable cohomotopy, p. 194 -/

section Action

variable [DecidableEq A] (T : StableCohomologyTheory.{u, u, w} C A) (hC : IsSuspensionStable C)
  (S : AddSubmonoid (ComplexRepClass G)) {U V W : ComplexRep G}

/-- **The action of stable equivariant cohomotopy on `h^*(X)`**, p. 194. A pointed `G`-map
`f : S^V → S^W` gives a homomorphism `x ↦ f · x` with `σ^V(f · x) = (f ∧ id)^* σ^W(x)`. It raises
the degree by `W - V`, depends only on the homotopy class of `f`, is natural in `X` and compatible
with composition, and it commutes with the multiplications with Euler classes. -/
theorem display_III_3_cohomotopy_action (f : SphereMap V W) (X : C.FullSubcategory) :
    (∀ x, T.susp hC V X (T.sphereOp hC f X x) = T.res (sphereMapHom hC f X) (T.susp hC W X x)) ∧
      (∀ a (x : (T.h a).obj (.op X)), ∃ y : (T.h (a + T.ρ W.repClass - T.ρ V.repClass)).obj (.op X),
        T.sphereOp hC f X (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
          .of (fun a ↦ (T.h a).obj (.op X)) _ y) ∧
      (∀ f' : SphereMap V W, Homotopic (sphereMapSmash f X.obj) (sphereMapSmash f' X.obj) →
        T.sphereOp hC f X = T.sphereOp hC f' X) ∧
      (∀ x, T.sphereOp hC (.id G ∞ : SphereMap V V) X x = x) ∧
      (∀ (k : SphereMap U V) x,
        T.sphereOp hC (f.comp k) X x = T.sphereOp hC k X (T.sphereOp hC f X x)) ∧
      (∀ {Y : C.FullSubcategory} (k : X ⟶ Y) y,
        T.sphereOp hC f X (T.res k y) = T.res k (T.sphereOp hC f Y y)) ∧
      ∀ (R : ComplexRep G) x,
        T.sphereOp hC f X (T.euler hC R X x) = T.euler hC R X (T.sphereOp hC f X x) :=
  ⟨T.susp_sphereOp hC f X, T.exists_sphereOp_of hC f X, fun _ h ↦ T.sphereOp_congr hC X h,
    T.sphereOp_id hC X, fun k ↦ T.sphereOp_comp hC k f X, fun k ↦ T.sphereOp_naturality hC f k,
    fun R ↦ T.sphereOp_euler hC (U := R) f X⟩

/-- **The multiplication with the Euler class of `V` is a special case of the action**, p. 194: it
is the operator of the inclusion `S⁰ → S^V`, where `S⁰` is the one-point compactification of the
representation `0`. -/
theorem display_III_3_euler_action (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V))
    (X : C.FullSubcategory) (x : T.Total X) : T.sphereOp hC f X x = T.euler hC V X x :=
  T.sphereOp_eq_euler hC f hf X x

/-- **The action on the localization `S⁻¹h^*(X)`**, p. 194: `f · (x / e(V)) = (f · x) / e(V)`. The
action is natural in `X` and compatible with composition. For a representation `V ∈ S` the
inclusion `S⁰ → S^V` acts by an isomorphism. -/
theorem display_III_3_cohomotopy_action_localized (X : C.FullSubcategory) :
    (∀ (f : SphereMap V W) x (s : S),
      T.localizedSphereOp hC S f X ((T.eulerAction hC X).frac x s) =
        (T.eulerAction hC X).frac (T.sphereOp hC f X x) s) ∧
      (∀ (f : SphereMap V W) {Y : C.FullSubcategory} (k : X ⟶ Y) z,
        T.localizedSphereOp hC S f X (T.localizedRes hC S k z) =
          T.localizedRes hC S k (T.localizedSphereOp hC S f Y z)) ∧
      (∀ (f : SphereMap V W) (k : SphereMap U V) z, T.localizedSphereOp hC S (f.comp k) X z =
        T.localizedSphereOp hC S k X (T.localizedSphereOp hC S f X z)) ∧
      ∀ f : SphereMap (.zero G) V, .mk V ∈ S →
        f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V) →
          Function.Bijective (T.localizedSphereOp hC S f X) :=
  ⟨fun f ↦ T.localizedSphereOp_frac hC S f X, fun f _ k ↦ T.localizedSphereOp_naturality hC S f k,
    fun f k ↦ T.localizedSphereOp_comp hC S k f X,
    fun f hV hf ↦ T.bijective_localizedSphereOp hC hV f hf X⟩

end Action

/-! ### The modules over `ω₀ᴳ`, p. 194 -/

section Modules

variable [TopologicalSpace G] [DiscreteTopology G] [DecidableEq A]
  (T : StableCohomologyTheory.{u, u, w} C A) (hC : IsTransferStable C)
  (S : AddSubmonoid (ComplexRepClass G))

/-- **The groups `(S⁻¹h^*(X))_a` are modules over the ring `ω₀ᴳ`**, p. 194. Here `h^a(X)` has the
module structure of (8.13), Exercise 9 (`TomDieck.exercise_II_8_13_9_cohomology`), and
`s · (x / e(V)) = (s · x) / e(V)`. The canonical maps `h^a(X) → (S⁻¹h^*(X))_a` and the maps which
are induced by pointed `G`-maps are linear. -/
theorem display_III_3_localized_module :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory),
        Module (StableStem G) (T.localizedPiece hC.suspension S X a),
      (∀ a X s (d : S) {b : A} (hb : b = a + (T.eulerAction hC.suspension X).deg d)
          (x : (T.h b).obj (.op X)),
        (((M a X).smul s ⟨_, (T.eulerAction hC.suspension X).frac_of_mem_piece d hb x⟩ :
            T.localizedPiece hC.suspension S X a) : T.Localized hC.suspension S X) =
          (T.eulerAction hC.suspension X).frac
            (.of (fun a ↦ (T.h a).obj (.op X)) b ((T.stemModule hC b X).smul s x)) d) ∧
      (∀ a X s x, T.toLocalizedPiece S hC.suspension X a ((T.stemModule hC a X).smul s x) =
        (M a X).smul s (T.toLocalizedPiece S hC.suspension X a x)) ∧
      ∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) s z,
        T.localizedPieceMap S hC.suspension f a ((M a Y).smul s z) =
          (M a X).smul s (T.localizedPieceMap S hC.suspension f a z) :=
  ⟨T.localizedStemModule hC S, fun a X s d _ hb x ↦ T.coe_stem_smul_frac hC S a X s d hb x,
    fun a X ↦ T.toLocalizedPiece_stem_smul hC S a X,
    fun a _ _ f ↦ T.localizedPieceMap_stem_smul hC S f a⟩

omit [DecidableEq A] in
/-- The multiplications with Euler classes `e(V) : h^a(X) → h^{a+V}(X)` are linear over `ω₀ᴳ`. -/
theorem display_III_3_euler_linear (V : ComplexRep G) (a : A) (X : C.FullSubcategory)
    (s : StableStem G) (x : (T.h a).obj (.op X)) :
    T.eulerMap hC.suspension V a X ((T.stemModule hC a X).smul s x) =
      (T.stemModule hC (a + T.ρ V.repClass) X).smul s (T.eulerMap hC.suspension V a X x) :=
  T.eulerMap_stem_smul hC V a X s x

end Modules

/-! ### (3.12) for cohomology, p. 195 -/

section Triangle

variable [TopologicalSpace G] [DiscreteTopology G]
  (T : StableCohomologyTheory.{u, u, w} C A) (hC : IsFamilyStable C)

/-- **The Gysin sequence of the unit sphere `S(V)`**, p. 195:

`h^a(X) → h^{a+V}(X) → h^{a+V}(S(V)⁺ ∧ X) → h^{a+1}(X) → h^{a+1+V}(X)`

is exact. The first and the last map are the multiplications with the Euler class of `V`, and the
second one is induced by the projection. -/
theorem display_III_3_gysin (V : ComplexRep G) (X : C.FullSubcategory) (a : A) :
    ∃ δ : (T.h (a + T.ρ V.repClass)).obj (.op (sphereObj hC V X)) →+
        (T.h (a + T.ι 1)).obj (.op X),
      Function.Exact (T.eulerMap hC.suspension V a X)
          ((T.h (a + T.ρ V.repClass)).map (sphereProj hC V X).op) ∧
        Function.Exact ((T.h (a + T.ρ V.repClass)).map (sphereProj hC V X).op) δ ∧
        Function.Exact δ (T.eulerMap hC.suspension V (a + T.ι 1) X) :=
  ⟨T.gysinBoundary hC V X a, T.exact_euler_sphere hC V X a, T.exact_sphere_gysinBoundary hC V X a,
    T.exact_gysinBoundary_euler hC V X a⟩

variable [DecidableEq A] {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S)

/-- **The Gysin homomorphisms `h^b(S(V)⁺ ∧ X) → h^{b+W}(S(V ⊕ W)⁺ ∧ X)`** of the direct system, p.
195: the composite of the suspension isomorphism `σ^W` and the map induced by the collapse
`S(V ⊕ W)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X` of the tubular neighbourhood of `S(V)`. In the direct system
`V = V_i`, `W = W_i`; the degrees `a + V_i + W_i` and `a + V_{i+1}` are equal, but not by
definition, so that the equation is stated in the direct sum of the groups. -/
theorem limit_III_3_12_gysin (a : A) (X : C.FullSubcategory) (i : ℕ)
    (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op (sphereObj hC (c.V i) X))) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (i + 1)) X))) _
        (T.gysinStep hC c a X i x) =
      T.res (collapseHom hC (c.isoSwap i) (c.isoSwap_smul i) X)
        (T.susp hC.suspension (c.W i) (sphereObj hC (c.V i) X)
          (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V i) X))) _ x)) :=
  T.of_gysinStep hC c a X i x

/-- **The exact triangle for the cohomology map `h^*(X) → S⁻¹h^*(X)`**, (3.12), p. 195. Let
`L^a(X)` be the direct limit of the groups `h^{a+V_i}(S(V_i)⁺ ∧ X)` over the Gysin homomorphisms.
There are homomorphisms `π : (S⁻¹h^*(X))_a → L^a(X)` and `δ : L^a(X) → h^{a+1}(X)`, natural in `X`,
such that

`h^a(X) → (S⁻¹h^*(X))_a → L^a(X) → h^{a+1}(X) → (S⁻¹h^*(X))_{a+1}`

is exact. The homomorphism `π` maps `x / e(V_i)` to the class of the image of `x` under the
projection `S(V_i)⁺ ∧ X → X`, and `δ` is given by the homomorphisms of the Gysin sequences. -/
theorem remark_III_3_12_cohomology :
    ∃ (π : ∀ (X : C.FullSubcategory) (a : A),
        T.localizedPiece hC.suspension S X a →+ T.SphereLimit hC c a X)
      (δ : ∀ (X : C.FullSubcategory) (a : A),
        T.SphereLimit hC c a X →+ (T.h (a + T.ι 1)).obj (.op X)),
      (∀ X a, Function.Exact (T.toLocalizedPiece S hC.suspension X a) (π X a) ∧
        Function.Exact (π X a) (δ X a) ∧
        Function.Exact (δ X a) (T.toLocalizedPiece S hC.suspension X (a + T.ι 1))) ∧
      (∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a,
        (∀ z, π X a (T.localizedPieceMap S hC.suspension f a z) =
          T.sphereLimitMap hC c a f (π Y a z)) ∧
        ∀ z, δ X a (T.sphereLimitMap hC c a f z) = (T.h _).map f.op (δ Y a z)) ∧
      (∀ X a i (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X))
        (z : T.localizedPiece hC.suspension S X a),
        (z : T.Localized hC.suspension S X) =
            (T.eulerAction hC.suspension X).frac (.of (fun a ↦ (T.h a).obj (.op X)) _ x)
              ⟨.mk (c.V i), c.mem i⟩ →
          π X a z = AddCommGroup.DirectLimit.of _ _ i
            ((T.h (a + T.ρ (c.V i).repClass)).map (sphereProj hC (c.V i) X).op x)) ∧
      ∀ X a i x, δ X a (AddCommGroup.DirectLimit.of _ _ i x) = T.gysinBoundary hC (c.V i) X a x :=
  ⟨fun X a ↦ T.toSphereLimit hC c a X, fun X a ↦ T.sphereLimitBoundary hC c a X,
    fun X a ↦ ⟨T.exact_toLocalizedPiece hC c a X, T.exact_toSphereLimit hC c a X,
      T.exact_sphereLimitBoundary hC c a X⟩,
    fun f a ↦ ⟨T.toSphereLimit_naturality hC c a f, T.sphereLimitBoundary_naturality hC c a f⟩,
    fun X a ↦ T.toSphereLimit_frac hC c a X, fun X a ↦ T.sphereLimitBoundary_of hC c a X⟩

end Triangle

end TomDieck
