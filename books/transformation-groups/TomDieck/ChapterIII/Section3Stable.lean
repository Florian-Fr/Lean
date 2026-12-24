module

public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits

/-!
# Chapter III, Section 3. Localization of stable equivariant theories

T. tom Dieck, *Transformation Groups*, III.(3.9), (3.10) and the localization of homology theories,
pp. 193–195, for finite groups `G`.

The theories `h` are stable cohomology and homology theories on a full subcategory `C` of the
category of pointed `G`-spaces, graded over an abelian group `A` with a homomorphism `ρ : R(G) → A`
(the book's (6.8), p. 144). The category `C` is closed under the suspensions `X ↦ S^V ∧ X`
(`hC : IsSuspensionStable C`); all pointed `G`-spaces form such a category
(`isSuspensionStable_top`). A class of representations which contains `0` and is closed under direct
sums and isomorphisms is a submonoid `S` of the monoid `ComplexRepClass G` of isomorphism classes.

The total groups are `T.Total X = ⨁ h^a(X)` and `⨁ h_a(X)`; `T.euler hC V X` is the multiplication
`e(V)` with the Euler class on them, and `T.Localized hC S X` is `S⁻¹h^*(X)` or `S⁻¹h_*(X)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace MulAction Set

universe u v w

namespace TomDieck

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A]

/-! ### Euler classes -/

section Euler

variable (T : StableCohomologyTheory.{u, v, w} C A) (T' : StableHomologyTheory.{u, v, w} C A)
  (hC : IsSuspensionStable C)

/-- **Multiplication with the Euler class**, p. 194: `e(V)` is the composite of the suspension
isomorphism `σ^V : h^a(X) → h^{a+V}(S^V ∧ X)` and the map `h^{a+V}(S^V ∧ X) → h^{a+V}(X)` induced by
the inclusion `{0} ⊂ V`. -/
theorem definition_III_3_eulerMap (V : ComplexRep G) (a : A) (X : C.FullSubcategory) :
    T.eulerMap hC V a X = T.σRep V a X (hC V X.obj X.property) ≫ (T.h _).map (zeroHom hC V X).op :=
  rfl

/-- **Multiplication with the Euler class in homology**, p. 194: the composite of `e(V)` with the
suspension isomorphism `h_{a-V}(X) ≅ h_a(S^V ∧ X)` is the map `h_a(X) → h_a(S^V ∧ X)` induced by
the inclusion `{0} ⊂ V`. -/
theorem definition_III_3_eulerMap_homology (V : ComplexRep G) (a : A) (X : C.FullSubcategory) :
    T'.eulerMap hC V a X ≫ T'.σRep V (a - T'.ρ V.repClass) X (hC V X.obj X.property) =
      (T'.h a).map (zeroHom hC V X) ≫
        (eqToHom (congrArg T'.h (sub_add_cancel a (T'.ρ V.repClass)).symm)).app _ :=
  T'.eulerMap_comp_σRep hC V a X

/-- The Euler maps are natural, p. 194; cohomology. -/
theorem eulerMap_III_3_naturality (V : ComplexRep G) (a : A) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) :
    (T.h a).map f.op ≫ T.eulerMap hC V a X = T.eulerMap hC V a Y ≫ (T.h _).map f.op :=
  T.eulerMap_naturality hC V a f

/-- The Euler maps are natural, p. 194; homology. -/
theorem eulerMap_III_3_naturality_homology (V : ComplexRep G) (a : A) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) :
    (T'.h a).map f ≫ T'.eulerMap hC V a Y = T'.eulerMap hC V a X ≫ (T'.h _).map f :=
  T'.eulerMap_naturality hC V a f

/-- **`e(V) e(W) = e(V ⊕ W)`, and `e(V)` depends only on the isomorphism class of `V`**, p. 194;
cohomology. -/
theorem eulerMap_III_3_prod [DecidableEq A] (V W : ComplexRep G) (X : C.FullSubcategory) :
    T.euler hC (V.prod W) X = T.euler hC V X * T.euler hC W X ∧
      (V.IsIsomorphic W → T.euler hC V X = T.euler hC W X) :=
  ⟨T.euler_prod hC V W X, fun h ↦ T.euler_congr hC h X⟩

/-- **`e(V) e(W) = e(V ⊕ W)`, and `e(V)` depends only on the isomorphism class of `V`**, p. 194;
homology. -/
theorem eulerMap_III_3_prod_homology [DecidableEq A] (V W : ComplexRep G) (X : C.FullSubcategory) :
    T'.euler hC (V.prod W) X = T'.euler hC V X * T'.euler hC W X ∧
      (V.IsIsomorphic W → T'.euler hC V X = T'.euler hC W X) :=
  ⟨T'.euler_prod hC V W X, fun h ↦ T'.euler_congr hC h X⟩

/-- **Proposition (3.10)**, p. 194: if there is a `G`-map `u : X → V ∖ {0}`, then `e(V)` annihilates
`h^*(X⁺)`. -/
theorem proposition_III_3_10_stable (hP : ContainsPoints C) (V : ComplexRep G) (a : A) {X : Type u}
    [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X)) (u : EquivariantMap G X V)
    (hu : ∀ x, u x ≠ 0) (y : (T.h a).obj (.op ⟨_, hX⟩)) : T.eulerMap hC V a ⟨_, hX⟩ y = 0 := by
  rw [T.eulerMap_addBasepoint_eq_zero hC hP V a hX u hu]
  rfl

/-- **Proposition (3.10)**, p. 194, for homology: if there is a `G`-map `u : X → V ∖ {0}`, then
`e(V)` annihilates `h_*(X⁺)`. -/
theorem proposition_III_3_10_stable_homology (hP : ContainsPoints C) (V : ComplexRep G) (a : A)
    {X : Type u} [TopologicalSpace X] [MulAction G X] (hX : C (addBasepoint X))
    (u : EquivariantMap G X V) (hu : ∀ x, u x ≠ 0) (y : (T'.h a).obj ⟨_, hX⟩) :
    T'.eulerMap hC V a ⟨_, hX⟩ y = 0 := by
  rw [T'.eulerMap_addBasepoint_eq_zero hC hP V a hX u hu]
  rfl

end Euler

/-! ### The localization theorem -/

section Localization

variable [DecidableEq A] (T : StableCohomologyTheory.{u, v, w} C A)
  (T' : StableHomologyTheory.{u, v, w} C A) (hC : IsSuspensionStable C)
  {S : AddSubmonoid (ComplexRepClass G)}

/-- **The set `X(S)`**, p. 194: a point lies in the complement of `X^S` if and only if its orbit can
be mapped equivariantly into `V ∖ {0}` for a representation `V` of the given class. -/
theorem definition_III_3_9_localizedSet {X : Type u} [TopologicalSpace X] [T1Space X]
    [MulAction G X] {x : X} :
    x ∉ localizedSet S X ↔ ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∃ u : EquivariantMap G (orbit G x) V, ∀ y, u y ≠ 0 :=
  notMem_localizedSet_iff

/-- **`X^S = X^G`** for the class of the representations without trivial direct summand, p. 194. -/
theorem localizedSet_III_3_9_fixedPoints {X : Type u} [MulAction G X] :
    localizedSet (withoutTrivialSummand G) X = fixedPoints G X :=
  localizedSet_withoutTrivialSummand

/-- The kernel of `h^a(X) → S⁻¹h^*(X)` consists of the elements which are annihilated by the Euler
class of a representation of the given class, p. 190 and p. 194. -/
theorem toLocalized_III_3_9_eq_zero_iff (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj (.op X)) : T.toLocalized hC S X a x = 0 ↔
      ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ T.eulerMap hC V a X x = 0 :=
  T.toLocalized_eq_zero_iff hC X a x

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **Display (3.9)**, p. 194. Let `X` be a pointed `G`-complex of finite dimension. The inclusion
of `X^S`, with the base point added, induces an isomorphism `S⁻¹h^*(X) → S⁻¹h^*(X^S)`. -/
theorem display_III_3_9 (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS)) :=
  T.bijective_localizedRes_localizedSub hC X K hd hXS

/-- **Display (3.9)**, p. 194, in each degree: for every `a` the restriction to `X^S` is an
isomorphism `(S⁻¹h^*(X))_a ≅ (S⁻¹h^*(X^S))_a`. -/
theorem display_III_3_9_degree (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    ∃ e : T.localizedPiece hC S X a ≃+
        T.localizedPiece hC S (subObj X (localizedSub S X.obj) _ hXS) a,
      ∀ z, (e z : T.Localized hC S _) =
        T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS) z :=
  ⟨T.localizedPieceEquiv hC X K hd hXS a, fun _ ↦ rfl⟩

/-- **Display (3.9)**, p. 194, for the class of the representations without trivial direct summand:
the subspace is the fixed point set `X^G`. -/
theorem display_III_3_9_fixedPoints (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (B : SubMulAction G X.obj) (hB : (B : Set X.obj) = fixedPoints G X.obj) (hpt : X.obj.pt ∈ B)
    (hBC : C (X.obj.sub B hpt)) :
    Function.Bijective (T.localizedRes hC (withoutTrivialSummand G) (subHom X B hpt hBC)) := by
  obtain rfl : B = localizedSub (withoutTrivialSummand G) X.obj :=
    SetLike.coe_injective (hB.trans (coe_localizedSub_withoutTrivialSummand X.obj).symm)
  exact T.bijective_localizedRes_localizedSub hC X K hd hBC

/-- **Display (3.9)**, p. 194, for homology: the inclusion of `X^S`, with the base point added,
induces an isomorphism `S⁻¹h_*(X^S) → S⁻¹h_*(X)`. -/
theorem display_III_3_9_homology (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T'.localizedPush hC S (subHom X (localizedSub S X.obj) _ hXS)) :=
  T'.bijective_localizedPush_localizedSub hC X K hd hXS

/-- **Display (3.9)**, p. 194, for a relative `G`-complex `(X, B)` of finite dimension with
`X^S ⊆ B`; cohomology and homology. -/
theorem display_III_3_9_relative (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B) (hBC : C (X.obj.sub B hB))
    (K : RelGCWComplex G (univ : Set X.obj) (B : Set X.obj)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hS : localizedSet S X.obj ⊆ B) :
    Function.Bijective (T.localizedRes hC S (subHom X B hB hBC)) ∧
      Function.Bijective (T'.localizedPush hC S (subHom X B hB hBC)) :=
  ⟨T.bijective_localizedRes_sub hC X B hB hBC K hd hS,
    T'.bijective_localizedPush_sub hC X B hB hBC K hd hS⟩

end Localization

/-! ### Direct limits -/

section Limits

variable [DecidableEq A] (T : StableCohomologyTheory.{u, v, w} C A)
  (T' : StableHomologyTheory.{u, v, w} C A) (hC : IsSuspensionStable C)
  {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S) (X : C.FullSubcategory) (a : A)

/-- **The localization of a homology theory as a direct limit**, p. 195, first system:
`(S⁻¹h_*(X))_a` is the direct limit of the groups `h_{a-V_i}(X)`, and the class of
`x ∈ h_{a-V_i}(X)` is the fraction `x / e(V_i)`. By `limit_III_3_11_transition` the maps are the
multiplications with the Euler classes of the `W_i`. -/
theorem limit_III_3_11_euler :
    ∃ e : AddCommGroup.DirectLimit (fun i ↦ (T'.h (a + -T'.ρ (c.V i).repClass)).obj X)
        (T'.eulerTransition hC c X a) ≃+ T'.localizedPiece hC S X a,
      ∀ i x, (e (AddCommGroup.DirectLimit.of _ _ i x) : T'.Localized hC S X) =
        (T'.eulerAction hC X).frac (DirectSum.of (fun a ↦ (T'.h a).obj X) _ x)
          ⟨.mk (c.V i), c.mem i⟩ :=
  ⟨T'.directLimitEquiv hC c X a, T'.directLimitEquiv_of hC c X a⟩

/-- The map `h_{a-V_i}(X) → h_{a-V_{i+1}}(X)` of the first system, p. 195, is the multiplication
with the Euler class of `W_i`, where `V_i ⊕ W_i ≅ V_{i+1}`. The equation is stated in `⨁ h_a(X)`,
since the degrees `(a - V_i) - W_i` and `a - V_{i+1}` are equal, but not by definition. -/
theorem limit_III_3_11_transition (i : ℕ) (x : (T'.h (a + -T'.ρ (c.V i).repClass)).obj X) :
    DirectSum.of (fun a ↦ (T'.h a).obj X) _ (T'.eulerTransition hC c X a i (i + 1) i.le_succ x) =
      DirectSum.of (fun a ↦ (T'.h a).obj X) _ (T'.eulerMap hC (c.W i) _ X x) :=
  T'.of_eulerTransition_succ hC c X a i x

/-- **The localization of a homology theory as a direct limit**, p. 195, second system:
`(S⁻¹h_*(X))_a` is the direct limit of the groups `h_a((DV_i, SV_i) × X) = h_a(S^{V_i} ∧ X)` and the
maps induced by the inclusions `V_i ⊂ V_{i+1}`. The canonical map `h_a(X) → (S⁻¹h_*(X))_a`
corresponds to the maps `h_a(X) → h_a(S^{V_i} ∧ X)` induced by the inclusions `{0} ⊂ V_i`. -/
theorem limit_III_3_11_spheres :
    ∃ e : AddCommGroup.DirectLimit (fun i ↦ (T'.h a).obj (hC.obj (c.V i) X))
        (T'.sphereTransition hC c X a) ≃+ T'.localizedPiece hC S X a,
      ∀ i x, (e (AddCommGroup.DirectLimit.of _ _ i ((T'.h a).map (zeroHom hC (c.V i) X) x)) :
        T'.Localized hC S X) = T'.toLocalized hC S X a x :=
  ⟨T'.sphereLimitEquiv hC c X a, T'.sphereLimitEquiv_of_zeroHom hC c X a⟩

omit [Finite G] in
/-- The map `S^{V_i} ∧ X → S^{V_{i+1}} ∧ X` of the second system, p. 195, is given by the inclusion
`V_i ⊂ V_i ⊕ W_i ≅ V_{i+1}`. -/
theorem limit_III_3_11_inclusion (i : ℕ) (v : c.V i) (x : X.obj) :
    (map (c.sphereIncl hC X i).hom).1 (Smash.mk (v : OnePoint (c.V i)) x) =
      Smash.mk ((c.iso i ((v, 0) : c.V i × c.W i) : c.V (i + 1)) : OnePoint (c.V (i + 1))) x :=
  c.sphereIncl_apply hC X i v x

/-- **The localization of a cohomology theory as a direct limit**, the analogue of p. 195 for
cohomology: `(S⁻¹h^*(X))_a` is the direct limit of the groups `h^{a+V_i}(X)` and the multiplications
with the Euler classes of the `W_i`. -/
theorem limit_III_3_11_cohomology :
    ∃ e : AddCommGroup.DirectLimit (fun i ↦ (T.h (a + T.ρ (c.V i).repClass)).obj (.op X))
        (T.eulerTransition hC c X a) ≃+ T.localizedPiece hC S X a,
      ∀ i x, (e (AddCommGroup.DirectLimit.of _ _ i x) : T.Localized hC S X) =
        (T.eulerAction hC X).frac (DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ x)
          ⟨.mk (c.V i), c.mem i⟩ :=
  ⟨T.directLimitEquiv hC c X a, T.directLimitEquiv_of hC c X a⟩

end Limits

end TomDieck
