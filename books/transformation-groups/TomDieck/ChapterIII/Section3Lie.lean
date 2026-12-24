module

public import TomDieck.ChapterIII.Section3Families
public import TomDieck.ChapterIII.Section3Exercises
public import TopComb.EquivariantHomotopy.LocalizationLie.AllSubgroups
public import TopComb.EquivariantHomotopy.LocalizationLie.CoefficientFamilies
public import TopComb.EquivariantHomotopy.LocalizationLie.CofinalInclusions
public import TopComb.EquivariantHomotopy.LocalizationLie.DiscreteFamilies
public import TopComb.EquivariantHomotopy.LocalizationLie.FinitisticSpaces
public import TopComb.EquivariantHomotopy.LocalizationLie.InfiniteSphere
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationExcision
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationPairs
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizedAction

/-!
# Chapter III, Section 3. Localization for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, pp. 193–197, for
compact Lie groups of any dimension.

* (3.15), Exercise 4: the family of the subgroups `H` such that some `s ∈ S` annihilates
  `h*_G(G/H)`, and Theorems (3.6) and (3.8) with this family.
* (3.15), Exercise 2: Theorem (3.6) for `G`-finitistic spaces.
* (3.9): the localization theorem for stable equivariant theories and finite-dimensional
  `G`-complexes of finite orbit type; p. 194: Euler classes, (3.10) for stable theories, the
  equality `X^S = X^G`, and the action of stable cohomotopy on the localization.
* p. 195: the localization as a direct limit.
* (3.11): the isomorphism `S⁻¹h_* ≅ h_*[𝔉_∞, 𝔉_S]` for additive homology theories.
* (3.12): the exact triangle in homology and in cohomology, and the relation of the localization
  theorem to excision.

Conventions for the exercises.

* `k*_G(X) = H*(X_G; k)` and `h*_G(X) = H*(X_G; M)` for a commutative ring `k` and a `k`-module `M`,
  where `X_G` is the Borel construction with Milnor's space `EG`. A homogeneous class of
  `H*(BG; k)` is a pair of a degree and a class; `S` is a set of such pairs which contains `1` and
  is closed under products. `JoinBorel.IsLocalIso M S f` states that `S⁻¹h*_G(f)` is an isomorphism.
* For a discrete group the statements agree with those for the model of `BG` which is used in
  `TomDieck.ChapterIII.Section3` (`exercise_III_3_15_4_discrete_lie`).

Conventions for the stable theories.

* A theory `h` is a stable equivariant homology or cohomology theory of (6.8) over the class
  `AdmissibleReps.continuous G` of the continuous complex representations of `G`, on a full
  subcategory `C` of the category of pointed `G`-spaces. The class `C` is closed under suspensions
  (`IsSuspensionStable`), and from (3.11) on also under mapping cones, wedges and the formation of
  `E ∧ X` (`IsFamilyStable`); all pointed `G`-spaces form such a class.
* A class of representations which contains `0` and is closed under direct sums and isomorphisms is
  a submonoid `S` of `ComplexRepClass G`; the hypothesis `hS` states that its members are
  continuous.
* The names of the maps and groups are those of `TomDieck.ChapterIII.Section3Stable`,
  `TomDieck.ChapterIII.Section3Families` and `TomDieck.ChapterIII.Section3Cohomology`, where the
  statements for finite groups are. A finite group with the discrete topology is a compact Lie
  group, each of its representations is continuous, and each of its spaces has finite orbit type.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.AdmissibleReps Set

open scoped OnePoint

universe u v w

namespace TomDieck

/-! ### Exercises 2 and 4 of (3.15) -/

section Borel

open TopComb.JoinBorel ClassLocalization MulAction

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {k : Type} [CommRing k]

/-- **Exercise III.(3.15), 4**, p. 197, the family. For `h*_G = H*_G(-; M)` it consists of the
subgroups `H` such that multiplication by some `s ∈ S` annihilates `h*_G(G/H)`. It contains the
family `𝔉(S)` of (3.2), and for `M = k` the two families are equal. -/
theorem exercise_III_3_15_4_family_lie (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)) :
    (∀ (M : ModuleCat.{0} k) (H : Subgroup G), H ∈ JoinBorel.annihilatorFamily M S ↔
      ∃ s ∈ S, ∀ (n m : ℕ) (h : s.1 + n = m) (y : ModuleCohomology M G (G ⧸ H) n),
        baseMul M s h y = 0) ∧
      (∀ M : ModuleCat.{0} k, zeroFamily S ⊆ JoinBorel.annihilatorFamily M S) ∧
      JoinBorel.annihilatorFamily (ModuleCat.of k k) S = zeroFamily S :=
  ⟨fun _ _ ↦ .rfl, fun M ↦ zeroFamily_subset_annihilatorFamily M S, annihilatorFamily_self S⟩

/-- **Exercise III.(3.15), 4**, p. 197, for a field `F` and a nonzero vector space `M` over `F`: the
family defined by `H*_G(-; M)` is the family `𝔉(S)` of (3.2). -/
theorem exercise_III_3_15_4_field_lie {F : Type} [Field F] (M : ModuleCat.{0} F) [Nontrivial M]
    (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) F)) :
    JoinBorel.annihilatorFamily M S = zeroFamily S :=
  annihilatorFamily_eq_zeroFamily_of_field M S

variable [IsTopologicalGroup G] {M : ModuleCat.{0} k}
  {S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)} {A : SubMulAction G X}

/-- **Exercise III.(3.15), 4**, p. 197, Theorem (3.6), p. 192, for `h*_G = H*_G(-; M)` and an
arbitrary topological group `G`: let `A` be closed and taut in `X`, and let `X ∖ A` have a finite
covering by open `G`-sets `U j` with `G`-maps `U j → G/H j`, such that multiplication by some
element of `S` annihilates `h*_G(G/H j)`. Then `S⁻¹h*_G(X) → S⁻¹h*_G(A)` is an isomorphism. -/
theorem exercise_III_3_15_4_lie [ContinuousConstSMul G X] (hS : IsMultiplicativeSet S)
    (hA : IsClosed (A : Set X)) (htaut : IsModuleTaut M A) {r : ℕ}
    (U : Fin r → SubMulAction G (subMulActionCompl A)) (H : Fin r → Subgroup G)
    (hU : ∀ j, IsOpen (U j : Set (subMulActionCompl A))) (hcov : ∀ x, ∃ j, x ∈ U j)
    (hH : ∀ j, H j ∈ JoinBorel.annihilatorFamily M S)
    (hf : ∀ j, Nonempty (EquivariantMap G (U j) (G ⧸ H j))) :
    IsLocalIso M S (Volovikov.subMulActionIncl A) :=
  localization_of_orbitCover hS hA htaut U H hU hcov hH hf

/-- **Exercise III.(3.15), 4**, p. 197, Theorem (3.8), p. 193, for `h*_G = H*_G(-; M)` and an
arbitrary topological group `G`: let `(X, A)` be a finite-dimensional relative `G`-complex whose
cells have finitely many isotropy groups, and for each of them let some element of `S` annihilate
`h*_G(G/H)`. Then `S⁻¹h*_G(X) → S⁻¹h*_G(A)` is an isomorphism. -/
theorem exercise_III_3_15_4_complexes_lie [ContinuousSMul G X] (hS : IsMultiplicativeSet S)
    (K : RelGCWComplex G univ (A : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ JoinBorel.annihilatorFamily M S) :
    IsLocalIso M S (Volovikov.subMulActionIncl A) :=
  localization_of_relGCWComplex hS K hd hfin h

/-- **Exercise III.(3.15), 4**, p. 197, for a discrete group `G`: the family, tautness and the
statement that `S⁻¹h*_G(f)` is an isomorphism do not depend on the model of the classifying space.
Here `weakClass` is the bijection from the homogeneous classes of the cohomology of Milnor's space
`BG` to those of the model in `TomDieck.ChapterIII.Section3`. -/
theorem exercise_III_3_15_4_discrete_lie [DiscreteTopology G] [ContinuousConstSMul G X] {Y : Type}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] :
    Function.Bijective (weakClass (G := G) (k := k)) ∧
      (∀ H : Subgroup G, H ∈ TopComb.annihilatorFamily M (weakClass '' S) ↔
        H ∈ JoinBorel.annihilatorFamily M S) ∧
      (IsBorelTaut M A ↔ IsModuleTaut M A) ∧
      ∀ f : EquivariantMap G X Y, IsBorelLocalIso M (weakClass '' S) f ↔ IsLocalIso M S f :=
  ⟨bijective_weakClass, fun _ ↦ mem_annihilatorFamily_weakClass_iff, isBorelTaut_iff,
    fun _ ↦ isBorelLocalIso_iff⟩

variable [CompactSpace G] [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]

/-- **Exercise III.(3.15), 2**, p. 197, for a compact Lie group `G`: let `X` be a `G`-finitistic
paracompact Hausdorff space, `A` closed and taut in `X`, and let `X ∖ A` have finite orbit type and
isotropy groups in `𝔉(S)`. Then `S⁻¹H*_G(X; k) → S⁻¹H*_G(A; k)` is an isomorphism, as in Theorem
(3.6). -/
theorem exercise_III_3_15_2_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsEquivariantlyFinitistic G X) (hS : IsMultiplicativeSet S) (hA : IsClosed (A : Set X))
    (htaut : IsModuleTaut (ModuleCat.of k k) A)
    (hfin : (orbitTypeOf G '' (A : Set X)ᶜ).Finite)
    (hout : ∀ x : X, x ∉ A → stabilizer G x ∈ zeroFamily S) :
    IsLocalIso (ModuleCat.of k k) S (Volovikov.subMulActionIncl A) :=
  localization_of_isEquivariantlyFinitistic hG hX hS hA htaut hfin fun x hx ↦
    zeroFamily_subset_annihilatorFamily _ S (hout x hx)

/-- **Exercise III.(3.15), 2**, p. 197, for a compact Lie group `G` and `h*_G = H*_G(-; M)` with the
family of Exercise 4. -/
theorem exercise_III_3_15_2_modules_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsEquivariantlyFinitistic G X) (hS : IsMultiplicativeSet S) (hA : IsClosed (A : Set X))
    (htaut : IsModuleTaut M A) (hfin : (orbitTypeOf G '' (A : Set X)ᶜ).Finite)
    (hout : ∀ x : X, x ∉ A → stabilizer G x ∈ JoinBorel.annihilatorFamily M S) :
    IsLocalIso M S (Volovikov.subMulActionIncl A) :=
  localization_of_isEquivariantlyFinitistic hG hX hS hA htaut hfin hout

end Borel

/-! ### Euler classes, p. 194 -/

section Euler

variable {G : Type v} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (T : StableCohomologyTheoryOver.{u, v, w} (continuous G) C A)
  (T' : StableHomologyTheoryOver.{u, v, w} (continuous G) C A) (hC : IsSuspensionStable C)
  {V W : ComplexRep G} (hV : V ∈ continuous G) (hW : W ∈ continuous G)

/-- **Multiplication with the Euler class**, p. 194: `e(V)` is the composite of the suspension
isomorphism `σ^V : h^a(X) → h^{a+V}(S^V ∧ X)` and the map `h^{a+V}(S^V ∧ X) → h^{a+V}(X)` induced by
the inclusion `{0} ⊂ V`. In homology the composite of `e(V)` with `h_{a-V}(X) ≅ h_a(S^V ∧ X)` is
the map `h_a(X) → h_a(S^V ∧ X)` induced by this inclusion. -/
theorem definition_III_3_eulerMap_lie (a : A) (X : C.FullSubcategory) :
    T.eulerMap hC hV a X = T.σRep V hV a X (hC V X.obj X.property) ≫
        (T.h _).map (zeroHom hC V X).op ∧
      T'.eulerMap hC hV a X ≫
          T'.σRep V hV (a - T'.ρ (classOf hV)) X (hC V X.obj X.property) =
        (T'.h a).map (zeroHom hC V X) ≫
          (eqToHom (congrArg T'.h (sub_add_cancel a (T'.ρ (classOf hV))).symm)).app _ :=
  ⟨rfl, T'.eulerMap_comp_σRep hC hV a X⟩

/-- The multiplications with Euler classes are natural, p. 194. -/
theorem eulerMap_III_3_naturality_lie (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    (T.h a).map f.op ≫ T.eulerMap hC hV a X = T.eulerMap hC hV a Y ≫ (T.h _).map f.op ∧
      (T'.h a).map f ≫ T'.eulerMap hC hV a Y = T'.eulerMap hC hV a X ≫ (T'.h _).map f :=
  ⟨T.eulerMap_naturality hC hV a f, T'.eulerMap_naturality hC hV a f⟩

/-- **`e(V ⊕ W) = e(V) e(W)`, and `e(V)` depends only on the isomorphism class of `V`**, p. 194, in
cohomology and in homology. -/
theorem eulerMap_III_3_prod_lie [DecidableEq A] (X : C.FullSubcategory) :
    (T.euler hC (prod_mem hV hW) X = T.euler hC hV X * T.euler hC hW X ∧
      (V.IsIsomorphic W → T.euler hC hV X = T.euler hC hW X)) ∧
    T'.euler hC (prod_mem hV hW) X = T'.euler hC hV X * T'.euler hC hW X ∧
      (V.IsIsomorphic W → T'.euler hC hV X = T'.euler hC hW X) :=
  ⟨⟨T.euler_prod hC hV hW X, fun h ↦ T.euler_congr hC hV hW h X⟩,
    T'.euler_prod hC hV hW X, fun h ↦ T'.euler_congr hC hV hW h X⟩

/-- **Proposition (3.10)**, p. 194, for stable theories: if there is a `G`-map `u : X → V ∖ {0}`,
then `e(V)` annihilates `h^*(X⁺)` and `h_*(X⁺)`. -/
theorem proposition_III_3_10_lie (hP : ContainsPoints C) (a : A) {X : Type u} [TopologicalSpace X]
    [MulAction G X] (hX : C (addBasepoint X)) (f : EquivariantMap G X V) (hf : ∀ x, f x ≠ 0) :
    (∀ y : (T.h a).obj (.op ⟨_, hX⟩), T.eulerMap hC hV a ⟨_, hX⟩ y = 0) ∧
      ∀ y : (T'.h a).obj ⟨_, hX⟩, T'.eulerMap hC hV a ⟨_, hX⟩ y = 0 := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [T.eulerMap_addBasepoint_eq_zero hC hP hV a hX f hf]
    rfl
  · rw [T'.eulerMap_addBasepoint_eq_zero hC hP hV a hX f hf]
    rfl

end Euler

/-! ### The localization theorem (3.9) -/

section Localization

variable {G : Type v} [Group G] [TopologicalSpace G] {S : AddSubmonoid (ComplexRepClass G)}

/-- **The set `X^S`**, p. 194, for a compact group `G` and a Hausdorff `G`-space `X`: a point lies
in the complement of `X^S` if and only if its orbit can be mapped equivariantly into `V ∖ {0}` for a
representation `V` of the given class. -/
theorem definition_III_3_9_localizedSet_lie [CompactSpace G]
    (hS : S ≤ (continuous G).toAddSubmonoid) {X : Type u} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] {x : X} :
    x ∉ localizedSet S X ↔ ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∃ f : EquivariantMap G (MulAction.orbit G x) V, ∀ y, f y ≠ 0 :=
  notMem_localizedSet_iff_of_compactSpace hS

/-- **`X^S = X^G`**, p. 194, for a compact Lie group `G` and the class of the continuous
representations without trivial direct summand: a proper closed subgroup of `G` fixes a non-zero
vector in such a representation. -/
theorem localizedSet_III_3_9_fixedPoints_lie [IsTopologicalGroup G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type u} [TopologicalSpace X] [T1Space X]
    [MulAction G X] [ContinuousSMul G X] :
    localizedSet (continuousWithoutTrivialSummand G) X = MulAction.fixedPoints G X :=
  localizedSet_continuousWithoutTrivialSummand hG

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  (T : StableCohomologyTheoryOver.{u, v, w} (continuous G) C A)
  (T' : StableHomologyTheoryOver.{u, v, w} (continuous G) C A) (hC : IsSuspensionStable C)
  (hS : S ≤ (continuous G).toAddSubmonoid)

/-- The kernels of `h^a(X) → S⁻¹h^*(X)` and `h_a(X) → S⁻¹h_*(X)` consist of the elements which are
annihilated by the Euler class of a representation of the given class, p. 190 and p. 194. -/
theorem toLocalized_III_3_9_eq_zero_iff_lie (X : C.FullSubcategory) (a : A) :
    (∀ x : (T.h a).obj (.op X), T.toLocalized hC S X a x = 0 ↔
      ∃ (V : ComplexRep G) (hV : V ∈ continuous G), ComplexRepClass.mk V ∈ S ∧
        T.eulerMap hC hV a X x = 0) ∧
    ∀ x : (T'.h a).obj X, T'.toLocalized hC S X a x = 0 ↔
      ∃ (V : ComplexRep G) (hV : V ∈ continuous G), ComplexRepClass.mk V ∈ S ∧
        T'.eulerMap hC hV a X x = 0 :=
  ⟨T.toLocalized_eq_zero_iff hC X a, T'.toLocalized_eq_zero_iff hC X a⟩

include hS

/-- **Display (3.9)**, p. 194, the localization theorem for stable cohomology theories. Let `S` be a
class of continuous representations, closed under direct sums, and `X` a pointed `G`-complex of
finite dimension and finite orbit type. The inclusion of `X^S`, with the base point added, induces
an isomorphism `S⁻¹h^*(X) → S⁻¹h^*(X^S)`. -/
theorem display_III_3_9_lie (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS)) :=
  T.bijective_localizedRes_localizedSub hC hS hS X K hd hfin hXS

/-- **Display (3.9)**, p. 194, for homology: the inclusion of `X^S`, with the base point added,
induces an isomorphism `S⁻¹h_*(X^S) → S⁻¹h_*(X)`. -/
theorem display_III_3_9_homology_lie (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T'.localizedPush hC S (subHom X (localizedSub S X.obj) _ hXS)) :=
  T'.bijective_localizedPush_localizedSub hC hS hS X K hd hfin hXS

/-- **Display (3.9)**, p. 194, in each degree: the isomorphisms `(S⁻¹h^*(X))_a ≅ (S⁻¹h^*(X^S))_a`
and `(S⁻¹h_*(X^S))_a ≅ (S⁻¹h_*(X))_a` given by the inclusion. -/
theorem display_III_3_9_degree_lie (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    (∃ e : T.localizedPiece hC S X a ≃+
        T.localizedPiece hC S (subObj X (localizedSub S X.obj) _ hXS) a,
      ∀ z, (e z : T.Localized hC S _) =
        T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS) z) ∧
    ∃ e : T'.localizedPiece hC S (subObj X (localizedSub S X.obj) _ hXS) a ≃+
        T'.localizedPiece hC S X a,
      ∀ z, (e z : T'.Localized hC S _) =
        T'.localizedPush hC S (subHom X (localizedSub S X.obj) _ hXS) z :=
  ⟨⟨T.localizedPieceEquiv hC hS hS X K hd hfin hXS a, fun _ ↦ rfl⟩,
    T'.localizedPieceEquiv hC hS hS X K hd hfin hXS a, fun _ ↦ rfl⟩

/-- **Display (3.9)**, p. 194, for a relative `G`-complex `(X, B)` of finite dimension with finitely
many orbit types in `X ∖ B` and `X^S ⊆ B`; cohomology and homology. -/
theorem display_III_3_9_relative_lie (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B) (hBC : C (X.obj.sub B hB))
    (K : RelGCWComplex G (univ : Set X.obj) (B : Set X.obj)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (orbitTypeOf G '' (B : Set X.obj)ᶜ).Finite) (hXS : localizedSet S X.obj ⊆ B) :
    Function.Bijective (T.localizedRes hC S (subHom X B hB hBC)) ∧
      Function.Bijective (T'.localizedPush hC S (subHom X B hB hBC)) :=
  ⟨T.bijective_localizedRes_sub hC hS hS X B hB hBC K hd hfin hXS,
    T'.bijective_localizedPush_sub hC hS hS X B hB hBC K hd hfin hXS⟩

omit hS in
/-- **Display (3.9)**, p. 194, for a compact Lie group and the class of the continuous
representations without trivial direct summand: the subspace is the fixed point set `X^G`. -/
theorem display_III_3_9_fixedPoints_lie [IsTopologicalGroup G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X : C.FullSubcategory) [T1Space X.obj]
    [ContinuousSMul G X.obj] (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ}
    (hd : K.skeletonLT d = univ) (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (B : SubMulAction G X.obj) (hB : (B : Set X.obj) = MulAction.fixedPoints G X.obj)
    (hpt : X.obj.pt ∈ B) (hBC : C (X.obj.sub B hpt)) :
    Function.Bijective
        (T.localizedRes hC (continuousWithoutTrivialSummand G) (subHom X B hpt hBC)) ∧
      Function.Bijective
        (T'.localizedPush hC (continuousWithoutTrivialSummand G) (subHom X B hpt hBC)) := by
  have hc : continuousWithoutTrivialSummand G ≤ (continuous G).toAddSubmonoid := inf_le_right
  obtain rfl : B = localizedSub (continuousWithoutTrivialSummand G) X.obj :=
    SetLike.coe_injective
      (hB.trans (coe_localizedSub_continuousWithoutTrivialSummand hG X.obj).symm)
  exact ⟨T.bijective_localizedRes_localizedSub hC hc hc X K hd hfin hBC,
    T'.bijective_localizedPush_localizedSub hC hc hc X K hd hfin hBC⟩

end Localization

/-! ### The action of stable cohomotopy, p. 194 -/

section Action

open TopComb.StableCohomologyTheory (sphereMapHom)

variable {G : Type u} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] [DecidableEq A]
  (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) (hC : IsSuspensionStable C)
  (S : AddSubmonoid (ComplexRepClass G)) {U V W : ComplexRep G} (hU : U ∈ continuous G)
  (hV : V ∈ continuous G) (hW : W ∈ continuous G)

/-- **The action of stable equivariant cohomotopy on `h^*(X)`**, p. 194. For continuous
representations `V`, `W` a pointed `G`-map `f : S^V → S^W` gives a homomorphism `x ↦ f · x` with
`σ^V(f · x) = (f ∧ id)^* σ^W(x)`. It raises the degree by `W - V`, depends only on the homotopy
class of `f`, is natural in `X` and compatible with composition, and it commutes with the
multiplications with Euler classes. -/
theorem display_III_3_cohomotopy_action_lie (f : SphereMap V W) (X : C.FullSubcategory) :
    (∀ x, T.susp hC hV X (T.sphereOp hC hV hW f X x) =
        T.res (sphereMapHom hC f X) (T.susp hC hW X x)) ∧
      (∀ a (x : (T.h a).obj (.op X)),
        ∃ y : (T.h (a + T.ρ (classOf hW) - T.ρ (classOf hV))).obj (.op X),
          T.sphereOp hC hV hW f X (.of (fun a ↦ (T.h a).obj (.op X)) a x) =
            .of (fun a ↦ (T.h a).obj (.op X)) _ y) ∧
      (∀ f' : SphereMap V W, Homotopic (sphereMapSmash f X.obj) (sphereMapSmash f' X.obj) →
        T.sphereOp hC hV hW f X = T.sphereOp hC hV hW f' X) ∧
      (∀ x, T.sphereOp hC hV hV (.id G ∞ : SphereMap V V) X x = x) ∧
      (∀ (k : SphereMap U V) x, T.sphereOp hC hU hW (f.comp k) X x =
        T.sphereOp hC hU hV k X (T.sphereOp hC hV hW f X x)) ∧
      (∀ {Y : C.FullSubcategory} (k : X ⟶ Y) y,
        T.sphereOp hC hV hW f X (T.res k y) = T.res k (T.sphereOp hC hV hW f Y y)) ∧
      ∀ {R : ComplexRep G} (hR : R ∈ continuous G) x,
        T.sphereOp hC hV hW f X (T.euler hC hR X x) =
          T.euler hC hR X (T.sphereOp hC hV hW f X x) :=
  ⟨T.susp_sphereOp hC hV hW f X, T.exists_sphereOp_of hC hV hW f X,
    fun _ h ↦ T.sphereOp_congr hC hV hW X h, T.sphereOp_id hC hV X,
    fun k ↦ T.sphereOp_comp hC hU hV hW k f X, fun k ↦ T.sphereOp_naturality hC hV hW f k,
    fun hR ↦ T.sphereOp_euler hC hR hV hW f X⟩

/-- **The multiplication with the Euler class of `V` is a special case of the action**, p. 194: it
is the operator of the inclusion `S⁰ → S^V`. -/
theorem display_III_3_euler_action_lie (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V))
    (X : C.FullSubcategory) (x : T.Total X) :
    T.sphereOp hC zero_mem hV f X x = T.euler hC hV X x :=
  T.sphereOp_eq_euler hC hV f hf X x

/-- **The action on the localization `S⁻¹h^*(X)`**, p. 194: `f · (x / e(V)) = (f · x) / e(V)`. The
action is natural in `X` and compatible with composition. For a representation `V ∈ S` the
inclusion `S⁰ → S^V` acts by an isomorphism. -/
theorem display_III_3_cohomotopy_action_localized_lie (X : C.FullSubcategory) :
    (∀ (f : SphereMap V W) x (s : S.within (continuous G)),
      T.localizedSphereOp hC S hV hW f X ((T.eulerAction hC X).frac x s) =
        (T.eulerAction hC X).frac (T.sphereOp hC hV hW f X x) s) ∧
      (∀ (f : SphereMap V W) {Y : C.FullSubcategory} (k : X ⟶ Y) z,
        T.localizedSphereOp hC S hV hW f X (T.localizedRes hC S k z) =
          T.localizedRes hC S k (T.localizedSphereOp hC S hV hW f Y z)) ∧
      (∀ (f : SphereMap V W) (k : SphereMap U V) z,
        T.localizedSphereOp hC S hU hW (f.comp k) X z =
          T.localizedSphereOp hC S hU hV k X (T.localizedSphereOp hC S hV hW f X z)) ∧
      ∀ f : SphereMap (.zero G) V, .mk V ∈ S →
        f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V) →
          Function.Bijective (T.localizedSphereOp hC S zero_mem hV f X) :=
  ⟨fun f ↦ T.localizedSphereOp_frac hC S hV hW f X,
    fun f _ k ↦ T.localizedSphereOp_naturality hC S hV hW f k,
    fun f k ↦ T.localizedSphereOp_comp hC S hU hV hW k f X,
    fun f hVS hf ↦ T.bijective_localizedSphereOp hC hV hVS f hf X⟩

/-- **The groups `(S⁻¹h^*(X))_a` are modules over the ring `ω₀ᴳ`**, p. 194. Here `h^a(X)` has the
module structure of (8.13), Exercise 9 (`TomDieck.exercise_II_8_13_9_cohomology_lie`), and
`s · (x / e(V)) = (s · x) / e(V)`. The canonical maps `h^a(X) → (S⁻¹h^*(X))_a` and the maps which
are induced by pointed `G`-maps are linear. -/
theorem display_III_3_localized_module_lie (hA : IsActionStable (continuous G) C) :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory),
        Module (StableStemOver (continuous G)) (T.localizedPiece hC S X a),
      (∀ a X s (d : S.within (continuous G)) {b : A} (hb : b = a + (T.eulerAction hC X).deg d)
          (x : (T.h b).obj (.op X)),
        (((M a X).smul s ⟨_, (T.eulerAction hC X).frac_of_mem_piece d hb x⟩ :
            T.localizedPiece hC S X a) : T.Localized hC S X) =
          (T.eulerAction hC X).frac
            (.of (fun a ↦ (T.h a).obj (.op X)) b ((T.stemModule hA b X).smul s x)) d) ∧
      (∀ a X s x, T.toLocalizedPiece S hC X a ((T.stemModule hA a X).smul s x) =
        (M a X).smul s (T.toLocalizedPiece S hC X a x)) ∧
      ∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) s z,
        T.localizedPieceMap S hC f a ((M a Y).smul s z) =
          (M a X).smul s (T.localizedPieceMap S hC f a z) :=
  ⟨T.localizedStemModule hC hA S, fun a X s d _ hb x ↦ T.coe_stem_smul_frac hC hA S a X s d hb x,
    fun a X ↦ T.toLocalizedPiece_stem_smul hC hA S a X,
    fun a _ _ f ↦ T.localizedPieceMap_stem_smul hC hA S f a⟩

end Action

/-! ### The representations `V_i`, p. 195 -/

section Representations

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : AddSubmonoid (ComplexRepClass G)} (hS : S ≤ (continuous G).toAddSubmonoid)

include hS in
/-- **Cofinal sequences exist**, p. 195, for a compact Lie group `G`: there are representations
`V_0 ⊂ V_1 ⊂ …` of the class `S` with `V_{i+1} ≅ V_i ⊕ W_i`, such that each representation of the
class `S` is a direct summand of some `V_i`. -/
theorem cofinal_III_3_11_exists_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Nonempty (CofinalSequence S) := CofinalSequence.nonempty_of_isLieGroup hG hS

include hS in
/-- **Cofinal sequences given by inclusions**, p. 195: let `V_0 → V_1 → …` be injective equivariant
linear maps between representations of the class `S`, such that each representation of `S` is
isomorphic to a subrepresentation of some `V_i`. Then there is a cofinal sequence which is
isomorphic to the sequence of the `V_i` and these maps. -/
theorem cofinal_III_3_11_inclusions_lie (V : ℕ → ComplexRep G) (f : ∀ i, V i →ₗ[ℂ] V (i + 1))
    (hf : ∀ i, Function.Injective (f i)) (hfG : ∀ i (g : G) v, f i (g • v) = g • f i v)
    (hV : ∀ i, ComplexRepClass.mk (V i) ∈ S)
    (hcof : ∀ U : ComplexRep G, ComplexRepClass.mk U ∈ S →
      ∃ i, ∃ k : U →ₗ[ℂ] V i, Function.Injective k ∧ ∀ (g : G) u, k (g • u) = g • k u) :
    ∃ (c : CofinalSequence S) (φ : ∀ i, c.V i ≃ₗ[ℂ] V i), (∀ i (g : G) v, φ i (g • v) = g • φ i v) ∧
      ∀ i (v : c.V i), φ (i + 1) (c.iso i ((v, 0) : c.V i × c.W i)) = f i (φ i v) :=
  ⟨.ofContinuousInjective hS V f hf hfG hV hcof, fun i ↦ .refl ℂ (V i), fun _ _ _ ↦ rfl,
    CofinalSequence.ofContinuousInjective_iso hS V f hf hfG hV hcof⟩

end Representations

/-! ### The localization as a direct limit, p. 195 -/

section Limits

variable {G : Type v} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] [DecidableEq A]
  (T : StableCohomologyTheoryOver.{u, v, w} (continuous G) C A)
  (T' : StableHomologyTheoryOver.{u, v, w} (continuous G) C A) (hC : IsSuspensionStable C)
  {S : AddSubmonoid (ComplexRepClass G)} (hS : S ≤ (continuous G).toAddSubmonoid)
  (c : CofinalSequence S) (X : C.FullSubcategory) (a : A)

/-- **The localization of a homology theory as a direct limit**, p. 195, first system:
`(S⁻¹h_*(X))_a` is the direct limit of the groups `h_{a-V_i}(X)`, and the class of
`x ∈ h_{a-V_i}(X)` is the fraction `x / e(V_i)`. The map `h_{a-V_i}(X) → h_{a-V_{i+1}}(X)` is the
multiplication with the Euler class of `W_i`; this is stated in `⨁ h_a(X)`, since the degrees
`(a - V_i) - W_i` and `a - V_{i+1}` are equal, but not by definition. -/
theorem limit_III_3_11_euler_lie :
    (∃ e : AddCommGroup.DirectLimit (fun i ↦ (T'.h (a + -T'.ρ (c.degree hS i))).obj X)
        (T'.eulerTransition hC hS c X a) ≃+ T'.localizedPiece hC S X a,
      ∀ i x, (e (AddCommGroup.DirectLimit.of _ _ i x) : T'.Localized hC S X) =
        (T'.eulerAction hC X).frac (DirectSum.of (fun a ↦ (T'.h a).obj X) _ x)
          ⟨classMk (c.V_mem hS i), c.mem i⟩) ∧
    ∀ i (x : (T'.h (a + -T'.ρ (c.degree hS i))).obj X),
      DirectSum.of (fun a ↦ (T'.h a).obj X) _
          (T'.eulerTransition hC hS c X a i (i + 1) i.le_succ x) =
        DirectSum.of (fun a ↦ (T'.h a).obj X) _ (T'.eulerMap hC (c.W_mem hS i) _ X x) :=
  ⟨⟨T'.directLimitEquiv hC hS c X a, T'.directLimitEquiv_of hC hS c X a⟩,
    T'.of_eulerTransition_succ hC hS c X a⟩

include hS in
/-- **The localization of a homology theory as a direct limit**, p. 195, second system:
`(S⁻¹h_*(X))_a` is the direct limit of the groups `h_a((DV_i, SV_i) × X) = h_a(S^{V_i} ∧ X)` and the
maps induced by the inclusions `V_i ⊂ V_{i+1}` (`limit_III_3_11_inclusion`). The canonical map
`h_a(X) → (S⁻¹h_*(X))_a` corresponds to the maps `h_a(X) → h_a(S^{V_i} ∧ X)` induced by the
inclusions `{0} ⊂ V_i`. -/
theorem limit_III_3_11_spheres_lie :
    ∃ e : AddCommGroup.DirectLimit (fun i ↦ (T'.h a).obj (hC.obj (c.V i) X))
        (T'.sphereTransition hC c X a) ≃+ T'.localizedPiece hC S X a,
      ∀ i x, (e (AddCommGroup.DirectLimit.of _ _ i ((T'.h a).map (zeroHom hC (c.V i) X) x)) :
        T'.Localized hC S X) = T'.toLocalized hC S X a x :=
  ⟨T'.sphereLimitEquiv hC hS c X a, T'.sphereLimitEquiv_of_zeroHom hC hS c X a⟩

/-- **The localization of a cohomology theory as a direct limit**, the analogue of p. 195 for
cohomology: `(S⁻¹h^*(X))_a` is the direct limit of the groups `h^{a+V_i}(X)` and the multiplications
with the Euler classes of the `W_i`. -/
theorem limit_III_3_11_cohomology_lie :
    ∃ e : AddCommGroup.DirectLimit (fun i ↦ (T.h (a + T.ρ (c.degree hS i))).obj (.op X))
        (T.eulerTransition hC hS c X a) ≃+ T.localizedPiece hC S X a,
      ∀ i x, (e (AddCommGroup.DirectLimit.of _ _ i x) : T.Localized hC S X) =
        (T.eulerAction hC X).frac (DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ x)
          ⟨classMk (c.V_mem hS i), c.mem i⟩ :=
  ⟨T.directLimitEquiv hC hS c X a, T.directLimitEquiv_of hC hS c X a⟩

end Limits

/-! ### Proposition (3.11) -/

section Families

open TopComb.StableHomologyTheory (pointHom smashHom smashTwistHom smashLineTwistHom projHom
  coneInclHom)

open TopComb.StableHomologyTheoryOver

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {S : AddSubmonoid (ComplexRepClass G)}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **The family `𝔉_∞`**, p. 194: a pair of `G`-spaces is a pair of classifying spaces for the set
of all closed subgroups and `𝔉_S` if and only if it is one for the set `univ` of all subgroups and
`𝔉_S`. -/
theorem definition_III_3_11_allSubgroups_lie {E : GTopPair G} :
    IsFamilyPair {H : Subgroup G | IsClosed (H : Set G)} (eulerFamily S) E ↔
      IsFamilyPair univ (eulerFamily S) E :=
  isFamilyPair_iff_univ isClosed_univ

include hG in
/-- **`(DV_∞, SV_∞)` is a pair of classifying spaces for `𝔉_∞` and `𝔉_S`**, p. 195, for a compact
Lie group `G`; in particular `SV_∞` is a model for `E𝔉_S`. The inclusion `SV_∞ ⊂ DV_∞` is a closed
cofibration. Here `DV_∞` and `SV_∞` are the unit disc and the unit sphere for an invariant norm on
the union `V_∞` of a cofinal sequence, see `union_III_3_11`. The representations `V_i` are
continuous, if `S` consists of continuous representations. -/
theorem pair_III_3_11_lie (c : CofinalSequence S) [∀ i, ContinuousSMul G (c.V i)] :
    IsFamilyPair univ (eulerFamily S) c.orbitUnionPair ∧
      IsFamilyClassifying (eulerFamily S) c.orbitUnionPair.sub ∧
        IsGCofibration G (c.orbitUnionPair.sub : Set c.orbitUnionPair.carrier) :=
  ⟨c.isFamilyPair_orbitUnionPair hG, c.isFamilyClassifying_orbitSphere hG,
    c.isGCofibration_orbitUnionPair⟩

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheoryOver.{u, u, w} (continuous G) C A}
  (hS : S ≤ (continuous G).toAddSubmonoid) (hC : IsFamilyStable C) (hT : T.IsAdditive)

include hG hS hT in
/-- **The second direct limit**, p. 195: the direct limit of the groups
`h_a((DV_i, SV_i) × X) = h_a(S^{V_i} ∧ X)` is isomorphic to `h_a((DV_∞, SV_∞) × X)` by the maps
induced by the inclusions. -/
theorem limit_III_3_11_union_lie (c : CofinalSequence S) [∀ i, ContinuousSMul G (c.V i)]
    (X : C.FullSubcategory) (a : A) :
    ∃ θ : AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.suspension.obj (c.V i) X))
        (T.sphereTransition hC.suspension c X a) ≃+
          (T.h a).obj (hC.smashObj c.orbitUnionPair c.isGCofibration_orbitUnionPair X),
      ∀ i y, θ (AddCommGroup.DirectLimit.of _ _ i y) =
        (T.h a).map (gaugeDiskSmashHom hC c.isGCofibration_orbitUnionPair (c.orbitInclPair i) X)
          y :=
  ⟨orbitSphereUnionEquiv c hG hS hS hC hT X a, orbitSphereUnionEquiv_of c hG hS hS hC hT X a⟩

variable {E : GTopPair G} (hcof : IsGCofibration G (E.sub : Set E.carrier))
  (hE : IsFamilyPair univ (eulerFamily S) E) (e : E.carrier) (he : ∀ g : G, g • e = e)

/-- **Proposition (3.11)**, p. 194, for a compact Lie group `G` and an additive stable homology
theory. There are isomorphisms `θ : (S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` for all `X` in `C` and all
degrees `a` which

* are compatible with the canonical maps: `h_a(X) → (S⁻¹h_*(X))_a → h_a[𝔉_∞, 𝔉_S](X)` is induced by
  `x ↦ e ∧ x` for a fixed point `e` of `E₁`;
* are natural in `X`;
* commute with the suspension isomorphisms `σ^W` and `σ`;
* commute with the boundary maps `h_{a+1}(X, A) → h_a(A)`, where `(X, A)` stands for a pointed
  `G`-map `f : A → X` and its mapping cone. -/
theorem proposition_III_3_11_lie : ∃ θ : ∀ (X : C.FullSubcategory) (a : A),
    T.localizedPiece hC.suspension S X a ≃+ (T.h a).obj (hC.smashObj E hcof X),
    (∀ X a (x : (T.h a).obj X), θ X a (T.toLocalizedPiece hC.suspension S X a x) =
      (T.h a).map (pointHom hC hcof e he X) x) ∧
    (∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a z,
      θ Y a (T.localizedPieceMap hC.suspension S f a z) =
        (T.h a).map (smashHom hC hcof f) (θ X a z)) ∧
    (∀ {W : ComplexRep G} (hW : W ∈ continuous G) X a (z : T.localizedPiece hC.suspension S X a),
      θ (hC.suspension.obj W X) (a + T.ρ (classOf hW))
          ⟨_, localizedSusp_mem hC.suspension hW X a z.2⟩ =
        (T.h _).map (smashTwistHom hC hcof W X)
          (T.σRep W hW a (hC.smashObj E hcof X) (hC.suspension.obj W _).property (θ X a z))) ∧
    (∀ X a (z : T.localizedPiece hC.suspension S X a),
      θ (hC.lineObj X) (a + T.ι 1) ⟨_, localizedLineSusp_mem hC.suspension hC.line X a z.2⟩ =
        (T.h _).map (smashLineTwistHom hC hcof X)
          (T.σ a (hC.smashObj E hcof X) (hC.lineObj _).property (θ X a z))) ∧
    ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a z,
      θ X a (T.localizedPairBoundary S hC f a z) =
        familyPairBoundary hG hS hS hC hcof hE hT e he f a (θ (hC.coneObj f) (a + T.ι 1) z) :=
  ⟨localizationFamilyEquiv hG hS hS hC hcof hE hT e he,
    localizationFamilyEquiv_toLocalizedPiece hG hS hS hC hcof hE hT e he,
    localizationFamilyEquiv_naturality hG hS hS hC hcof hE hT e he,
    localizationFamilyEquiv_susp hG hS hS hC hcof hE hT e he,
    localizationFamilyEquiv_lineSusp hG hS hS hC hcof hE hT e he,
    localizationFamilyEquiv_pairBoundary hG hS hS hC hcof hE hT e he⟩

include hG hS hC hT in
/-- **Proposition (3.11)**, p. 194, in the model `(DV_∞, SV_∞)`: for a compact Lie group `G` there
are natural isomorphisms `(S⁻¹h_*(X))_a ≅ h_a((DV_∞, SV_∞) × X)`. The hypotheses of
`proposition_III_3_11_lie` on the pair `E` can be satisfied for each class `S` of continuous
representations. -/
theorem proposition_III_3_11_exists_lie : ∃ (E : GTopPair G)
    (hcof : IsGCofibration G (E.sub : Set E.carrier)) (_ : IsFamilyPair univ (eulerFamily S) E)
    (θ : ∀ (X : C.FullSubcategory) (a : A),
      T.localizedPiece hC.suspension S X a ≃+ (T.h a).obj (hC.smashObj E hcof X)),
    ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a z,
      θ Y a (T.localizedPieceMap hC.suspension S f a z) =
        (T.h a).map (smashHom hC hcof f) (θ X a z) := by
  obtain ⟨c⟩ := CofinalSequence.nonempty_of_isLieGroup hG hS
  have := c.continuousSMul hS
  have hE := c.isFamilyPair_orbitUnionPair hG
  obtain ⟨e, he⟩ := hE.space.exists_fixed (mem_univ _)
  exact ⟨c.orbitUnionPair, c.isGCofibration_orbitUnionPair, hE,
    localizationFamilyEquiv hG hS hS hC c.isGCofibration_orbitUnionPair hE hT e he,
    localizationFamilyEquiv_naturality hG hS hS hC c.isGCofibration_orbitUnionPair hE hT e he⟩

/-- **The two sides of (3.11) are homology theories**, p. 194: the long exact sequences of a pair,
that is, of a pointed `G`-map `f : X → Y` and its mapping cone, for `S⁻¹h_*` and `h_*[𝔉_∞, 𝔉_S]`. -/
theorem proposition_III_3_11_exact_lie {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) :
    (Function.Exact (T.localizedPieceMap hC.suspension S f a)
        (T.localizedPieceMap hC.suspension S (coneInclHom hC f) a) ∧
      Function.Exact (T.localizedPieceMap hC.suspension S (coneInclHom hC f) (a + T.ι 1))
        (T.localizedPairBoundary S hC f a) ∧
      Function.Exact (T.localizedPairBoundary S hC f a)
        (T.localizedPieceMap hC.suspension S f a)) ∧
    Function.Exact ((T.h a).map (smashHom hC hcof f))
        ((T.h a).map (smashHom hC hcof (coneInclHom hC f))) ∧
      Function.Exact ((T.h (a + T.ι 1)).map (smashHom hC hcof (coneInclHom hC f)))
        (familyPairBoundary hG hS hS hC hcof hE hT e he f a) ∧
      Function.Exact (familyPairBoundary hG hS hS hC hcof hE hT e he f a)
        ((T.h a).map (smashHom hC hcof f)) :=
  ⟨⟨T.exact_localized_coneIncl S hC f a, T.exact_localized_pairBoundary S hC f a,
    T.exact_localizedPairBoundary_map S hC f a⟩,
    exact_family_coneIncl hG hS hS hC hcof hE hT e he f a,
    exact_familyPairBoundary hG hS hS hC hcof hE hT e he f a,
    exact_familyPairBoundary_map hG hS hS hC hcof hE hT e he f a⟩

include hG hS hE hT in
/-- **The Euler classes of the class `S` act on `h_*[𝔉_∞, 𝔉_S](X)` by isomorphisms, and
`h_*[𝔉_S](X)` is annihilated by them**; the two facts behind (3.11), pp. 194–195. -/
theorem proposition_III_3_11_euler_lie (X : C.FullSubcategory) :
    (∀ {V : ComplexRep G} (hV : V ∈ continuous G), ComplexRepClass.mk V ∈ S →
      Function.Bijective (T.euler hC.suspension hV (hC.smashObj E hcof X))) ∧
    ∀ (a : A) (x : (T.h a).obj (hC.halfObj E.sub X)),
      ∃ (V : ComplexRep G) (hV : V ∈ continuous G), ComplexRepClass.mk V ∈ S ∧
        T.eulerMap hC.suspension hV a _ x = 0 :=
  ⟨fun {V} hV hVS ↦
    haveI : ContinuousSMul G V := mem_continuous_iff.1 hV
    T.bijective_euler_relSmash V hC hG hcof hE hV hVS X,
    fun a x ↦ (T.toLocalized_eq_zero_iff hC.suspension _ a x).1
      (T.isEulerAcyclic_sub hG hS hS hC hT hE X a x)⟩

/-! ### Remark (3.12), homology -/

include hG hS hcof hE hT in
/-- **Remark (3.12)**, p. 195, for a compact Lie group `G` and an additive stable homology theory:
there are homomorphisms `∂ : (S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X)`, natural in `X`, such that

`h_{a+1}(X) → (S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X) → h_a(X) → (S⁻¹h_*(X))_a`

is exact. -/
theorem remark_III_3_12_lie : ∃ δ : ∀ (X : C.FullSubcategory) (a : A),
    T.localizedPiece hC.suspension S X (a + T.ι 1) →+ (T.h a).obj (hC.halfObj E.sub X),
    (∀ X a, Function.Exact (T.toLocalizedPiece hC.suspension S X (a + T.ι 1)) (δ X a) ∧
      Function.Exact (δ X a) ((T.h a).map (projHom hC E.sub X)) ∧
      Function.Exact ((T.h a).map (projHom hC E.sub X))
        (T.toLocalizedPiece hC.suspension S X a)) ∧
    ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a z,
      δ Y a (T.localizedPieceMap hC.suspension S f (a + T.ι 1) z) =
        (T.h a).map (smashHom hC (isGCofibration_bot G) f : hC.halfObj E.sub X ⟶ hC.halfObj E.sub Y)
          (δ X a z) := by
  obtain ⟨e, he⟩ := hE.space.exists_fixed (mem_univ _)
  exact ⟨localizationBoundary hG hS hS hC hcof hE hT e he, fun X a ↦
    ⟨exact_toLocalizedPiece_boundary hG hS hS hC hcof hE hT e he X a,
      exact_boundary_proj hG hS hS hC hcof hE hT e he X a,
      exact_proj_toLocalizedPiece hG hS hS hC hcof hE hT e he X a⟩,
    localizationBoundary_naturality hG hS hS hC hcof hE hT e he⟩

omit [CompactSpace G] [DecidableEq A] in
include hE in
/-- **The excision isomorphism for homology with families**, (3.12), p. 195: for a pointed
`G`-complex `X` of arbitrary dimension the inclusion of `X^S`, with the base point added, induces
isomorphisms `h_a[𝔉_∞, 𝔉_S](X^S) ≅ h_a[𝔉_∞, 𝔉_S](X)`. -/
theorem remark_III_3_12_excision_lie (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective ((T.h a).map
      (smashHom hC hcof (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS))) :=
  bijective_map_smashHom_localizedSub hC hcof hE X K hXS a

include hG hS hT in
/-- **The localization theorem (3.9) for additive homology theories of a compact Lie group without a
condition on the dimension or the orbit types**; it corresponds to the excision isomorphism under
(3.11), p. 195. -/
theorem display_III_3_9_additive_lie (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective (T.localizedPieceMap hC.suspension S
      (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS) a) :=
  bijective_localizedPieceMap_localizedSub hG hS hS hC hT X K hXS a

end Families

/-! ### (3.12) for cohomology, p. 195 -/

section Triangle

open TopComb.StableCohomologyTheoryOver

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  (T : StableCohomologyTheoryOver.{u, u, w} (continuous G) C A) (hC : IsFamilyStable C)

/-- **The Gysin sequence of the unit sphere `S(V)`**, p. 195, for a continuous representation `V` of
a compact group `G`:

`h^a(X) → h^{a+V}(X) → h^{a+V}(S(V)⁺ ∧ X) → h^{a+1}(X) → h^{a+1+V}(X)`

is exact. The first and the last map are the multiplications with the Euler class of `V`, and the
second one is induced by the projection. The sphere is the unit sphere for an invariant norm. -/
theorem display_III_3_gysin_lie {V : ComplexRep G} [ContinuousSMul G V] (hV : V ∈ continuous G)
    (X : C.FullSubcategory) (a : A) :
    ∃ δ : (T.h (a + T.ρ (classOf hV))).obj (.op (sphereObj hC V X)) →+
        (T.h (a + T.ι 1)).obj (.op X),
      Function.Exact (T.eulerMap hC.suspension hV a X)
          ((T.h (a + T.ρ (classOf hV))).map (sphereProj hC V X).op) ∧
        Function.Exact ((T.h (a + T.ρ (classOf hV))).map (sphereProj hC V X).op) δ ∧
        Function.Exact δ (T.eulerMap hC.suspension hV (a + T.ι 1) X) :=
  ⟨T.gysinBoundary hC hV X a, T.exact_euler_sphere hC hV X a,
    T.exact_sphere_gysinBoundary hC hV X a, T.exact_gysinBoundary_euler hC hV X a⟩

variable [DecidableEq A] {S : AddSubmonoid (ComplexRepClass G)}
  (hS : S ≤ (continuous G).toAddSubmonoid) (c : CofinalSequence S)
  [∀ i, ContinuousSMul G (c.V i)]

/-- **The Gysin homomorphisms `h^b(S(V)⁺ ∧ X) → h^{b+W}(S(V ⊕ W)⁺ ∧ X)`** of the direct system, p.
195: the composite of the suspension isomorphism `σ^W` and the map induced by the collapse
`S(V ⊕ W)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X` of the tubular neighbourhood of `S(V)`. In the direct system
`V = V_i`, `W = W_i`; the degrees `a + V_i + W_i` and `a + V_{i+1}` are equal, but not by
definition, so that the equation is stated in the direct sum of the groups. -/
theorem limit_III_3_12_gysin_lie (a : A) (X : C.FullSubcategory) (i : ℕ)
    (x : (T.h (a + T.ρ (c.degree hS i))).obj (.op (sphereObj hC (c.V i) X))) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V (i + 1)) X))) _
        (T.gysinStep hC hS c a X i x) =
      T.res (collapseHom hC (c.isoSwap i) (c.isoSwap_smul i) X)
        (T.susp hC.suspension (c.W_mem hS i) (sphereObj hC (c.V i) X)
          (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC (c.V i) X))) _ x)) :=
  T.of_gysinStep hC hS c a X i x

/-- **The exact triangle for the cohomology map `h^*(X) → S⁻¹h^*(X)`**, (3.12), p. 195, for a
compact group `G` and a cofinal sequence of continuous representations; for a compact Lie group such
a sequence exists by `cofinal_III_3_11_exists_lie`. Let `L^a(X)` be the direct limit of the groups
`h^{a+V_i}(S(V_i)⁺ ∧ X)` over the Gysin homomorphisms. There are homomorphisms
`π : (S⁻¹h^*(X))_a → L^a(X)` and `δ : L^a(X) → h^{a+1}(X)`, natural in `X`, such that

`h^a(X) → (S⁻¹h^*(X))_a → L^a(X) → h^{a+1}(X) → (S⁻¹h^*(X))_{a+1}`

is exact. The homomorphism `π` maps `x / e(V_i)` to the class of the image of `x` under the
projection `S(V_i)⁺ ∧ X → X`, and `δ` is given by the homomorphisms of the Gysin sequences. -/
theorem remark_III_3_12_cohomology_lie :
    ∃ (π : ∀ (X : C.FullSubcategory) (a : A),
        T.localizedPiece hC.suspension S X a →+ T.SphereLimit hC hS c a X)
      (δ : ∀ (X : C.FullSubcategory) (a : A),
        T.SphereLimit hC hS c a X →+ (T.h (a + T.ι 1)).obj (.op X)),
      (∀ X a, Function.Exact (T.toLocalizedPiece S hC.suspension X a) (π X a) ∧
        Function.Exact (π X a) (δ X a) ∧
        Function.Exact (δ X a) (T.toLocalizedPiece S hC.suspension X (a + T.ι 1))) ∧
      (∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) a,
        (∀ z, π X a (T.localizedPieceMap S hC.suspension f a z) =
          T.sphereLimitMap hC hS c a f (π Y a z)) ∧
        ∀ z, δ X a (T.sphereLimitMap hC hS c a f z) = (T.h _).map f.op (δ Y a z)) ∧
      (∀ X a i (x : (T.h (a + T.ρ (c.degree hS i))).obj (.op X))
        (z : T.localizedPiece hC.suspension S X a),
        (z : T.Localized hC.suspension S X) =
            (T.eulerAction hC.suspension X).frac (.of (fun a ↦ (T.h a).obj (.op X)) _ x)
              ⟨classMk (c.V_mem hS i), c.mem i⟩ →
          π X a z = AddCommGroup.DirectLimit.of _ _ i
            ((T.h (a + T.ρ (c.degree hS i))).map (sphereProj hC (c.V i) X).op x)) ∧
      ∀ X a i x, δ X a (AddCommGroup.DirectLimit.of _ _ i x) =
        T.gysinBoundaryAt hC (c.V_mem hS i) X a (T.degree_eq hS c a i) x :=
  ⟨fun X a ↦ T.toSphereLimit hC hS c a X, fun X a ↦ T.sphereLimitBoundary hC hS c a X,
    fun X a ↦ ⟨T.exact_toLocalizedPiece hC hS c a X, T.exact_toSphereLimit hC hS c a X,
      T.exact_sphereLimitBoundary hC hS c a X⟩,
    fun f a ↦
      ⟨T.toSphereLimit_naturality hC hS c a f, T.sphereLimitBoundary_naturality hC hS c a f⟩,
    fun X a ↦ T.toSphereLimit_frac hC hS c a X, fun X a ↦ T.sphereLimitBoundary_of hC hS c a X⟩

end Triangle

/-! ### Stable equivariant homotopy -/

section StableHomotopy

open TopComb.StableHomologyTheory (pointHom smashHom)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [DecidableEq ((continuous G).RepGroup × ℤ)] {S : AddSubmonoid (ComplexRepClass G)}

/-- **Proposition (3.11) for stable equivariant homotopy**, p. 194, for a compact Lie group `G`: the
theory `ω_*ᴳ` on all pointed `G`-spaces is additive, so that there are natural isomorphisms
`(S⁻¹ω_*ᴳ(X))_a ≅ ω_aᴳ[𝔉_∞, 𝔉_S](X)` which are compatible with the canonical maps. -/
theorem proposition_III_3_11_stableHomotopy_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hS : S ≤ (continuous G).toAddSubmonoid) {E : GTopPair G}
    (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)
    (e : E.carrier) (he : ∀ g : G, g • e = e) :
    ∃ θ : ∀ (X : (⊤ : ObjectProperty (PointedGSpace.{u} G)).FullSubcategory)
        (a : (continuous G).RepGroup × ℤ),
      (stableHomotopyOver (continuous G) ⊤).localizedPiece isFamilyStable_top.suspension S X a ≃+
        ((stableHomotopyOver (continuous G) ⊤).h a).obj (isFamilyStable_top.smashObj E hcof X),
      (∀ X a x, θ X a ((stableHomotopyOver (continuous G) ⊤).toLocalizedPiece
          isFamilyStable_top.suspension S X a x) =
        ((stableHomotopyOver (continuous G) ⊤).h a).map
          (pointHom isFamilyStable_top hcof e he X) x) ∧
      ∀ {X Y : (⊤ : ObjectProperty (PointedGSpace.{u} G)).FullSubcategory} (f : X ⟶ Y) a z,
        θ Y a ((stableHomotopyOver (continuous G) ⊤).localizedPieceMap
            isFamilyStable_top.suspension S f a z) =
          ((stableHomotopyOver (continuous G) ⊤).h a).map (smashHom isFamilyStable_top hcof f)
            (θ X a z) :=
  let hT := isAdditive_stableHomotopyOver (continuous G) (⊤ : ObjectProperty (PointedGSpace.{u} G))
  ⟨StableHomologyTheoryOver.localizationFamilyEquiv hG hS hS isFamilyStable_top hcof hE hT e he,
    StableHomologyTheoryOver.localizationFamilyEquiv_toLocalizedPiece hG hS hS isFamilyStable_top
      hcof hE hT e he,
    StableHomologyTheoryOver.localizationFamilyEquiv_naturality hG hS hS isFamilyStable_top hcof hE
      hT e he⟩

end StableHomotopy

end TomDieck
