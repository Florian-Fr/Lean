module

public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SphereElements
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TotalFunctors

/-!
# Equivariant theories over a class of representations as modules over stable cohomotopy

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and let `h` be a stable equivariant homology or
cohomology theory with suspension isomorphisms for the representations of `𝒜`, with groups graded by
a group `A`. A pointed `G`-map `θ : Y → K ∧ Y'` defines products of the stable cohomotopy of `K`
  with
the groups of `h`. In particular the sum of the groups of `h` for `Y` is a module over the graded
ring `CohomotopyRingOver 𝒜` of the stable maps of spheres, and, if there is a diagonal map
`Y → X⁺ ∧ Y`, over the graded ring `SpaceCohomotopyOver 𝒜 X` of the stable cohomotopy of the
`G`-space `X`. For a cohomology theory these are right modules (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `StableCohomologyTheoryOver.capProduct`, `StableHomologyTheoryOver.capProduct`: the products, with
  the rule for composites, naturality, the degrees and the suspension isomorphisms.
* `StableCohomologyTheoryOver.cohomotopyModule`, `StableHomologyTheoryOver.cohomotopyModule`: the
  modules over the ring of the stable maps of spheres.
* `StableCohomologyTheoryOver.spaceModule`, `StableHomologyTheoryOver.spaceModule`: the modules over
  the stable cohomotopy of a `G`-space.
* `StableCohomologyTheoryOver.repShift_smul_ofSphereMap`,
  `StableHomologyTheoryOver.repShift_smul_ofSphereMap`: the products with the elements of maps of
  spheres.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePairOver AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-! ### Diagonal maps -/

/-- The suspension of the map `y ↦ 1 ∧ y` is the map `z ↦ 1 ∧ z`. -/
theorem suspendSmash_pointMap (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [DistribMulAction G D] (Y : PointedGSpace.{u} G) :
    suspendSmash D Y.smul_pt (pointMap Y) = pointMap ((suspension D).obj Y) :=
  Smash.map_ext fun d y ↦ suspendSmash_mk (θ := pointMap Y) Y.smul_pt (y := y) rfl d

theorem DegreePairOver.map_degree {A : Type*} [AddCommGroup A] (δ : 𝒜.RepGroup × ℤ →+ A)
    (P : DegreePairOver 𝒜) :
    (δ (classOf P.1.mem, 0) + P.1.n • δ (0, 1)) - (δ (classOf P.2.mem, 0) + P.2.n • δ (0, 1)) =
      δ P.degree := by
  have h1 : ∀ U : GradedRepOver 𝒜, δ (classOf U.mem, 0) + U.n • δ (0, 1) = δ U.degree := fun U ↦ by
    rw [← map_nsmul, ← _root_.map_add]
    refine congrArg δ (Prod.ext ?_ ?_)
    · change classOf U.mem + U.n • (0 : 𝒜.RepGroup) = _
      rw [nsmul_zero, add_zero]
      rfl
    · change (0 : ℤ) + U.n • (1 : ℤ) = _
      rw [nsmul_one, zero_add]
      rfl
  rw [h1, h1, ← map_sub]
  rfl

variable {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsGradedActionStable 𝒜 C) {A : Type v} [AddCommGroup A] [DecidableEq A]
  {K K₁ K₂ : PointedGSpace.{u} G} {Y Y' Y₁ Y₁' : C.FullSubcategory}

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)

/-- The homomorphism `R × ℤ → A` of the degrees, where `R` is the Grothendieck group of `𝒜`. -/
def degreeHom : 𝒜.RepGroup × ℤ →+ A := T.ρ.coprod T.ι

/-- The degrees of the homomorphisms between the sums of the groups of a cohomology theory. -/
def degreeRelation : (T.totalSuspension hC).DegreeRelation A where
  Has {X Y} k d := ∀ (a b : A) (_ : b = a - d) (x : (T.h a).obj (.op Y)), ∃ y : (T.h b).obj (.op X),
    k.unop.hom (.of (fun a ↦ (T.h a).obj (.op Y)) a x : T.Total Y) =
      .of (fun a ↦ (T.h a).obj (.op X)) b y
  ρ _ hV := T.degreeHom (classOf hV, 0)
  ι := T.degreeHom (0, 1)
  comp {X Y Z f g a b} hf hg c d hd x := by
    obtain ⟨y, hy⟩ := hg c (c - b) rfl x
    obtain ⟨z, hz⟩ := hf (c - b) d (hd.trans (by rw [add_comm, sub_sub])) y
    exact ⟨z, (congrArg f.unop.hom hy).trans hz⟩
  map f a b hb x := by
    obtain rfl : b = a := hb.trans (sub_zero a)
    exact ⟨_, T.res_of f b x⟩
  rep V hV X a b hb x := by
    obtain rfl : a = b + T.ρ (classOf hV) := by
      have h1 : T.degreeHom (classOf hV, 0) = T.ρ (classOf hV) := by
        change T.ρ (classOf hV) + T.ι 0 = _
        rw [map_zero, add_zero]
      rw [hb, h1, sub_add_cancel]
    have := T.isIso_σRep V hV b X (hC.suspension.repObj hV X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σRep V hV b X (hC.suspension.repObj hV X).property)).2 x
    exact ⟨y, (congrArg (T.repShiftIso hC hV X).inv.hom (T.repShift_of hC hV X b y).symm).trans
      ((T.repShiftIso hC hV X).hom_inv_id_apply _)⟩
  rep_inv V hV X a b hb x := by
    obtain rfl : b = a + T.ρ (classOf hV) := hb.trans ((sub_neg_eq_add _ _).trans
      (congrArg (a + ·) (by
        change T.ρ (classOf hV) + T.ι 0 = _
        rw [map_zero, add_zero])))
    refine ⟨_, Eq.trans ?_ (T.repShift_of hC hV X a x)⟩
    have h1 : inv ((T.totalSuspension hC).rep V hV X) = (T.repShiftIso hC hV X).hom.op :=
      IsIso.inv_eq_of_hom_inv_id (congrArg Quiver.Hom.op (T.repShiftIso hC hV X).hom_inv_id)
    exact congrArg (fun k ↦ k.unop.hom (.of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X)) h1
  line X a b hb x := by
    obtain rfl : a = b + T.ι 1 := by
      have h1 : T.degreeHom (0, 1) = T.ι 1 := by
        change T.ρ 0 + T.ι 1 = _
        rw [map_zero, zero_add]
      rw [hb, h1, sub_add_cancel]
    have := T.isIso_σ b X (hC.lineObj X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σ b X (hC.lineObj X).property)).2 x
    exact ⟨y, (congrArg (T.lineShiftIso hC X).inv.hom (T.lineShift_of hC X b y).symm).trans
      ((T.lineShiftIso hC X).hom_inv_id_apply _)⟩
  line_inv X a b hb x := by
    obtain rfl : b = a + T.ι 1 := hb.trans ((sub_neg_eq_add _ _).trans
      (congrArg (a + ·) (by
        change T.ρ 0 + T.ι 1 = _
        rw [map_zero, zero_add])))
    refine ⟨_, Eq.trans ?_ (T.lineShift_of hC X a x)⟩
    have h1 : inv ((T.totalSuspension hC).line X) = (T.lineShiftIso hC X).hom.op :=
      IsIso.inv_eq_of_hom_inv_id (congrArg Quiver.Hom.op (T.lineShiftIso hC X).hom_inv_id)
    exact congrArg (fun k ↦ k.unop.hom (.of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X)) h1

/-- **The product** `h^*(Y') × ω(K) → h^*(Y)` of a pointed `G`-map `θ : Y → K ∧ Y'`, as a
homomorphism in the element of `ω(K)`. -/
def capProduct (θ : SmashMap K Y.obj Y'.obj) :
    ClassSumOver 𝒜 K (pointedZeroSphere G) →+ T.Total Y' →+ T.Total Y :=
  AddMonoidHom.mk' (fun x ↦ ((T.totalSuspension hC).along
    (T.totalFunctor_isHalfExact hC.point) θ x).unop.hom) fun x y ↦ by rw [_root_.map_add]; rfl

/-- **The rule for composites**, which contains the associativity of the products. -/
theorem capProduct_comp {θ : SmashMap K Y.obj Y'.obj} {δ : SmashMap K₁ K K₂}
    {θ₁ : SmashMap K₁ Y.obj Y₁.obj} {θ₂ : SmashMap K₂ Y₁.obj Y'.obj}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSumOver 𝒜 K₂ (pointedZeroSphere G)) (y : ClassSumOver 𝒜 K₁ (pointedZeroSphere G))
    (m : T.Total Y') :
    T.capProduct hC θ (ClassSumOver.comp x (ClassSumOver.capSum δ y)) m =
      T.capProduct hC θ₁ y (T.capProduct hC θ₂ x m) :=
  congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_comp (T.totalFunctor_isHalfExact hC.point) h x y)

/-- **Naturality of the products.** -/
theorem res_capProduct {θ : SmashMap K Y.obj Y'.obj} {θ₁ : SmashMap K₁ Y₁.obj Y₁'.obj}
    {α : K ⟶ K₁} {β : Y ⟶ Y₁} {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β.hom).1 y) = Smash.mk ((map α).1 k) ((map β'.hom).1 y'))
    (x : ClassSumOver 𝒜 K₁ (pointedZeroSphere G)) (m : T.Total Y₁') :
    T.res β (T.capProduct hC θ₁ x m) =
      T.capProduct hC θ (ClassSumOver.pull α x) (T.res β' m) :=
  congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).map_along (T.totalFunctor_isHalfExact hC.point) h x)

/-- **The product with the element of a map** `f : S^U ∧ K → S^V`: if `k : S^U ∧ Y → S^V ∧ Y'` is
the map with `k(u ∧ y) = f(u ∧ l) ∧ y'` for `θ(y) = l ∧ y'`, then
`σ^U(m · f) = k^* σ^V(m)`. -/
theorem repShift_capProduct_ofMap {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    {θ : SmashMap K Y.obj Y'.obj}
    {f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞}
    {k : hC.suspension.repObj hU Y ⟶ hC.suspension.repObj hV Y'}
    (h : ∀ u y, ∃ l y', θ.1 y = Smash.mk l y' ∧
      (map k.hom).1 (Smash.mk u y) = Smash.mk (f.1 (Smash.mk u l)) y') (m : T.Total Y') :
    T.repShift hC hU Y (T.capProduct hC θ (ClassSumOver.ofMap hU hV f) m) =
      T.res k (T.repShift hC hV Y' m) := by
  let a : AddCommGrpCat.of (T.Total Y') ⟶ AddCommGrpCat.of (T.Total Y) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) θ
      (ClassSumOver.ofMap hU hV f)).unop
  have h1 : (T.repShiftIso hC hV Y').inv ≫ a =
      AddCommGrpCat.ofHom (T.res k) ≫ (T.repShiftIso hC hU Y).inv :=
    congrArg Quiver.Hom.unop ((T.totalSuspension hC).along_ofMap
      (T.totalFunctor_isHalfExact hC.point) hU hV h)
  exact congrArg (fun k ↦ k.hom m) (comp_hom_eq_hom_comp _ _ h1)

/-- **The degrees**: the product with the element of a stable map `S^U ∧ K → S^V` is a map
`h^a(Y') → h^{a + δ(V - U)}(Y)`. -/
theorem capProduct_ofPair (θ : SmashMap K Y.obj Y'.obj) (P : DegreePairOver 𝒜)
    (z : P.Classes K (pointedZeroSphere G)) (a : A) (m : (T.h a).obj (.op Y')) :
    ∃ y : (T.h (a - T.degreeHom P.degree)).obj (.op Y),
      T.capProduct hC θ (ClassSumOver.degreeClass P z)
          (.of (fun a ↦ (T.h a).obj (.op Y')) a m) =
        .of (fun a ↦ (T.h a).obj (.op Y)) _ y := by
  obtain ⟨y, hy⟩ := (T.degreeRelation hC).has_stableMap (P.cap θ z) a (a - T.degreeHom P.degree)
    (congrArg (a - ·) (map_degree T.degreeHom P).symm) m
  exact ⟨y, (congrArg (fun k ↦ k.unop.hom (.of (fun a ↦ (T.h a).obj (.op Y')) a m : T.Total Y'))
    ((T.totalSuspension hC).along_degreeClass (T.totalFunctor_isHalfExact hC.point) θ P z)).trans
      hy⟩

/-- **The products and the suspension isomorphism of the line**: `σ(m · x) = σ(m) · (-1)ⁿ x` for `x`
of degree `(b, n)`. -/
theorem lineShift_capProduct (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) (m : T.Total Y') :
    T.lineShift hC Y (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.lineObj Y) (Y' := hC.lineObj Y')
        (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ) (ClassSumOver.sign x)
          (T.lineShift hC Y' m) := by
  have h := (T.totalSuspension hC).line_along (T.totalFunctor_isHalfExact hC.point) θ
    (ClassSumOver.sign x)
  rw [ClassSumOver.sign_sign] at h
  let a : AddCommGrpCat.of (T.Total Y') ⟶ AddCommGrpCat.of (T.Total Y) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) θ x).unop
  let b : AddCommGrpCat.of (T.Total (hC.lineObj Y')) ⟶ AddCommGrpCat.of (T.Total (hC.lineObj Y)) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) (Y := hC.lineObj Y)
      (Y' := hC.lineObj Y') (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ)
        (ClassSumOver.sign x)).unop
  have h1 : (T.lineShiftIso hC Y').inv ≫ a = b ≫ (T.lineShiftIso hC Y).inv :=
    (congrArg Quiver.Hom.unop h).symm
  exact congrArg (fun k ↦ k.hom m) (comp_hom_eq_hom_comp _ _ h1)

/-- **The products commute with the suspension isomorphisms** of the complex representations. -/
theorem repShift_capProduct {W : ComplexRep G} (hW : W ∈ 𝒜) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) (m : T.Total Y') :
    T.repShift hC hW Y (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.suspension.repObj hW Y) (Y' := hC.suspension.repObj hW Y')
        (suspendSmash W Y.obj.smul_pt θ) x (T.repShift hC hW Y' m) := by
  have h := (T.totalSuspension hC).rep_along (T.totalFunctor_isHalfExact hC.point) hW θ x
  let a : AddCommGrpCat.of (T.Total Y') ⟶ AddCommGrpCat.of (T.Total Y) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) θ x).unop
  let b : AddCommGrpCat.of (T.Total (hC.suspension.repObj hW Y')) ⟶
      AddCommGrpCat.of (T.Total (hC.suspension.repObj hW Y)) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point)
      (Y := hC.suspension.repObj hW Y) (Y' := hC.suspension.repObj hW Y')
        (suspendSmash W Y.obj.smul_pt θ) x).unop
  have h1 : (T.repShiftIso hC hW Y').inv ≫ a = b ≫ (T.repShiftIso hC hW Y).inv :=
    (congrArg Quiver.Hom.unop h).symm
  exact congrArg (fun k ↦ k.hom m) (comp_hom_eq_hom_comp _ _ h1)

/-! ### The module over the stable maps of spheres -/

/-- The action of the ring of the stable maps of spheres on `⨁ h^a(X)`, from the right. -/
def cohomotopyAction (X : C.FullSubcategory) :
    (CohomotopyRingOver 𝒜)ᵐᵒᵖ →+* AddMonoid.End (T.Total X) where
  toFun x := T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj) x.unop
  map_zero' := map_zero (T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj))
  map_add' x y := _root_.map_add (T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj))
    x.unop y.unop
  map_one' := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_pointMap_one (T.totalFunctor_isHalfExact hC.point) (Y := X))
  map_mul' x y := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_pointMap_mul (T.totalFunctor_isHalfExact hC.point) (Y := X)
      y.unop x.unop)

/-- **The sum of the groups `h^a(X)` is a right module over the graded ring of the stable maps of
spheres**, for each stable equivariant cohomology theory `h` over the class `𝒜`. -/
@[implicit_reducible]
def cohomotopyModule (X : C.FullSubcategory) : Module (CohomotopyRingOver 𝒜)ᵐᵒᵖ (T.Total X) :=
  Module.compHom _ (T.cohomotopyAction hC X)

theorem cohomotopyModule_smul (X : C.FullSubcategory) (r : (CohomotopyRingOver 𝒜)ᵐᵒᵖ)
    (x : T.Total X) : (T.cohomotopyModule hC X).smul r x =
      T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj) r.unop x := rfl

/-- The induced maps are linear. -/
theorem res_smul {X Y : C.FullSubcategory} (f : X ⟶ Y) (r : (CohomotopyRingOver 𝒜)ᵐᵒᵖ)
    (y : T.Total Y) :
    T.res f ((T.cohomotopyModule hC Y).smul r y) =
      (T.cohomotopyModule hC X).smul r (T.res f y) :=
  congrArg (fun k ↦ k.unop.hom y) ((T.totalSuspension hC).map_along_pointMap
    (T.totalFunctor_isHalfExact hC.point) f r.unop)

/-- The suspension isomorphisms of the complex representations are linear. -/
theorem repShift_smul {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory)
    (r : (CohomotopyRingOver 𝒜)ᵐᵒᵖ) (x : T.Total X) :
    T.repShift hC hV X ((T.cohomotopyModule hC X).smul r x) =
      (T.cohomotopyModule hC (hC.suspension.repObj hV X)).smul r (T.repShift hC hV X x) := by
  refine (T.repShift_capProduct hC hV _ r.unop x).trans ?_
  rw [suspendSmash_pointMap]
  rfl

/-- **The module structure over the stable cohomotopy of a point and the suspension isomorphism of
the line**: `σ(x · r) = σ(x) · (-1)ⁿ r` for `r` of degree `(b, n)`. -/
theorem lineShift_smul_sign (X : C.FullSubcategory) (r : CohomotopyRingOver 𝒜) (x : T.Total X) :
    T.lineShift hC X ((T.cohomotopyModule hC X).smul (.op r) x) =
      (T.cohomotopyModule hC (hC.lineObj X)).smul (.op (CohomotopyRingOver.sign r))
        (T.lineShift hC X x) := by
  refine (T.lineShift_capProduct hC _ r x).trans ?_
  rw [suspendSmash_pointMap]
  rfl

/-- **The product with the element of a stable map `S^U → S^V`** maps `h^a(X)` to
`h^{a + δ(V - U)}(X)`. -/
theorem smul_ofPair (P : DegreePairOver 𝒜) (z : CohomotopyRingOver.Maps P) (X : C.FullSubcategory)
    (a : A) (x : (T.h a).obj (.op X)) :
    ∃ y : (T.h (a - T.degreeHom P.degree)).obj (.op X),
      (T.cohomotopyModule hC X).smul (.op (CohomotopyRingOver.ofPair P z))
        (.of (fun a ↦ (T.h a).obj (.op X)) a x) = .of (fun a ↦ (T.h a).obj (.op X)) _ y :=
  T.capProduct_ofPair hC (Y := X) (Y' := X) (pointMap X.obj) P z a x

/-- **The degrees of the action**: `h^a(X) · ω_b ⊆ h^{a - δ(b)}(X)`. -/
theorem smul_ofDegree (b : 𝒜.RepGroup × ℤ) (z : CohomotopyRingOver.Maps (StableOver.pairOf b))
    (X : C.FullSubcategory) (a : A) (x : (T.h a).obj (.op X)) :
    ∃ y : (T.h (a - T.degreeHom b)).obj (.op X),
      (T.cohomotopyModule hC X).smul (.op (CohomotopyRingOver.ofDegree b z))
        (.of (fun a ↦ (T.h a).obj (.op X)) a x) = .of (fun a ↦ (T.h a).obj (.op X)) _ y := by
  have h := T.smul_ofPair hC (StableOver.pairOf b) z X a x
  rwa [CohomotopyRingOver.ofPair_pairOf, StableOver.degree_pairOf] at h

section SphereMaps

variable {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)

/-- **The product with the element of a map `f : S^V → S^W`** corresponds under the suspension
isomorphisms to the map induced by `f ∧ id`. -/
theorem repShift_smul_ofSphereMap (f : SphereMap V W) (X : C.FullSubcategory) (x : T.Total X) :
    T.repShift hC hV X ((T.cohomotopyModule hC X).smul
        (.op (CohomotopyRingOver.ofSphereMap hV hW f)) x) =
      T.res (hC.sphereHom hV hW f X) (T.repShift hC hW X x) := by
  let k : AddCommGrpCat.of (T.Total X) ⟶ AddCommGrpCat.of (T.Total X) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) (Y := X) (Y' := X)
      (pointMap X.obj) (CohomotopyRingOver.ofSphereMap hV hW f)).unop
  have h1 : (T.repShiftIso hC hW X).inv ≫ k = AddCommGrpCat.ofHom
      (T.res (hC.sphereHom hV hW f X)) ≫ (T.repShiftIso hC hV X).inv :=
    congrArg Quiver.Hom.unop ((T.totalSuspension hC).along_ofSphereMap
      (T.totalFunctor_isHalfExact hC.point) hV hW f X)
  exact congrArg (fun k ↦ k.hom x) (comp_hom_eq_hom_comp _ _ h1)

end SphereMaps

/-! ### The module over the stable cohomotopy of a space -/

variable {X X' : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X']
  [MulAction G X']

/-- The action of the ring `ω(X)` on `⨁ h^a(Y)` for a diagonal map `Y → X⁺ ∧ Y`. -/
def spaceAction (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    (SpaceCohomotopyOver 𝒜 X)ᵐᵒᵖ →+* AddMonoid.End (T.Total Y) where
  toFun x := T.capProduct hC Δ.toMap x.unop
  map_zero' := map_zero (T.capProduct hC Δ.toMap)
  map_add' x y := _root_.map_add (T.capProduct hC Δ.toMap) x.unop y.unop
  map_one' := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_one (T.totalFunctor_isHalfExact hC.point) Δ)
  map_mul' x y := AddMonoidHom.ext fun m ↦ T.capProduct_comp hC Δ.assoc y.unop x.unop m

/-- **The right module** `⨁ h^a(Y)` **over the stable cohomotopy ring of `X`** for a diagonal map
`Y → X⁺ ∧ Y`. For `Y = X⁺` this is the module `h^*(X)`, for the mapping cone of a pair `(X, A)` the
module `h^*(X, A)`. -/
@[implicit_reducible]
def spaceModule (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    Module (SpaceCohomotopyOver 𝒜 X)ᵐᵒᵖ (T.Total Y) := Module.compHom _ (T.spaceAction hC Δ)

theorem spaceModule_smul (Δ : DiagonalMap (addBasepoint X) Y.obj)
    (x : (SpaceCohomotopyOver 𝒜 X)ᵐᵒᵖ) (m : T.Total Y) :
    (T.spaceModule hC Δ).smul x m = T.capProduct hC Δ.toMap x.unop m := rfl

/-- **The induced maps** are linear along the restriction of the rings. -/
theorem res_spaceModule_smul {Δ : DiagonalMap (addBasepoint X) Y.obj}
    {Δ' : DiagonalMap (addBasepoint X') Y'.obj} {f : EquivariantMap G X X'} {β : Y ⟶ Y'}
    (h : Δ.Compatible Δ' (plusHom f) β.hom) (x : SpaceCohomotopyOver 𝒜 X') (m : T.Total Y') :
    T.res β ((T.spaceModule hC Δ').smul (.op x) m) =
      (T.spaceModule hC Δ).smul (.op (SpaceCohomotopyOver.restrict f x)) (T.res β m) :=
  T.res_capProduct hC (fun y ↦ let ⟨k, h1, h2⟩ := h y; ⟨k, y, h1, h2⟩) x m

/-- The induced maps are linear over the ring of `X`, for spaces with diagonal maps to `X⁺`. -/
theorem res_spaceModule_smul_id {Δ : DiagonalMap (addBasepoint X) Y.obj}
    {Δ' : DiagonalMap (addBasepoint X) Y'.obj} {β : Y ⟶ Y'}
    (h : Δ.Compatible Δ' (𝟙 _) β.hom) (x : (SpaceCohomotopyOver 𝒜 X)ᵐᵒᵖ) (m : T.Total Y') :
    T.res β ((T.spaceModule hC Δ').smul x m) = (T.spaceModule hC Δ).smul x (T.res β m) :=
  (T.res_capProduct hC (fun y ↦ let ⟨k, h1, h2⟩ := h y; ⟨k, y, h1, h2⟩) x.unop m).trans
    (congrArg (fun z ↦ T.capProduct hC Δ.toMap z (T.res β m)) (ClassSumOver.pull_id x.unop))

/-- **Agreement with the module structure over the stable cohomotopy of a point.** -/
theorem spaceModule_ofPoint (Δ : DiagonalMap (addBasepoint X) Y.obj) (r : CohomotopyRingOver 𝒜)
    (m : T.Total Y) :
    (T.spaceModule hC Δ).smul (.op (SpaceCohomotopyOver.ofPoint 𝒜 X r)) m =
      (T.cohomotopyModule hC Y).smul (.op r) m :=
  congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_ofPoint (T.totalFunctor_isHalfExact hC.point) Δ r)

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A)

/-- The homomorphism `R × ℤ → A` of the degrees, where `R` is the Grothendieck group of `𝒜`. -/
def degreeHom : 𝒜.RepGroup × ℤ →+ A := T.ρ.coprod T.ι

/-- The degrees of the homomorphisms between the sums of the groups of a homology theory. -/
def degreeRelation : (T.totalSuspension hC).DegreeRelation A where
  Has {X Y} k d := ∀ (a b : A) (_ : b = a + d) (x : (T.h a).obj X), ∃ y : (T.h b).obj Y,
    k.hom (.of (fun a ↦ (T.h a).obj X) a x : T.Total X) = .of (fun a ↦ (T.h a).obj Y) b y
  ρ _ hV := T.degreeHom (classOf hV, 0)
  ι := T.degreeHom (0, 1)
  comp {X Y Z f g a b} hf hg c d hd x := by
    obtain ⟨y, hy⟩ := hf c (c + a) rfl x
    obtain ⟨z, hz⟩ := hg (c + a) d (hd.trans (add_assoc _ _ _).symm) y
    exact ⟨z, (congrArg g.hom hy).trans hz⟩
  map f a b hb x := by
    obtain rfl : b = a := hb.trans (add_zero a)
    exact ⟨_, T.push_of f b x⟩
  rep V hV X a b hb x := by
    obtain rfl : b = a + T.ρ (classOf hV) := hb.trans (congrArg (a + ·) (by
      change T.ρ (classOf hV) + T.ι 0 = _
      rw [map_zero, add_zero]))
    exact ⟨_, T.repShift_of hC hV X a x⟩
  rep_inv V hV X a b hb x := by
    obtain rfl : a = b + T.ρ (classOf hV) := by
      have h1 : T.degreeHom (classOf hV, 0) = T.ρ (classOf hV) := by
        change T.ρ (classOf hV) + T.ι 0 = _
        rw [map_zero, add_zero]
      rw [hb, h1, neg_add_cancel_right]
    have := T.isIso_σRep V hV b X (hC.suspension.repObj hV X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σRep V hV b X (hC.suspension.repObj hV X).property)).2 x
    refine ⟨y, ?_⟩
    have h2 := (T.totalSuspension hC).isIso_rep V hV X
    exact (congrArg (inv ((T.totalSuspension hC).rep V hV X)).hom
      (T.repShift_of hC hV X b y).symm).trans
        (congrArg (fun k ↦ k.hom (.of (fun a ↦ (T.h a).obj X) b y : T.Total X))
          (IsIso.hom_inv_id ((T.totalSuspension hC).rep V hV X)))
  line X a b hb x := by
    obtain rfl : b = a + T.ι 1 := hb.trans (congrArg (a + ·) (by
      change T.ρ 0 + T.ι 1 = _
      rw [map_zero, zero_add]))
    exact ⟨_, T.lineShift_of hC X a x⟩
  line_inv X a b hb x := by
    obtain rfl : a = b + T.ι 1 := by
      have h1 : T.degreeHom (0, 1) = T.ι 1 := by
        change T.ρ 0 + T.ι 1 = _
        rw [map_zero, zero_add]
      rw [hb, h1, neg_add_cancel_right]
    have := T.isIso_σ b X (hC.lineObj X).property
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (T.σ b X (hC.lineObj X).property)).2 x
    refine ⟨y, ?_⟩
    have h2 := (T.totalSuspension hC).isIso_line X
    exact (congrArg (inv ((T.totalSuspension hC).line X)).hom
      (T.lineShift_of hC X b y).symm).trans
        (congrArg (fun k ↦ k.hom (.of (fun a ↦ (T.h a).obj X) b y : T.Total X))
          (IsIso.hom_inv_id ((T.totalSuspension hC).line X)))

/-- **The cap product** `ω(K) × h_*(Y) → h_*(Y')` of a pointed `G`-map `θ : Y → K ∧ Y'`. -/
def capProduct (θ : SmashMap K Y.obj Y'.obj) :
    ClassSumOver 𝒜 K (pointedZeroSphere G) →+ T.Total Y →+ T.Total Y' :=
  AddMonoidHom.mk' (fun x ↦ ((T.totalSuspension hC).along
    (T.totalFunctor_isHalfExact hC.point) θ x).hom) fun x y ↦ by rw [_root_.map_add]; rfl

/-- **The rule for composites**, which contains the associativity of the products. -/
theorem capProduct_comp {θ : SmashMap K Y.obj Y'.obj} {δ : SmashMap K₁ K K₂}
    {θ₁ : SmashMap K₁ Y.obj Y₁.obj} {θ₂ : SmashMap K₂ Y₁.obj Y'.obj}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSumOver 𝒜 K₂ (pointedZeroSphere G)) (y : ClassSumOver 𝒜 K₁ (pointedZeroSphere G))
    (m : T.Total Y) :
    T.capProduct hC θ (ClassSumOver.comp x (ClassSumOver.capSum δ y)) m =
      T.capProduct hC θ₂ x (T.capProduct hC θ₁ y m) :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_comp (T.totalFunctor_isHalfExact hC.point) h x y)

/-- **Naturality of the cap products**: the projection formula. -/
theorem capProduct_push {θ : SmashMap K Y.obj Y'.obj} {θ₁ : SmashMap K₁ Y₁.obj Y₁'.obj}
    {α : K ⟶ K₁} {β : Y ⟶ Y₁} {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β.hom).1 y) = Smash.mk ((map α).1 k) ((map β'.hom).1 y'))
    (x : ClassSumOver 𝒜 K₁ (pointedZeroSphere G)) (m : T.Total Y) :
    T.capProduct hC θ₁ x (T.push β m) =
      T.push β' (T.capProduct hC θ (ClassSumOver.pull α x) m) :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).map_along (T.totalFunctor_isHalfExact hC.point) h x)

/-- **The cap product with the element of a map** `f : S^U ∧ K → S^V`: if `k : S^U ∧ Y → S^V ∧ Y'`
is the map with `k(u ∧ y) = f(u ∧ l) ∧ y'` for `θ(y) = l ∧ y'`, then `σ^V(f · m) = k_* σ^U(m)`. -/
theorem repShift_capProduct_ofMap {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    {θ : SmashMap K Y.obj Y'.obj}
    {f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞}
    {k : hC.suspension.repObj hU Y ⟶ hC.suspension.repObj hV Y'}
    (h : ∀ u y, ∃ l y', θ.1 y = Smash.mk l y' ∧
      (map k.hom).1 (Smash.mk u y) = Smash.mk (f.1 (Smash.mk u l)) y') (m : T.Total Y) :
    T.repShift hC hV Y' (T.capProduct hC θ (ClassSumOver.ofMap hU hV f) m) =
      T.push k (T.repShift hC hU Y m) :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_ofMap (T.totalFunctor_isHalfExact hC.point) hU hV h)

/-- **The degrees**: the product with the element of a stable map `S^U ∧ K → S^V` is a map
`h_a(Y) → h_{a + δ(U - V)}(Y')`. -/
theorem capProduct_ofPair (θ : SmashMap K Y.obj Y'.obj) (P : DegreePairOver 𝒜)
    (z : P.Classes K (pointedZeroSphere G)) (a : A) (m : (T.h a).obj Y) :
    ∃ y : (T.h (a + T.degreeHom P.degree)).obj Y',
      T.capProduct hC θ (ClassSumOver.degreeClass P z) (.of (fun a ↦ (T.h a).obj Y) a m) =
        .of (fun a ↦ (T.h a).obj Y') _ y := by
  obtain ⟨y, hy⟩ := (T.degreeRelation hC).has_stableMap (P.cap θ z) a (a + T.degreeHom P.degree)
    (congrArg (a + ·) (map_degree T.degreeHom P).symm) m
  exact ⟨y, (congrArg (fun k ↦ k.hom (.of (fun a ↦ (T.h a).obj Y) a m : T.Total Y))
    ((T.totalSuspension hC).along_degreeClass (T.totalFunctor_isHalfExact hC.point) θ P z)).trans
      hy⟩

/-- **The cap products and the suspension isomorphism of the line**: `σ(x · m) = (-1)ⁿ x · σ(m)` for
`x` of degree `(b, n)`. -/
theorem lineShift_capProduct (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) (m : T.Total Y) :
    T.lineShift hC Y' (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.lineObj Y) (Y' := hC.lineObj Y')
        (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ) (ClassSumOver.sign x)
          (T.lineShift hC Y m) := by
  have h := (T.totalSuspension hC).line_along (T.totalFunctor_isHalfExact hC.point) θ
    (ClassSumOver.sign x)
  rw [ClassSumOver.sign_sign] at h
  exact congrArg (fun k ↦ k.hom m) h.symm

/-- **The cap products commute with the suspension isomorphisms** of the complex representations. -/
theorem repShift_capProduct {W : ComplexRep G} (hW : W ∈ 𝒜) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) (m : T.Total Y) :
    T.repShift hC hW Y' (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.suspension.repObj hW Y) (Y' := hC.suspension.repObj hW Y')
        (suspendSmash W Y.obj.smul_pt θ) x (T.repShift hC hW Y m) :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).rep_along (T.totalFunctor_isHalfExact hC.point) hW θ x).symm

/-! ### The module over the stable maps of spheres -/

/-- The action of the ring of the stable maps of spheres on `⨁ h_a(X)`. -/
def cohomotopyAction (X : C.FullSubcategory) :
    CohomotopyRingOver 𝒜 →+* AddMonoid.End (T.Total X) where
  toFun x := T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj) x
  map_zero' := map_zero (T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj))
  map_add' x y := _root_.map_add (T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj)) x y
  map_one' := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_pointMap_one (T.totalFunctor_isHalfExact hC.point) (Y := X))
  map_mul' x y := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_pointMap_mul (T.totalFunctor_isHalfExact hC.point) (Y := X) x y)

/-- **The sum of the groups `h_a(X)` is a module over the graded ring of the stable maps of
spheres**, for each stable equivariant homology theory `h` over the class `𝒜`. -/
@[implicit_reducible]
def cohomotopyModule (X : C.FullSubcategory) : Module (CohomotopyRingOver 𝒜) (T.Total X) :=
  Module.compHom _ (T.cohomotopyAction hC X)

theorem cohomotopyModule_smul (X : C.FullSubcategory) (r : CohomotopyRingOver 𝒜)
    (x : T.Total X) : (T.cohomotopyModule hC X).smul r x =
      T.capProduct hC (Y := X) (Y' := X) (pointMap X.obj) r x := rfl

/-- The induced maps are linear. -/
theorem push_smul {X Y : C.FullSubcategory} (f : X ⟶ Y) (r : CohomotopyRingOver 𝒜)
    (x : T.Total X) :
    T.push f ((T.cohomotopyModule hC X).smul r x) =
      (T.cohomotopyModule hC Y).smul r (T.push f x) :=
  congrArg (fun k ↦ k.hom x) ((T.totalSuspension hC).map_along_pointMap
    (T.totalFunctor_isHalfExact hC.point) f r).symm

/-- The suspension isomorphisms of the complex representations are linear. -/
theorem repShift_smul {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory)
    (r : CohomotopyRingOver 𝒜) (x : T.Total X) :
    T.repShift hC hV X ((T.cohomotopyModule hC X).smul r x) =
      (T.cohomotopyModule hC (hC.suspension.repObj hV X)).smul r (T.repShift hC hV X x) := by
  refine (T.repShift_capProduct hC hV _ r x).trans ?_
  rw [suspendSmash_pointMap]
  rfl

/-- **The module structure over the stable homotopy of spheres and the suspension isomorphism of the
line**: `σ(r · x) = (-1)ⁿ r · σ(x)` for `r` of degree `(b, n)`. -/
theorem lineShift_smul_sign (X : C.FullSubcategory) (r : CohomotopyRingOver 𝒜) (x : T.Total X) :
    T.lineShift hC X ((T.cohomotopyModule hC X).smul r x) =
      (T.cohomotopyModule hC (hC.lineObj X)).smul (CohomotopyRingOver.sign r)
        (T.lineShift hC X x) := by
  refine (T.lineShift_capProduct hC _ r x).trans ?_
  rw [suspendSmash_pointMap]
  rfl

/-- **The product with the element of a stable map `S^U → S^V`** maps `h_a(X)` to
`h_{a + δ(U - V)}(X)`. -/
theorem smul_ofPair (P : DegreePairOver 𝒜) (z : CohomotopyRingOver.Maps P) (X : C.FullSubcategory)
    (a : A) (x : (T.h a).obj X) :
    ∃ y : (T.h (a + T.degreeHom P.degree)).obj X,
      (T.cohomotopyModule hC X).smul (CohomotopyRingOver.ofPair P z)
        (.of (fun a ↦ (T.h a).obj X) a x) = .of (fun a ↦ (T.h a).obj X) _ y :=
  T.capProduct_ofPair hC (Y := X) (Y' := X) (pointMap X.obj) P z a x

/-- **The degrees of the action**: `ω_b · h_a(X) ⊆ h_{a + δ(b)}(X)`. -/
theorem smul_ofDegree (b : 𝒜.RepGroup × ℤ) (z : CohomotopyRingOver.Maps (StableOver.pairOf b))
    (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X) :
    ∃ y : (T.h (a + T.degreeHom b)).obj X,
      (T.cohomotopyModule hC X).smul (CohomotopyRingOver.ofDegree b z)
        (.of (fun a ↦ (T.h a).obj X) a x) = .of (fun a ↦ (T.h a).obj X) _ y := by
  have h := T.smul_ofPair hC (StableOver.pairOf b) z X a x
  rwa [CohomotopyRingOver.ofPair_pairOf, StableOver.degree_pairOf] at h

section SphereMaps

variable {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)

/-- **The product with the element of a map `f : S^V → S^W`** corresponds under the suspension
isomorphisms to the map induced by `f ∧ id`. -/
theorem repShift_smul_ofSphereMap (f : SphereMap V W) (X : C.FullSubcategory) (x : T.Total X) :
    T.repShift hC hW X ((T.cohomotopyModule hC X).smul
        (CohomotopyRingOver.ofSphereMap hV hW f) x) =
      T.push (hC.sphereHom hV hW f X) (T.repShift hC hV X x) :=
  congrArg (fun k ↦ k.hom x) ((T.totalSuspension hC).along_ofSphereMap
    (T.totalFunctor_isHalfExact hC.point) hV hW f X)

end SphereMaps

/-! ### The module over the stable cohomotopy of a space -/

variable {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The action of the ring `ω(X)` on `⨁ h_a(Y)` for a diagonal map `Y → X⁺ ∧ Y`. -/
def spaceAction (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    SpaceCohomotopyOver 𝒜 X →+* AddMonoid.End (T.Total Y) where
  toFun x := T.capProduct hC Δ.toMap x
  map_zero' := map_zero (T.capProduct hC Δ.toMap)
  map_add' x y := _root_.map_add (T.capProduct hC Δ.toMap) x y
  map_one' := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_one (T.totalFunctor_isHalfExact hC.point) Δ)
  map_mul' x y := AddMonoidHom.ext fun m ↦ T.capProduct_comp hC Δ.assoc x y m

/-- **The left module** `⨁ h_a(Y)` **over the stable cohomotopy ring of `X`** for a diagonal map
`Y → X⁺ ∧ Y`, given by the cap products. -/
@[implicit_reducible]
def spaceModule (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    Module (SpaceCohomotopyOver 𝒜 X) (T.Total Y) := Module.compHom _ (T.spaceAction hC Δ)

theorem spaceModule_smul (Δ : DiagonalMap (addBasepoint X) Y.obj) (x : SpaceCohomotopyOver 𝒜 X)
    (m : T.Total Y) : (T.spaceModule hC Δ).smul x m = T.capProduct hC Δ.toMap x m := rfl

/-- **The projection formula** for a map which is compatible with the diagonal maps to `X⁺`: it is
linear over the ring of `X`. -/
theorem push_spaceModule_smul {Δ : DiagonalMap (addBasepoint X) Y.obj}
    {Δ' : DiagonalMap (addBasepoint X) Y'.obj} {β : Y ⟶ Y'} (h : Δ.Compatible Δ' (𝟙 _) β.hom)
    (x : SpaceCohomotopyOver 𝒜 X) (m : T.Total Y) :
    (T.spaceModule hC Δ').smul x (T.push β m) = T.push β ((T.spaceModule hC Δ).smul x m) :=
  (T.capProduct_push hC (fun y ↦ let ⟨k, h1, h2⟩ := h y; ⟨k, y, h1, h2⟩) x m).trans
    (congrArg (fun z ↦ T.push β (T.capProduct hC Δ.toMap z m)) (ClassSumOver.pull_id x))

/-- **Agreement with the module structure over the stable cohomotopy of a point.** -/
theorem spaceModule_ofPoint (Δ : DiagonalMap (addBasepoint X) Y.obj) (r : CohomotopyRingOver 𝒜)
    (m : T.Total Y) :
    (T.spaceModule hC Δ).smul (SpaceCohomotopyOver.ofPoint 𝒜 X r) m =
      (T.cohomotopyModule hC Y).smul r m :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_ofPoint (T.totalFunctor_isHalfExact hC.point) Δ r)

end StableHomologyTheoryOver

end TopComb
