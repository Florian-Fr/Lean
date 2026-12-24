module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.PairDiagonals
public import TopComb.EquivariantHomotopy.CohomotopyModules.ActionDegrees

/-!
# Equivariant theories as modules over the stable cohomotopy of a space

Let `h` be a stable equivariant cohomology theory for a finite group `G`, let `X` be a `G`-space and
let `ω(X)` be the graded ring of the stable cohomotopy of `X`. A pointed `G`-map `θ : Y → K ∧ Y'`
defines a product `h(Y') × ω(K) → h(Y)`. In particular a diagonal map `Y → X⁺ ∧ Y` makes the sum of
the groups `h^a(Y)` a right module over `ω(X)`. For `Y = X⁺` this is the module `h(X)` over `ω(X)`,
and for the mapping cone or the quotient of a pair `(X, A)` the module `h(X, A)` over `ω(X)`. The
restriction of the module structure to the stable cohomotopy of a point is the structure of
`StableCohomologyTheory.cohomotopyModule`. For a homology theory one obtains the cap products
`ω(K) × h(Y) → h(Y')` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3,
p. 193–194).

* `SuspensionFunctor.along`: the values of a functor on the stable maps `Y → Y'` along `θ`.
* `StableCohomologyTheory.capProduct`, `StableHomologyTheory.capProduct`: the products.
* `StableCohomologyTheory.spaceModule`, `StableHomologyTheory.spaceModule`: the modules.
* `StableCohomologyTheory.capProduct_ofPair`: the degrees.
* `StableCohomologyTheory.susp_capProduct_ofMap`: the product with the element of a map
  `f : S^U ∧ K → S^V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G]

/-! ### The element of a map `S^U ∧ K → S^V` -/

section Maps

variable {K : PointedGSpace.{u} G} {U V : ComplexRep G}

/-- The map `S^V → S^V ∧ S⁰`, `v ↦ v ∧ 1`. -/
def smashOne (V : ComplexRep G) : PointedEquivariantMap G (OnePoint V)
    (RepSuspension G V (ZeroSphere.fix.{u} G)) ∞ Smash.base :=
  ⟨⟨⟨fun v ↦ Smash.mk v (Sum.inl PUnit.unit),
    Collapse.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩, fun _ _ ↦ rfl⟩,
      Smash.mk_left _⟩

/-- The stable map of a pointed `G`-map `f : S^U ∧ K → S^V`. -/
def stableOfMap (f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base
    ∞) : Classes K (pointedZeroSphere G) ((⟨U, 0⟩, ⟨V, 0⟩) : DegreePair G) :=
  StableClasses.classOfMap _ _
    ((smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) (markSphere V)).comp
      ((smashOne V).comp (f.comp (smashLeft onePoint_smul_infty onePoint_smul_infty K.smul_pt
        (unmarkSphere U)))))

/-- **The element of the stable cohomotopy of a pointed `G`-map** `f : S^U ∧ K → S^V`, for complex
representations `U` and `V`. -/
def ClassSum.ofMap [Finite G] (f : PointedEquivariantMap G (RepSuspension G U K.smul_pt)
    (OnePoint V) Smash.base ∞) : ClassSum K (pointedZeroSphere G) :=
  degreeClass (⟨U, 0⟩, ⟨V, 0⟩) (stableOfMap f)

/-- **The map** `S^U ∧ K → S^V ∧ K`, `u ∧ k ↦ f(u ∧ k) ∧ k`, of a map `f : S^U ∧ K → S^V`. -/
def graphMap (f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞) :
    (suspension U).obj K ⟶ (suspension V).obj K :=
  Smash.desc onePoint_smul_infty K.smul_pt Smash.smul_base
    (fun u k ↦ Smash.mk (f.1 (Smash.mk u k)) k)
    (Collapse.continuous_mk.comp
      ((f.1.continuous.comp Collapse.continuous_mk).prodMk continuous_snd))
    (fun g u k ↦ congrArg (Smash.mk · (g • k)) (f.1.map_smul g (Smash.mk u k)))
    (fun k ↦ (congrArg (Smash.mk · k) ((congrArg f.1 (Smash.mk_left k)).trans f.2)).trans
      (Smash.mk_left k))
    fun _ ↦ Smash.mk_right _

theorem graphMap_mk (f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V)
    Smash.base ∞) (u : OnePoint U) (k : K) :
    (map (graphMap f)).1 (Smash.mk u k) = Smash.mk (f.1 (Smash.mk u k)) k := rfl

end Maps

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]

namespace SuspensionFunctor

variable {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
  {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctor hC F) (hF : IsHalfExact F)
  {K K₁ K₂ : PointedGSpace.{u} G} {Y Y' Y₁ Y₁' : C.FullSubcategory}

/-- **The homomorphism** `⨁ ω_a(K; S⁰) → Hom(F(Y), F(Y'))` of a pointed `G`-map
`θ : Y → K ∧ Y'`. -/
def along (θ : SmashMap K Y.obj Y'.obj) :
    ClassSum K (pointedZeroSphere G) →+ (F.obj Y ⟶ F.obj Y') :=
  (S.total hF).comp (ClassSum.capSum θ)

theorem along_degreeClass (θ : SmashMap K Y.obj Y'.obj) (P : DegreePair G)
    (z : P.Classes K (pointedZeroSphere G)) :
    S.along hF θ (degreeClass P z) = S.stableMap (P.cap θ z) :=
  (congrArg (S.total hF) (ClassSum.capSum_degreeClass θ P z)).trans (S.total_degreeClass hF P _)

/-- **The rule for composites**, which contains the associativity of the products. -/
theorem along_comp {θ : SmashMap K Y.obj Y'.obj} {δ : SmashMap K₁ K K₂}
    {θ₁ : SmashMap K₁ Y.obj Y₁.obj} {θ₂ : SmashMap K₂ Y₁.obj Y'.obj}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSum K₂ (pointedZeroSphere G)) (y : ClassSum K₁ (pointedZeroSphere G)) :
    S.along hF θ (ClassSum.comp x (ClassSum.capSum δ y)) =
      S.along hF θ₁ y ≫ S.along hF θ₂ x :=
  (congrArg (S.total hF) (ClassSum.capSum_comp h x y)).trans (S.total_comp hF _ _)

/-- **Naturality.** -/
theorem map_along {θ : SmashMap K Y.obj Y'.obj} {θ₁ : SmashMap K₁ Y₁.obj Y₁'.obj} {α : K ⟶ K₁}
    {β : Y ⟶ Y₁} {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β.hom).1 y) = Smash.mk ((map α).1 k) ((map β'.hom).1 y'))
    (x : ClassSum K₁ (pointedZeroSphere G)) :
    F.map β ≫ S.along hF θ₁ x = S.along hF θ (ClassSum.pull α x) ≫ F.map β' :=
  (S.total_pull hF β _).symm.trans ((congrArg (S.total hF) (ClassSum.pull_capSum h x)).trans
    (S.total_push hF β' _))

/-- Along the map `y ↦ 1 ∧ y` one obtains the action of the stable maps of spheres. -/
theorem along_pointMap (r : CohomotopyRing G) :
    S.along hF (pointMap Y.obj) r = S.action hF Y r := by
  induction r using CohomotopyRing.induction_on with
  | of P z =>
    refine (S.along_degreeClass hF (pointMap Y.obj) P z).trans ?_
    rw [ClassSum.cap_pointMap, action_ofPair]
    rfl
  | add x y h h' =>
    exact (map_add (S.along hF (pointMap Y.obj)) x y).trans
      ((congrArg₂ (· + ·) h h').trans (map_add (S.action hF Y) x y).symm)

variable {X : Type u} [TopologicalSpace X] [MulAction G X]
  (Δ : DiagonalMap (addBasepoint X) Y.obj)

/-- **Agreement with the action of the stable cohomotopy of a point.** -/
theorem along_ofPoint (r : CohomotopyRing G) :
    S.along hF Δ.toMap (SpaceCohomotopy.ofPoint G X r) = S.action hF Y r :=
  (congrArg (S.total hF) (ClassSum.capSum_pull_counit Δ r)).trans (S.along_pointMap hF r)

theorem along_mul (x y : SpaceCohomotopy G X) :
    S.along hF Δ.toMap (x * y) = S.along hF Δ.toMap y ≫ S.along hF Δ.toMap x :=
  S.along_comp hF Δ.assoc x y

theorem along_one : S.along hF Δ.toMap (1 : SpaceCohomotopy G X) = 𝟙 _ :=
  (congrArg (S.total hF) (SpaceCohomotopy.along_one Δ)).trans (S.total_id hF)

/-- **The value on the element of a map** `f : S^U ∧ K → S^V`: if `k : S^U ∧ Y → S^V ∧ Y'` is the
map with `k(u ∧ y) = f(u ∧ k) ∧ y'` for `θ(y) = k ∧ y'`, then the value corresponds to the map
induced by `k` under the suspension isomorphisms. -/
theorem along_ofMap {U V : ComplexRep G} {θ : SmashMap K Y.obj Y'.obj}
    {f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞}
    {k : hC.suspension.obj U Y ⟶ hC.suspension.obj V Y'}
    (h : ∀ u y, ∃ l y', θ.1 y = Smash.mk l y' ∧
      (map k.hom).1 (Smash.mk u y) = Smash.mk (f.1 (Smash.mk u l)) y') :
    S.along hF θ (ClassSum.ofMap f) ≫ S.rep V Y' = S.rep U Y ≫ F.map k := by
  let P : DegreePair G := (⟨U, 0⟩, ⟨V, 0⟩)
  rw [← cancel_mono (F.map (hC.repRelabelHom V Y'))]
  let k' : hC.sph ⟨U, 0⟩ Y ⟶ hC.sph ⟨V, 0⟩ Y' := ObjectProperty.homMk
    ((smashLeft onePoint_smul_infty onePoint_smul_infty Y'.obj.smul_pt (markSphere V)).comp
      ((map k.hom).comp (smashLeft onePoint_smul_infty onePoint_smul_infty Y.obj.smul_pt
        (unmarkSphere U))))
  have h1 : P.cap θ (stableOfMap f) =
      StableClasses.classOfMap _ _ (map k'.hom) := by
    refine StableClasses.cap_classOfMap Y.obj.smul_pt fun u y ↦ ?_
    obtain ⟨l, y', h1, h2⟩ := h ((unmarkSphere U).1 u) y
    exact ⟨l, y', _, h1, rfl, congrArg (smashLeft onePoint_smul_infty onePoint_smul_infty
      Y'.obj.smul_pt (markSphere V)).1 h2⟩
  have h2 : S.along hF θ (ClassSum.ofMap f) ≫ S.sph ⟨V, 0⟩ Y' = S.sph ⟨U, 0⟩ Y ≫ F.map k' :=
    (congrArg (· ≫ S.sph ⟨V, 0⟩ Y') ((S.along_degreeClass hF θ P _).trans
      (congrArg S.stableMap h1))).trans (S.stableMap_classOfMap (P := P) k')
  rw [sph_zero, sph_zero] at h2
  refine (Category.assoc _ _ _).trans (h2.trans ?_)
  rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
  refine congrArg (S.rep U Y ≫ F.map ·) (ObjectProperty.hom_ext _ (smash_ext fun u y ↦ ?_))
  exact congrArg (fun z ↦ (smashLeft onePoint_smul_infty onePoint_smul_infty Y'.obj.smul_pt
    (markSphere V)).1 ((map k.hom).1 (Smash.mk z y))) (unmarkSphere_markSphere U u)

omit [Finite G] [Preadditive 𝒟] in
/-- **The map of a stable map `S^U ∧ Y → S^V ∧ Y'` has the degree `U - V`.** -/
theorem DegreeRelation.has_stableMap {S : SuspensionFunctor hC F} {A : Type*} [AddCommGroup A]
    (H : S.DegreeRelation A) {P : DegreePair G} (z : P.Classes Y.obj Y'.obj) :
    H.Has (S.stableMap z) (H.deg P.1 - H.deg P.2) := by
  obtain ⟨M, c, hc⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.obj M.rep (hC.sph P.1 Y) ⟶ hC.suspension.obj M.rep (hC.sph P.2 Y') :=
    ObjectProperty.homMk f
  have h1 : S.extension.onStable (hC.sph P.1 Y) (hC.sph P.2 Y') z =
      S.rep M.rep _ ≫ F.map k ≫ inv (S.rep M.rep _) :=
    (congrArg _ hc.symm).trans (S.extension.onStable_mk M.rep k)
  have h2 := H.comp (H.has_sph P.1 Y) (H.comp (H.comp (H.rep M.rep (hC.sph P.1 Y))
    (H.comp (H.map k) (H.rep_inv M.rep (hC.sph P.2 Y')))) (H.has_inv_sph P.2 Y'))
  have h3 : H.deg P.1 + (H.ρ M.rep + (0 + -H.ρ M.rep) + -H.deg P.2) = H.deg P.1 - H.deg P.2 := by
    abel
  rw [h3] at h2
  refine (congrArg (H.Has · _) ?_).mpr h2
  exact congrArg (fun k ↦ S.sph P.1 Y ≫ k ≫ inv (S.sph P.2 Y')) h1

end SuspensionFunctor

/-! ### Theories -/

section Theories

variable (hC : IsTransferStable C) {A : Type v} [AddCommGroup A] [DecidableEq A]
  {K K₁ K₂ : PointedGSpace.{u} G} {Y Y' Y₁ Y₁' : C.FullSubcategory}

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

/-- **The product** `h^*(Y') × ω(K) → h^*(Y)` of a pointed `G`-map `θ : Y → K ∧ Y'`, as a
homomorphism in the element of `ω(K)`. -/
def capProduct (θ : SmashMap K Y.obj Y'.obj) :
    ClassSum K (pointedZeroSphere G) →+ T.Total Y' →+ T.Total Y :=
  AddMonoidHom.mk' (fun x ↦ ((T.totalSuspension hC).along
    (T.totalFunctor_isHalfExact hC.point) θ x).unop.hom) fun x y ↦ by rw [map_add]; rfl

/-- **The rule for composites**, which contains the associativity of the products. -/
theorem capProduct_comp {θ : SmashMap K Y.obj Y'.obj} {δ : SmashMap K₁ K K₂}
    {θ₁ : SmashMap K₁ Y.obj Y₁.obj} {θ₂ : SmashMap K₂ Y₁.obj Y'.obj}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSum K₂ (pointedZeroSphere G)) (y : ClassSum K₁ (pointedZeroSphere G))
    (m : T.Total Y') :
    T.capProduct hC θ (ClassSum.comp x (ClassSum.capSum δ y)) m =
      T.capProduct hC θ₁ y (T.capProduct hC θ₂ x m) :=
  congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_comp (T.totalFunctor_isHalfExact hC.point) h x y)

/-- **Naturality of the products.** -/
theorem res_capProduct {θ : SmashMap K Y.obj Y'.obj} {θ₁ : SmashMap K₁ Y₁.obj Y₁'.obj}
    {α : K ⟶ K₁} {β : Y ⟶ Y₁} {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β.hom).1 y) = Smash.mk ((map α).1 k) ((map β'.hom).1 y'))
    (x : ClassSum K₁ (pointedZeroSphere G)) (m : T.Total Y₁') :
    T.res β (T.capProduct hC θ₁ x m) = T.capProduct hC θ (ClassSum.pull α x) (T.res β' m) :=
  congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).map_along (T.totalFunctor_isHalfExact hC.point) h x)

/-- **The product with the element of a map** `f : S^U ∧ K → S^V`: if `k : S^U ∧ Y → S^V ∧ Y'` is
the map with `k(u ∧ y) = f(u ∧ l) ∧ y'` for `θ(y) = l ∧ y'`, then
`σ^U(m · f) = k^* σ^V(m)`. -/
theorem susp_capProduct_ofMap {U V : ComplexRep G} {θ : SmashMap K Y.obj Y'.obj}
    {f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞}
    {k : hC.suspension.obj U Y ⟶ hC.suspension.obj V Y'}
    (h : ∀ u y, ∃ l y', θ.1 y = Smash.mk l y' ∧
      (map k.hom).1 (Smash.mk u y) = Smash.mk (f.1 (Smash.mk u l)) y') (m : T.Total Y') :
    T.susp hC.suspension U Y (T.capProduct hC θ (ClassSum.ofMap f) m) =
      T.res k (T.susp hC.suspension V Y' m) := by
  let a : AddCommGrpCat.of (T.Total Y') ⟶ AddCommGrpCat.of (T.Total Y) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) θ (ClassSum.ofMap f)).unop
  have h1 : (T.suspIso hC V Y').inv ≫ a = AddCommGrpCat.ofHom (T.res k) ≫ (T.suspIso hC U Y).inv :=
    congrArg Quiver.Hom.unop ((T.totalSuspension hC).along_ofMap
      (T.totalFunctor_isHalfExact hC.point) h)
  exact congrArg (fun k ↦ k.hom m) (comp_hom_eq_hom_comp _ _ h1)

/-- **The degrees**: the product with the element of a stable map `S^U ∧ K → S^V` is a map
`h^a(Y') → h^{a + δ(V - U)}(Y)`. -/
theorem capProduct_ofPair (θ : SmashMap K Y.obj Y'.obj) (P : DegreePair G)
    (z : P.Classes K (pointedZeroSphere G)) (a : A) (m : (T.h a).obj (.op Y')) :
    ∃ y : (T.h (a - T.degreeHom P.degree)).obj (.op Y),
      T.capProduct hC θ (degreeClass P z) (.of (fun a ↦ (T.h a).obj (.op Y')) a m) =
        .of (fun a ↦ (T.h a).obj (.op Y)) _ y := by
  obtain ⟨y, hy⟩ := (T.degreeRelation hC).has_stableMap (P.cap θ z) a (a - T.degreeHom P.degree)
    (congrArg (a - ·) (degree_sub_eq T.degreeHom P).symm) m
  exact ⟨y, (congrArg (fun k ↦ k.unop.hom (.of (fun a ↦ (T.h a).obj (.op Y')) a m : T.Total Y'))
    ((T.totalSuspension hC).along_degreeClass (T.totalFunctor_isHalfExact hC.point) θ P z)).trans
      hy⟩

variable {X X' : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X']
  [MulAction G X']

/-- The action of the ring `ω(X)` on `⨁ h^a(Y)` for a diagonal map `Y → X⁺ ∧ Y`. -/
def spaceAction (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    (SpaceCohomotopy G X)ᵐᵒᵖ →+* AddMonoid.End (T.Total Y) where
  toFun x := T.capProduct hC Δ.toMap x.unop
  map_zero' := map_zero (T.capProduct hC Δ.toMap)
  map_add' x y := map_add (T.capProduct hC Δ.toMap) x.unop y.unop
  map_one' := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_one (T.totalFunctor_isHalfExact hC.point) Δ)
  map_mul' x y := AddMonoidHom.ext fun m ↦ T.capProduct_comp hC Δ.assoc y.unop x.unop m

/-- **The right module** `⨁ h^a(Y)` **over the stable cohomotopy ring of `X`** for a diagonal map
`Y → X⁺ ∧ Y`. For `Y = X⁺` this is the module `h^*(X)`, for the mapping cone of a pair `(X, A)` the
module `h^*(X, A)`. -/
@[implicit_reducible]
def spaceModule (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    Module (SpaceCohomotopy G X)ᵐᵒᵖ (T.Total Y) := Module.compHom _ (T.spaceAction hC Δ)

theorem spaceModule_smul (Δ : DiagonalMap (addBasepoint X) Y.obj) (x : (SpaceCohomotopy G X)ᵐᵒᵖ)
    (m : T.Total Y) :
    (T.spaceModule hC Δ).smul x m = T.capProduct hC Δ.toMap x.unop m := rfl

/-- **The induced maps** are linear along the restriction of the rings. -/
theorem res_spaceModule_smul {Δ : DiagonalMap (addBasepoint X) Y.obj}
    {Δ' : DiagonalMap (addBasepoint X') Y'.obj} {f : EquivariantMap G X X'} {β : Y ⟶ Y'}
    (h : Δ.Compatible Δ' (plusHom f) β.hom) (x : SpaceCohomotopy G X') (m : T.Total Y') :
    T.res β ((T.spaceModule hC Δ').smul (.op x) m) =
      (T.spaceModule hC Δ).smul (.op (SpaceCohomotopy.restrict f x)) (T.res β m) :=
  T.res_capProduct hC (fun y ↦ let ⟨k, h1, h2⟩ := h y; ⟨k, y, h1, h2⟩) x m

/-- The induced maps are linear over the ring of `X`, for spaces with diagonal maps to `X⁺`. -/
theorem res_spaceModule_smul_id {Δ : DiagonalMap (addBasepoint X) Y.obj}
    {Δ' : DiagonalMap (addBasepoint X) Y'.obj} {β : Y ⟶ Y'}
    (h : Δ.Compatible Δ' (𝟙 _) β.hom) (x : (SpaceCohomotopy G X)ᵐᵒᵖ) (m : T.Total Y') :
    T.res β ((T.spaceModule hC Δ').smul x m) = (T.spaceModule hC Δ).smul x (T.res β m) :=
  (T.res_capProduct hC (fun y ↦ let ⟨k, h1, h2⟩ := h y; ⟨k, y, h1, h2⟩) x.unop m).trans
    (congrArg (fun z ↦ T.capProduct hC Δ.toMap z (T.res β m)) (ClassSum.pull_id x.unop))

/-- **Agreement with the module structure over the stable cohomotopy of a point.** -/
theorem spaceModule_ofPoint (Δ : DiagonalMap (addBasepoint X) Y.obj) (r : CohomotopyRing G)
    (m : T.Total Y) :
    (T.spaceModule hC Δ).smul (.op (SpaceCohomotopy.ofPoint G X r)) m =
      (T.cohomotopyModule hC Y).smul (.op r) m :=
  congrArg (fun k ↦ k.unop.hom m)
    ((T.totalSuspension hC).along_ofPoint (T.totalFunctor_isHalfExact hC.point) Δ r)

end StableCohomologyTheory

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

/-- **The cap product** `ω(K) × h_*(Y) → h_*(Y')` of a pointed `G`-map `θ : Y → K ∧ Y'`. -/
def capProduct (θ : SmashMap K Y.obj Y'.obj) :
    ClassSum K (pointedZeroSphere G) →+ T.Total Y →+ T.Total Y' :=
  AddMonoidHom.mk' (fun x ↦ ((T.totalSuspension hC).along
    (T.totalFunctor_isHalfExact hC.point) θ x).hom) fun x y ↦ by rw [map_add]; rfl

/-- **The rule for composites**, which contains the associativity of the products. -/
theorem capProduct_comp {θ : SmashMap K Y.obj Y'.obj} {δ : SmashMap K₁ K K₂}
    {θ₁ : SmashMap K₁ Y.obj Y₁.obj} {θ₂ : SmashMap K₂ Y₁.obj Y'.obj}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSum K₂ (pointedZeroSphere G)) (y : ClassSum K₁ (pointedZeroSphere G))
    (m : T.Total Y) :
    T.capProduct hC θ (ClassSum.comp x (ClassSum.capSum δ y)) m =
      T.capProduct hC θ₂ x (T.capProduct hC θ₁ y m) :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_comp (T.totalFunctor_isHalfExact hC.point) h x y)

/-- **Naturality of the cap products**: the projection formula. -/
theorem capProduct_push {θ : SmashMap K Y.obj Y'.obj} {θ₁ : SmashMap K₁ Y₁.obj Y₁'.obj}
    {α : K ⟶ K₁} {β : Y ⟶ Y₁} {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β.hom).1 y) = Smash.mk ((map α).1 k) ((map β'.hom).1 y'))
    (x : ClassSum K₁ (pointedZeroSphere G)) (m : T.Total Y) :
    T.capProduct hC θ₁ x (T.push β m) = T.push β' (T.capProduct hC θ (ClassSum.pull α x) m) :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).map_along (T.totalFunctor_isHalfExact hC.point) h x)

/-- **The degrees**: the product with the element of a stable map `S^U ∧ K → S^V` is a map
`h_a(Y) → h_{a + δ(U - V)}(Y')`. -/
theorem capProduct_ofPair (θ : SmashMap K Y.obj Y'.obj) (P : DegreePair G)
    (z : P.Classes K (pointedZeroSphere G)) (a : A) (m : (T.h a).obj Y) :
    ∃ y : (T.h (a + T.degreeHom P.degree)).obj Y',
      T.capProduct hC θ (degreeClass P z) (.of (fun a ↦ (T.h a).obj Y) a m) =
        .of (fun a ↦ (T.h a).obj Y') _ y := by
  obtain ⟨y, hy⟩ := (T.degreeRelation hC).has_stableMap (P.cap θ z) a (a + T.degreeHom P.degree)
    (congrArg (a + ·) (degree_sub_eq T.degreeHom P).symm) m
  exact ⟨y, (congrArg (fun k ↦ k.hom (.of (fun a ↦ (T.h a).obj Y) a m : T.Total Y))
    ((T.totalSuspension hC).along_degreeClass (T.totalFunctor_isHalfExact hC.point) θ P z)).trans
      hy⟩

variable {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The action of the ring `ω(X)` on `⨁ h_a(Y)` for a diagonal map `Y → X⁺ ∧ Y`. -/
def spaceAction (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    SpaceCohomotopy G X →+* AddMonoid.End (T.Total Y) where
  toFun x := T.capProduct hC Δ.toMap x
  map_zero' := map_zero (T.capProduct hC Δ.toMap)
  map_add' x y := map_add (T.capProduct hC Δ.toMap) x y
  map_one' := AddMonoidHom.ext fun m ↦ congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_one (T.totalFunctor_isHalfExact hC.point) Δ)
  map_mul' x y := AddMonoidHom.ext fun m ↦ T.capProduct_comp hC Δ.assoc x y m

/-- **The left module** `⨁ h_a(Y)` **over the stable cohomotopy ring of `X`** for a diagonal map
`Y → X⁺ ∧ Y`, given by the cap products. -/
@[implicit_reducible]
def spaceModule (Δ : DiagonalMap (addBasepoint X) Y.obj) :
    Module (SpaceCohomotopy G X) (T.Total Y) := Module.compHom _ (T.spaceAction hC Δ)

theorem spaceModule_smul (Δ : DiagonalMap (addBasepoint X) Y.obj) (x : SpaceCohomotopy G X)
    (m : T.Total Y) : (T.spaceModule hC Δ).smul x m = T.capProduct hC Δ.toMap x m := rfl

/-- **Agreement with the module structure over the stable cohomotopy of a point.** -/
theorem spaceModule_ofPoint (Δ : DiagonalMap (addBasepoint X) Y.obj) (r : CohomotopyRing G)
    (m : T.Total Y) :
    (T.spaceModule hC Δ).smul (SpaceCohomotopy.ofPoint G X r) m =
      (T.cohomotopyModule hC Y).smul r m :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).along_ofPoint (T.totalFunctor_isHalfExact hC.point) Δ r)

end StableHomologyTheory

end Theories

end TopComb
