module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.LineSign
public import TopComb.EquivariantHomotopy.StableCohomotopy.PairCohomologyMackeyStructure

/-!
# The products with stable cohomotopy and the suspension isomorphisms

Let `h` be a stable equivariant cohomology theory for a finite group `G`. The products with the
stable cohomotopy of a `G`-space commute with the suspension isomorphisms of the complex
representations. For the suspension isomorphism `σ : h^a(Y) ≅ h^{a+1}(S¹ ∧ Y)` of the line and an
element `x` of degree `(b, n) ∈ R(G) × ℤ` one has `σ(m x) = (-1)ⁿ σ(m) x`. This holds in particular
for the elements of the stable cohomotopy of a point. It gives the compatibility of the products
with the boundary homomorphism `h^a(A) → h^{a+1}(X, A)` of a pair, with the same sign
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `ClassSum.sign`: the involution `(-1)ⁿ` on the elements of degree `(b, n)`; it is compatible with
  composition, `ClassSum.sign_comp`, and gives the automorphisms `SpaceCohomotopy.sign` and
  `CohomotopyRing.sign` of the rings.
* `SuspensionFunctor.line_along`, `SuspensionFunctor.rep_along`, `SuspensionFunctor.line_action`.
* `StableCohomologyTheory.lineShift_capProduct`, `StableCohomologyTheory.susp_capProduct`,
  `StableCohomologyTheory.lineShift_smul_sign`, `StableCohomologyTheory.pairDelta_smul`.
* `StableHomologyTheory.lineSusp_capProduct`, `StableHomologyTheory.lineSusp_smul_sign`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair GTopPair

variable {G : Type u} [Group G]

/-- The sign `(-1)ⁿ` of the degree `(a, n) ∈ R(G) × ℤ` of a pair. -/
def DegreePair.sign (P : DegreePair G) : ℤ := (Int.negOnePow P.degree.2 : ℤˣ)

theorem DegreePair.sign_eq (P : DegreePair G) : P.sign = (-1) ^ (P.1.n + P.2.n) := by
  have h1 : P.degree.2 = ((P.1.n + P.2.n : ℕ) : ℤ) - 2 * (P.2.n : ℤ) := by
    change (P.1.n : ℤ) - (P.2.n : ℤ) = _
    push_cast
    ring
  rw [DegreePair.sign, h1, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one,
    Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

theorem DegreePair.sign_mul_self (P : DegreePair G) : P.sign * P.sign = 1 := by
  rw [DegreePair.sign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-! ### The involution -/

namespace ClassSum

variable [Finite G] {X X' Y Y' Z K : PointedGSpace.{u} G}

/-- **The involution** of `⨁ ω_a(X; Y)` with the value `(-1)ⁿ x` on the elements `x` of the degree
`(a, n) ∈ R(G) × ℤ`. -/
def sign : ClassSum X Y →+ ClassSum X Y :=
  lift fun a ↦ (pairOf (G := G) a).sign • degreeClass (pairOf a)

theorem sign_degreeClass (P : DegreePair G) (z : P.Classes X Y) :
    sign (degreeClass P z) = P.sign • degreeClass P z :=
  lift_degreeClass (fun P : DegreePair G ↦ P.sign • degreeClass (K := X) (X := Y) P)
    (fun h z ↦ congrArg₂ (· • ·)
      (congrArg (fun d : repRing ℂ G × ℤ ↦ ((Int.negOnePow d.2 : ℤˣ) : ℤ)) h.symm)
      (degreeClass_transition h z)) P z

theorem sign_sign (x : ClassSum X Y) : sign (sign x) = x := by
  induction x using induction_on with
  | of P z => rw [sign_degreeClass, map_zsmul, sign_degreeClass, smul_smul, P.sign_mul_self,
      one_smul]
  | add x y h h' => simp only [map_add, h, h']

/-- **The involution is multiplicative.** -/
theorem sign_comp (x : ClassSum Y Z) (y : ClassSum X Y) :
    sign (comp x y) = comp (sign x) (sign y) := by
  induction x, y using induction₂ with
  | of A B D w z =>
    have h1 : DegreePair.sign (A, D) = DegreePair.sign (B, D) * DegreePair.sign (A, B) := by
      have h2 : DegreePair.degree (A, D) = DegreePair.degree (B, D) + DegreePair.degree (A, B) :=
        ((add_comm _ _).trans (sub_add_sub_cancel A.degree B.degree D.degree)).symm
      rw [DegreePair.sign, h2, Prod.snd_add, Int.negOnePow_add, Units.val_mul]
      rfl
    rw [comp_degreeClass, sign_degreeClass, sign_degreeClass, sign_degreeClass, map_zsmul,
      map_zsmul, AddMonoidHom.smul_apply, comp_degreeClass, smul_smul, h1, mul_comm]
  | add_left x x' y h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add_right x y y' h h' => simp only [map_add, h, h']

theorem sign_pull (f : X' ⟶ X) (x : ClassSum X Y) : sign (pull f x) = pull f (sign x) := by
  induction x using induction_on with
  | of P z => rw [pull_degreeClass, sign_degreeClass, sign_degreeClass, map_zsmul, pull_degreeClass]
  | add x y h h' => simp only [map_add, h, h']

theorem sign_id : sign (ClassSum.id X) = ClassSum.id X := by
  refine (sign_degreeClass _ _).trans ?_
  have h1 : DegreePair.sign ((.zero G, .zero G) : DegreePair G) = 1 := by
    rw [DegreePair.sign_eq]
    rfl
  rw [h1, one_smul]
  rfl

theorem sign_capSum (θ : SmashMap K Y Y') (x : ClassSum K (pointedZeroSphere G)) :
    sign (capSum θ x) = capSum θ (sign x) := by
  induction x using induction_on with
  | of P z => rw [capSum_degreeClass, sign_degreeClass, sign_degreeClass, map_zsmul,
      capSum_degreeClass]
  | add x y h h' => simp only [map_add, h, h']

end ClassSum

/-- **The automorphism** of the stable cohomotopy ring of a space with the value `(-1)ⁿ x` on the
elements `x` of the degree `(a, n) ∈ R(G) × ℤ`. -/
def SpaceCohomotopy.sign [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X] :
    SpaceCohomotopy G X →+* SpaceCohomotopy G X where
  __ := (ClassSum.sign : SpaceCohomotopy G X →+ SpaceCohomotopy G X)
  map_one' := (ClassSum.sign_pull _ _).trans (congrArg _ ClassSum.sign_id)
  map_mul' x y := (ClassSum.sign_comp x _).trans (congrArg (ClassSum.comp (ClassSum.sign x))
    (ClassSum.sign_capSum _ y))

theorem SpaceCohomotopy.sign_ofPair [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
    (P : DegreePair G) (z : SpaceCohomotopy.Maps X P) :
    SpaceCohomotopy.sign (SpaceCohomotopy.ofPair P z) = P.sign • SpaceCohomotopy.ofPair P z :=
  ClassSum.sign_degreeClass P z

/-- **The automorphism** of the stable cohomotopy ring of a point with the value `(-1)ⁿ x` on the
elements `x` of the degree `(a, n) ∈ R(G) × ℤ`. -/
def CohomotopyRing.sign [Finite G] : CohomotopyRing G →+* CohomotopyRing G where
  __ := (ClassSum.sign : ClassSum (pointedZeroSphere G) (pointedZeroSphere G) →+ _)
  map_one' := ClassSum.sign_id
  map_mul' x y := (congrArg _ (ClassSum.comp_eq_mul x y).symm).trans
    ((ClassSum.sign_comp _ _).trans (ClassSum.comp_eq_mul _ _))

theorem CohomotopyRing.sign_ofPair [Finite G] (P : DegreePair G) (z : CohomotopyRing.Maps P) :
    CohomotopyRing.sign (CohomotopyRing.ofPair P z) = P.sign • CohomotopyRing.ofPair P z :=
  ClassSum.sign_degreeClass P z

theorem CohomotopyRing.sign_ofDegree [Finite G] (b : repRing ℂ G × ℤ)
    (z : CohomotopyRing.Maps (pairOf b)) : CohomotopyRing.sign (CohomotopyRing.ofDegree b z) =
      ((Int.negOnePow b.2 : ℤˣ) : ℤ) • CohomotopyRing.ofDegree b z := by
  rw [← CohomotopyRing.ofPair_pairOf, sign_ofPair, DegreePair.sign, degree_pairOf]

/-! ### The suspension isomorphisms and the values of a functor -/

namespace SuspensionFunctor

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
  {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctor hC F) (hF : IsHalfExact F)
  {K : PointedGSpace.{u} G} {Y Y' : C.FullSubcategory}

/-- **The products and the suspension isomorphism of the line**, with the sign `(-1)ⁿ` for the
elements of degree `(a, n)`. -/
theorem line_along (θ : SmashMap K Y.obj Y'.obj) (x : ClassSum K (pointedZeroSphere G)) :
    S.line Y ≫ S.along hF (Y := hC.lineObj Y) (Y' := hC.lineObj Y')
        (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ) x =
      S.along hF θ (ClassSum.sign x) ≫ S.line Y' := by
  induction x using ClassSum.induction_on with
  | of P z =>
    refine (congrArg (S.line Y ≫ ·) (S.along_degreeClass hF (Y := hC.lineObj Y)
      (Y' := hC.lineObj Y') _ P z)).trans ?_
    rw [ClassSum.sign_degreeClass, map_zsmul, along_degreeClass, P.sign_eq, Preadditive.zsmul_comp]
    exact S.line_stableMap hF (P.cap θ z) _
      (StableClasses.map_twistMap_cap (TrivialRep G 1) Y.obj.smul_pt θ z)
  | add x y h h' => simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']

/-- The products and the suspension isomorphism of `V ⊕ ℝ⁰`. -/
theorem sph_along (W : ComplexRep G) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSum K (pointedZeroSphere G)) :
    S.sph ⟨W, 0⟩ Y ≫ S.along hF (Y := hC.sph ⟨W, 0⟩ Y) (Y' := hC.sph ⟨W, 0⟩ Y')
        (suspendSmash (GradedRep.Space ⟨W, 0⟩) Y.obj.smul_pt θ) x =
      S.along hF θ x ≫ S.sph ⟨W, 0⟩ Y' := by
  induction x using ClassSum.induction_on with
  | of P z =>
    refine (congrArg (S.sph ⟨W, 0⟩ Y ≫ ·) (S.along_degreeClass hF (Y := hC.sph ⟨W, 0⟩ Y)
      (Y' := hC.sph ⟨W, 0⟩ Y') _ P z)).trans ?_
    rw [along_degreeClass]
    let B : GradedRep G := ⟨W, 0⟩
    let t : ∀ (A : GradedRep G) (X : C.FullSubcategory),
        hC.sph A (hC.sph B X) ⟶ hC.sph B (hC.sph A X) := fun A X ↦
      ObjectProperty.homMk (twist A.Space B.Space X.obj)
    let w' : P.Classes (hC.sph B Y).obj (hC.sph B Y').obj :=
      P.cap (suspendSmash B.Space Y.obj.smul_pt θ) z
    have h1 := S.stableMap_comp_sph w'
    have h2 := S.stableMap_comp_sph (P.cap θ z)
    have h3 := S.sph_onStable_suspend B (X := hC.sph P.1 Y) (Y := hC.sph P.2 Y') (P.cap θ z)
    have h4 : S.extension.onStable (hC.sph P.1 (hC.sph B Y)) (hC.sph P.2 (hC.sph B Y')) w' ≫
        F.map (t P.2 Y') = F.map (t P.1 Y) ≫ S.extension.onStable (hC.sph B (hC.sph P.1 Y))
          (hC.sph B (hC.sph P.2 Y')) (StableClasses.suspend B.Space (P.cap θ z)) := by
      have h5 := S.extension.onStable_map (𝟙 (hC.sph P.1 (hC.sph B Y))) (t P.2 Y') w'
      have h6 := S.extension.onStable_map (t P.1 Y) (𝟙 (hC.sph B (hC.sph P.2 Y')))
        (StableClasses.suspend B.Space (P.cap θ z))
      rw [F.map_id, Category.id_comp] at h5
      rw [F.map_id, Category.comp_id] at h6
      refine h5.symm.trans (Eq.trans (congrArg _ ?_) h6)
      exact StableClasses.map_twistMap_cap B.Space Y.obj.smul_pt θ z
    have hi : IsIso (t P.2 Y') := ⟨ObjectProperty.homMk (twist B.Space P.2.Space Y'.obj),
      ObjectProperty.hom_ext _ (twist_twist Y'.obj), ObjectProperty.hom_ext _ (twist_twist Y'.obj)⟩
    rw [← cancel_mono (S.sph P.2 (hC.sph B Y')), ← cancel_mono (F.map (t P.2 Y'))]
    have h7 := zsmul_exchange (c₁ := 1) (c₂ := 1) h1 h2 h3 h4
      (by rw [one_smul]; exact (S.sph_sph_twist P.1 W Y).symm)
      (by rw [one_smul]; exact (S.sph_sph_twist P.2 W Y').symm)
    rwa [one_smul, one_smul] at h7
  | add x y h h' => simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']

/-- **The products commute with the suspension isomorphisms** of the complex representations. -/
theorem rep_along (W : ComplexRep G) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSum K (pointedZeroSphere G)) :
    S.rep W Y ≫ S.along hF (Y := hC.suspension.obj W Y) (Y' := hC.suspension.obj W Y')
        (suspendSmash W Y.obj.smul_pt θ) x = S.along hF θ x ≫ S.rep W Y' := by
  have h1 := S.map_along hF (θ := suspendSmash W Y.obj.smul_pt θ)
    (θ₁ := suspendSmash (GradedRep.Space ⟨W, 0⟩) Y.obj.smul_pt θ) (α := 𝟙 K)
    (β := hC.repRelabelHom W Y) (β' := hC.repRelabelHom W Y') (fun y ↦ ?_) x
  · rw [ClassSum.pull_id] at h1
    have h2 := S.sph_along hF W θ x
    rw [sph_zero, sph_zero, Category.assoc, h1] at h2
    rw [← cancel_mono (F.map (hC.repRelabelHom W Y')), Category.assoc, Category.assoc, h2]
  · induction y using Smash.mk_induction with
    | h d y =>
      obtain ⟨k, y', h⟩ := exists_smash_eq (θ.1 y)
      refine ⟨k, Smash.mk d y', suspendSmash_mk Y.obj.smul_pt h d, ?_⟩
      have h2 := relabel_mk _ (repMarking W).map_smul Y.obj d y
      have h3 := relabel_mk _ (repMarking W).map_smul Y'.obj d y'
      exact (congrArg _ h2).trans ((suspendSmash_mk Y.obj.smul_pt h _).trans
        (congrArg (Smash.mk k) h3.symm))

/-- **The action of the stable cohomotopy ring of a point and the suspension isomorphism of the
line**, with the sign `(-1)ⁿ` for the elements of degree `(a, n)`. -/
theorem line_action (X : C.FullSubcategory) (r : CohomotopyRing G) :
    S.line X ≫ S.action hF (hC.lineObj X) r =
      S.action hF X (CohomotopyRing.sign r) ≫ S.line X := by
  induction r using CohomotopyRing.induction_on with
  | of P z =>
    rw [CohomotopyRing.sign_ofPair, map_zsmul, action_ofPair, action_ofPair, P.sign_eq,
      Preadditive.zsmul_comp]
    exact S.line_stableMap hF (P.smashWith X.obj z) _
      (StableClasses.map_twistMap_smashSpace (TrivialRep G 1) X.obj.smul_pt z)
  | add x y h h' => simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']

end SuspensionFunctor

/-! ### Theories -/

section Theories

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsTransferStable C) {A : Type v} [AddCommGroup A] [DecidableEq A]
  {K : PointedGSpace.{u} G} {Y Y' : C.FullSubcategory}

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

/-- **The products and the suspension isomorphism of the line**: `σ(m · x) = σ(m) · (-1)ⁿ x` for `x`
of degree `(b, n)`. -/
theorem lineShift_capProduct (θ : SmashMap K Y.obj Y'.obj) (x : ClassSum K (pointedZeroSphere G))
    (m : T.Total Y') : T.lineShift hC Y (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.lineObj Y) (Y' := hC.lineObj Y')
        (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ) (ClassSum.sign x)
          (T.lineShift hC Y' m) := by
  have h := (T.totalSuspension hC).line_along (T.totalFunctor_isHalfExact hC.point) θ
    (ClassSum.sign x)
  rw [ClassSum.sign_sign] at h
  let a : AddCommGrpCat.of (T.Total Y') ⟶ AddCommGrpCat.of (T.Total Y) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) θ x).unop
  let b : AddCommGrpCat.of (T.Total (hC.lineObj Y')) ⟶ AddCommGrpCat.of (T.Total (hC.lineObj Y)) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) (Y := hC.lineObj Y)
      (Y' := hC.lineObj Y') (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ)
        (ClassSum.sign x)).unop
  have h1 : (T.lineShiftIso hC Y').inv ≫ a = b ≫ (T.lineShiftIso hC Y).inv :=
    (congrArg Quiver.Hom.unop h).symm
  exact congrArg (fun k ↦ k.hom m) (comp_hom_eq_hom_comp _ _ h1)

/-- **The products commute with the suspension isomorphisms** of the complex representations. -/
theorem susp_capProduct (W : ComplexRep G) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSum K (pointedZeroSphere G)) (m : T.Total Y') :
    T.susp hC.suspension W Y (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.suspension.obj W Y) (Y' := hC.suspension.obj W Y')
        (suspendSmash W Y.obj.smul_pt θ) x (T.susp hC.suspension W Y' m) := by
  have h := (T.totalSuspension hC).rep_along (T.totalFunctor_isHalfExact hC.point) W θ x
  let a : AddCommGrpCat.of (T.Total Y') ⟶ AddCommGrpCat.of (T.Total Y) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point) θ x).unop
  let b : AddCommGrpCat.of (T.Total (hC.suspension.obj W Y')) ⟶
      AddCommGrpCat.of (T.Total (hC.suspension.obj W Y)) :=
    ((T.totalSuspension hC).along (T.totalFunctor_isHalfExact hC.point)
      (Y := hC.suspension.obj W Y) (Y' := hC.suspension.obj W Y')
        (suspendSmash W Y.obj.smul_pt θ) x).unop
  have h1 : (T.suspIso hC W Y').inv ≫ a = b ≫ (T.suspIso hC W Y).inv :=
    (congrArg Quiver.Hom.unop h).symm
  exact congrArg (fun k ↦ k.hom m) (comp_hom_eq_hom_comp _ _ h1)

/-- **The module structure over the stable cohomotopy of a point and the suspension isomorphism of
the line**: `σ(x · r) = σ(x) · (-1)ⁿ r` for `r` of degree `(b, n)`. -/
theorem lineShift_smul_sign (X : C.FullSubcategory) (r : CohomotopyRing G) (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC (hC.lineObj X)
    T.lineShift hC X (MulOpposite.op r • x) =
      MulOpposite.op (CohomotopyRing.sign r) • T.lineShift hC X x := by
  have h := (T.totalSuspension hC).line_action (T.totalFunctor_isHalfExact hC.point) X
    (CohomotopyRing.sign r)
  have hr : CohomotopyRing.sign (CohomotopyRing.sign r) = r := ClassSum.sign_sign _
  rw [hr] at h
  let a : AddCommGrpCat.of (T.Total X) ⟶ AddCommGrpCat.of (T.Total X) :=
    ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) X r).unop
  let b : AddCommGrpCat.of (T.Total (hC.lineObj X)) ⟶ AddCommGrpCat.of (T.Total (hC.lineObj X)) :=
    ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) (hC.lineObj X)
      (CohomotopyRing.sign r)).unop
  have h1 : (T.lineShiftIso hC X).inv ≫ a = b ≫ (T.lineShiftIso hC X).inv :=
    (congrArg Quiver.Hom.unop h).symm
  exact congrArg (fun k ↦ k.hom x) (comp_hom_eq_hom_comp _ _ h1)

/-- The homomorphism `⨁ h^a(A) → ⨁ h^a(X, A)` of a pair with the values of `δ`. -/
def pairDelta {P : GTopPair G} (hP : IsPairIn C P) :
    T.Total (pairSubObj hP) →+ T.Total (pairObj hC hP) :=
  (T.res (pairCollapse hC hP)).comp (T.lineShift hC (pairSubObj hP))

omit [C.IsClosedUnderIsomorphisms] in
theorem pairDelta_of {P : GTopPair G} (hP : IsPairIn C P) (a : A)
    (x : (T.h a).obj (.op (pairSubObj hP))) :
    T.pairDelta hC hP (.of (fun a ↦ (T.h a).obj (.op (pairSubObj hP))) a x) =
      .of (fun a ↦ (T.h a).obj (.op (pairObj hC hP))) (a + T.ι 1) (T.coboundaryOfPair hC hP a x) :=
  (congrArg (T.res _) (T.lineShift_of hC _ a x)).trans (T.res_of _ _ _)

/-- **The products and the boundary homomorphism of a pair**: `δ(m · x|_A) = δ(m) · (-1)ⁿ x` for `x`
of degree `(b, n)` in the stable cohomotopy of `X`. -/
theorem pairDelta_smul {P : GTopPair G} (hP : IsPairIn C P) (x : SpaceCohomotopy G P.carrier)
    (m : T.Total (pairSubObj hP)) :
    T.pairDelta hC hP ((T.spaceModule hC (Y := pairSubObj hP) P.subDiagonal).smul (.op x) m) =
      (T.spaceModule hC (Y := pairObj hC hP) P.coneDiagonal).smul
        (.op (SpaceCohomotopy.sign x)) (T.pairDelta hC hP m) := by
  refine (congrArg (T.res (pairCollapse hC hP)) (T.lineShift_capProduct hC _ x m)).trans ?_
  exact T.res_spaceModule_smul_id hC (Y := pairObj hC hP) (Y' := hC.lineObj (pairSubObj hP))
    (Δ := P.coneDiagonal) (Δ' := P.subDiagonal.suspend (TrivialRep G 1))
    (β := pairCollapse hC hP) P.coneToLine_compatible (.op (SpaceCohomotopy.sign x)) _

end StableCohomologyTheory

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

/-- **The cap products and the suspension isomorphism of the line**: `σ(x · m) = (-1)ⁿ x · σ(m)` for
`x` of degree `(b, n)`. -/
theorem lineSusp_capProduct (θ : SmashMap K Y.obj Y'.obj) (x : ClassSum K (pointedZeroSphere G))
    (m : T.Total Y) : T.lineSusp hC.line Y' (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.lineObj Y) (Y' := hC.lineObj Y')
        (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ) (ClassSum.sign x)
          (T.lineSusp hC.line Y m) := by
  have h := (T.totalSuspension hC).line_along (T.totalFunctor_isHalfExact hC.point) θ
    (ClassSum.sign x)
  rw [ClassSum.sign_sign] at h
  exact congrArg (fun k ↦ k.hom m) h.symm

/-- **The cap products commute with the suspension isomorphisms** of the complex representations. -/
theorem susp_capProduct (W : ComplexRep G) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSum K (pointedZeroSphere G)) (m : T.Total Y) :
    T.susp hC.suspension W Y' (T.capProduct hC θ x m) =
      T.capProduct hC (Y := hC.suspension.obj W Y) (Y' := hC.suspension.obj W Y')
        (suspendSmash W Y.obj.smul_pt θ) x (T.susp hC.suspension W Y m) :=
  congrArg (fun k ↦ k.hom m)
    ((T.totalSuspension hC).rep_along (T.totalFunctor_isHalfExact hC.point) W θ x).symm

/-- **The module structure over the stable homotopy of spheres and the suspension isomorphism of the
line**: `σ(r · x) = (-1)ⁿ r · σ(x)` for `r` of degree `(b, n)`. -/
theorem lineSusp_smul_sign (X : C.FullSubcategory) (r : CohomotopyRing G) (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC (hC.lineObj X)
    T.lineSusp hC.line X (r • x) = CohomotopyRing.sign r • T.lineSusp hC.line X x := by
  have h := (T.totalSuspension hC).line_action (T.totalFunctor_isHalfExact hC.point) X
    (CohomotopyRing.sign r)
  have hr : CohomotopyRing.sign (CohomotopyRing.sign r) = r := ClassSum.sign_sign _
  rw [hr] at h
  exact congrArg (fun k ↦ k.hom x) h.symm

end StableHomologyTheory

end Theories

end TopComb
