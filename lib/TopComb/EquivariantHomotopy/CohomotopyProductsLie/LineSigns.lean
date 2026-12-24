module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.SignedProducts
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.StableOperators

/-!
# Products and suspension isomorphisms over a class of representations: the signs

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group. The exchange map of two circles `S¹ ∧ S¹ ∧ X` has
the stable class `-1`; the homotopy takes place on the suspension with the trivial representation
`ℂ`, which belongs to `𝒜`. Hence the suspension isomorphism of the line commutes with a stable map
`S^U ∧ X → S^V ∧ Y` up to the sign `(-1)^{m + n}` for `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ`, and the
suspension isomorphisms of the representations commute with all stable maps. This is used for the
module structures of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194.

* `StableClassesOver.ofMap_twist_line`: the class of the exchange map of two circles is `-1`.
* `SuspensionFunctorOver.line_stableMap`: the sign for a stable map.
* `SuspensionFunctorOver.line_along`, `SuspensionFunctorOver.rep_along`: the products along a map
  and the suspension isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePairOver StableClassesOver AdmissibleReps ComplexRep

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-- The stable class of the inverse of a homotopy class. -/
theorem StableClassesOver.stableClassOver_neg {X Y : Type u} [TopologicalSpace X] [MulAction G X]
    {x₀ : X} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hx₀ : ∀ g : G, g • x₀ = x₀}
    {hy₀ : ∀ g : G, g • y₀ = y₀} {V : ComplexRep G} (hV : V ∈ 𝒜)
    (c : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    (stableClassOver (V := (line G).prod V) (line_prod_mem hV) (-c) :
      StableClassesOver 𝒜 hx₀ hy₀) =
        -stableClassOver (V := (line G).prod V) (line_prod_mem hV) c := by
  have h0 := stableClassOver_add (𝒜 := 𝒜) hV (0 : RepClasses hx₀ hy₀ _) 0
  rw [add_zero] at h0
  have h := stableClassOver_add (𝒜 := 𝒜) hV (-c) c
  rw [neg_add_cancel] at h
  exact eq_neg_of_add_eq_zero_left (h.symm.trans (left_eq_add.mp h0))

/-- **The stable class of the exchange map of two circles is `-1`**, over each class of
representations. The representation `ℂ` with the trivial action belongs to the class. -/
theorem StableClassesOver.ofMap_twist_line (X : PointedGSpace.{u} G) :
    StableClassesOver.ofMap 𝒜 (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
        (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
        (map (twist (TrivialRep G 1) (TrivialRep G 1) X)) =
      -StableClassesOver.ofMap 𝒜
        (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
        (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt)) (.id G Smash.base) := by
  have hV : (line G).prod (.zero G) ∈ 𝒜 := line_prod_mem zero_mem
  have h := StableClassesOver.stableClassOver_mk_repSmashMap (𝒜 := 𝒜) hV
    (hx₀ := suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
    (hy₀ := suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt)) (.id G Smash.base)
  rw [← h]
  refine (StableClassesOver.stableClassOver_mk_repSmashMap hV _).symm.trans ?_
  refine Eq.trans ?_ (stableClassOver_neg zero_mem _)
  refine congrArg (stableClassOver hV) (Quotient.sound ?_)
  refine PointedEquivariantHomotopic.trans (homotopic_twist_line X) ?_
  rw [repSmashMap_id]
  exact .refl _

variable {C : ObjectProperty (PointedGSpace.{u} G)} {hC : IsGradedActionStable 𝒜 C} {𝒟 : Type*}
  [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}

section Functor

variable [Preadditive 𝒟] (S : SuspensionFunctorOver hC F) (hF : IsHalfExact F)

/-- The exchange map of `S¹ ∧ S¹ ∧ X` as a morphism of `C`. -/
abbrev IsGradedActionStable.lineTwistHom (hC : IsGradedActionStable 𝒜 C) (X : C.FullSubcategory) :
    hC.lineObj (hC.lineObj X) ⟶ hC.lineObj (hC.lineObj X) :=
  ObjectProperty.homMk (twist (TrivialRep G 1) (TrivialRep G 1) X.obj)

include S hF in
/-- **The exchange map of two circles** induces multiplication by `-1` on `F(S¹ ∧ S¹ ∧ X)`, for a
half exact functor `F` with suspension isomorphisms. -/
theorem SuspensionFunctorOver.map_twist_line (X : C.FullSubcategory) :
    F.map (hC.lineTwistHom X) = -𝟙 _ := by
  let Z := hC.lineObj (hC.lineObj X)
  let φ : StableClassesOver 𝒜 Z.obj.smul_pt Z.obj.smul_pt →+ (F.obj Z ⟶ F.obj Z) :=
    AddMonoidHom.mk' (S.extension.onStable Z Z) (S.extension.onStable_add hC.toIsActionStable hF)
  have h1 : φ (StableClassesOver.ofMap 𝒜 Z.obj.smul_pt Z.obj.smul_pt (map (hC.lineTwistHom X).hom))
    =
      F.map (hC.lineTwistHom X) := S.extension.onStable_ofMap (hC.lineTwistHom X)
  have h2 : φ (StableClassesOver.ofMap 𝒜 Z.obj.smul_pt Z.obj.smul_pt (map (𝟙 Z.obj))) = F.map
    (𝟙 Z) :=
    S.extension.onStable_ofMap (𝟙 Z)
  rw [F.map_id] at h2
  rw [← h1, ← h2, ← map_neg]
  exact congrArg φ (ofMap_twist_line X.obj)

end Functor

namespace SuspensionFunctorOver

variable (S : SuspensionFunctorOver hC F)

/-- The value of the suspension of a stable map with the line. -/
theorem line_onStable_suspend {X Y : C.FullSubcategory}
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    S.line X ≫ S.extension.onStable (hC.lineObj X) (hC.lineObj Y)
        (StableClassesOver.suspendHom (TrivialRep G 1) z) =
      S.extension.onStable X Y z ≫ S.line Y := by
  induction z using stableClassOver_induction with | _ M hM c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.repObj hM X ⟶ hC.suspension.repObj hM Y := ObjectProperty.homMk f
  let k' : hC.suspension.repObj hM (hC.lineObj X) ⟶ hC.suspension.repObj hM (hC.lineObj Y) :=
    ObjectProperty.homMk (suspendMap (TrivialRep G 1) f)
  have h1 := S.extension.onStable_mk hM k.hom
  have h2 : S.extension.onStable (hC.lineObj X) (hC.lineObj Y)
      (StableClassesOver.suspendHom (TrivialRep G 1) (stableClassOver hM (.mk f))) = S.extension.act
        M hM k'.hom :=
    (congrArg _ (StableClassesOver.suspendHom_stableClassOver (TrivialRep G 1) hM _)).trans
      (S.extension.onStable_mk hM k'.hom)
  refine (congrArg (S.line X ≫ ·) h2).trans (Eq.trans ?_ (congrArg (· ≫ S.line Y) h1).symm)
  rw [← cancel_mono (S.rep M hM (hC.lineObj Y)), Category.assoc, Category.assoc, act_comp_rep,
    S.rep_twist, reassoc_of% S.act_comp_rep hM k, reassoc_of% S.rep_twist M hM X,
    reassoc_of% S.line_naturality k, ← F.map_comp, ← F.map_comp]
  refine congrArg (S.rep M hM X ≫ S.line _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
  refine hom_ext_apply fun y ↦ ?_
  induction y using Smash.mk_induction with
  | h a z =>
    cases a with
    | infty =>
      refine (congrArg _ (Smash.mk_left _)).trans (Eq.trans ?_ (congrArg _ (Smash.mk_left _)).symm)
      exact ((twist (TrivialRep G 1) M X.obj ≫ k'.hom).2).trans
        (((suspension (TrivialRep G 1)).map k.hom ≫ twist (TrivialRep G 1) M Y.obj).2).symm
    | coe a => exact suspendMap_insertPoint f a z

section Signs

variable [C.IsClosedUnderIsomorphisms] [Preadditive 𝒟] (hF : IsHalfExact F)

/-- The exchange map `S¹ ∧ S^A ∧ X → S^A ∧ S¹ ∧ X` as a morphism of `C`. -/
abbrev lineSphTwist (hC : IsGradedActionStable 𝒜 C) (A : GradedRepOver 𝒜) (X : C.FullSubcategory) :
    hC.lineObj (hC.sph A X) ⟶ hC.sph A (hC.lineObj X) :=
  ObjectProperty.homMk (twist (TrivialRep G 1) A.Space X.obj)

/-- The exchange map `S^A ∧ S¹ ∧ X → S¹ ∧ S^A ∧ X` as a morphism of `C`. -/
abbrev sphLineTwist (hC : IsGradedActionStable 𝒜 C) (A : GradedRepOver 𝒜) (X : C.FullSubcategory) :
    hC.sph A (hC.lineObj X) ⟶ hC.lineObj (hC.sph A X) :=
  ObjectProperty.homMk (twist A.Space (TrivialRep G 1) X.obj)

include hF in
/-- **The exchange of the suspension isomorphisms of the line and of `V ⊕ ℝⁿ`** has the sign
`(-1)ⁿ`. -/
theorem line_sph_twist {V : ComplexRep G} (hV : V ∈ 𝒜) (n : ℕ) (X : C.FullSubcategory) :
    S.line X ≫ S.sph ⟨⟨V, n⟩, hV⟩ (hC.lineObj X) =
      ((-1 : ℤ) ^ n) • (S.sph ⟨⟨V, n⟩, hV⟩ X ≫ S.line (hC.sph ⟨⟨V, n⟩, hV⟩ X) ≫
        F.map (lineSphTwist hC ⟨⟨V, n⟩, hV⟩ X)) := by
  induction n generalizing X with
  | zero =>
    rw [pow_zero, one_smul, sph_zero, sph_zero, reassoc_of% S.rep_twist V hV X, Category.assoc,
      reassoc_of% S.line_naturality (hC.repRelabelHom hV X), ← F.map_comp, ← F.map_comp]
    refine congrArg (S.rep V hV X ≫ S.line _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
    refine smash₂_ext fun l a x ↦ ?_
    exact (comp_eq_of_eq (twist (TrivialRep G 1) V X.obj)
      (repRelabel V ((suspension (TrivialRep G 1)).obj X.obj)) (twist_mk X.obj l a x)
        (relabel_mk _ (repMarking V).map_smul ((suspension (TrivialRep G 1)).obj X.obj) a
          (Smash.mk l x))).trans
      (comp_eq_of_eq ((suspension (TrivialRep G 1)).map (repRelabel V X.obj))
        (twist (TrivialRep G 1) (GradedRep.Space ⟨V, 0⟩) X.obj) (suspension_map_mk _ l
          (relabel_mk _ (repMarking V).map_smul X.obj a x)) (twist_mk X.obj l _ x)).symm
  | succ n ih =>
    have h1 : S.line X ≫ S.line (hC.lineObj X) =
        -(S.line X ≫ S.line (hC.lineObj X) ≫ F.map (hC.lineTwistHom X)) := by
      rw [S.map_twist_line hF X, Preadditive.comp_neg, Preadditive.comp_neg, neg_neg,
        Category.comp_id]
    have h2 := S.sph_naturality ⟨⟨V, n⟩, hV⟩ (hC.lineTwistHom X)
    rw [sph_succ, sph_succ, reassoc_of% h1, Preadditive.neg_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% ih (hC.lineObj X)]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
    rw [reassoc_of% S.line_naturality (hC.linePushHom hV n X), pow_succ, mul_neg_one, neg_smul]
    simp only [← F.map_comp]
    refine congrArg (fun k ↦ -((-1 : ℤ) ^ n • (S.line X ≫ S.sph ⟨⟨V, n⟩, hV⟩ (hC.lineObj X) ≫
      S.line _ ≫ F.map k))) (ObjectProperty.hom_ext _ ?_)
    refine smash₃_ext fun l a l' x ↦ ?_
    let χ := (lineMarking G).lin (lineSumIso V n)
    have hχ := (lineMarking G).lin_smul (lineSumIso V n)
    have h3 := comp_eq_of_eq (twist (TrivialRep G 1) (GradedRep.Space ⟨V, n⟩)
      ((suspension (TrivialRep G 1)).obj X.obj))
      ((suspension (GradedRep.Space ⟨V, n⟩)).map (twist (TrivialRep G 1) (TrivialRep G 1) X.obj) ≫
        linePush V n ((suspension (TrivialRep G 1)).obj X.obj))
      (twist_mk ((suspension (TrivialRep G 1)).obj X.obj) l a (Smash.mk l' x))
      (comp_eq_of_eq ((suspension (GradedRep.Space ⟨V, n⟩)).map _)
        (linePush V n ((suspension (TrivialRep G 1)).obj X.obj))
        (suspension_map_mk _ a (twist_mk X.obj l l' x))
          (push_mk χ hχ ((suspension (TrivialRep G 1)).obj X.obj) a l' (Smash.mk l x)))
    have h4 := comp_eq_of_eq ((suspension (TrivialRep G 1)).map (linePush V n X.obj))
      (twist (TrivialRep G 1) (GradedRep.Space ⟨V, n + 1⟩) X.obj)
      (suspension_map_mk _ l (push_mk χ hχ X.obj a l' x)) (twist_mk X.obj l _ x)
    exact h3.trans h4.symm

omit [Preadditive 𝒟] in
theorem lineSphTwist_comp_sphLineTwist (A : GradedRepOver 𝒜) (X : C.FullSubcategory) :
    F.map (lineSphTwist hC A X) ≫ F.map (sphLineTwist hC A X) = 𝟙 _ := by
  rw [← F.map_comp, ← F.map_id]
  exact congrArg F.map (ObjectProperty.hom_ext _ (twist_twist X.obj))

omit [Preadditive 𝒟] in
theorem sphLineTwist_comp_lineSphTwist (A : GradedRepOver 𝒜) (X : C.FullSubcategory) :
    F.map (sphLineTwist hC A X) ≫ F.map (lineSphTwist hC A X) = 𝟙 _ := by
  rw [← F.map_comp, ← F.map_id]
  exact congrArg F.map (ObjectProperty.hom_ext _ (twist_twist X.obj))

include hF in
/-- **The suspension of a stable map with the line.** Let `w'` be a stable map
`S^U ∧ S¹ ∧ X → S^V ∧ S¹ ∧ Y` which corresponds to the suspension `S¹ ∧ w` of a stable map
`w : S^U ∧ X → S^V ∧ Y` under the exchange maps. Then the maps induced by `w'` and `w` correspond to
each other under the suspension isomorphisms of the line, up to the sign `(-1)^{m + n}` for
`U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ`. -/
theorem line_stableMap {P : DegreePairOver 𝒜} {X Y : C.FullSubcategory} (w : P.Classes X.obj Y.obj)
    (w' : P.Classes (hC.lineObj X).obj (hC.lineObj Y).obj)
    (h : (StableClassesOver.mapHom (.id G Smash.base) (twistMap Y.obj.smul_pt P.2.Space
      (TrivialRep G 1))
        w' : StableClassesOver 𝒜 (suspBase P.1.Space (suspBase (TrivialRep G 1) X.obj.smul_pt))
          (suspBase (TrivialRep G 1) (suspBase P.2.Space Y.obj.smul_pt))) =
      StableClassesOver.mapHom (twistMap X.obj.smul_pt P.1.Space (TrivialRep G 1))
        (.id G Smash.base)
        (StableClassesOver.suspendHom (TrivialRep G 1) w)) :
    S.line X ≫ S.stableMap w' =
      ((-1 : ℤ) ^ (P.1.n + P.2.n)) • (S.stableMap w ≫ S.line Y) := by
  have h1 := S.stableMap_comp_sph w'
  have h2 := S.stableMap_comp_sph w
  have h3 := S.line_onStable_suspend (X := hC.sph P.1 X) (Y := hC.sph P.2 Y) w
  have h4 : S.extension.onStable (hC.sph P.1 (hC.lineObj X)) (hC.sph P.2 (hC.lineObj Y)) w' ≫
      F.map (sphLineTwist hC P.2 Y) = F.map (sphLineTwist hC P.1 X) ≫
        S.extension.onStable (hC.lineObj (hC.sph P.1 X)) (hC.lineObj (hC.sph P.2 Y))
          (StableClassesOver.suspendHom (TrivialRep G 1) w) := by
    have h5 := S.extension.onStable_mapHom (𝟙 (hC.sph P.1 (hC.lineObj X))) (sphLineTwist hC P.2 Y)
      w'
    have h6 := S.extension.onStable_mapHom (sphLineTwist hC P.1 X)
      (𝟙 (hC.lineObj (hC.sph P.2 Y))) (StableClassesOver.suspendHom (TrivialRep G 1) w)
    rw [F.map_id, Category.id_comp] at h5
    rw [F.map_id, Category.comp_id] at h6
    exact h5.symm.trans (Eq.trans (congrArg _ h) h6)
  have h7 : ∀ (A : GradedRepOver 𝒜) (Z : C.FullSubcategory), S.line Z ≫ S.sph A (hC.lineObj Z) ≫
      F.map (sphLineTwist hC A Z) = ((-1 : ℤ) ^ A.n) • (S.sph A Z ≫ S.line (hC.sph A Z)) := by
    intro A Z
    rw [reassoc_of% S.line_sph_twist hF A.mem A.n Z]
    simp only [Preadditive.zsmul_comp, Category.assoc]
    rw [lineSphTwist_comp_sphLineTwist, Category.comp_id]
  have h8 := zsmul_exchange h1 h2 h3 h4 (h7 P.1 X) (h7 P.2 Y)
  have hi : IsIso (F.map (sphLineTwist hC P.2 Y)) :=
    ⟨F.map (lineSphTwist hC P.2 Y), sphLineTwist_comp_lineSphTwist P.2 Y,
      lineSphTwist_comp_sphLineTwist P.2 Y⟩
  rw [← cancel_mono (S.sph P.2 (hC.lineObj Y)), ← cancel_mono (F.map (sphLineTwist hC P.2 Y))]
  have h9 := congrArg (((-1 : ℤ) ^ P.2.n) • ·) h8
  simp only [smul_smul, ← pow_add] at h9
  rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, add_comm] at h9
  rw [h9]
  simp only [Preadditive.zsmul_comp]

end Signs

/-! ### Products along a map -/

section Along

variable [Preadditive 𝒟] [C.IsClosedUnderIsomorphisms] (hF : IsHalfExact F)
  {K : PointedGSpace.{u} G} {Y Y' : C.FullSubcategory}

/-- **The products and the suspension isomorphism of the line**, with the sign `(-1)ⁿ` for the
elements of degree `(a, n)`. -/
theorem line_along (θ : SmashMap K Y.obj Y'.obj) (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) :
    S.line Y ≫ S.along hF (Y := hC.lineObj Y) (Y' := hC.lineObj Y')
        (suspendSmash (TrivialRep G 1) Y.obj.smul_pt θ) x =
      S.along hF θ (ClassSumOver.sign x) ≫ S.line Y' := by
  induction x using ClassSumOver.induction_on with
  | of P z =>
    refine (congrArg (S.line Y ≫ ·) (S.along_degreeClass hF (Y := hC.lineObj Y)
      (Y' := hC.lineObj Y') _ P z)).trans ?_
    rw [ClassSumOver.sign_degreeClass, map_zsmul, along_degreeClass, P.sign_eq,
      Preadditive.zsmul_comp]
    exact S.line_stableMap hF (P.cap θ z) _
      (StableClassesOver.mapHom_twistMap_cap Y.obj.smul_pt θ z)
  | add x y h h' => simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']

/-- The products and the suspension isomorphism of `V ⊕ ℝ⁰`. -/
theorem sph_along {W : ComplexRep G} (hW : W ∈ 𝒜) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) :
    S.sph ⟨⟨W, 0⟩, hW⟩ Y ≫ S.along hF (Y := hC.sph ⟨⟨W, 0⟩, hW⟩ Y) (Y' := hC.sph ⟨⟨W, 0⟩, hW⟩ Y')
        (suspendSmash (GradedRep.Space ⟨W, 0⟩) Y.obj.smul_pt θ) x =
      S.along hF θ x ≫ S.sph ⟨⟨W, 0⟩, hW⟩ Y' := by
  induction x using ClassSumOver.induction_on with
  | of P z =>
    refine (congrArg (S.sph ⟨⟨W, 0⟩, hW⟩ Y ≫ ·) (S.along_degreeClass hF (Y := hC.sph ⟨⟨W, 0⟩, hW⟩ Y)
      (Y' := hC.sph ⟨⟨W, 0⟩, hW⟩ Y') _ P z)).trans ?_
    rw [along_degreeClass]
    let B : GradedRepOver 𝒜 := ⟨⟨W, 0⟩, hW⟩
    let t : ∀ (A : GradedRepOver 𝒜) (X : C.FullSubcategory),
        hC.sph A (hC.sph B X) ⟶ hC.sph B (hC.sph A X) := fun A X ↦
      ObjectProperty.homMk (twist A.Space B.Space X.obj)
    let w' : P.Classes (hC.sph B Y).obj (hC.sph B Y').obj :=
      P.cap (suspendSmash B.Space Y.obj.smul_pt θ) z
    have h1 := S.stableMap_comp_sph w'
    have h2 := S.stableMap_comp_sph (P.cap θ z)
    have h3 := S.sph_onStable_suspend B (X := hC.sph P.1 Y) (Y := hC.sph P.2 Y') (P.cap θ z)
    have h4 : S.extension.onStable (hC.sph P.1 (hC.sph B Y)) (hC.sph P.2 (hC.sph B Y')) w' ≫
        F.map (t P.2 Y') = F.map (t P.1 Y) ≫ S.extension.onStable (hC.sph B (hC.sph P.1 Y))
          (hC.sph B (hC.sph P.2 Y')) (StableClassesOver.suspendHom B.Space (P.cap θ z)) := by
      have h5 := S.extension.onStable_mapHom (𝟙 (hC.sph P.1 (hC.sph B Y))) (t P.2 Y') w'
      have h6 := S.extension.onStable_mapHom (t P.1 Y) (𝟙 (hC.sph B (hC.sph P.2 Y')))
        (StableClassesOver.suspendHom B.Space (P.cap θ z))
      rw [F.map_id, Category.id_comp] at h5
      rw [F.map_id, Category.comp_id] at h6
      refine h5.symm.trans (Eq.trans (congrArg _ ?_) h6)
      exact StableClassesOver.mapHom_twistMap_cap Y.obj.smul_pt θ z
    have hi : IsIso (t P.2 Y') := ⟨ObjectProperty.homMk (twist B.Space P.2.Space Y'.obj),
      ObjectProperty.hom_ext _ (twist_twist Y'.obj), ObjectProperty.hom_ext _ (twist_twist Y'.obj)⟩
    rw [← cancel_mono (S.sph P.2 (hC.sph B Y')), ← cancel_mono (F.map (t P.2 Y'))]
    have h7 := zsmul_exchange (c₁ := 1) (c₂ := 1) h1 h2 h3 h4
      (by rw [one_smul]; exact (S.sph_sph_twist P.1 hW Y).symm)
      (by rw [one_smul]; exact (S.sph_sph_twist P.2 hW Y').symm)
    rwa [one_smul, one_smul] at h7
  | add x y h h' => simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']

/-- **The products commute with the suspension isomorphisms** of the complex representations. -/
theorem rep_along {W : ComplexRep G} (hW : W ∈ 𝒜) (θ : SmashMap K Y.obj Y'.obj)
    (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) :
    S.rep W hW Y ≫ S.along hF (Y := hC.suspension.repObj hW Y) (Y' := hC.suspension.repObj hW Y')
        (suspendSmash W Y.obj.smul_pt θ) x = S.along hF θ x ≫ S.rep W hW Y' := by
  have h1 := S.map_along hF (θ := suspendSmash W Y.obj.smul_pt θ)
    (θ₁ := suspendSmash (GradedRep.Space ⟨W, 0⟩) Y.obj.smul_pt θ) (α := 𝟙 K)
    (β := hC.repRelabelHom hW Y) (β' := hC.repRelabelHom hW Y') (fun y ↦ ?_) x
  · rw [ClassSumOver.pull_id] at h1
    have h2 := S.sph_along hF hW θ x
    rw [sph_zero, sph_zero, Category.assoc, h1] at h2
    rw [← cancel_mono (F.map (hC.repRelabelHom hW Y')), Category.assoc, Category.assoc, h2]
  · induction y using Smash.mk_induction with
    | h d y =>
      obtain ⟨k, y', h⟩ := exists_smash_eq (θ.1 y)
      refine ⟨k, Smash.mk d y', suspendSmash_mk Y.obj.smul_pt h d, ?_⟩
      have h2 := relabel_mk _ (repMarking W).map_smul Y.obj d y
      have h3 := relabel_mk _ (repMarking W).map_smul Y'.obj d y'
      exact (congrArg _ h2).trans ((suspendSmash_mk Y.obj.smul_pt h _).trans
        (congrArg (Smash.mk k) h3.symm))

end Along

end SuspensionFunctorOver

end TopComb
