module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.TheoryProducts
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SpaceRings
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SuspensionFunctors

/-!
# Stable maps of arbitrary degrees and functors with suspension isomorphisms

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and let `F` be a half exact functor with
suspension isomorphisms for the representations of `𝒜` and for the line. A stable map
`S^U ∧ X → S^V ∧ Y` gives the map `F(X) ≅ F(S^U ∧ X) → F(S^V ∧ Y) ≅ F(Y)`. Hence a pointed `G`-map
`θ : Y → K ∧ Y'` gives a homomorphism `⨁ ω_a(K; S⁰) → Hom(F(Y), F(Y'))`. This is the general form of
the products of stable equivariant cohomotopy with a homology or cohomology theory (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `SuspensionFunctorOver.extension`: the functor on stable maps.
* `SuspensionFunctorOver.stableMap`: the map of a stable map of arbitrary degree.
* `SuspensionFunctorOver.total`: the homomorphism `⨁ ω_a(X; Y) → Hom(F(X), F(Y))`.
* `SuspensionFunctorOver.along`: the homomorphism of a map `θ : Y → K ∧ Y'`, with the rule for
  composites `along_comp`, naturality `map_along` and the value on maps `along_ofMap`.
* `SuspensionFunctorOver.DegreeRelation`: degrees of the maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePairOver StableClassesOver AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-! ### The element of a map `S^U ∧ K → S^V` -/

section Maps

variable {K : PointedGSpace.{u} G} {U V : ComplexRep G}

/-- The pair `(U, V)` of two representations of the class `𝒜`. -/
abbrev DegreePairOver.ofReps (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) : DegreePairOver 𝒜 :=
  (⟨⟨U, 0⟩, hU⟩, ⟨⟨V, 0⟩, hV⟩)

/-- The stable map over the class `𝒜` of a pointed `G`-map `f : S^U ∧ K → S^V`. -/
def stableOfMapOver (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    (f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞) :
    Classes K (pointedZeroSphere G) (DegreePairOver.ofReps hU hV) :=
  StableClassesOver.ofMap 𝒜 _ _
    ((smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) (markSphere V)).comp
      ((smashOne V).comp (f.comp (smashLeft onePoint_smul_infty onePoint_smul_infty K.smul_pt
        (unmarkSphere U)))))

/-- **The element of the stable cohomotopy of a pointed `G`-map** `f : S^U ∧ K → S^V`, for
representations `U` and `V` of the class `𝒜`. -/
def ClassSumOver.ofMap (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    (f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞) :
    ClassSumOver 𝒜 K (pointedZeroSphere G) :=
  ClassSumOver.degreeClass (DegreePairOver.ofReps hU hV) (stableOfMapOver hU hV f)

end Maps

namespace SuspensionFunctorOver

variable {C : ObjectProperty (PointedGSpace.{u} G)} {hC : IsGradedActionStable 𝒜 C}
  {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}

section Extension

open SuspensionFunctor (joinCoord_zero isIso_homMk)

variable (S : SuspensionFunctorOver hC F)

/-- **The functor `F` on stable maps**: a map `f : S^V ∧ X → S^V ∧ Y`, `V ∈ 𝒜`, gives the composite
`F(X) ≅ F(S^V ∧ X) → F(S^V ∧ Y) ≅ F(Y)`. -/
def extension : StableExtensionOver 𝒜 F where
  act V hV {X Y} f := S.rep V hV X ≫ F.map (ObjectProperty.homMk f) ≫ inv (S.rep V hV Y)
  act_comp V hV {X Y Z} f g := by
    have h : (ObjectProperty.homMk (f ≫ g) :
        hC.suspension.repObj hV X ⟶ hC.suspension.repObj hV Z) =
        (ObjectProperty.homMk f : _ ⟶ hC.suspension.repObj hV Y) ≫ ObjectProperty.homMk g := rfl
    simp only [h, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  act_suspension V hV {X Y} f := by
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (S.rep_naturality V hV f).symm
  act_congr V hV {X Y} f g h := by
    let k : hC.suspension.repObj hV X ⟶ hC.suspension.repObj hV Y := ObjectProperty.homMk f
    let k' : hC.suspension.repObj hV X ⟶ hC.suspension.repObj hV Y := ObjectProperty.homMk g
    exact congrArg (S.rep V hV X ≫ · ≫ inv (S.rep V hV Y)) (S.map_congr k k' h)
  act_sum {U V W} hU hV hW e X Y f f' h := by
    let k : hC.suspension.repObj hV X ⟶ hC.suspension.repObj hV Y := ObjectProperty.homMk f
    have h1 : hC.suspension.sumHom hU hV hW e X ≫ ObjectProperty.homMk f' =
        hC.suspension.map hU k ≫ hC.suspension.sumHom hU hV hW e Y := ObjectProperty.hom_ext _ h
    rw [← Category.assoc, IsIso.comp_inv_eq, ← S.rep_sum hU hV hW e X, ← S.rep_sum hU hV hW e Y]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← F.map_comp, h1, F.map_comp, ← Category.assoc (S.rep U hU _), ← S.rep_naturality]
    simp only [Category.assoc]
    rfl

theorem act_comp_rep {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (f : hC.suspension.repObj hV X ⟶ hC.suspension.repObj hV Y) :
    S.extension.act V hV f.hom ≫ S.rep V hV Y = S.rep V hV X ≫ F.map f := by
  change (S.rep V hV X ≫ F.map f ≫ inv (S.rep V hV Y)) ≫ S.rep V hV Y = _
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable [C.IsClosedUnderIsomorphisms]

/-- **The exchange of two suspension isomorphisms**, for `A = V ⊕ ℝⁿ` and a complex representation
`W`. -/
theorem sph_rep_twist (A : GradedRepOver 𝒜) {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory)
    :
    S.sph A X ≫ S.rep W hW (hC.sph A X) =
      S.rep W hW X ≫ S.sph A (hC.suspension.repObj hW X) ≫
        F.map (ObjectProperty.homMk (twist A.Space W X.obj) :
          hC.sph A (hC.suspension.repObj hW X) ⟶ hC.suspension.repObj hW (hC.sph A X)) := by
  let N : GradedRepOver 𝒜 := ⟨⟨W.prod A.rep, A.n⟩, prod_mem hW A.mem⟩
  let φ : SumIsoOver (⟨⟨W, 0⟩, hW⟩ : GradedRepOver 𝒜) A N := ⟨.refl ℂ _, fun _ _ ↦ rfl, zero_add _⟩
  let ψ : SumIsoOver A (⟨⟨W, 0⟩, hW⟩ : GradedRepOver 𝒜) N :=
    ⟨LinearEquiv.prodComm ℂ _ _, fun _ _ ↦ rfl, add_zero _⟩
  let k : hC.suspension.repObj hW (hC.sph A X) ⟶ hC.sph N X :=
    hC.repRelabelHom hW (hC.sph A X) ≫ hC.sphPush φ X
  have h1 := S.sph_sum φ X
  rw [← S.sph_sum ψ X, sph_zero, sph_zero] at h1
  simp only [Category.assoc] at h1
  have h2 := S.sph_naturality A (hC.repRelabelHom hW X)
  rw [reassoc_of% h2, ← F.map_comp, ← F.map_comp] at h1
  rw [← cancel_mono (F.map k)]
  simp only [Category.assoc]
  refine h1.trans ?_
  rw [← F.map_comp]
  refine congrArg (S.rep W hW X ≫ S.sph A _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
  refine smash₂_ext fun a w x ↦ ?_
  have h3 := comp_eq_of_eq ((suspension A.Space).map (repRelabel W X.obj))
    (push ψ.lin ψ.lin_smul X.obj) (suspension_map_mk _ a (relabel_mk _ (repMarking W).map_smul
      X.obj w x)) (push_mk ψ.lin ψ.lin_smul X.obj a _ x)
  have h4 := comp_eq_of_eq (twist A.Space W X.obj)
    (repRelabel W ((suspension A.Space).obj X.obj) ≫ push φ.lin φ.lin_smul X.obj)
    (twist_mk X.obj a w x) (comp_eq_of_eq (repRelabel W ((suspension A.Space).obj X.obj))
      (push φ.lin φ.lin_smul X.obj) (relabel_mk _ (repMarking W).map_smul
        ((suspension A.Space).obj X.obj) w (Smash.mk a x)) (push_mk φ.lin φ.lin_smul X.obj _ a x))
  refine h3.trans (Eq.trans ?_ h4.symm)
  refine congrArg (Smash.mk · x) ?_
  cases a with
  | infty => exact (sphereAdd_infty_right _ _).symm
  | coe a =>
    cases w with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some (Prod.ext rfl ?_)
      refine (joinCoord_zero ψ.n_eq a.2 0).trans (funext fun i ↦ ?_)
      refine Eq.trans ?_ (joinCoord_apply φ.n_eq _ _ i).symm
      rw [dite_eq_right (Nat.not_lt_zero _)]
      rfl

/-- The value of the suspension of a stable map with `S^A`, for `A = V ⊕ ℝⁿ`. -/
theorem sph_onStable_suspend (A : GradedRepOver 𝒜) {X Y : C.FullSubcategory}
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    S.sph A X ≫ S.extension.onStable (hC.sph A X) (hC.sph A Y)
        (StableClassesOver.suspendHom A.Space z) =
      S.extension.onStable X Y z ≫ S.sph A Y := by
  induction z using stableClassOver_induction with | _ M hM c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.repObj hM X ⟶ hC.suspension.repObj hM Y := ObjectProperty.homMk f
  let k' : hC.suspension.repObj hM (hC.sph A X) ⟶ hC.suspension.repObj hM (hC.sph A Y) :=
    ObjectProperty.homMk (suspendMap A.Space f)
  have h1 := S.extension.onStable_mk hM k.hom
  have h2 : S.extension.onStable (hC.sph A X) (hC.sph A Y)
      (StableClassesOver.suspendHom A.Space (stableClassOver hM (.mk f))) = S.extension.act M hM
        k'.hom :=
    (congrArg _ (StableClassesOver.suspendHom_stableClassOver A.Space hM _)).trans
      (S.extension.onStable_mk hM k'.hom)
  refine (congrArg (S.sph A X ≫ ·) h2).trans (Eq.trans ?_ (congrArg (· ≫ S.sph A Y) h1).symm)
  rw [← cancel_mono (S.rep M hM (hC.sph A Y)), Category.assoc, Category.assoc, act_comp_rep,
    sph_rep_twist, reassoc_of% S.act_comp_rep hM k, reassoc_of% S.sph_rep_twist A hM X,
    reassoc_of% S.sph_naturality A k, ← F.map_comp, ← F.map_comp]
  refine congrArg (S.rep M hM X ≫ S.sph A _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
  refine hom_ext_apply fun y ↦ ?_
  induction y using Smash.mk_induction with
  | h a z =>
    cases a with
    | infty =>
      refine (congrArg _ (Smash.mk_left _)).trans (Eq.trans ?_ (congrArg _ (Smash.mk_left _)).symm)
      exact ((twist A.Space M X.obj ≫ k'.hom).2).trans
        (((suspension A.Space).map k.hom ≫ twist A.Space M Y.obj).2).symm
    | coe a => exact suspendMap_insertPoint f a z

/-! ### Stable maps in arbitrary degrees -/

/-- **The map** `F(X) → F(Y)` **of a stable map** `z ∈ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`: the composite of
`F(X) ≅ F(S^U ∧ X) → F(S^V ∧ Y) ≅ F(Y)`. -/
def stableMap {P : DegreePairOver 𝒜} {X Y : C.FullSubcategory} (z : P.Classes X.obj Y.obj) :
    F.obj X ⟶ F.obj Y :=
  S.sph P.1 X ≫ S.extension.onStable (hC.sph P.1 X) (hC.sph P.2 Y) z ≫ inv (S.sph P.2 Y)

variable {P Q : DegreePairOver 𝒜} {X Y Z : C.FullSubcategory}

theorem stableMap_comp_sph (z : P.Classes X.obj Y.obj) : S.stableMap z ≫ S.sph P.2 Y =
    S.sph P.1 X ≫ S.extension.onStable (hC.sph P.1 X) (hC.sph P.2 Y) z := by
  rw [stableMap, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem stableMap_eq_iff (z : P.Classes X.obj Y.obj) (k : F.obj X ⟶ F.obj Y) :
    S.stableMap z = k ↔
      S.sph P.1 X ≫ S.extension.onStable (hC.sph P.1 X) (hC.sph P.2 Y) z = k ≫ S.sph P.2 Y := by
  rw [← cancel_mono (S.sph P.2 Y), stableMap_comp_sph]

/-- **The maps are additive** in the stable map, for a half exact functor `F`. -/
theorem stableMap_add [Preadditive 𝒟] (hF : IsHalfExact F) (z w : P.Classes X.obj Y.obj) :
    S.stableMap (z + w) = S.stableMap z + S.stableMap w := by
  have h1 := S.extension.onStable_add hC.toIsActionStable hF (X := hC.sph P.1 X) (Y := hC.sph P.2 Y)
    z w
  exact (congrArg (fun k ↦ S.sph P.1 X ≫ k ≫ inv (S.sph P.2 Y)) h1).trans (by
    rw [Preadditive.add_comp, Preadditive.comp_add]; rfl)

/-- The maps are natural. -/
theorem stableMap_map {X' Y' : C.FullSubcategory} (f : X' ⟶ X) (g : Y ⟶ Y')
    (z : P.Classes X.obj Y.obj) :
    S.stableMap (P := P) (X := X') (Y := Y') (StableClassesOver.mapHom
      (repSmashMap X'.obj.smul_pt X.obj.smul_pt P.1.Space (map f.hom))
        (repSmashMap Y.obj.smul_pt Y'.obj.smul_pt P.2.Space (map g.hom)) z) =
      F.map f ≫ S.stableMap z ≫ F.map g := by
  refine (S.stableMap_eq_iff _ _).2 ?_
  have h1 := S.extension.onStable_mapHom (hC.sphHom P.1 f) (hC.sphHom P.2 g) z
  refine (congrArg (S.sph P.1 X' ≫ ·) h1).trans ?_
  rw [Category.assoc, Category.assoc, S.sph_naturality P.2 g, reassoc_of% S.stableMap_comp_sph z,
    reassoc_of% S.sph_naturality P.1 f]

/-- The map of a composite of stable maps. -/
theorem stableMap_comp {A B D : GradedRepOver 𝒜}
    (w : StableClassesOver 𝒜 (suspBase B.Space Y.obj.smul_pt) (suspBase D.Space Z.obj.smul_pt))
    (z : StableClassesOver 𝒜 (suspBase A.Space X.obj.smul_pt) (suspBase B.Space Y.obj.smul_pt)) :
    S.stableMap (P := (A, D)) (X := X) (Y := Z) (w ⊚ₛ z) =
      S.stableMap (P := (A, B)) z ≫ S.stableMap (P := (B, D)) w := by
  refine (S.stableMap_eq_iff _ _).2 ?_
  have h1 := S.extension.onStable_comp (X := hC.sph A X) (Y := hC.sph B Y) (Z := hC.sph D Z) w z
  refine (congrArg (S.sph A X ≫ ·) h1).trans ?_
  have h2 := S.stableMap_comp_sph (P := (B, D)) w
  have h3 := S.stableMap_comp_sph (P := (A, B)) z
  exact comp_eq_comp_of_squares h2 h3

/-- The maps do not change under common suspensions of source and target. -/
theorem stableMap_shift (D : DegreeHomOver P Q) (z : P.Classes X.obj Y.obj) :
    S.stableMap (D.shift _ _ z) = S.stableMap z := by
  refine (S.stableMap_eq_iff _ _).2 ?_
  let e : hC.sph Q.1 X ⟶ hC.sph D.A (hC.sph P.1 X) :=
    ObjectProperty.homMk (sphereSumInv X.obj.smul_pt D.φ.lin D.φ.lin_smul)
  have h1 : F.map (hC.sphPush D.φ X) ≫ F.map e = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    exact congrArg F.map (ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦
      (sphereSumHomeomorph X.obj.smul_pt D.φ.lin).symm_apply_apply z))
  have h2 := S.extension.onStable_mapHom e (hC.sphPush D.ψ Y)
    (StableClassesOver.suspendHom D.A.Space z)
  have h3 := S.sph_onStable_suspend D.A (X := hC.sph P.1 X) (Y := hC.sph P.2 Y) z
  refine (congrArg (S.sph Q.1 X ≫ ·) h2).trans ?_
  rw [← S.sph_sum D.φ X, ← S.sph_sum D.ψ Y, reassoc_of% S.stableMap_comp_sph z,
    ← reassoc_of% h3]
  simp only [Category.assoc]
  rw [reassoc_of% h1]

/-- The map of the class of a map `h : S^U ∧ X → S^V ∧ Y`. -/
theorem stableMap_ofMap (h : hC.sph P.1 X ⟶ hC.sph P.2 Y) :
    S.stableMap (P := P) (StableClassesOver.ofMap 𝒜 _ _ (map h.hom)) ≫ S.sph P.2 Y =
      S.sph P.1 X ≫ F.map h :=
  (S.stableMap_comp_sph _).trans
    (congrArg (S.sph P.1 X ≫ ·) (S.extension.onStable_ofMap h))

/-- **The map depends only on the class in the group of the degree** `U - V`. -/
theorem stableMap_transition (h : P.degree = Q.degree) (z : P.Classes X.obj Y.obj) :
    S.stableMap (transition _ _ h z) = S.stableMap z := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  rw [← S.stableMap_shift D', transition_spec h D D', S.stableMap_shift]

/-- The class of the identity acts as the identity. -/
theorem stableMap_id (A : GradedRepOver 𝒜) :
    S.stableMap (P := (A, A)) (X := X) (Y := X) (StableClassesOver.ofMap 𝒜 _ _ (.id G _)) = 𝟙 _ :=
      by
  rw [← cancel_mono (S.sph A X), Category.id_comp]
  refine (S.stableMap_ofMap (P := (A, A)) (𝟙 (hC.sph A X))).trans ?_
  rw [F.map_id, Category.comp_id]

/-- The exchange of two suspension isomorphisms, one of them for a complex representation. -/
theorem sph_sph_twist (A : GradedRepOver 𝒜) {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory)
    :
    S.sph A X ≫ S.sph ⟨⟨W, 0⟩, hW⟩ (hC.sph A X) = S.sph ⟨⟨W, 0⟩, hW⟩ X ≫ S.sph A
      (hC.sph ⟨⟨W, 0⟩, hW⟩ X) ≫
      F.map (ObjectProperty.homMk (twist A.Space (GradedRep.Space ⟨W, 0⟩) X.obj) :
        hC.sph A (hC.sph ⟨⟨W, 0⟩, hW⟩ X) ⟶ hC.sph ⟨⟨W, 0⟩, hW⟩ (hC.sph A X)) := by
  rw [sph_zero, sph_zero, reassoc_of% S.sph_rep_twist A hW X, Category.assoc,
    reassoc_of% S.sph_naturality A (hC.repRelabelHom hW X), ← F.map_comp, ← F.map_comp]
  refine congrArg (S.rep W hW X ≫ S.sph A _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
  refine smash₂_ext fun a w x ↦ ?_
  exact (comp_eq_of_eq (twist A.Space W X.obj) (repRelabel W ((suspension A.Space).obj X.obj))
    (twist_mk X.obj a w x) (relabel_mk _ (repMarking W).map_smul ((suspension A.Space).obj X.obj) w
      (Smash.mk a x))).trans
      (comp_eq_of_eq ((suspension A.Space).map (repRelabel W X.obj))
        (twist A.Space (GradedRep.Space ⟨W, 0⟩) X.obj) (suspension_map_mk _ a (relabel_mk _
          (repMarking W).map_smul X.obj w x)) (twist_mk X.obj a _ x)).symm

end Extension

/-! ### The values on stable maps of arbitrary degrees -/

section Total

variable [C.IsClosedUnderIsomorphisms] [Preadditive 𝒟] (S : SuspensionFunctorOver hC F)
  (hF : IsHalfExact F) {X Y Z : C.FullSubcategory}

/-- **The value of `F` on the sum of the groups of stable maps**: the homomorphism
`⨁ ω_aᴳ(X; Y) → Hom(F(X), F(Y))`. -/
def total : ClassSumOver 𝒜 X.obj Y.obj →+ (F.obj X ⟶ F.obj Y) :=
  ClassSumOver.lift fun _ ↦ AddMonoidHom.mk' S.stableMap (S.stableMap_add hF)

theorem total_degreeClass (P : DegreePairOver 𝒜) (z : P.Classes X.obj Y.obj) :
    S.total hF (ClassSumOver.degreeClass P z) = S.stableMap z :=
  ClassSumOver.lift_degreeClass (fun P ↦ AddMonoidHom.mk' (S.stableMap (P := P) (X := X) (Y := Y))
    (S.stableMap_add hF)) (fun h z ↦ S.stableMap_transition h z) P z

/-- **The values on composites.** -/
theorem total_comp (x : ClassSumOver 𝒜 Y.obj Z.obj) (y : ClassSumOver 𝒜 X.obj Y.obj) :
    S.total hF (ClassSumOver.comp x y) = S.total hF y ≫ S.total hF x := by
  induction x, y using ClassSumOver.induction₂ with
  | of A B D w z =>
    rw [ClassSumOver.comp_degreeClass, total_degreeClass, total_degreeClass, total_degreeClass]
    exact S.stableMap_comp w z
  | add_left x x' y h h' =>
    simp only [map_add, AddMonoidHom.add_apply, h, h', Preadditive.comp_add]
  | add_right x y y' h h' => simp only [map_add, h, h', Preadditive.add_comp]

theorem total_id : S.total hF (ClassSumOver.id X.obj) = 𝟙 (F.obj X) :=
  (S.total_degreeClass hF _ _).trans (S.stableMap_id _)

theorem total_push (g : Y ⟶ Z) (x : ClassSumOver 𝒜 X.obj Y.obj) :
    S.total hF (ClassSumOver.push g.hom x) = S.total hF x ≫ F.map g := by
  induction x using ClassSumOver.induction_on with
  | of P z =>
    rw [ClassSumOver.push_degreeClass, total_degreeClass, total_degreeClass]
    have h1 := S.stableMap_map (𝟙 X) g z
    rw [F.map_id, Category.id_comp] at h1
    have h2 : repSmashMap X.obj.smul_pt X.obj.smul_pt P.1.Space (map (𝟙 X : X ⟶ X).hom) =
        .id G Smash.base := ClassSumOver.repSmashMap_id_hom X.obj P.1
    rw [h2] at h1
    exact h1
  | add x y h h' => simp only [map_add, h, h', Preadditive.add_comp]

theorem total_pull (f : Z ⟶ X) (x : ClassSumOver 𝒜 X.obj Y.obj) :
    S.total hF (ClassSumOver.pull f.hom x) = F.map f ≫ S.total hF x := by
  induction x using ClassSumOver.induction_on with
  | of P z =>
    rw [ClassSumOver.pull_degreeClass, total_degreeClass, total_degreeClass]
    have h1 := S.stableMap_map f (𝟙 Y) z
    rw [F.map_id, Category.comp_id] at h1
    have h2 : repSmashMap Y.obj.smul_pt Y.obj.smul_pt P.2.Space (map (𝟙 Y : Y ⟶ Y).hom) =
        .id G Smash.base := ClassSumOver.repSmashMap_id_hom Y.obj P.2
    rw [h2] at h1
    exact h1
  | add x y h h' => simp only [map_add, h, h', Preadditive.comp_add]

end Total

/-! ### Products along a map -/

section Along

variable [C.IsClosedUnderIsomorphisms] [Preadditive 𝒟] (S : SuspensionFunctorOver hC F)
  (hF : IsHalfExact F) {K K₁ K₂ : PointedGSpace.{u} G} {Y Y' Y₁ Y₁' : C.FullSubcategory}

/-- **The homomorphism** `⨁ ω_a(K; S⁰) → Hom(F(Y), F(Y'))` of a pointed `G`-map
`θ : Y → K ∧ Y'`. -/
def along (θ : SmashMap K Y.obj Y'.obj) :
    ClassSumOver 𝒜 K (pointedZeroSphere G) →+ (F.obj Y ⟶ F.obj Y') :=
  (S.total hF).comp (ClassSumOver.capSum θ)

theorem along_degreeClass (θ : SmashMap K Y.obj Y'.obj) (P : DegreePairOver 𝒜)
    (z : P.Classes K (pointedZeroSphere G)) :
    S.along hF θ (ClassSumOver.degreeClass P z) = S.stableMap (P.cap θ z) :=
  (congrArg (S.total hF) (ClassSumOver.capSum_degreeClass θ P z)).trans (S.total_degreeClass hF P _)

/-- **The rule for composites**, which contains the associativity of the products. -/
theorem along_comp {θ : SmashMap K Y.obj Y'.obj} {δ : SmashMap K₁ K K₂}
    {θ₁ : SmashMap K₁ Y.obj Y₁.obj} {θ₂ : SmashMap K₂ Y₁.obj Y'.obj}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (x : ClassSumOver 𝒜 K₂ (pointedZeroSphere G)) (y : ClassSumOver 𝒜 K₁ (pointedZeroSphere G)) :
    S.along hF θ (ClassSumOver.comp x (ClassSumOver.capSum δ y)) =
      S.along hF θ₁ y ≫ S.along hF θ₂ x :=
  (congrArg (S.total hF) (ClassSumOver.capSum_comp h x y)).trans (S.total_comp hF _ _)

/-- **Naturality.** -/
theorem map_along {θ : SmashMap K Y.obj Y'.obj} {θ₁ : SmashMap K₁ Y₁.obj Y₁'.obj} {α : K ⟶ K₁}
    {β : Y ⟶ Y₁} {β' : Y' ⟶ Y₁'} (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧
      θ₁.1 ((map β.hom).1 y) = Smash.mk ((map α).1 k) ((map β'.hom).1 y'))
    (x : ClassSumOver 𝒜 K₁ (pointedZeroSphere G)) :
    F.map β ≫ S.along hF θ₁ x = S.along hF θ (ClassSumOver.pull α x) ≫ F.map β' :=
  (S.total_pull hF β _).symm.trans ((congrArg (S.total hF) (ClassSumOver.pull_capSum h x)).trans
    (S.total_push hF β' _))

/-- **The action of the ring of stable maps of spheres**: along the map `y ↦ 1 ∧ y` the product of
the ring corresponds to the composite in the reversed order. -/
theorem along_pointMap_mul (x y : CohomotopyRingOver 𝒜) :
    S.along hF (Y := Y) (Y' := Y) (pointMap Y.obj) (x * y) =
      S.along hF (Y' := Y) (pointMap Y.obj) y ≫ S.along hF (Y' := Y) (pointMap Y.obj) x :=
  (congrArg (S.total hF) (ClassSumOver.capSum_pointMap_mul Y.obj x y)).trans (S.total_comp hF _ _)

theorem along_pointMap_one :
    S.along hF (Y := Y) (Y' := Y) (pointMap Y.obj) (1 : CohomotopyRingOver 𝒜) = 𝟙 _ :=
  (congrArg (S.total hF) (ClassSumOver.capSum_pointMap_id Y.obj)).trans (S.total_id hF)

/-- The action of the stable maps of spheres is natural. -/
theorem map_along_pointMap (β : Y ⟶ Y')
    (r : ClassSumOver 𝒜 (pointedZeroSphere G) (pointedZeroSphere G)) :
    F.map β ≫ S.along hF (Y' := Y') (pointMap Y'.obj) r =
      S.along hF (Y' := Y) (pointMap Y.obj) r ≫ F.map β := by
  have h1 : ∀ y : Y.obj, ∃ (k : pointedZeroSphere.{u} G) (y' : Y.obj),
      (pointMap Y.obj).1 y = Smash.mk k y' ∧ (pointMap Y'.obj).1 ((map β.hom).1 y) =
        Smash.mk ((map (𝟙 (pointedZeroSphere.{u} G))).1 k) ((map β.hom).1 y') :=
    fun y ↦ ⟨Sum.inl PUnit.unit, y, rfl, rfl⟩
  have h2 := S.map_along hF h1 r
  rwa [ClassSumOver.pull_id] at h2

variable {X : Type u} [TopologicalSpace X] [MulAction G X]
  (Δ : DiagonalMap (addBasepoint X) Y.obj)

/-- **Agreement with the action of the stable cohomotopy of a point.** -/
theorem along_ofPoint (r : CohomotopyRingOver 𝒜) :
    S.along hF Δ.toMap (SpaceCohomotopyOver.ofPoint 𝒜 X r) =
      S.along hF (Y' := Y) (pointMap Y.obj) r :=
  congrArg (S.total hF (X := Y) (Y := Y)) (ClassSumOver.capSum_pull_counit Δ r)

theorem along_mul (x y : SpaceCohomotopyOver 𝒜 X) :
    S.along hF Δ.toMap (x * y) = S.along hF Δ.toMap y ≫ S.along hF Δ.toMap x :=
  S.along_comp hF Δ.assoc x y

theorem along_one : S.along hF Δ.toMap (1 : SpaceCohomotopyOver 𝒜 X) = 𝟙 _ :=
  (congrArg (S.total hF) (SpaceCohomotopyOver.along_one Δ)).trans (S.total_id hF)

/-- The map `S^U ∧ Y → S^V ∧ Y'` as a map of the suspensions with `U ⊕ ℝ⁰` and `V ⊕ ℝ⁰`. -/
def markedHom {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    (k : hC.suspension.repObj hU Y ⟶ hC.suspension.repObj hV Y') :
    hC.sph ⟨⟨U, 0⟩, hU⟩ Y ⟶ hC.sph ⟨⟨V, 0⟩, hV⟩ Y' := ObjectProperty.homMk
  ((smashLeft onePoint_smul_infty onePoint_smul_infty Y'.obj.smul_pt (markSphere V)).comp
    ((map k.hom).comp (smashLeft onePoint_smul_infty onePoint_smul_infty Y.obj.smul_pt
      (unmarkSphere U))))

theorem repRelabelHom_comp_markedHom {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    (k : hC.suspension.repObj hU Y ⟶ hC.suspension.repObj hV Y') :
    hC.repRelabelHom hU Y ≫ markedHom hU hV k = k ≫ hC.repRelabelHom hV Y' := by
  refine ObjectProperty.hom_ext _ (smash_ext fun u y ↦ ?_)
  exact congrArg (fun z ↦ (smashLeft onePoint_smul_infty onePoint_smul_infty Y'.obj.smul_pt
    (markSphere V)).1 ((map k.hom).1 (Smash.mk z y))) (unmarkSphere_markSphere U u)

/-- The class along `θ` of the stable map of `f : S^U ∧ K → S^V`. -/
theorem cap_stableOfMapOver {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    {θ : SmashMap K Y.obj Y'.obj}
    {f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞}
    {k : hC.suspension.repObj hU Y ⟶ hC.suspension.repObj hV Y'}
    (h : ∀ u y, ∃ l y', θ.1 y = Smash.mk l y' ∧
      (map k.hom).1 (Smash.mk u y) = Smash.mk (f.1 (Smash.mk u l)) y') :
    DegreePairOver.cap θ (DegreePairOver.ofReps hU hV) (stableOfMapOver hU hV f) =
      StableClassesOver.ofMap 𝒜 (hC.sph ⟨⟨U, 0⟩, hU⟩ Y).obj.smul_pt
        (hC.sph ⟨⟨V, 0⟩, hV⟩ Y').obj.smul_pt (map (markedHom hU hV k).hom) := by
  refine StableClassesOver.cap_ofMap Y.obj.smul_pt fun u y ↦ ?_
  obtain ⟨l, y', h1, h2⟩ := h ((unmarkSphere U).1 u) y
  refine ⟨l, y', (markSphere V).1 (f.1 (Smash.mk ((unmarkSphere U).1 u) l)), h1, rfl, ?_⟩
  exact congrArg (smashLeft onePoint_smul_infty onePoint_smul_infty
    Y'.obj.smul_pt (markSphere V)).1 h2

/-- The value on the class of a stable map whose class along `θ` is that of a map
`k : S^U ∧ Y → S^V ∧ Y'`. -/
theorem along_of_cap_eq_ofMap {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜)
    {θ : SmashMap K Y.obj Y'.obj} {z : Classes K (pointedZeroSphere G)
      (DegreePairOver.ofReps hU hV)}
    {k : hC.suspension.repObj hU Y ⟶ hC.suspension.repObj hV Y'}
    (h : DegreePairOver.cap θ (DegreePairOver.ofReps hU hV) z =
      StableClassesOver.ofMap 𝒜 (hC.sph ⟨⟨U, 0⟩, hU⟩ Y).obj.smul_pt
        (hC.sph ⟨⟨V, 0⟩, hV⟩ Y').obj.smul_pt (map (markedHom hU hV k).hom)) :
    S.along hF θ (ClassSumOver.degreeClass (DegreePairOver.ofReps hU hV) z) ≫ S.rep V hV Y' =
      S.rep U hU Y ≫ F.map k := by
  have h1 : S.along hF θ (ClassSumOver.degreeClass (DegreePairOver.ofReps hU hV) z) = S.stableMap
      (P := DegreePairOver.ofReps hU hV) (StableClassesOver.ofMap 𝒜
        (hC.sph ⟨⟨U, 0⟩, hU⟩ Y).obj.smul_pt (hC.sph ⟨⟨V, 0⟩, hV⟩ Y').obj.smul_pt
          (map (markedHom hU hV k).hom)) :=
    (S.along_degreeClass hF θ _ _).trans (congrArg S.stableMap h)
  have h2 : S.along hF θ (ClassSumOver.degreeClass (DegreePairOver.ofReps hU hV) z) ≫
      S.sph ⟨⟨V, 0⟩, hV⟩ Y' = S.sph ⟨⟨U, 0⟩, hU⟩ Y ≫ F.map (markedHom hU hV k) :=
    (congrArg (· ≫ S.sph ⟨⟨V, 0⟩, hV⟩ Y') h1).trans
      (S.stableMap_ofMap (P := DegreePairOver.ofReps hU hV) (markedHom hU hV k))
  have h3 := S.sph_zero hU Y
  have h4 := S.sph_zero hV Y'
  rw [← cancel_mono (F.map (hC.repRelabelHom hV Y')), Category.assoc, Category.assoc, ← h4,
    ← F.map_comp, ← repRelabelHom_comp_markedHom, F.map_comp, ← Category.assoc (S.rep U hU Y), ← h3]
  exact h2

/-- **The value on the element of a map** `f : S^U ∧ K → S^V`: if `k : S^U ∧ Y → S^V ∧ Y'` is the
map with `k(u ∧ y) = f(u ∧ k) ∧ y'` for `θ(y) = k ∧ y'`, then the value corresponds to the map
induced by `k` under the suspension isomorphisms. -/
theorem along_ofMap {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) {θ : SmashMap K Y.obj Y'.obj}
    {f : PointedEquivariantMap G (RepSuspension G U K.smul_pt) (OnePoint V) Smash.base ∞}
    {k : hC.suspension.repObj hU Y ⟶ hC.suspension.repObj hV Y'}
    (h : ∀ u y, ∃ l y', θ.1 y = Smash.mk l y' ∧
      (map k.hom).1 (Smash.mk u y) = Smash.mk (f.1 (Smash.mk u l)) y') :
    S.along hF θ (ClassSumOver.ofMap hU hV f) ≫ S.rep V hV Y' = S.rep U hU Y ≫ F.map k :=
  S.along_of_cap_eq_ofMap hF hU hV (cap_stableOfMapOver hU hV h)

end Along

/-! ### Degrees -/

section Degrees

variable [C.IsClosedUnderIsomorphisms] {Y Y' : C.FullSubcategory}

/-- A notion of degree for the morphisms between the values of a functor with suspension
isomorphisms: the induced maps have degree `0`, the suspension isomorphisms have degrees which
depend only on the representation, and degrees add under composition. -/
structure DegreeRelation (S : SuspensionFunctorOver hC F) (A : Type*)
    [AddCommGroup A] where
  /-- The morphism has degree `a`. -/
  Has : ∀ {X Y : C.FullSubcategory}, (F.obj X ⟶ F.obj Y) → A → Prop
  /-- The degree of the suspension isomorphism of `V`. -/
  ρ : ∀ V : ComplexRep G, V ∈ 𝒜 → A
  /-- The degree of the suspension isomorphism of the line. -/
  ι : A
  comp : ∀ {X Y Z : C.FullSubcategory} {f : F.obj X ⟶ F.obj Y} {g : F.obj Y ⟶ F.obj Z} {a b : A},
    Has f a → Has g b → Has (f ≫ g) (a + b)
  map : ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y), Has (F.map f) 0
  rep : ∀ V hV X, Has (S.rep V hV X) (ρ V hV)
  rep_inv : ∀ V hV X, Has (inv (S.rep V hV X)) (-ρ V hV)
  line : ∀ X, Has (S.line X) ι
  line_inv : ∀ X, Has (inv (S.line X)) (-ι)

namespace DegreeRelation

variable {S : SuspensionFunctorOver hC F} {A : Type*} [AddCommGroup A] (H : S.DegreeRelation A)

/-- The degree of the suspension isomorphism of `V ⊕ ℝⁿ`. -/
def deg (U : GradedRepOver 𝒜) : A := H.ρ U.rep U.mem + U.n • H.ι

theorem has_sph (U : GradedRepOver 𝒜) (X : C.FullSubcategory) : H.Has (S.sph U X) (H.deg U) := by
  obtain ⟨⟨V, n⟩, hV⟩ := U
  induction n generalizing X with
  | zero =>
    have h := H.comp (H.rep V hV X) (H.map (hC.repRelabelHom hV X))
    rwa [add_zero, ← add_zero (H.ρ V hV), ← zero_nsmul H.ι] at h
  | succ n ih =>
    have h := H.comp (H.line X) (H.comp (ih (hC.lineObj X) hV) (H.map (hC.linePushHom hV n X)))
    have h1 : H.ι + (H.deg ⟨⟨V, n⟩, hV⟩ + 0) = H.deg ⟨⟨V, n + 1⟩, hV⟩ := by
      simp only [deg, succ_nsmul]
      abel
    rwa [h1] at h

theorem has_inv_sph (U : GradedRepOver 𝒜) (X : C.FullSubcategory) :
    H.Has (inv (S.sph U X)) (-H.deg U) := by
  obtain ⟨⟨V, n⟩, hV⟩ := U
  induction n generalizing X with
  | zero =>
    have h := H.comp (H.map (inv (hC.repRelabelHom hV X))) (H.rep_inv V hV X)
    have h2 : inv (S.sph ⟨⟨V, 0⟩, hV⟩ X) = F.map (inv (hC.repRelabelHom hV X)) ≫ inv
      (S.rep V hV X) :=
      IsIso.inv_eq_of_hom_inv_id (by
        rw [S.sph_zero, Category.assoc, ← F.map_comp_assoc, IsIso.hom_inv_id, F.map_id,
          Category.id_comp, IsIso.hom_inv_id])
    rw [h2]
    have h1 : 0 + -H.ρ V hV = -H.deg ⟨⟨V, 0⟩, hV⟩ := by simp only [deg, zero_nsmul]; abel
    rwa [h1] at h
  | succ n ih =>
    have h := H.comp (H.map (inv (hC.linePushHom hV n X)))
      (H.comp (ih (hC.lineObj X) hV) (H.line_inv X))
    have h2 : inv (S.sph ⟨⟨V, n + 1⟩, hV⟩ X) = F.map (inv (hC.linePushHom hV n X)) ≫
        inv (S.sph ⟨⟨V, n⟩, hV⟩ (hC.lineObj X)) ≫ inv (S.line X) :=
      IsIso.inv_eq_of_hom_inv_id (by
        rw [S.sph_succ, Category.assoc, Category.assoc, ← F.map_comp_assoc, IsIso.hom_inv_id,
          F.map_id, Category.id_comp, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id])
    rw [h2]
    have h1 : 0 + (-H.deg ⟨⟨V, n⟩, hV⟩ + -H.ι) = -H.deg ⟨⟨V, n + 1⟩, hV⟩ := by
      simp only [deg, succ_nsmul]
      abel
    rwa [h1] at h

/-- **The map of a stable map `S^U ∧ Y → S^V ∧ Y'` has the degree `U - V`.** -/
theorem has_stableMap {P : DegreePairOver 𝒜} (z : P.Classes Y.obj Y'.obj) :
    H.Has (S.stableMap z) (H.deg P.1 - H.deg P.2) := by
  obtain ⟨M, hM, c, hc⟩ : ∃ (M : ComplexRep G) (hM : M ∈ 𝒜) (c : RepClasses _ _ M),
      stableClassOver hM c = z := by
    induction z using stableClassOver_induction with | _ M hM c
    exact ⟨M, hM, c, rfl⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.repObj hM (hC.sph P.1 Y) ⟶ hC.suspension.repObj hM (hC.sph P.2 Y') :=
    ObjectProperty.homMk f
  have h1 : S.extension.onStable (hC.sph P.1 Y) (hC.sph P.2 Y') z =
      S.rep M hM _ ≫ F.map k ≫ inv (S.rep M hM _) :=
    (congrArg _ hc.symm).trans (S.extension.onStable_mk hM k.hom)
  have h2 := H.comp (H.has_sph P.1 Y) (H.comp (H.comp (H.rep M hM (hC.sph P.1 Y))
    (H.comp (H.map k) (H.rep_inv M hM (hC.sph P.2 Y')))) (H.has_inv_sph P.2 Y'))
  have h3 : H.deg P.1 + (H.ρ M hM + (0 + -H.ρ M hM) + -H.deg P.2) = H.deg P.1 - H.deg P.2 := by
    abel
  rw [h3] at h2
  refine (congrArg (H.Has · _) ?_).mpr h2
  exact congrArg (fun k ↦ S.sph P.1 Y ≫ k ≫ inv (S.sph P.2 Y')) h1

end DegreeRelation

end Degrees

end SuspensionFunctorOver

end TopComb
