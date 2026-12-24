module

public import TopComb.EquivariantHomotopy.CohomotopyModules.SphereFunctors
public import TopComb.EquivariantHomotopy.CohomotopyModules.SmashSpace
public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyWedges

/-!
# The operators of stable maps of spheres

Let `F` be a functor with suspension isomorphisms `F(X) ≅ F(S^U ∧ X)` for the representations
`U = V ⊕ ℝⁿ`. Each stable map `z ∈ ω₀ᴳ(S^U; S^V)` gives a natural endomorphism of `F`, namely the
composite `F(X) ≅ F(S^U ∧ X) → F(S^V ∧ X) ≅ F(X)` of the map induced by `z ∧ X` with the suspension
isomorphisms. This is the action of the stable homotopy groups of spheres on an equivariant homology
or cohomology theory (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3,
p. 193–194).

* `SuspensionFunctor.extension`: the functor `F` on stable maps.
* `SuspensionFunctor.op`: the operator of `z`.
* `SuspensionFunctor.op_add`: the operators are additive in `z`, for all pairs `(U, V)`.
* `SuspensionFunctor.op_transition`: the operator depends only on the element of the group of
  degree `U - V` which `z` represents.
* `SuspensionFunctor.op_compose`: composites of operators are operators.
* `SuspensionFunctor.op_naturality`, `SuspensionFunctor.op_rep`: compatibility with induced maps and
  with the suspension isomorphisms of complex representations.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟]
  {F : C.FullSubcategory ⥤ 𝒟}

theorem comp_eq_comp_of_squares {X Y Z X' Y' Z' : 𝒟} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
    {g' : Y' ⟶ Z'} {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} (h : g ≫ c = b ≫ g')
    (h' : f ≫ b = a ≫ f') : a ≫ f' ≫ g' = (f ≫ g) ≫ c := by
  rw [Category.assoc, h, reassoc_of% h']

/-- A diagram chase: `z'` and `z` are compatible with `b`, if `e'` and `e` correspond under the
exchange maps `t₁` and `t₂`. -/
theorem exchange_aux {X X' U U' BU BU' V V' : 𝒟} {b : X ⟶ X'} {z : X ⟶ X} {z' : X' ⟶ X'}
    {u : X ⟶ U} {v : X ⟶ V} {u' : X' ⟶ U'} {v' : X' ⟶ V'} {e : U ⟶ V} {e' : U' ⟶ V'}
    {bu : U ⟶ BU} {bv : V ⟶ BU'} {be : BU ⟶ BU'} {t₁ : U' ⟶ BU} {t₂ : V' ⟶ BU'}
    (h1 : z' ≫ v' = u' ≫ e') (h2 : z ≫ v = u ≫ e) (h3 : bu ≫ be = e ≫ bv)
    (h4 : e' ≫ t₂ = t₁ ≫ be) (h5 : u ≫ bu = b ≫ u' ≫ t₁) (h6 : v ≫ bv = b ≫ v' ≫ t₂) :
    ((b ≫ z') ≫ v') ≫ t₂ = ((z ≫ b) ≫ v') ≫ t₂ := by
  simp only [Category.assoc]
  rw [reassoc_of% h1, h4, ← h6, reassoc_of% h2, ← h3, reassoc_of% h5]

namespace SuspensionFunctor

variable (S : SuspensionFunctor hC F)

/-- **The functor `F` on stable maps**: a map `f : S^V ∧ X → S^V ∧ Y` gives the composite
`F(X) ≅ F(S^V ∧ X) → F(S^V ∧ Y) ≅ F(Y)`. -/
def extension : StableExtension hC.suspension F where
  act V {X Y} f := S.rep V X ≫ F.map f ≫ inv (S.rep V Y)
  act_comp V {X Y Z} f g := by
    simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  act_suspHom V {X Y} f := by
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (S.rep_naturality V f).symm
  act_congr V {X Y} f g h := by rw [S.map_congr f g h]
  act_sum {U V W} φ hφ X Y f f' h := by
    rw [← Category.assoc, IsIso.comp_inv_eq, ← S.rep_sum φ hφ X, ← S.rep_sum φ hφ Y]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← F.map_comp, h, F.map_comp, ← Category.assoc (S.rep U _), ← S.rep_naturality]
    simp only [Category.assoc]

theorem act_comp_rep (V : ComplexRep G) {X Y : C.FullSubcategory}
    (f : hC.suspension.obj V X ⟶ hC.suspension.obj V Y) :
    S.extension.act V f ≫ S.rep V Y = S.rep V X ≫ F.map f := by
  change (S.rep V X ≫ F.map f ≫ inv (S.rep V Y)) ≫ S.rep V Y = _
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The value on a composite of stable maps. -/
theorem onStable_compose {X Y Z : C.FullSubcategory}
    (w : StableClasses Y.obj.smul_pt Z.obj.smul_pt)
    (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    S.extension.onStable X Z (StableClasses.compose w z) =
      S.extension.onStable X Y z ≫ S.extension.onStable Y Z w := by
  obtain ⟨M, d, c, rfl, rfl⟩ := StableClasses.exists_common_pair w z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨f', rfl⟩ := Quotient.exists_rep d
  let k : hC.suspension.obj M.rep X ⟶ hC.suspension.obj M.rep Y := ObjectProperty.homMk f
  let k' : hC.suspension.obj M.rep Y ⟶ hC.suspension.obj M.rep Z := ObjectProperty.homMk f'
  refine (congrArg _ (StableClasses.compose_stableClass _ _)).trans ?_
  refine (S.extension.onStable_mk M.rep (k ≫ k')).trans ((S.extension.act_comp _ k k').trans ?_)
  exact (congrArg₂ (· ≫ ·) (S.extension.onStable_mk M.rep k)
    (S.extension.onStable_mk M.rep k')).symm

variable [C.IsClosedUnderIsomorphisms]

/-- **The exchange of two suspension isomorphisms**, for `A = V ⊕ ℝⁿ` and a complex representation
`W`. -/
theorem sph_rep_twist (A : GradedRep G) (W : ComplexRep G) (X : C.FullSubcategory) :
    S.sph A X ≫ S.rep W (hC.sph A X) =
      S.rep W X ≫ S.sph A (hC.suspension.obj W X) ≫
        F.map (ObjectProperty.homMk (twist A.Space W X.obj) :
          hC.sph A (hC.suspension.obj W X) ⟶ hC.suspension.obj W (hC.sph A X)) := by
  let N : GradedRep G := ⟨W.prod A.rep, A.n⟩
  let φ : SumIso (⟨W, 0⟩ : GradedRep G) A N := ⟨.refl ℂ _, fun _ _ ↦ rfl, zero_add _⟩
  let ψ : SumIso A (⟨W, 0⟩ : GradedRep G) N :=
    ⟨LinearEquiv.prodComm ℂ _ _, fun _ _ ↦ rfl, add_zero _⟩
  let k : hC.suspension.obj W (hC.sph A X) ⟶ hC.sph N X :=
    hC.repRelabelHom W (hC.sph A X) ≫ hC.sphPush φ X
  have h1 := S.sph_sum φ X
  rw [← S.sph_sum ψ X, sph_zero, sph_zero] at h1
  simp only [Category.assoc] at h1
  have h2 := S.sph_naturality A (hC.repRelabelHom W X)
  rw [reassoc_of% h2, ← F.map_comp, ← F.map_comp] at h1
  rw [← cancel_mono (F.map k)]
  simp only [Category.assoc]
  refine h1.trans ?_
  rw [← F.map_comp]
  refine congrArg (S.rep W X ≫ S.sph A _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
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
theorem sph_onStable_suspend (A : GradedRep G) {X Y : C.FullSubcategory}
    (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    S.sph A X ≫ S.extension.onStable (hC.sph A X) (hC.sph A Y)
        (StableClasses.suspend A.Space z) =
      S.extension.onStable X Y z ≫ S.sph A Y := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.obj M.rep X ⟶ hC.suspension.obj M.rep Y := ObjectProperty.homMk f
  let k' : hC.suspension.obj M.rep (hC.sph A X) ⟶ hC.suspension.obj M.rep (hC.sph A Y) :=
    ObjectProperty.homMk (suspendMap A.Space f)
  have h1 := S.extension.onStable_mk M.rep k
  have h2 : S.extension.onStable (hC.sph A X) (hC.sph A Y)
      (StableClasses.suspend A.Space (stableClass (.mk f))) = S.extension.act M.rep k' :=
    (congrArg _ (StableClasses.suspend_stableClass A.Space _)).trans
      (S.extension.onStable_mk M.rep k')
  refine (congrArg (S.sph A X ≫ ·) h2).trans (Eq.trans ?_ (congrArg (· ≫ S.sph A Y) h1).symm)
  rw [← cancel_mono (S.rep M.rep (hC.sph A Y)), Category.assoc, Category.assoc, act_comp_rep,
    sph_rep_twist, reassoc_of% S.act_comp_rep M.rep k, reassoc_of% S.sph_rep_twist A M.rep X,
    reassoc_of% S.sph_naturality A k, ← F.map_comp, ← F.map_comp]
  refine congrArg (S.rep M.rep X ≫ S.sph A _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
  refine hom_ext_apply fun y ↦ ?_
  induction y using Smash.mk_induction with
  | h a z =>
    cases a with
    | infty =>
      refine (congrArg _ (Smash.mk_left _)).trans (Eq.trans ?_ (congrArg _ (Smash.mk_left _)).symm)
      exact ((twist A.Space M.rep X.obj ≫ k'.hom).2).trans
        (((suspension A.Space).map k.hom ≫ twist A.Space M.rep Y.obj).2).symm
    | coe a => exact suspendMap_insertPoint f a z

/-! ### Stable maps in arbitrary degrees -/

/-- **The map** `F(X) → F(Y)` **of a stable map** `z ∈ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`: the composite of
`F(X) ≅ F(S^U ∧ X) → F(S^V ∧ Y) ≅ F(Y)`. -/
def stableMap {P : DegreePair G} {X Y : C.FullSubcategory} (z : P.Classes X.obj Y.obj) :
    F.obj X ⟶ F.obj Y :=
  S.sph P.1 X ≫ S.extension.onStable (hC.sph P.1 X) (hC.sph P.2 Y) z ≫ inv (S.sph P.2 Y)

variable {P Q : DegreePair G} {X Y Z : C.FullSubcategory}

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
  have h1 := S.extension.onStable_add hC hF (X := hC.sph P.1 X) (Y := hC.sph P.2 Y) z w
  exact (congrArg (fun k ↦ S.sph P.1 X ≫ k ≫ inv (S.sph P.2 Y)) h1).trans (by
    rw [Preadditive.add_comp, Preadditive.comp_add]; rfl)

/-- The maps are natural. -/
theorem stableMap_map {X' Y' : C.FullSubcategory} (f : X' ⟶ X) (g : Y ⟶ Y')
    (z : P.Classes X.obj Y.obj) :
    S.stableMap (P := P) (X := X') (Y := Y') (StableClasses.map
      (repSmashMap X'.obj.smul_pt X.obj.smul_pt P.1.Space (map f.hom))
        (repSmashMap Y.obj.smul_pt Y'.obj.smul_pt P.2.Space (map g.hom)) z) =
      F.map f ≫ S.stableMap z ≫ F.map g := by
  refine (S.stableMap_eq_iff _ _).2 ?_
  have h1 := S.extension.onStable_map (hC.sphHom P.1 f) (hC.sphHom P.2 g) z
  refine (congrArg (S.sph P.1 X' ≫ ·) h1).trans ?_
  rw [Category.assoc, Category.assoc, S.sph_naturality P.2 g, reassoc_of% S.stableMap_comp_sph z,
    reassoc_of% S.sph_naturality P.1 f]

/-- The map of a composite of stable maps. -/
theorem stableMap_compose {A B D : GradedRep G}
    (w : StableClasses (suspBase B.Space Y.obj.smul_pt) (suspBase D.Space Z.obj.smul_pt))
    (z : StableClasses (suspBase A.Space X.obj.smul_pt) (suspBase B.Space Y.obj.smul_pt)) :
    S.stableMap (P := (A, D)) (X := X) (Y := Z) (StableClasses.compose w z) =
      S.stableMap (P := (A, B)) z ≫ S.stableMap (P := (B, D)) w := by
  refine (S.stableMap_eq_iff _ _).2 ?_
  have h1 := S.onStable_compose (X := hC.sph A X) (Y := hC.sph B Y) (Z := hC.sph D Z) w z
  refine (congrArg (S.sph A X ≫ ·) h1).trans ?_
  have h2 := S.stableMap_comp_sph (P := (B, D)) w
  have h3 := S.stableMap_comp_sph (P := (A, B)) z
  exact comp_eq_comp_of_squares h2 h3

/-- The maps do not change under common suspensions of source and target. -/
theorem stableMap_shift (D : DegreeHom P Q) (z : P.Classes X.obj Y.obj) :
    S.stableMap (D.shift _ _ z) = S.stableMap z := by
  refine (S.stableMap_eq_iff _ _).2 ?_
  let e : hC.sph Q.1 X ⟶ hC.sph D.A (hC.sph P.1 X) :=
    ObjectProperty.homMk (sphereSumInv X.obj.smul_pt D.φ.lin D.φ.lin_smul)
  have h1 : F.map (hC.sphPush D.φ X) ≫ F.map e = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    exact congrArg F.map (ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦
      (sphereSumHomeomorph X.obj.smul_pt D.φ.lin).symm_apply_apply z))
  have h2 := S.extension.onStable_map e (hC.sphPush D.ψ Y)
    (StableClasses.suspend D.A.Space z)
  have h3 := S.sph_onStable_suspend D.A (X := hC.sph P.1 X) (Y := hC.sph P.2 Y) z
  refine (congrArg (S.sph Q.1 X ≫ ·) h2).trans ?_
  rw [← S.sph_sum D.φ X, ← S.sph_sum D.ψ Y, reassoc_of% S.stableMap_comp_sph z,
    ← reassoc_of% h3]
  simp only [Category.assoc]
  rw [reassoc_of% h1]

/-- The map of the class of a map `h : S^U ∧ X → S^V ∧ Y`. -/
theorem stableMap_classOfMap (h : hC.sph P.1 X ⟶ hC.sph P.2 Y) :
    S.stableMap (P := P) (StableClasses.classOfMap _ _ (map h.hom)) ≫ S.sph P.2 Y =
      S.sph P.1 X ≫ F.map h :=
  (S.stableMap_comp_sph _).trans
    (congrArg (S.sph P.1 X ≫ ·) (S.extension.onStable_classOfMap h))

/-- **The map depends only on the class in the group of the degree** `U - V`. -/
theorem stableMap_transition [Finite G] (h : P.degree = Q.degree) (z : P.Classes X.obj Y.obj) :
    S.stableMap (transition _ _ h z) = S.stableMap z := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  rw [← S.stableMap_shift D', transition_spec h D D', S.stableMap_shift]

/-- The class of the identity acts as the identity. -/
theorem stableMap_id (A : GradedRep G) :
    S.stableMap (P := (A, A)) (X := X) (Y := X) (StableClasses.classOfMap _ _ (.id G _)) = 𝟙 _ := by
  rw [← cancel_mono (S.sph A X), Category.id_comp]
  refine (S.stableMap_classOfMap (P := (A, A)) (𝟙 (hC.sph A X))).trans ?_
  rw [F.map_id, Category.comp_id]

/-! ### The operators -/

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The smash product with `X` as a map `ω₀ᴳ(S^U; S^V) → ω₀ᴳ(S^U ∧ X; S^V ∧ X)`. -/
def _root_.TopComb.DegreePair.smashWith (P : DegreePair G) (X : PointedGSpace.{u} G) :
    P.Classes (pointedZeroSphere G) (pointedZeroSphere G) →+ P.Classes X X :=
  StableClasses.smashSpace X.smul_pt

/-- **The operator of a stable map** `z ∈ ω₀ᴳ(S^U; S^V)`: the composite of the isomorphism
`F(X) ≅ F(S^U ∧ X)`, the map `F(S^U ∧ X) → F(S^V ∧ X)` of `z ∧ X`, and `F(S^V ∧ X) ≅ F(X)`. -/
def op (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G))
    (X : C.FullSubcategory) : F.obj X ⟶ F.obj X := S.stableMap (P.smashWith X.obj z)

/-- **The operators are additive**, for a half exact functor `F` and for all pairs `(U, V)`. -/
theorem op_add [Preadditive 𝒟] (hF : IsHalfExact F)
    (z w : P.Classes (pointedZeroSphere G) (pointedZeroSphere G)) (X : C.FullSubcategory) :
    S.op (z + w) X = S.op z X + S.op w X :=
  (congrArg S.stableMap (map_add (P.smashWith X.obj) z w)).trans (S.stableMap_add hF _ _)

/-- **The operators are natural** in `X`. -/
theorem op_naturality (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G))
    (f : X ⟶ Y) : S.op z X ≫ F.map f = F.map f ≫ S.op z Y := by
  have h1 := S.stableMap_map (𝟙 X) f (P.smashWith X.obj z)
  have h2 := S.stableMap_map f (𝟙 Y) (P.smashWith Y.obj z)
  rw [F.map_id, Category.id_comp] at h1
  rw [F.map_id, Category.comp_id] at h2
  refine h1.symm.trans (Eq.trans (congrArg _ ?_) h2)
  have h3 : ∀ (X : PointedGSpace.{u} G) (A : GradedRep G),
      repSmashMap X.smul_pt X.smul_pt A.Space (map (𝟙 X)) = .id G Smash.base :=
    fun X _ ↦ repSmashMap_id (hx₀ := X.smul_pt)
  refine (congrArg (fun k ↦ StableClasses.map k _ _) (h3 X.obj P.1)).trans ?_
  refine Eq.trans ?_ (congrArg (fun k ↦ StableClasses.map _ k _) (h3 Y.obj P.2)).symm
  exact StableClasses.map_smashSpace (map f.hom) z

/-- The operators do not change under common suspensions of source and target. -/
theorem op_shift (D : DegreeHom P Q)
    (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G)) (X : C.FullSubcategory) :
    S.op (D.shift _ _ z) X = S.op z X := by
  refine Eq.trans (congrArg S.stableMap ?_) (S.stableMap_shift D (P.smashWith X.obj z))
  exact StableClasses.smashSpace_shift X.obj.smul_pt D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul z

/-- The operator of a composite of stable maps. -/
theorem op_compose {A B D : GradedRep G}
    (w : Classes (pointedZeroSphere G) (pointedZeroSphere G) (B, D))
    (z : Classes (pointedZeroSphere G) (pointedZeroSphere G) (A, B)) (X : C.FullSubcategory) :
    S.op (P := (A, D)) (StableClasses.compose w z) X =
      S.op (P := (A, B)) z X ≫ S.op (P := (B, D)) w X :=
  (congrArg (S.stableMap (P := (A, D))) (StableClasses.smashSpace_compose X.obj.smul_pt w z)).trans
    (S.stableMap_compose _ _)

/-- **The operator of the class of a pointed** `G`-**map** `h : S^U → S^V` is
`F(X) ≅ F(S^U ∧ X) → F(S^V ∧ X) ≅ F(X)`, with the map induced by `h ∧ id`. -/
theorem op_classOfMap (h : PointedEquivariantMap G (OnePoint P.1.Space) (OnePoint P.2.Space) ∞ ∞)
    (X : C.FullSubcategory) :
    S.op (P := P) (StableClasses.classOfMap _ _ (smashLeft onePoint_smul_infty onePoint_smul_infty
      (ZeroSphere.fix.{u} G) h)) X ≫ S.sph P.2 X =
        S.sph P.1 X ≫ F.map (ObjectProperty.homMk (smashLeft onePoint_smul_infty
          onePoint_smul_infty X.obj.smul_pt h) : hC.sph P.1 X ⟶ hC.sph P.2 X) :=
  (congrArg (S.stableMap · ≫ S.sph P.2 X)
    (StableClasses.smashSpace_classOfMap X.obj.smul_pt h)).trans
      (S.stableMap_classOfMap (P := P) (X := X) (Y := X) (ObjectProperty.homMk
        (smashLeft onePoint_smul_infty onePoint_smul_infty X.obj.smul_pt h)))

/-- The exchange of two suspension isomorphisms, one of them for a complex representation. -/
theorem sph_sph_twist (A : GradedRep G) (W : ComplexRep G) (X : C.FullSubcategory) :
    S.sph A X ≫ S.sph ⟨W, 0⟩ (hC.sph A X) = S.sph ⟨W, 0⟩ X ≫ S.sph A (hC.sph ⟨W, 0⟩ X) ≫
      F.map (ObjectProperty.homMk (twist A.Space (GradedRep.Space ⟨W, 0⟩) X.obj) :
        hC.sph A (hC.sph ⟨W, 0⟩ X) ⟶ hC.sph ⟨W, 0⟩ (hC.sph A X)) := by
  rw [sph_zero, sph_zero, reassoc_of% S.sph_rep_twist A W X, Category.assoc,
    reassoc_of% S.sph_naturality A (hC.repRelabelHom W X), ← F.map_comp, ← F.map_comp]
  refine congrArg (S.rep W X ≫ S.sph A _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
  refine smash₂_ext fun a w x ↦ ?_
  exact (comp_eq_of_eq (twist A.Space W X.obj) (repRelabel W ((suspension A.Space).obj X.obj))
    (twist_mk X.obj a w x) (relabel_mk _ (repMarking W).map_smul ((suspension A.Space).obj X.obj) w
      (Smash.mk a x))).trans
      (comp_eq_of_eq ((suspension A.Space).map (repRelabel W X.obj))
        (twist A.Space (GradedRep.Space ⟨W, 0⟩) X.obj) (suspension_map_mk _ a (relabel_mk _
          (repMarking W).map_smul X.obj w x)) (twist_mk X.obj a _ x)).symm

theorem op_sph_zero (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G))
    (W : ComplexRep G) (X : C.FullSubcategory) :
    S.sph ⟨W, 0⟩ X ≫ S.op z (hC.sph ⟨W, 0⟩ X) = S.op z X ≫ S.sph ⟨W, 0⟩ X := by
  let B : GradedRep G := ⟨W, 0⟩
  let t : ∀ A : GradedRep G, hC.sph A (hC.sph B X) ⟶ hC.sph B (hC.sph A X) := fun A ↦
    ObjectProperty.homMk (twist A.Space B.Space X.obj)
  rw [← cancel_mono (S.sph P.2 (hC.sph B X)), ← cancel_mono (F.map (t P.2))]
  have h1 := S.stableMap_comp_sph (P.smashWith (hC.sph B X).obj z)
  have h2 := S.stableMap_comp_sph (P.smashWith X.obj z)
  have h3 := S.sph_onStable_suspend B (X := hC.sph P.1 X) (Y := hC.sph P.2 X)
    (P.smashWith X.obj z)
  have h4 : S.extension.onStable (hC.sph P.1 (hC.sph B X)) (hC.sph P.2 (hC.sph B X))
      (P.smashWith (hC.sph B X).obj z) ≫ F.map (t P.2) =
        F.map (t P.1) ≫ S.extension.onStable (hC.sph B (hC.sph P.1 X)) (hC.sph B (hC.sph P.2 X))
          (StableClasses.suspend B.Space (P.smashWith X.obj z)) := by
    have h5 := S.extension.onStable_map (𝟙 (hC.sph P.1 (hC.sph B X))) (t P.2)
      (P.smashWith (hC.sph B X).obj z)
    have h6 := S.extension.onStable_map (t P.1) (𝟙 (hC.sph B (hC.sph P.2 X)))
      (StableClasses.suspend B.Space (P.smashWith X.obj z))
    rw [F.map_id, Category.id_comp] at h5
    rw [F.map_id, Category.comp_id] at h6
    refine h5.symm.trans (Eq.trans (congrArg _ ?_) h6)
    exact StableClasses.map_twistMap_smashSpace B.Space X.obj.smul_pt z
  exact exchange_aux h1 h2 h3 h4 (S.sph_sph_twist P.1 W X) (S.sph_sph_twist P.2 W X)

/-- **The operators commute with the suspension isomorphisms** of the complex representations. -/
theorem op_rep (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G)) (W : ComplexRep G)
    (X : C.FullSubcategory) :
    S.rep W X ≫ S.op z (hC.suspension.obj W X) = S.op z X ≫ S.rep W X := by
  rw [← cancel_mono (F.map (hC.repRelabelHom W X)), Category.assoc, Category.assoc,
    S.op_naturality z (hC.repRelabelHom W X), ← sph_zero, ← S.op_sph_zero z W X, sph_zero,
    Category.assoc]

variable [Finite G]

/-- **The operator depends only on the class in the group of the degree** `U - V`. -/
theorem op_transition (h : P.degree = Q.degree)
    (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G)) (X : C.FullSubcategory) :
    S.op (transition _ _ h z) X = S.op z X := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  rw [← S.op_shift D', transition_spec h D D', S.op_shift]

end SuspensionFunctor

end TopComb
