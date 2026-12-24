module

public import TopComb.EquivariantHomotopy.StableTheories.StemAction
public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyTheory

/-!
# Functors with suspension isomorphisms for the representations `V ⊕ ℝⁿ`

Let `C` be a full subcategory of the pointed `G`-spaces and `F` a functor on `C`. The structure
`SuspensionFunctor` consists of natural isomorphisms `F(X) ≅ F(S^V ∧ X)` for the complex
representations `V` and `F(X) ≅ F(S¹ ∧ X)` with the properties of the suspension isomorphisms of a
stable equivariant homology theory (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8),
p. 144–145). The direct sum of the groups of a stable homology or cohomology theory is of this kind.

* `SuspensionFunctor.sph`: the isomorphisms `F(X) ≅ F(S^U ∧ X)` for `U = V ⊕ ℝⁿ`.
* `SuspensionFunctor.sph_sum`: for an admissible isomorphism `A ⊕ B ≅ N` the composite
  `F(X) ≅ F(S^B ∧ X) ≅ F(S^A ∧ S^B ∧ X) ≅ F(S^N ∧ X)` is the isomorphism of `N`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Maps between iterated suspensions -/

section Push

variable {G : Type v} [Group G]
  {A B D E N N' W : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [DistribMulAction G B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [DistribMulAction G D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [DistribMulAction G N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [DistribMulAction G N']

theorem PointedGSpace.comp_eq_of_eq {X Y Z : PointedGSpace.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z) {x : X}
    {y : Y} {z : Z} (h : f.1 x = y) (h' : g.1 y = z) : (f ≫ g).1 x = z :=
  (congrArg g.1 h).trans h'

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem PointedGSpace.suspension_map_mk {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) (a : OnePoint A)
    {x : X} {y : Y} (h : f.1 x = y) :
    ((suspension A).map f).1 (Smash.mk a x) = Smash.mk a y := congrArg (Smash.mk a) h

/-- The homeomorphism `S^A ∧ S^B ∧ X ≅ S^N ∧ X` of an isomorphism `A ⊕ B ≅ N`. -/
def PointedGSpace.push (φ : (A × B) ≃ₗ[ℝ] N) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (X : PointedGSpace.{u} G) : (suspension A).obj ((suspension B).obj X) ⟶ (suspension N).obj X :=
  sphereSumMap X.smul_pt φ hφ

omit [FiniteDimensional ℝ N] in
theorem PointedGSpace.push_mk (φ : (A × B) ≃ₗ[ℝ] N) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (X : PointedGSpace.{u} G) (a : OnePoint A) (b : OnePoint B) (x : X) :
    (PointedGSpace.push φ hφ X).1 (Smash.mk a (Smash.mk b x)) = Smash.mk (sphereAdd φ (a, b)) x :=
  sphereSumHomeomorph_mk X.smul_pt φ a b x

omit [FiniteDimensional ℝ N] in
instance PointedGSpace.isIso_push (φ : (A × B) ≃ₗ[ℝ] N) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (X : PointedGSpace.{u} G) : IsIso (PointedGSpace.push φ hφ X) :=
  ⟨sphereSumInv X.smul_pt φ hφ,
    hom_ext_apply fun z ↦ (sphereSumHomeomorph X.smul_pt φ).symm_apply_apply z,
    hom_ext_apply fun z ↦ (sphereSumHomeomorph X.smul_pt φ).apply_symm_apply z⟩

omit [FiniteDimensional ℝ N] in
theorem PointedGSpace.push_naturality (φ : (A × B) ≃ₗ[ℝ] N)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    push φ hφ X ≫ (suspension N).map f =
      (suspension A).map ((suspension B).map f) ≫ push φ hφ Y :=
  hom_ext_apply fun z ↦ congrArg (fun k : PointedEquivariantMap G _ _ _ _ ↦ k.1 z)
    (sphereSumMap_naturality (hx₀ := X.smul_pt) (hy₀ := Y.smul_pt) φ hφ (map f))

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
theorem PointedGSpace.smash₃_ext {X Y : PointedGSpace.{u} G}
    {f g : (suspension A).obj ((suspension B).obj ((suspension D).obj X)) ⟶ Y}
    (h : ∀ (a : OnePoint A) (b : OnePoint B) (d : OnePoint D) (x : X),
      f.1 (Smash.mk a (Smash.mk b (Smash.mk d x))) = g.1 (Smash.mk a (Smash.mk b (Smash.mk d x)))) :
    f = g := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using smash₂_induction with
  | h a b y =>
    induction y using Smash.mk_induction with
    | h d x => exact h a b d x

omit [FiniteDimensional ℝ N'] in
/-- Associativity of the homeomorphisms `S^A ∧ S^B ∧ X ≅ S^{A ⊕ B} ∧ X`. -/
theorem PointedGSpace.push_assoc (μ : (B × D) ≃ₗ[ℝ] E) (hμ : ∀ (g : G) p, μ (g • p) = g • μ p)
    (χ : (A × E) ≃ₗ[ℝ] N') (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (ψ : (A × B) ≃ₗ[ℝ] N) (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (μ' : (N × D) ≃ₗ[ℝ] N') (hμ' : ∀ (g : G) p, μ' (g • p) = g • μ' p)
    (h : ∀ a b d, χ (a, μ (b, d)) = μ' (ψ (a, b), d)) (X : PointedGSpace.{u} G) :
    (suspension A).map (push μ hμ X) ≫ push χ hχ X =
      push ψ hψ ((suspension D).obj X) ≫ push μ' hμ' X := by
  refine smash₃_ext fun a b d x ↦ ?_
  refine (congrArg (fun y ↦ (push χ hχ X).1 (Smash.mk a y)) (push_mk μ hμ X b d x)).trans
    ((push_mk χ hχ X a _ x).trans ?_)
  refine Eq.trans ?_ (congrArg (push μ' hμ' X).1
    (push_mk ψ hψ ((suspension D).obj X) a b (Smash.mk d x))).symm
  refine Eq.trans ?_ (push_mk μ' hμ' X _ d x).symm
  exact congrArg (Smash.mk · x) (sphereAdd_assoc χ μ μ' ψ h a b d)

/-- The exchange `S^A ∧ S^B ∧ X ≅ S^B ∧ S^A ∧ X`. -/
def PointedGSpace.twist (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [DistribMulAction G B] (X : PointedGSpace.{u} G) :
    (suspension A).obj ((suspension B).obj X) ⟶ (suspension B).obj ((suspension A).obj X) :=
  twistMap X.smul_pt A B

theorem PointedGSpace.twist_mk (X : PointedGSpace.{u} G) (a : OnePoint A) (b : OnePoint B) (x : X) :
    (twist A B X).1 (Smash.mk a (Smash.mk b x)) = Smash.mk b (Smash.mk a x) :=
  twistMap_mk X.smul_pt a b x

theorem PointedGSpace.twist_twist (X : PointedGSpace.{u} G) :
    twist A B X ≫ twist B A X = 𝟙 _ := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using smash₂_induction with
  | h a b x =>
    exact (congrArg (twist B A X).1 (twist_mk X a b x)).trans (twist_mk X b a x)

instance PointedGSpace.isIso_twist (X : PointedGSpace.{u} G) : IsIso (twist A B X) :=
  ⟨twist B A X, twist_twist X, twist_twist X⟩

theorem PointedGSpace.twist_naturality {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    twist A B X ≫ (suspension B).map ((suspension A).map f) =
      (suspension A).map ((suspension B).map f) ≫ twist A B Y := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using smash₂_induction with
  | h a b x =>
    exact (congrArg ((suspension B).map ((suspension A).map f)).1 (twist_mk X a b x)).trans
      (twist_mk Y a b (f.1 x)).symm

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ D]
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ N] [FiniteDimensional ℝ E] in
theorem sphereAdd_exchange (μ : (A × B) ≃ₗ[ℝ] D) (χ : (D × W) ≃ₗ[ℝ] E)
    (ψ : (A × W) ≃ₗ[ℝ] N) (ν : (N × B) ≃ₗ[ℝ] E)
    (h : ∀ a b w, χ (μ (a, b), w) = ν (ψ (a, w), b)) (a : OnePoint A) (b : OnePoint B)
    (w : OnePoint W) :
    sphereAdd χ (sphereAdd μ (a, b), w) = sphereAdd ν (sphereAdd ψ (a, w), b) := by
  cases a with
  | infty => rfl
  | coe a =>
    cases b with
    | infty => exact (sphereAdd_infty_right _ _).symm
    | coe b =>
      cases w with
      | infty => rfl
      | coe w => exact congrArg OnePoint.some (h a b w)

omit [FiniteDimensional ℝ E] in
/-- The homeomorphisms `S^A ∧ S^B ∧ X ≅ S^{A ⊕ B} ∧ X` and the exchange of the last two spheres. -/
theorem PointedGSpace.push_exchange (μ : (A × B) ≃ₗ[ℝ] D) (hμ : ∀ (g : G) p, μ (g • p) = g • μ p)
    (χ : (D × W) ≃ₗ[ℝ] E) (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (ψ : (A × W) ≃ₗ[ℝ] N) (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (ν : (N × B) ≃ₗ[ℝ] E) (hν : ∀ (g : G) p, ν (g • p) = g • ν p)
    (h : ∀ a b w, χ (μ (a, b), w) = ν (ψ (a, w), b)) (X : PointedGSpace.{u} G) :
    push μ hμ ((suspension W).obj X) ≫ push χ hχ X =
      (suspension A).map (twist B W X) ≫ push ψ hψ ((suspension B).obj X) ≫ push ν hν X := by
  refine smash₃_ext fun a b w x ↦ ?_
  have h1 := comp_eq_of_eq (push μ hμ ((suspension W).obj X)) (push χ hχ X)
    (push_mk μ hμ _ a b (Smash.mk w x)) (push_mk χ hχ X (sphereAdd μ (a, b)) w x)
  have h2 := comp_eq_of_eq ((suspension A).map (twist B W X))
    (push ψ hψ ((suspension B).obj X) ≫ push ν hν X)
    (suspension_map_mk (twist B W X) a (twist_mk X b w x))
    (comp_eq_of_eq (push ψ hψ ((suspension B).obj X)) (push ν hν X)
      (push_mk ψ hψ ((suspension B).obj X) a w (Smash.mk b x))
        (push_mk ν hν X (sphereAdd ψ (a, w)) b x))
  exact h1.trans ((congrArg (Smash.mk · x) (sphereAdd_exchange μ χ ψ ν h a b w)).trans h2.symm)

/-- The homeomorphism `S^A ∧ X ≅ S^B ∧ X` of an isomorphism `A ≅ B`. -/
def PointedGSpace.relabel (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (X : PointedGSpace.{u} G) : (suspension A).obj X ⟶ (suspension B).obj X :=
  smashLeft onePoint_smul_infty onePoint_smul_infty X.smul_pt
    ⟨⟨⟨OnePoint.map e, (e.toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous⟩,
      fun g u ↦ by
        induction u using OnePoint.rec with
        | infty => rfl
        | coe u => exact congrArg OnePoint.some (he g u)⟩, rfl⟩

omit [FiniteDimensional ℝ B] in
theorem PointedGSpace.relabel_mk (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (X : PointedGSpace.{u} G) (a : OnePoint A) (x : X) :
    (relabel e he X).1 (Smash.mk a x) = Smash.mk (OnePoint.map e a) x := rfl

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem PointedGSpace.smash_ext {X Y : PointedGSpace.{u} G} {f g : (suspension A).obj X ⟶ Y}
    (h : ∀ (a : OnePoint A) (x : X), f.1 (Smash.mk a x) = g.1 (Smash.mk a x)) : f = g := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using Smash.mk_induction with
  | h a x => exact h a x

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
theorem PointedGSpace.smash₂_ext {X Y : PointedGSpace.{u} G}
    {f g : (suspension A).obj ((suspension B).obj X) ⟶ Y}
    (h : ∀ (a : OnePoint A) (b : OnePoint B) (x : X),
      f.1 (Smash.mk a (Smash.mk b x)) = g.1 (Smash.mk a (Smash.mk b x))) : f = g := by
  refine hom_ext_apply fun z ↦ ?_
  induction z using smash₂_induction with
  | h a b x => exact h a b x

theorem PointedGSpace.relabel_relabel (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (e' : B ≃ₗ[ℝ] A) (he' : ∀ (g : G) a, e' (g • a) = g • e' a) (h : ∀ a, e' (e a) = a)
    (X : PointedGSpace.{u} G) : relabel e he X ≫ relabel e' he' X = 𝟙 _ := by
  refine smash_ext fun a x ↦ ?_
  refine congrArg (fun a ↦ (Smash.mk a x : RepSuspension G A X.smul_pt)) ?_
  cases a with
  | infty => rfl
  | coe a => exact congrArg OnePoint.some (h a)

instance PointedGSpace.isIso_relabel (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (X : PointedGSpace.{u} G) : IsIso (relabel e he X) := by
  have he' : ∀ (g : G) b, e.symm (g • b) = g • e.symm b := fun g b ↦
    e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  exact ⟨relabel e.symm he' X, relabel_relabel e he _ he' e.symm_apply_apply X,
    relabel_relabel _ he' e he e.apply_symm_apply X⟩

omit [FiniteDimensional ℝ B] in
theorem PointedGSpace.relabel_naturality (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a)
    {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    (suspension A).map f ≫ relabel e he Y = relabel e he X ≫ (suspension B).map f :=
  smash_ext fun _ _ ↦ rfl

omit [FiniteDimensional ℝ N] in
theorem PointedGSpace.map_relabel_push (e : B ≃ₗ[ℝ] D) (he : ∀ (g : G) b, e (g • b) = g • e b)
    (χ : (A × D) ≃ₗ[ℝ] N) (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (ψ : (A × B) ≃ₗ[ℝ] N) (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (h : ∀ a b, ψ (a, b) = χ (a, e b)) (X : PointedGSpace.{u} G) :
    (suspension A).map (relabel e he X) ≫ push χ hχ X = push ψ hψ X := by
  refine smash₂_ext fun a b x ↦ ?_
  refine (comp_eq_of_eq _ _ (congrArg (Smash.mk a) (relabel_mk e he X b x))
    (push_mk χ hχ X a (OnePoint.map e b) x)).trans (Eq.trans ?_ (push_mk ψ hψ X a b x).symm)
  refine congrArg (Smash.mk · x) ?_
  cases a with
  | infty => rfl
  | coe a =>
    cases b with
    | infty => rfl
    | coe b => exact congrArg OnePoint.some (h a b).symm

omit [FiniteDimensional ℝ N] in
theorem PointedGSpace.relabel_push (e : A ≃ₗ[ℝ] D) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (e' : N' ≃ₗ[ℝ] N) (he' : ∀ (g : G) a, e' (g • a) = g • e' a)
    (χ : (D × B) ≃ₗ[ℝ] N) (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (ψ : (A × B) ≃ₗ[ℝ] N') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (h : ∀ a b, e' (ψ (a, b)) = χ (e a, b)) (X : PointedGSpace.{u} G) :
    relabel e he ((suspension B).obj X) ≫ push χ hχ X = push ψ hψ X ≫ relabel e' he' X := by
  refine smash₂_ext fun a b x ↦ ?_
  have h1 := comp_eq_of_eq (relabel e he ((suspension B).obj X)) (push χ hχ X)
    (relabel_mk e he _ a (Smash.mk b x)) (push_mk χ hχ X (OnePoint.map e a) b x)
  have h2 := comp_eq_of_eq (push ψ hψ X) (relabel e' he' X) (push_mk ψ hψ X a b x)
    (relabel_mk e' he' X _ x)
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine congrArg (Smash.mk · x) ?_
  cases a with
  | infty => rfl
  | coe a =>
    cases b with
    | infty => rfl
    | coe b => exact congrArg OnePoint.some (h a b).symm

end Push

/-! ### Functors with suspension isomorphisms -/

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)}

/-- The suspension `S¹ ∧ X` as an object of `C`. -/
abbrev IsTransferStable.lineObj (hC : IsTransferStable C) (X : C.FullSubcategory) :
    C.FullSubcategory :=
  ⟨(PointedGSpace.suspension (TrivialRep G 1)).obj X.obj, hC.line _ X.property⟩

/-- The map `S¹ ∧ f` as a morphism of `C`. -/
abbrev IsTransferStable.lineHom (hC : IsTransferStable C) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    hC.lineObj X ⟶ hC.lineObj Y :=
  ObjectProperty.homMk ((PointedGSpace.suspension (TrivialRep G 1)).map f.hom)

/-- **A functor with suspension isomorphisms** `F(X) ≅ F(S^V ∧ X)`, for the complex
representations `V`, and `F(X) ≅ F(S¹ ∧ X)`. The conditions are those for the suspension
isomorphisms of a stable equivariant homology theory (T. tom Dieck, *Transformation Groups*, (6.8),
p. 144–145), without the degrees. -/
structure SuspensionFunctor (hC : IsTransferStable C) {𝒟 : Type*} [Category 𝒟]
    (F : C.FullSubcategory ⥤ 𝒟) where
  /-- The isomorphisms `F(X) ≅ F(S^V ∧ X)`. -/
  rep : ∀ (V : ComplexRep G) (X : C.FullSubcategory), F.obj X ⟶ F.obj (hC.suspension.obj V X)
  /-- The isomorphism `F(X) ≅ F(S¹ ∧ X)`. -/
  line : ∀ X : C.FullSubcategory, F.obj X ⟶ F.obj (hC.lineObj X)
  isIso_rep : ∀ V X, IsIso (rep V X)
  isIso_line : ∀ X, IsIso (line X)
  rep_naturality : ∀ V {X Y : C.FullSubcategory} (f : X ⟶ Y),
    F.map f ≫ rep V Y = rep V X ≫ F.map (suspHom hC.suspension V f)
  line_naturality : ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y),
    F.map f ≫ line Y = line X ≫ F.map (hC.lineHom f)
  map_congr : ∀ {X Y : C.FullSubcategory} (f g : X ⟶ Y), Homotopic f.hom g.hom → F.map f = F.map g
  rep_sum : ∀ {U V W : ComplexRep G} (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (X : C.FullSubcategory), rep V X ≫ rep U (hC.suspension.obj V X) ≫
      F.map (sumHom hC.suspension φ hφ X) = rep W X
  rep_twist : ∀ (V : ComplexRep G) (X : C.FullSubcategory),
    line X ≫ rep V (hC.lineObj X) = rep V X ≫ line (hC.suspension.obj V X) ≫
      F.map (ObjectProperty.homMk (twist (TrivialRep G 1) V X.obj) :
        hC.lineObj (hC.suspension.obj V X) ⟶ hC.suspension.obj V (hC.lineObj X))

/-- The isomorphism `(V ⊕ ℝⁿ) ⊕ ℝ ≅ V ⊕ ℝⁿ⁺¹`. -/
def lineSumIso (V : ComplexRep G) (n : ℕ) :
    SumIso (⟨V, n⟩ : GradedRep G) ⟨.zero G, 1⟩ ⟨V, n + 1⟩ where
  toEquiv := LinearEquiv.prodUnique (M₂ := PUnit)
  map_smul _ _ := rfl
  n_eq := rfl

/-- The homeomorphism `S^V ∧ X ≅ S^U ∧ X` for `U = V ⊕ ℝ⁰`. -/
abbrev PointedGSpace.repRelabel (V : ComplexRep G) (X : PointedGSpace.{u} G) :
    (PointedGSpace.suspension V).obj X ⟶
      (PointedGSpace.suspension (GradedRep.Space ⟨V, 0⟩)).obj X :=
  relabel (repMarking V).iso (repMarking V).map_smul X

instance PointedGSpace.isIso_repRelabel (V : ComplexRep G) (X : PointedGSpace.{u} G) :
    IsIso (repRelabel V X) := isIso_relabel (repMarking V).iso (repMarking V).map_smul X

/-- The homeomorphism `S^{V ⊕ ℝⁿ} ∧ S¹ ∧ X ≅ S^{V ⊕ ℝⁿ⁺¹} ∧ X`. -/
abbrev PointedGSpace.linePush (V : ComplexRep G) (n : ℕ) (X : PointedGSpace.{u} G) :
    (PointedGSpace.suspension (GradedRep.Space ⟨V, n⟩)).obj
        ((PointedGSpace.suspension (TrivialRep G 1)).obj X) ⟶
      (PointedGSpace.suspension (GradedRep.Space ⟨V, n + 1⟩)).obj X :=
  push ((lineMarking G).lin (lineSumIso V n)) ((lineMarking G).lin_smul (lineSumIso V n)) X

instance PointedGSpace.isIso_linePush (V : ComplexRep G) (n : ℕ) (X : PointedGSpace.{u} G) :
    IsIso (linePush V n X) :=
  isIso_push ((lineMarking G).lin (lineSumIso V n)) ((lineMarking G).lin_smul (lineSumIso V n)) X

/-- The class `C` contains `S^U ∧ X` for `U = V ⊕ ℝⁿ`. -/
theorem IsTransferStable.sph_mem [C.IsClosedUnderIsomorphisms] (hC : IsTransferStable C)
    (V : ComplexRep G) (n : ℕ) (X : PointedGSpace.{u} G) (hX : C X) :
    C ((PointedGSpace.suspension (GradedRep.Space ⟨V, n⟩)).obj X) := by
  induction n generalizing X with
  | zero => exact C.prop_of_iso (asIso (repRelabel V X)) (hC.suspension V X hX)
  | succ n ih => exact C.prop_of_iso (asIso (linePush V n X)) (ih _ (hC.line X hX))

variable [C.IsClosedUnderIsomorphisms] (hC : IsTransferStable C)

/-- The suspension `S^U ∧ X`, `U = V ⊕ ℝⁿ`, as an object of `C`. -/
abbrev IsTransferStable.sph (U : GradedRep G) (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨(PointedGSpace.suspension U.Space).obj X.obj, hC.sph_mem U.rep U.n X.obj X.property⟩

/-- The map `S^U ∧ f` as a morphism of `C`. -/
abbrev IsTransferStable.sphHom (U : GradedRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    hC.sph U X ⟶ hC.sph U Y := ObjectProperty.homMk ((PointedGSpace.suspension U.Space).map f.hom)

/-- The homeomorphism `S^A ∧ S^B ∧ X ≅ S^N ∧ X` of an admissible isomorphism `A ⊕ B ≅ N`. -/
abbrev IsTransferStable.sphPush {A B N : GradedRep G} (φ : SumIso A B N) (X : C.FullSubcategory) :
    hC.sph A (hC.sph B X) ⟶ hC.sph N X := ObjectProperty.homMk (push φ.lin φ.lin_smul X.obj)

/-- The homeomorphism `S^V ∧ X ≅ S^U ∧ X`, `U = V ⊕ ℝ⁰`, as a morphism of `C`. -/
abbrev IsTransferStable.repRelabelHom (V : ComplexRep G) (X : C.FullSubcategory) :
    hC.suspension.obj V X ⟶ hC.sph ⟨V, 0⟩ X := ObjectProperty.homMk (repRelabel V X.obj)

/-- The homeomorphism `S^{V ⊕ ℝⁿ} ∧ S¹ ∧ X ≅ S^{V ⊕ ℝⁿ⁺¹} ∧ X` as a morphism of `C`. -/
abbrev IsTransferStable.linePushHom (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) :
    hC.sph ⟨V, n⟩ (hC.lineObj X) ⟶ hC.sph ⟨V, n + 1⟩ X :=
  ObjectProperty.homMk (linePush V n X.obj)

/-- The exchange `S¹ ∧ S^V ∧ X ≅ S^V ∧ S¹ ∧ X` as a morphism of `C`. -/
abbrev IsTransferStable.twistHom (V : ComplexRep G) (X : C.FullSubcategory) :
    hC.lineObj (hC.suspension.obj V X) ⟶ hC.suspension.obj V (hC.lineObj X) :=
  ObjectProperty.homMk (twist (TrivialRep G 1) V X.obj)

/-- The homeomorphism `S^A ∧ S^W ∧ X ≅ S^N ∧ X` of an admissible isomorphism `A ⊕ (W ⊕ ℝ⁰) ≅ N`. -/
abbrev PointedGSpace.repPush {A N : GradedRep G} {W : ComplexRep G} (μ : SumIso A ⟨W, 0⟩ N)
    (X : PointedGSpace.{u} G) : (PointedGSpace.suspension A.Space).obj
      ((PointedGSpace.suspension W).obj X) ⟶ (PointedGSpace.suspension N.Space).obj X :=
  push ((repMarking W).lin μ) ((repMarking W).lin_smul μ) X

/-- The homeomorphism `S^A ∧ S^W ∧ X ≅ S^N ∧ X` as a morphism of `C`. -/
abbrev IsTransferStable.repPushHom {A N : GradedRep G} {W : ComplexRep G}
    (μ : SumIso A ⟨W, 0⟩ N) (X : C.FullSubcategory) :
    hC.sph A (hC.suspension.obj W X) ⟶ hC.sph N X := ObjectProperty.homMk (repPush μ X.obj)

namespace SuspensionFunctor

attribute [instance] isIso_rep isIso_line

variable {hC} {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctor hC F)

/-- **The isomorphism `F(X) ≅ F(S^U ∧ X)`** for `U = V ⊕ ℝⁿ`. -/
def sphAux (V : ComplexRep G) : ∀ (n : ℕ) (X : C.FullSubcategory),
    F.obj X ⟶ F.obj (hC.sph ⟨V, n⟩ X)
  | 0, X => S.rep V X ≫ F.map (hC.repRelabelHom V X)
  | n + 1, X => S.line X ≫ sphAux V n (hC.lineObj X) ≫
      F.map (hC.linePushHom V n X)

/-- **The isomorphism `F(X) ≅ F(S^U ∧ X)`** for `U = V ⊕ ℝⁿ`. -/
def sph (U : GradedRep G) (X : C.FullSubcategory) : F.obj X ⟶ F.obj (hC.sph U X) :=
  S.sphAux U.rep U.n X

instance isIso_homMk {X Y : C.FullSubcategory} (f : X.obj ⟶ Y.obj) [IsIso f] :
    IsIso (ObjectProperty.homMk f : X ⟶ Y) :=
  ⟨ObjectProperty.homMk (inv f), ObjectProperty.hom_ext _ (IsIso.hom_inv_id f),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id f)⟩

instance isIso_sph (U : GradedRep G) (X : C.FullSubcategory) : IsIso (S.sph U X) := by
  obtain ⟨V, n⟩ := U
  change IsIso (S.sphAux V n X)
  induction n generalizing X with
  | zero => rw [sphAux]; infer_instance
  | succ n ih => rw [sphAux]; infer_instance

theorem sph_naturality (U : GradedRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    F.map f ≫ S.sph U Y = S.sph U X ≫ F.map (hC.sphHom U f) := by
  obtain ⟨V, n⟩ := U
  change F.map f ≫ S.sphAux V n Y = S.sphAux V n X ≫ _
  induction n generalizing X Y with
  | zero =>
    rw [sphAux, sphAux, ← Category.assoc, S.rep_naturality, Category.assoc, Category.assoc,
      ← F.map_comp, ← F.map_comp]
    exact congrArg (S.rep V X ≫ F.map ·) (ObjectProperty.hom_ext _
      (relabel_naturality (repMarking V).iso (repMarking V).map_smul f.hom))
  | succ n ih =>
    rw [sphAux, sphAux, ← Category.assoc, S.line_naturality, Category.assoc,
      reassoc_of% ih (hC.lineHom f), Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
    exact congrArg (S.line X ≫ S.sphAux V n _ ≫ F.map ·) (ObjectProperty.hom_ext _
      (push_naturality _ ((lineMarking G).lin_smul (lineSumIso V n)) f.hom).symm)

/-! ### Sums -/

theorem sph_zero (V : ComplexRep G) (X : C.FullSubcategory) :
    S.sph ⟨V, 0⟩ X = S.rep V X ≫ F.map (hC.repRelabelHom V X) := rfl

theorem sph_succ (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) :
    S.sph ⟨V, n + 1⟩ X =
      S.line X ≫ S.sph ⟨V, n⟩ (hC.lineObj X) ≫ F.map (hC.linePushHom V n X) := rfl

omit [Group G] [TopologicalSpace G] [DiscreteTopology G] in
theorem joinCoord_zero {a : ℕ} (h : a + 0 = a) (s : TrivialRep G a) (t : TrivialRep G 0) :
    joinCoord G h (s, t) = s := by
  funext i
  rw [joinCoord_apply, dite_eq_left i.2]

/-- The isomorphism `F(X) ≅ F(S^A ∧ S^W ∧ X) ≅ F(S^N ∧ X)` for a complex representation `W`. -/
theorem rep_sph_push (W A₀ N₀ : ComplexRep G) (n : ℕ) (X : C.FullSubcategory)
    (μ : SumIso (⟨A₀, n⟩ : GradedRep G) ⟨W, 0⟩ ⟨N₀, n⟩) :
    S.rep W X ≫ S.sph ⟨A₀, n⟩ (hC.suspension.obj W X) ≫ F.map (hC.repPushHom μ X) =
      S.sph ⟨N₀, n⟩ X := by
  induction n generalizing X with
  | zero =>
    rw [sph_zero, sph_zero, ← S.rep_sum (U := A₀) (V := W) (W := N₀) μ.toEquiv μ.map_smul X]
    simp only [Category.assoc, ← F.map_comp]
    refine congrArg (S.rep W X ≫ S.rep A₀ _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
    exact relabel_push (repMarking A₀).iso (repMarking A₀).map_smul (repMarking N₀).iso
      (repMarking N₀).map_smul ((repMarking W).lin μ) ((repMarking W).lin_smul μ)
      (μ.toEquiv.restrictScalars ℝ) μ.map_smul (fun a b ↦ Prod.ext rfl
        (funext fun i : Fin 0 ↦ i.elim0)) X.obj
  | succ n ih =>
    let μ' : SumIso (⟨A₀, n⟩ : GradedRep G) ⟨W, 0⟩ ⟨N₀, n⟩ := ⟨μ.toEquiv, μ.map_smul, rfl⟩
    have h2 := S.rep_twist W X
    have h3 := S.sph_naturality ⟨A₀, n⟩ (hC.twistHom W X)
    rw [sph_succ, sph_succ, ← ih (hC.lineObj X) μ']
    simp only [Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h3]
    refine congrArg (S.rep W X ≫ S.line _ ≫ S.sph ⟨A₀, n⟩ _ ≫ ·) ?_
    simp only [← F.map_comp]
    refine congrArg F.map (ObjectProperty.hom_ext _ ?_)
    refine push_exchange _ ((lineMarking G).lin_smul (lineSumIso A₀ n)) _
      ((repMarking W).lin_smul μ) _ ((repMarking W).lin_smul μ') _
      ((lineMarking G).lin_smul (lineSumIso N₀ n)) (fun a b w ↦ Prod.ext rfl ?_) X.obj
    exact (joinCoord_zero μ.n_eq (joinCoord G rfl (a.2, b)) 0).trans (congrArg
      (fun s ↦ joinCoord G (rfl : n + 1 = n + 1) (s, b)) (joinCoord_zero μ'.n_eq a.2 0).symm)

/-- **Sums of representations.** For an admissible isomorphism `A ⊕ B ≅ N` the composite
`F(X) ≅ F(S^B ∧ X) ≅ F(S^A ∧ S^B ∧ X) ≅ F(S^N ∧ X)` is the isomorphism of `N`. -/
theorem sph_sum {A B N : GradedRep G} (φ : SumIso A B N) (X : C.FullSubcategory) :
    S.sph B X ≫ S.sph A (hC.sph B X) ≫ F.map (hC.sphPush φ X) = S.sph N X := by
  obtain ⟨A₀, a⟩ := A
  obtain ⟨B₀, b⟩ := B
  obtain ⟨N₀, n⟩ := N
  induction b generalizing n X with
  | zero =>
    obtain rfl : a = n := φ.n_eq
    have h1 := S.sph_naturality ⟨A₀, a⟩ (hC.repRelabelHom B₀ X)
    rw [sph_zero, Category.assoc, reassoc_of% h1, ← S.rep_sph_push B₀ A₀ N₀ a X φ]
    simp only [← F.map_comp]
    refine congrArg (S.rep B₀ X ≫ S.sph ⟨A₀, a⟩ _ ≫ F.map ·) (ObjectProperty.hom_ext _ ?_)
    exact map_relabel_push (repMarking B₀).iso (repMarking B₀).map_smul φ.lin φ.lin_smul
      ((repMarking B₀).lin φ) ((repMarking B₀).lin_smul φ) (fun _ _ ↦ rfl) X.obj
  | succ b ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨a + b, φ.n_eq.symm⟩
    let φ' : SumIso (⟨A₀, a⟩ : GradedRep G) ⟨B₀, b⟩ ⟨N₀, n⟩ :=
      ⟨φ.toEquiv, φ.map_smul, Nat.succ_injective φ.n_eq⟩
    have h1 := S.sph_naturality ⟨A₀, a⟩ (hC.linePushHom B₀ b X)
    have h2 := ih (hC.lineObj X) n φ'
    rw [sph_succ, sph_succ, ← h2]
    simp only [Category.assoc]
    rw [reassoc_of% h1]
    refine congrArg (S.line X ≫ S.sph ⟨B₀, b⟩ _ ≫ S.sph ⟨A₀, a⟩ _ ≫ ·) ?_
    simp only [← F.map_comp]
    refine congrArg F.map (ObjectProperty.hom_ext _ ?_)
    exact push_assoc _ ((lineMarking G).lin_smul (lineSumIso B₀ b)) φ.lin φ.lin_smul φ'.lin
      φ'.lin_smul _ ((lineMarking G).lin_smul (lineSumIso N₀ n))
      (fun x y z ↦ Prod.ext rfl (joinCoord_assoc rfl φ.n_eq φ'.n_eq rfl x.2 y.2 z).symm) X.obj

end SuspensionFunctor

end TopComb
