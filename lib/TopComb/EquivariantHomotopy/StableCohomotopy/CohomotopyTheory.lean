module

public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopySuspension
public import TopComb.EquivariantHomotopy.StableLocalization.CohomologyTheory
public import TopComb.EquivariantHomotopy.StableTheories.IntegerDegrees

/-!
# Stable equivariant cohomotopy as a stable cohomology theory

Let `G` be a finite group and `Y` a pointed `G`-space. The groups `ω_Gᵃ(X; Y)`, for
`a ∈ R(G) × ℤ`, form a stable equivariant cohomology theory in `X`
(`TopComb.stableCohomotopyTheory`), the dual notion of (6.8) in T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 144–145. For `Y = S⁰` this is stable equivariant cohomotopy
(`TopComb.stableCohomotopy`).

* `TopComb.stableCohomotopyTheoryEquiv`: the group in the degree `a` is `ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` for
  each pair `(U, V)` of representations `U = U₀ ⊕ ℝᵐ`, `V = V₀ ⊕ ℝⁿ` with `V - U = a`;
* `TopComb.stableCohomotopyTheoryIntEquiv`: in the degree `(0, n)` the group is
  `ω_Gⁿ(X; Y) = ω_{-n}ᴳ(X; Y)`, naturally in `X`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type v} [Group G] [Finite G]

variable (C : ObjectProperty (PointedGSpace.{u} G)) (Y : PointedGSpace.{u} G)

/-- The functor `X ↦ ω_Gᵃ(X; Y)`. -/
def codegreeFunctor (a : repRing ℂ G × ℤ) : C.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj X := .of (Classes X.unop.obj Y (copairOf a))
  map f := AddCommGrpCat.ofHom (classesComap (copairOf a) f.unop.hom)
  map_id X :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext (classesComap_id (copairOf a) X.unop.obj))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (classesComap_comp (copairOf a) g.unop.hom f.unop.hom))

variable {C Y}

theorem codegreeFunctor_map_apply (a : repRing ℂ G × ℤ) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (z : Classes X'.obj Y (copairOf a)) :
    (codegreeFunctor C Y a).map f.op z = classesComap (copairOf a) f.hom z := rfl

/-- The identification of the groups in equal degrees. -/
theorem eqToHom_codegreeFunctor_apply {a b : repRing ℂ G × ℤ} (e : a = b) (X : C.FullSubcategory)
    (h : (copairOf a).degree = (copairOf b).degree) (z : Classes X.obj Y (copairOf a)) :
    (eqToHom (congrArg (codegreeFunctor C Y) e)).app (.op X) z = transition X.obj Y h z := by
  subst e
  exact (transition_refl h z).symm

/-- The suspension isomorphism as a morphism of groups. -/
def cosuspendHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DistribMulAction G E] (m : Marking (G := G) E) {a b : repRing ℂ G × ℤ}
    (h : a + m.rep.degree = b) (X : C.FullSubcategory) (hX : C ((suspension E).obj X.obj)) :
    (codegreeFunctor C Y a).obj (.op X) ⟶ (codegreeFunctor C Y b).obj (.op ⟨_, hX⟩) :=
  AddCommGrpCat.ofHom (cosuspend m X.obj Y h).toAddMonoidHom

theorem isIso_cosuspendHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    {a b : repRing ℂ G × ℤ} (h : a + m.rep.degree = b) (X : C.FullSubcategory) (hX) :
    IsIso (cosuspendHom (Y := Y) m h X hX) := isIso_ofHom_addEquiv _

theorem cosuspendHom_naturality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E)
    {a b : repRing ℂ G × ℤ} (h : a + m.rep.degree = b) {X X' : C.FullSubcategory} (f : X ⟶ X') (hX)
    (hX') : (codegreeFunctor C Y a).map f.op ≫ cosuspendHom m h X hX =
      cosuspendHom m h X' hX' ≫ (codegreeFunctor C Y b).map (Quiver.Hom.op
        (ObjectProperty.homMk ((suspension E).map f.hom) :
          (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hX'⟩)) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ cosuspend_naturality m h f.hom z)

theorem cosuspendHom_prod (U V : ComplexRep G) {a b c d : repRing ℂ G × ℤ}
    (h : a + (repMarking V).rep.degree = b) (h' : b + (repMarking U).rep.degree = c)
    (h'' : a + (repMarking (U.prod V)).rep.degree = d) (e : c = d) (X : C.FullSubcategory) (hV)
    (hU) (hUV) :
    cosuspendHom (Y := Y) (repMarking V) h X hV ≫ cosuspendHom (repMarking U) h' ⟨_, hV⟩ hU ≫
        (eqToHom (congrArg (codegreeFunctor C Y) e)).app _ =
      cosuspendHom (repMarking (U.prod V)) h'' X hUV ≫ (codegreeFunctor C Y d).map
        (Quiver.Hom.op (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hUV⟩)) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_codegreeFunctor_apply (C := C) (Y := Y) e ⟨_, hU⟩ (degree_copairOf_eq e)
      (cosuspend (repMarking U) _ Y h' (cosuspend (repMarking V) X.obj Y h z))).trans
        (cosuspend_prod U V h h' h'' (degree_copairOf_eq e) z))

theorem cosuspendHom_twist (V : ComplexRep G) {a b b' c d : repRing ℂ G × ℤ}
    (h : a + (lineMarking G).rep.degree = b) (h' : b + (repMarking V).rep.degree = c)
    (k : a + (repMarking V).rep.degree = b') (k' : b' + (lineMarking G).rep.degree = d)
    (e : c = d) (X : C.FullSubcategory) (h1) (hV1) (hV) (h1V) :
    cosuspendHom (Y := Y) (lineMarking G) h X h1 ≫ cosuspendHom (repMarking V) h' ⟨_, h1⟩ hV1 ≫
        (codegreeFunctor C Y c).map (Quiver.Hom.op
          (ObjectProperty.homMk (suspensionTwist V X.obj) :
            (⟨_, h1V⟩ : C.FullSubcategory) ⟶ ⟨_, hV1⟩)) ≫
        (eqToHom (congrArg (codegreeFunctor C Y) e)).app _ =
      cosuspendHom (repMarking V) k X hV ≫ cosuspendHom (lineMarking G) k' ⟨_, hV⟩ h1V :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_codegreeFunctor_apply (C := C) (Y := Y) e ⟨_, h1V⟩ (degree_copairOf_eq e)
      (classesComap (copairOf c) (suspensionTwist V X.obj)
        (cosuspend (repMarking V) _ Y h' (cosuspend (lineMarking G) X.obj Y h z)))).trans
          (cosuspend_twist V h h' k k' (degree_copairOf_eq e) z))

theorem cosuspendHom_congr {U V : ComplexRep G} (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) {a b c : repRing ℂ G × ℤ}
    (h : a + (repMarking U).rep.degree = b) (h' : a + (repMarking V).rep.degree = c) (e : c = b)
    (X : C.FullSubcategory) (hU) (hV) :
    cosuspendHom (Y := Y) (repMarking V) h' X hV ≫ (codegreeFunctor C Y c).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionCongr i hi X.obj) :
          (⟨_, hU⟩ : C.FullSubcategory) ⟶ ⟨_, hV⟩)) ≫
        (eqToHom (congrArg (codegreeFunctor C Y) e)).app _ =
      cosuspendHom (repMarking U) h X hU :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_codegreeFunctor_apply (C := C) (Y := Y) e ⟨_, hU⟩ (degree_copairOf_eq e)
      (classesComap (copairOf c) (suspensionCongr i hi X.obj)
        (cosuspend (repMarking V) X.obj Y h' z))).trans
          (cosuspend_congr i hi h h' (degree_copairOf_eq e) z))

theorem codegreeFunctor_exact (a : repRing ℂ G × ℤ) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (hf : C (cone f.hom)) : Function.Exact
      ((codegreeFunctor C Y a).map
        (Quiver.Hom.op (ObjectProperty.homMk (coneIncl f.hom) : X' ⟶ ⟨_, hf⟩)))
      ((codegreeFunctor C Y a).map f.op) :=
  StableClasses.exact_left_smash (map f.hom) (copairOf a).1.Space

variable (C Y)

/-- **Stable equivariant cohomotopy as a stable cohomology theory** graded over `R(G) × ℤ`: the
groups `ω_Gᵃ(X; Y)`. The homomorphisms `R(G) → R(G) × ℤ` and `ℤ → R(G) × ℤ` are the inclusions. -/
def stableCohomotopyTheory : StableCohomologyTheory.{u, v, max u v} C (repRing ℂ G × ℤ) where
  h := codegreeFunctor C Y
  ρ := AddMonoidHom.inl _ _
  ι := AddMonoidHom.inr _ _
  σRep V a := cosuspendHom (repMarking V) (degree_add_repMarking a V)
  σRep_naturality V a _ _ := cosuspendHom_naturality (repMarking V) (degree_add_repMarking a V)
  σ a := cosuspendHom (lineMarking G) (degree_add_lineMarking a)
  σ_naturality a _ _ := cosuspendHom_naturality (lineMarking G) (degree_add_lineMarking a)
  homotopy_invariance a {X X'} f g h := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    StableClasses.map_congr (repSmashMap_homotopic h) (.refl _) z)
  isIso_σ a X _ := isIso_cosuspendHom _ _ _ _
  exact a _ _ := codegreeFunctor_exact a
  isIso_σRep V a X _ := isIso_cosuspendHom _ _ _ _
  σRep_prod U V a := cosuspendHom_prod U V (degree_add_repMarking a V) (degree_add_repMarking _ U)
    (degree_add_repMarking a (U.prod V)) (by rw [ComplexRep.repClass_prod, map_add, add_right_comm,
      add_assoc])
  σRep_twist V a := cosuspendHom_twist V (degree_add_lineMarking a) (degree_add_repMarking _ V)
    (degree_add_repMarking a V) (degree_add_lineMarking _) (add_right_comm _ _ _)
  σRep_congr {U V} i hi a := cosuspendHom_congr i hi (degree_add_repMarking a U)
    (degree_add_repMarking a V) (by rw [ComplexRep.repClass_congr i hi])

/-- **Stable equivariant cohomotopy** `ω_Gᵃ(X) = ω_Gᵃ(X; S⁰)`. -/
def stableCohomotopy {G : Type u} [Group G] [Finite G] (C : ObjectProperty (PointedGSpace.{u} G)) :
    StableCohomologyTheory.{u, u, u} C (repRing ℂ G × ℤ) :=
  stableCohomotopyTheory C (pointedZeroSphere G)

variable {C}

/-- **The groups of the theory**: `h^a(X) ≅ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` for each pair `(U, V)` of
representations with `a = V - U`. -/
def stableCohomotopyTheoryEquiv {a : repRing ℂ G × ℤ} (P : DegreePair G) (h : P.degree = -a)
    (X : C.FullSubcategory) :
    ((stableCohomotopyTheory C Y).h a).obj (.op X) ≃+ Classes X.obj Y P :=
  transition X.obj Y ((degree_copairOf a).trans h.symm)

/-- The isomorphisms `h^a(X) ≅ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` are natural in `X`. -/
theorem stableCohomotopyTheoryEquiv_map {a : repRing ℂ G × ℤ} (P : DegreePair G)
    (h : P.degree = -a) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (z : ((stableCohomotopyTheory C Y).h a).obj (.op X')) :
    stableCohomotopyTheoryEquiv Y P h X (((stableCohomotopyTheory C Y).h a).map f.op z) =
      classesComap P f.hom (stableCohomotopyTheoryEquiv Y P h X' z) :=
  transition_classesComap _ f.hom z

/-! ### The integral degrees -/

variable {Y}

omit [Finite G] in
/-- The isomorphisms `ω_nᴳ(X; Y) ≅ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` are natural in the first variable. -/
theorem gradedToClasses_comap {X X' : PointedGSpace.{u} G} (f : X ⟶ X') (n : ℤ)
    (z : GradedStableClasses X'.smul_pt Y.smul_pt n) :
    gradedToClasses X Y n (gradedMapHom (map f) (.id G Y.pt) n z) =
      classesComap (integerPair G n) f (gradedToClasses X' Y n z) :=
  match n with
  | .ofNat 0 => by
    have h1 := StableClasses.suspend_map (A := GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G))
      (hx₀ := X'.smul_pt) (hx₀' := X.smul_pt) (hy₀ := Y.smul_pt) (hy₀' := Y.smul_pt)
      (map f) (.id G Y.pt) z
    rw [repSmashMap_id] at h1
    exact h1
  | .ofNat (n + 1) => by
    have h1 := StableClasses.suspend_map (A := GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G))
      (hx₀ := trivialBase (n + 1) X'.smul_pt) (hx₀' := trivialBase (n + 1) X.smul_pt)
      (hy₀ := Y.smul_pt) (hy₀' := Y.smul_pt)
      (repSmashMap X.smul_pt X'.smul_pt (TrivialRep G (n + 1)) (map f)) (.id G Y.pt) z
    rw [repSmashMap_id] at h1
    refine (congrArg (StableClasses.map (sphereSumInv X.smul_pt (integerSum G (n + 1))
      (integerSum_smul _)) (.id G Smash.base)) h1).trans ?_
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    exact congrArg (fun k ↦ StableClasses.map k (.id G Smash.base) _)
      (sphereSumInv_naturality (integerSum G (n + 1)) (integerSum_smul _) (map f))
  | .negSucc n => by
    have h1 := StableClasses.suspend_map (A := GradedRep.Space (⟨.zero G, 0⟩ : GradedRep G))
      (hx₀ := X'.smul_pt) (hx₀' := X.smul_pt) (hy₀ := trivialBase (n + 1) Y.smul_pt)
      (hy₀' := trivialBase (n + 1) Y.smul_pt) (map f) (.id G Smash.base) z
    rw [repSmashMap_id] at h1
    have h2 : (gradedMapHom (map f) (.id G Y.pt) (.negSucc n) :
        GradedStableClasses X'.smul_pt Y.smul_pt _ →+ GradedStableClasses X.smul_pt Y.smul_pt _) =
          StableClasses.mapHom (map f) (.id G Smash.base) :=
      congrArg (fun k ↦ StableClasses.mapHom (map f) k) repSmashMap_id
    refine (congrArg (gradedToClasses X Y (.negSucc n)) (DFunLike.congr_fun h2 z)).trans ?_
    refine (congrArg (StableClasses.map (.id G Smash.base) (sphereSumMap Y.smul_pt
      (integerSum G (n + 1)) (integerSum_smul _))) h1).trans ?_
    refine (StableClasses.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
    rfl

variable (Y)

omit [Finite G] in
theorem degree_integerPair_neg (n : ℤ) :
    (integerPair G (-n)).degree = -AddMonoidHom.inr (repRing ℂ G) ℤ n := by
  rw [degree_integerPair, map_neg]

/-- **The groups in the integral degrees**: `h^{(0, n)}(X) ≅ ω_Gⁿ(X; Y)`, where
`ω_Gⁿ(X; Y) = ω_{-n}ᴳ(X; Y)`. -/
def stableCohomotopyTheoryIntEquiv (n : ℤ) (X : C.FullSubcategory) :
    GradedStableClasses X.obj.smul_pt Y.smul_pt (-n) ≃+
      ((stableCohomotopyTheory C Y).h ((stableCohomotopyTheory C Y).ι n)).obj (.op X) :=
  (AddEquiv.ofBijective _ (bijective_gradedToClasses (-n))).trans
    (stableCohomotopyTheoryEquiv Y _ (degree_integerPair_neg n) X).symm

/-- The isomorphisms `h^{(0, n)}(X) ≅ ω_Gⁿ(X; Y)` are natural in `X`. -/
theorem stableCohomotopyTheoryIntEquiv_map (n : ℤ) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (z : GradedStableClasses X'.obj.smul_pt Y.smul_pt (-n)) :
    stableCohomotopyTheoryIntEquiv Y n X (gradedMapHom (map f.hom) (.id G Y.pt) (-n) z) =
      ((stableCohomotopyTheory C Y).h ((stableCohomotopyTheory C Y).ι n)).map f.op
        (stableCohomotopyTheoryIntEquiv Y n X' z) := by
  let θ := fun X : C.FullSubcategory ↦
    stableCohomotopyTheoryEquiv Y _ (degree_integerPair_neg n) X
  refine (θ X).injective ?_
  have h1 : ∀ (X : C.FullSubcategory) z, θ X (stableCohomotopyTheoryIntEquiv Y n X z) =
      gradedToClasses X.obj Y (-n) z := fun X z ↦ (θ X).apply_symm_apply _
  refine (h1 X _).trans ((gradedToClasses_comap f.hom (-n) z).trans ?_)
  rw [← h1 X' z]
  exact (stableCohomotopyTheoryEquiv_map Y _ (degree_integerPair_neg n) f _).symm

end TopComb
