module

public import TopComb.EquivariantHomotopy.StableTheoryLie.CohomotopySuspension

/-!
# Stable equivariant cohomotopy over a class of representations as a cohomology theory

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and `Y` a pointed `G`-space. The groups
`ω_Gᵃ(X; Y)`, for `a ∈ R × ℤ` with the Grothendieck group `R` of `𝒜`, form a stable equivariant
cohomology theory in `X` (`TopComb.stableCohomotopyTheoryOver`), the dual notion of (6.8) in
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 144–145. For `Y = S⁰` this is stable
equivariant cohomotopy.

The group in the degree `a` is `ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` for each pair `(U, V)` of representations
`U = U₀ ⊕ ℝᵐ`, `V = V₀ ⊕ ℝⁿ`, `U₀, V₀ ∈ 𝒜`, with `V - U = a`
(`TopComb.stableCohomotopyTheoryOverEquiv`), naturally in `X`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace DegreePairOver
open AdmissibleReps (prod_mem)

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}

namespace StableOver

variable (C : ObjectProperty (PointedGSpace.{u} G)) (Y : PointedGSpace.{u} G)

/-- The functor `X ↦ ω_Gᵃ(X; Y)`. -/
def codegreeFunctor (a : 𝒜.RepGroup × ℤ) : C.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj X := .of (Classes X.unop.obj Y (copairOf a))
  map f := AddCommGrpCat.ofHom (classesComap (copairOf a) f.unop.hom)
  map_id X :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext (classesComap_id (copairOf a) X.unop.obj))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext
    (classesComap_comp (copairOf a) g.unop.hom f.unop.hom))

variable {C Y}

theorem codegreeFunctor_map_apply (a : 𝒜.RepGroup × ℤ) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (z : Classes X'.obj Y (copairOf a)) :
    (codegreeFunctor C Y a).map f.op z = classesComap (copairOf a) f.hom z := rfl

/-- The identification of the groups in equal degrees. -/
theorem eqToHom_codegreeFunctor_apply {a b : 𝒜.RepGroup × ℤ} (e : a = b) (X : C.FullSubcategory)
    (h : (copairOf a).degree = (copairOf b).degree) (z : Classes X.obj Y (copairOf a)) :
    (eqToHom (congrArg (codegreeFunctor C Y) e)).app (.op X) z = transition X.obj Y h z := by
  subst e
  exact (transition_refl h z).symm

/-- The suspension isomorphism as a morphism of groups. -/
def cosuspendHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DistribMulAction G E] (m : MarkingOver 𝒜 E) {a b : 𝒜.RepGroup × ℤ}
    (h : a + m.gr.degree = b) (X : C.FullSubcategory) (hX : C ((suspension E).obj X.obj)) :
    (codegreeFunctor C Y a).obj (.op X) ⟶ (codegreeFunctor C Y b).obj (.op ⟨_, hX⟩) :=
  AddCommGrpCat.ofHom (cosuspend m X.obj Y h).toAddMonoidHom

theorem isIso_cosuspendHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    {a b : 𝒜.RepGroup × ℤ} (h : a + m.gr.degree = b) (X : C.FullSubcategory) (hX) :
    IsIso (cosuspendHom (Y := Y) m h X hX) := isIso_ofHom_addEquiv _

theorem cosuspendHom_naturality {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E)
    {a b : 𝒜.RepGroup × ℤ} (h : a + m.gr.degree = b) {X X' : C.FullSubcategory} (f : X ⟶ X') (hX)
    (hX') : (codegreeFunctor C Y a).map f.op ≫ cosuspendHom m h X hX =
      cosuspendHom m h X' hX' ≫ (codegreeFunctor C Y b).map (Quiver.Hom.op
        (ObjectProperty.homMk ((suspension E).map f.hom) :
          (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hX'⟩)) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ cosuspend_naturality m h f.hom z)

theorem cosuspendHom_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) {a b c d : 𝒜.RepGroup × ℤ}
    (h : a + (repMarking hV).gr.degree = b) (h' : b + (repMarking hU).gr.degree = c)
    (h'' : a + (repMarking (prod_mem hU hV)).gr.degree = d) (e : c = d) (X : C.FullSubcategory)
    (k1) (k2) (k3) :
    cosuspendHom (Y := Y) (repMarking hV) h X k1 ≫ cosuspendHom (repMarking hU) h' ⟨_, k1⟩ k2 ≫
        (eqToHom (congrArg (codegreeFunctor C Y) e)).app _ =
      cosuspendHom (repMarking (prod_mem hU hV)) h'' X k3 ≫ (codegreeFunctor C Y d).map
        (Quiver.Hom.op (ObjectProperty.homMk (suspensionProd U V X.obj) :
          (⟨_, k2⟩ : C.FullSubcategory) ⟶ ⟨_, k3⟩)) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_codegreeFunctor_apply (C := C) (Y := Y) e ⟨_, k2⟩ (degree_copairOf_eq e)
      (cosuspend (repMarking hU) _ Y h' (cosuspend (repMarking hV) X.obj Y h z))).trans
        (cosuspend_prod hU hV h h' h'' (degree_copairOf_eq e) z))

theorem cosuspendHom_twist {V : ComplexRep G} (hV : V ∈ 𝒜) {a b b' c d : 𝒜.RepGroup × ℤ}
    (h : a + (lineMarking 𝒜).gr.degree = b) (h' : b + (repMarking hV).gr.degree = c)
    (k : a + (repMarking hV).gr.degree = b') (k' : b' + (lineMarking 𝒜).gr.degree = d)
    (e : c = d) (X : C.FullSubcategory) (k1) (k2) (k3) (k4) :
    cosuspendHom (Y := Y) (lineMarking 𝒜) h X k1 ≫ cosuspendHom (repMarking hV) h' ⟨_, k1⟩ k2 ≫
        (codegreeFunctor C Y c).map (Quiver.Hom.op
          (ObjectProperty.homMk (suspensionTwist V X.obj) :
            (⟨_, k4⟩ : C.FullSubcategory) ⟶ ⟨_, k2⟩)) ≫
        (eqToHom (congrArg (codegreeFunctor C Y) e)).app _ =
      cosuspendHom (repMarking hV) k X k3 ≫ cosuspendHom (lineMarking 𝒜) k' ⟨_, k3⟩ k4 :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_codegreeFunctor_apply (C := C) (Y := Y) e ⟨_, k4⟩ (degree_copairOf_eq e)
      (classesComap (copairOf c) (suspensionTwist V X.obj)
        (cosuspend (repMarking hV) _ Y h' (cosuspend (lineMarking 𝒜) X.obj Y h z)))).trans
          (cosuspend_twist hV h h' k k' (degree_copairOf_eq e) z))

theorem cosuspendHom_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (i : U ≃ₗ[ℂ] V)
    (hi : ∀ (g : G) u, i (g • u) = g • i u) {a b c : 𝒜.RepGroup × ℤ}
    (h : a + (repMarking hU).gr.degree = b) (h' : a + (repMarking hV).gr.degree = c) (e : c = b)
    (X : C.FullSubcategory) (k1) (k2) :
    cosuspendHom (Y := Y) (repMarking hV) h' X k2 ≫ (codegreeFunctor C Y c).map (Quiver.Hom.op
        (ObjectProperty.homMk (suspensionCongr i hi X.obj) :
          (⟨_, k1⟩ : C.FullSubcategory) ⟶ ⟨_, k2⟩)) ≫
        (eqToHom (congrArg (codegreeFunctor C Y) e)).app _ =
      cosuspendHom (repMarking hU) h X k1 :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (eqToHom_codegreeFunctor_apply (C := C) (Y := Y) e ⟨_, k1⟩ (degree_copairOf_eq e)
      (classesComap (copairOf c) (suspensionCongr i hi X.obj)
        (cosuspend (repMarking hV) X.obj Y h' z))).trans
          (cosuspend_congr hU hV i hi h h' (degree_copairOf_eq e) z))

theorem codegreeFunctor_exact (a : 𝒜.RepGroup × ℤ) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (hf : C (cone f.hom)) : Function.Exact
      ((codegreeFunctor C Y a).map
        (Quiver.Hom.op (ObjectProperty.homMk (coneIncl f.hom) : X' ⟶ ⟨_, hf⟩)))
      ((codegreeFunctor C Y a).map f.op) :=
  StableClassesOver.exact_left_smash (map f.hom) (copairOf a).1.Space

theorem codegreeFunctor_map_eq_of_homotopic (a : 𝒜.RepGroup × ℤ) {X X' : C.FullSubcategory}
    (f g : X ⟶ X') (h : Homotopic f.hom g.hom) :
    (codegreeFunctor C Y a).map f.op = (codegreeFunctor C Y a).map g.op :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    DFunLike.congr_fun (StableClassesOver.mapHom_congr (repSmashMap_homotopic h) (.refl _)) z)

variable (𝒜 C Y)

/-- **Stable equivariant cohomotopy as a stable cohomology theory** over a class `𝒜` of
representations, graded over `R(G) × ℤ`: the groups `ω_Gᵃ(X; Y)`. The homomorphisms
`R(G) → R(G) × ℤ` and `ℤ → R(G) × ℤ` are the inclusions. -/
def _root_.TopComb.stableCohomotopyTheoryOver :
    StableCohomologyTheoryOver.{u, v, max u v} 𝒜 C (𝒜.RepGroup × ℤ) :=
  .ofTransport (codegreeFunctor C Y) (.inl _ _) (.inr _ _)
    (t := fun X _ _ e ↦ transition X.obj Y (degree_copairOf_eq e))
    (t_refl := fun _ _ ↦ transition_refl _)
    (sRep := fun _ hV _ _ e ↦ cosuspendHom (repMarking hV) ((degree_add_repMarking _ hV).trans e))
    (s := fun e ↦ cosuspendHom (lineMarking 𝒜) ((degree_add_lineMarking _).trans e))
    (sRep_naturality := fun _ _ _ _ _ ↦ cosuspendHom_naturality _ _)
    (s_naturality := fun _ ↦ cosuspendHom_naturality _ _)
    (homotopy_invariance := codegreeFunctor_map_eq_of_homotopic)
    (isIso_s := fun _ ↦ isIso_cosuspendHom _ _)
    (exact := codegreeFunctor_exact)
    (isIso_sRep := fun _ _ _ _ _ ↦ isIso_cosuspendHom _ _)
    (sRep_prod := fun _ _ hU hV _ _ _ _ _ _ _ e _ _ _ _ z ↦
      cosuspend_prod hU hV _ _ _ (degree_copairOf_eq e) z)
    (sRep_twist := fun _ hV _ _ _ _ _ _ _ _ _ e _ _ _ _ _ z ↦
      cosuspend_twist hV _ _ _ _ (degree_copairOf_eq e) z)
    (sRep_congr := fun i hi hU hV _ _ _ _ _ e _ _ _ z ↦
      cosuspend_congr hU hV i hi _ _ (degree_copairOf_eq e) z)

variable {𝒜 C}

/-- **The groups of the theory**: `h^a(X) ≅ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` for each pair `(U, V)` of
representations of the class with `a = V - U`. -/
def _root_.TopComb.stableCohomotopyTheoryOverEquiv {a : 𝒜.RepGroup × ℤ} (P : DegreePairOver 𝒜)
    (h : P.degree = -a) (X : C.FullSubcategory) :
    ((stableCohomotopyTheoryOver 𝒜 C Y).h a).obj (.op X) ≃+ Classes X.obj Y P :=
  transition X.obj Y ((degree_copairOf a).trans h.symm)

/-- The isomorphisms `h^a(X) ≅ ω₀ᴳ(S^U ∧ X; S^V ∧ Y)` are natural in `X`. -/
theorem _root_.TopComb.stableCohomotopyTheoryOverEquiv_map {a : 𝒜.RepGroup × ℤ}
    (P : DegreePairOver 𝒜) (h : P.degree = -a) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (z : ((stableCohomotopyTheoryOver 𝒜 C Y).h a).obj (.op X')) :
    stableCohomotopyTheoryOverEquiv Y P h X
        (((stableCohomotopyTheoryOver 𝒜 C Y).h a).map f.op z) =
      classesComap P f.hom (stableCohomotopyTheoryOverEquiv Y P h X' z) :=
  transition_classesComap _ f.hom z

end StableOver

end TopComb
