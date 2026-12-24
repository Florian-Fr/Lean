module

public import TopComb.EquivariantHomotopy.StableTheoryLie.Theories

/-!
# Stable theories of finite groups and stable theories over a class of representations

For a finite group `G` the stable equivariant (co-)homology theories of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (6.8), p. 144–145, use a homomorphism `R(G) → A` on the
representation ring and the suspension isomorphisms of all complex representations
(`TopComb.StableHomologyTheory`, `TopComb.StableCohomologyTheory`).

* `TopComb.StableHomologyTheory.over`, `TopComb.StableCohomologyTheory.over`: such a theory gives a
  theory over each class `𝒜` of representations, with the same functors.
* `TopComb.StableHomologyTheoryOver.ofTop`, `TopComb.StableCohomologyTheoryOver.ofTop`: a theory
  over the class of all representations gives a theory in the first sense, with the same functors.

The two constructions use the homomorphism `TopComb.AdmissibleReps.toRepRing` and the isomorphism
`TopComb.AdmissibleReps.topRepGroupEquiv` from the Grothendieck group of the class of all
representations to `R(G)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A]

/-! ### Homology theories -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, v, w} C A)

@[reassoc]
theorem eqToHom_σRep (V : ComplexRep G) {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app X ≫ T.σRep V b X hX =
      T.σRep V a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ρ V.repClass)) e)).app _ := by
  subst e
  simp

@[reassoc]
theorem eqToHom_σ {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app X ≫ T.σ b X hX =
      T.σ a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ι 1)) e)).app _ := by
  subst e
  simp

theorem add_toRepRing_classOf {𝒜 : AdmissibleReps G} {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) :
    a + T.ρ V.repClass = a + (T.ρ.comp 𝒜.toRepRing) (classOf hV) := by
  rw [AddMonoidHom.comp_apply, toRepRing_classOf]

/-- **A stable homology theory of a finite group as a theory over a class `𝒜` of representations**,
with the same functors `h_a` and the homomorphism which is the composite of the comparison with
`R(G)` and `R(G) → A`. -/
def over (𝒜 : AdmissibleReps G) : StableHomologyTheoryOver.{u, v, w} 𝒜 C A where
  h := T.h
  ρ := T.ρ.comp 𝒜.toRepRing
  ι := T.ι
  σRep V hV a X hX :=
    T.σRep V a X hX ≫ (eqToHom (congrArg T.h (T.add_toRepRing_classOf hV a))).app _
  σRep_naturality V hV a X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V a f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  σ := T.σ
  σ_naturality a X Y f hX hY := T.σ_naturality a f hX hY
  homotopy_invariance a X Y f g h := T.homotopy_invariance a f g h
  isIso_σ := T.isIso_σ
  exact a X Y f hf := T.exact a f hf
  isIso_σRep V hV a X hX := by
    have := T.isIso_σRep V a X hX
    infer_instance
  σRep_prod U V hU hV a X h1 h2 h3 := by
    rw [← T.σRep_prod U V a X h1 h2 h3]
    simp only [Category.assoc]
    rw [T.eqToHom_σRep_assoc U (T.add_toRepRing_classOf hV a)]
    simp only [NatTrans.naturality, ← NatTrans.comp_app, ← NatTrans.comp_app_assoc, eqToHom_trans]
  σRep_twist V hV a X h1 h2 h3 h4 := by
    rw [← Category.assoc, T.σRep_twist V a X h1 h2 h3 h4]
    simp only [Category.assoc]
    rw [T.eqToHom_σ_assoc (T.add_toRepRing_classOf hV a)]
    simp only [NatTrans.naturality, ← NatTrans.comp_app, ← NatTrans.comp_app_assoc, eqToHom_trans]
  σRep_congr e he hU hV a X h1 h2 := by
    rw [← T.σRep_congr e he a X h1 h2]
    simp only [Category.assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc, eqToHom_trans]

/-- The unstable theories do not change. -/
theorem over_unstable (𝒜 : AdmissibleReps G) (a : A) :
    (T.over 𝒜).unstable a = T.unstable a := rfl

end StableHomologyTheory

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} (⊤ : AdmissibleReps G) C A)

omit [Finite G] in
@[reassoc]
theorem eqToHom_σRep {𝒜 : AdmissibleReps G} (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
    {V : ComplexRep G} (hV : V ∈ 𝒜) {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app X ≫ T.σRep V hV b X hX =
      T.σRep V hV a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ρ (classOf hV))) e)).app _ := by
  subst e
  simp

omit [Finite G] in
@[reassoc]
theorem eqToHom_σ {𝒜 : AdmissibleReps G} (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
    {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app X ≫ T.σ b X hX =
      T.σ a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ι 1)) e)).app _ := by
  subst e
  simp

theorem add_topRepGroupEquiv_symm (V : ComplexRep G) (a : A) :
    a + T.ρ (classOf (mem_top V)) =
      a + (T.ρ.comp topRepGroupEquiv.symm.toAddMonoidHom) V.repClass := by
  refine congrArg (a + ·) (congrArg T.ρ ?_)
  exact ((AddEquiv.symm_apply_eq _).2 (topRepGroupEquiv_classOf (mem_top V)).symm).symm

/-- **A stable homology theory over the class of all representations of a finite group** as a
theory with a homomorphism `R(G) → A`, with the same functors `h_a`. -/
def ofTop : StableHomologyTheory.{u, v, w} C A where
  h := T.h
  ρ := T.ρ.comp topRepGroupEquiv.symm.toAddMonoidHom
  ι := T.ι
  σRep V a X hX := T.σRep V (mem_top V) a X hX ≫
    (eqToHom (congrArg T.h (T.add_topRepGroupEquiv_symm V a))).app _
  σRep_naturality V a X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V _ a f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  σ := T.σ
  σ_naturality a X Y f hX hY := T.σ_naturality a f hX hY
  homotopy_invariance a X Y f g h := T.homotopy_invariance a f g h
  isIso_σ := T.isIso_σ
  exact a X Y f hf := T.exact a f hf
  isIso_σRep V a X hX := by
    have := T.isIso_σRep V (mem_top V) a X hX
    infer_instance
  σRep_prod U V a X h1 h2 h3 := by
    rw [← T.σRep_prod U V (mem_top U) (mem_top V) a X h1 h2 h3]
    simp only [Category.assoc]
    rw [T.eqToHom_σRep_assoc (mem_top U) (T.add_topRepGroupEquiv_symm V a)]
    simp only [NatTrans.naturality, ← NatTrans.comp_app, ← NatTrans.comp_app_assoc, eqToHom_trans]
  σRep_twist V a X h1 h2 h3 h4 := by
    rw [← Category.assoc, T.σRep_twist V (mem_top V) a X h1 h2 h3 h4]
    simp only [Category.assoc]
    rw [T.eqToHom_σ_assoc (T.add_topRepGroupEquiv_symm V a)]
    simp only [NatTrans.naturality, ← NatTrans.comp_app, ← NatTrans.comp_app_assoc, eqToHom_trans]
  σRep_congr e he a X h1 h2 := by
    rw [← T.σRep_congr e he (mem_top _) (mem_top _) a X h1 h2]
    simp only [Category.assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc, eqToHom_trans]

/-- The unstable theories do not change. -/
theorem ofTop_unstable (a : A) : T.ofTop.unstable a = T.unstable a := rfl

end StableHomologyTheoryOver

/-! ### Cohomology theories -/

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, v, w} C A)

@[reassoc]
theorem eqToHom_σRep (V : ComplexRep G) {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app (.op X) ≫ T.σRep V b X hX =
      T.σRep V a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ρ V.repClass)) e)).app _ := by
  subst e
  simp

@[reassoc]
theorem eqToHom_σ {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app (.op X) ≫ T.σ b X hX =
      T.σ a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ι 1)) e)).app _ := by
  subst e
  simp

theorem add_toRepRing_classOf {𝒜 : AdmissibleReps G} {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) :
    a + T.ρ V.repClass = a + (T.ρ.comp 𝒜.toRepRing) (classOf hV) := by
  rw [AddMonoidHom.comp_apply, toRepRing_classOf]

/-- **A stable cohomology theory of a finite group as a theory over a class `𝒜` of
representations**, with the same functors `h^a`. -/
def over (𝒜 : AdmissibleReps G) : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A where
  h := T.h
  ρ := T.ρ.comp 𝒜.toRepRing
  ι := T.ι
  σRep V hV a X hX :=
    T.σRep V a X hX ≫ (eqToHom (congrArg T.h (T.add_toRepRing_classOf hV a))).app _
  σRep_naturality V hV a X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V a f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  σ := T.σ
  σ_naturality a X Y f hX hY := T.σ_naturality a f hX hY
  homotopy_invariance a X Y f g h := T.homotopy_invariance a f g h
  isIso_σ := T.isIso_σ
  exact a X Y f hf := T.exact a f hf
  isIso_σRep V hV a X hX := by
    have := T.isIso_σRep V a X hX
    infer_instance
  σRep_prod U V hU hV a X h1 h2 h3 := by
    simp only [Category.assoc]
    rw [← NatTrans.naturality, ← reassoc_of% (T.σRep_prod U V a X h1 h2 h3)]
    rw [T.eqToHom_σRep_assoc U (T.add_toRepRing_classOf hV a)]
    simp only [← NatTrans.comp_app, eqToHom_trans]
  σRep_twist V hV a X h1 h2 h3 h4 := by
    simp only [Category.assoc]
    rw [T.eqToHom_σ (T.add_toRepRing_classOf hV a), ← reassoc_of% (T.σRep_twist V a X h1 h2 h3 h4)]
    simp only [NatTrans.naturality, ← NatTrans.comp_app, ← NatTrans.comp_app_assoc, eqToHom_trans]
  σRep_congr e he hU hV a X h1 h2 := by
    rw [← T.σRep_congr e he a X h1 h2]
    simp only [Category.assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc, eqToHom_trans]

/-- The unstable theories do not change. -/
theorem over_unstable (𝒜 : AdmissibleReps G) (a : A) :
    (T.over 𝒜).unstable a = T.unstable a := rfl

end StableCohomologyTheory

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} (⊤ : AdmissibleReps G) C A)

omit [Finite G] in
@[reassoc]
theorem eqToHom_σRep {𝒜 : AdmissibleReps G} (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)
    {V : ComplexRep G} (hV : V ∈ 𝒜) {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app (.op X) ≫ T.σRep V hV b X hX =
      T.σRep V hV a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ρ (classOf hV))) e)).app _ := by
  subst e
  simp

omit [Finite G] in
@[reassoc]
theorem eqToHom_σ {𝒜 : AdmissibleReps G} (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)
    {a b : A} (e : a = b) (X : C.FullSubcategory) (hX) :
    (eqToHom (congrArg T.h e)).app (.op X) ≫ T.σ b X hX =
      T.σ a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ι 1)) e)).app _ := by
  subst e
  simp

theorem add_topRepGroupEquiv_symm (V : ComplexRep G) (a : A) :
    a + T.ρ (classOf (mem_top V)) =
      a + (T.ρ.comp topRepGroupEquiv.symm.toAddMonoidHom) V.repClass := by
  refine congrArg (a + ·) (congrArg T.ρ ?_)
  exact ((AddEquiv.symm_apply_eq _).2 (topRepGroupEquiv_classOf (mem_top V)).symm).symm

/-- **A stable cohomology theory over the class of all representations of a finite group** as a
theory with a homomorphism `R(G) → A`, with the same functors `h^a`. -/
def ofTop : StableCohomologyTheory.{u, v, w} C A where
  h := T.h
  ρ := T.ρ.comp topRepGroupEquiv.symm.toAddMonoidHom
  ι := T.ι
  σRep V a X hX := T.σRep V (mem_top V) a X hX ≫
    (eqToHom (congrArg T.h (T.add_topRepGroupEquiv_symm V a))).app _
  σRep_naturality V a X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V _ a f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  σ := T.σ
  σ_naturality a X Y f hX hY := T.σ_naturality a f hX hY
  homotopy_invariance a X Y f g h := T.homotopy_invariance a f g h
  isIso_σ := T.isIso_σ
  exact a X Y f hf := T.exact a f hf
  isIso_σRep V a X hX := by
    have := T.isIso_σRep V (mem_top V) a X hX
    infer_instance
  σRep_prod U V a X h1 h2 h3 := by
    simp only [Category.assoc]
    rw [← NatTrans.naturality, ← reassoc_of% (T.σRep_prod U V (mem_top U) (mem_top V) a X h1 h2 h3)]
    rw [T.eqToHom_σRep_assoc (mem_top U) (T.add_topRepGroupEquiv_symm V a)]
    simp only [← NatTrans.comp_app, eqToHom_trans]
  σRep_twist V a X h1 h2 h3 h4 := by
    simp only [Category.assoc]
    rw [T.eqToHom_σ (T.add_topRepGroupEquiv_symm V a), ← reassoc_of% (T.σRep_twist V (mem_top V) a X
      h1 h2 h3 h4)]
    simp only [NatTrans.naturality, ← NatTrans.comp_app, ← NatTrans.comp_app_assoc, eqToHom_trans]
  σRep_congr e he a X h1 h2 := by
    rw [← T.σRep_congr e he (mem_top _) (mem_top _) a X h1 h2]
    simp only [Category.assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc, eqToHom_trans]

/-- The unstable theories do not change. -/
theorem ofTop_unstable (a : A) : T.ofTop.unstable a = T.unstable a := rfl

end StableCohomologyTheoryOver

end TopComb
