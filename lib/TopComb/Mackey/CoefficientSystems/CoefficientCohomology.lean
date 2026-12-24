module

public import TopComb.Mackey.CoefficientSystems.CoefficientHomology
public import TopComb.Mackey.OrdinaryTheory.CohomologyMaps

/-!
# Equivariant cohomology with coefficients in a contravariant functor on the orbits

For a finite group `G` and a contravariant functor `M` from the transitive `G`-sets to the abelian
groups the cochain complexes `Hom(C_*(Hom_G(?, X), Hom_G(?, A)), M(?))` define an ordinary
equivariant cohomology theory `CoefficientSystem.cohomologyTheory M`. A cochain is determined by its
values `CoefficientSystem.val` on the `G`-maps from transitive `G`-sets to the singular simplices,
and `CoefficientSystem.cochainMk` constructs a cochain with prescribed values.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

namespace TopComb

universe u w

variable {G : Type u} [Group G]

open GSpacePair

/-! ### Cochain complexes of homomorphisms from a functor of chain complexes -/

section HomCochains

variable {C : Type*} [Category* C] [Abelian C] [Linear ℤ C]

/-- **Functors from pairs of `G`-spaces to chain complexes whose complexes of homomorphisms form a
cohomology theory**: degreewise split sequences of pairs, and chain homotopy equivalences for the
projections of the cylinders and for excisions. -/
structure SplitHomologicalFunctor (F : GSpacePair G ⥤ ChainComplex C ℕ) : Prop where
  comp_zero : ∀ P : GSpacePair G, F.map P.inclMap ≫ F.map P.toPairMap = 0
  splitting : ∀ (P : GSpacePair G) (n : ℕ), Nonempty ((ShortComplex.mk _ _ (comp_zero P)).map
    (HomologicalComplex.eval C _ n)).Splitting
  cylinder : ∀ P : GSpacePair G,
    HomologicalComplex.homotopyEquivalences _ _ (F.map P.cylinderProj)
  excision : ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
    closure A ⊆ interior P.sub →
      HomologicalComplex.homotopyEquivalences _ _ (F.map (P.exciseIncl A hA))

variable (F : GSpacePair G ⥤ ChainComplex C ℕ) (Y : C)

/-- The cochain complexes `Hom(F(X, A), Y)`. -/
def functorCochains : (GSpacePair G)ᵒᵖ ⥤ CochainComplex (ModuleCat ℤ) ℕ :=
  F.op ⋙ TauCeti.ChainComplex.linearYonedaFunctor ℤ Y

/-- The cohomology groups of the complexes `Hom(F(X, A), Y)`. -/
abbrev functorCohomology (n : ℕ) : (GSpacePair G)ᵒᵖ ⥤ ModuleCat ℤ :=
  functorCochains F Y ⋙ HomologicalComplex.homologyFunctor _ _ n

variable {F}

theorem isIso_homCohomology_map {P Q : GSpacePair G} (h : P ⟶ Q)
    (hh : HomologicalComplex.homotopyEquivalences _ _ (F.map h)) (n : ℕ) :
    IsIso ((functorCohomology F Y n).map h.op) := by
  obtain ⟨e, he⟩ := hh
  have h2 : (functorCochains F Y).map h.op = (e.linearYonedaFunctorMap ℤ Y).hom := by
    rw [HomotopyEquiv.linearYonedaFunctorMap_hom]
    exact congrArg (fun φ => (TauCeti.ChainComplex.linearYonedaFunctor ℤ Y).map
      (Quiver.Hom.op φ)) he.symm
  change IsIso (HomologicalComplex.homologyMap ((functorCochains F Y).map h.op) n)
  rw [h2]
  exact isIso_homologyMap_hom _ n

namespace SplitHomologicalFunctor

variable (hF : SplitHomologicalFunctor F)

/-- The sequence of cochain complexes `0 → C(X, A) → C(X, ∅) → C(A, ∅) → 0`. -/
def cochainSequence (P : GSpacePair G) : ShortComplex (CochainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk ((functorCochains F Y).map P.toPairMap.op)
    ((functorCochains F Y).map P.inclMap.op) (by
    have h := congrArg (fun φ => (TauCeti.ChainComplex.linearYonedaFunctor ℤ Y).map
      (Quiver.Hom.op φ)) (hF.comp_zero P)
    rw [op_comp, Functor.map_comp, Limits.op_zero, Functor.map_zero] at h
    exact h)

theorem shortExact_cochainSequence (P : GSpacePair G) :
    (hF.cochainSequence Y P).ShortExact := by
  let S := ShortComplex.mk _ _ (hF.comp_zero P)
  have (n : ℕ) : IsSplitMono (S.f.f n) :=
    ⟨⟨⟨(hF.splitting P n).some.r, (hF.splitting P n).some.f_r⟩⟩⟩
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (hF.splitting P n).some.shortExact
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor ℤ Y hS

/-- The connecting homomorphism `δ : H^n(A, ∅) → H^{n+1}(X, A)`. -/
def coδ (n : ℕ) :
    (absSub G).op ⋙ functorCohomology F Y n ⟶ functorCohomology F Y (n + 1) where
  app P := (hF.shortExact_cochainSequence Y P.unop).δ n (n + 1) rfl
  naturality P Q h := by
    let φ : hF.cochainSequence Y P.unop ⟶ hF.cochainSequence Y Q.unop :=
      { τ₁ := (functorCochains F Y).map h
        τ₂ := (functorCochains F Y).map ((absSpace G).map h.unop).op
        τ₃ := (functorCochains F Y).map ((absSub G).map h.unop).op
        comm₁₂ := map_comp_eq_map_comp (functorCochains F Y)
          (congrArg Quiver.Hom.op ((spaceToPair G).naturality h.unop).symm)
        comm₂₃ := map_comp_eq_map_comp (functorCochains F Y)
          (congrArg Quiver.Hom.op ((subToSpace G).naturality h.unop).symm) }
    exact (HomologicalComplex.HomologySequence.δ_naturality φ
      (hF.shortExact_cochainSequence Y P.unop) (hF.shortExact_cochainSequence Y Q.unop) n (n + 1)
        rfl).symm

include hF in
theorem injective_cohomology_zero (P : GSpacePair G) :
    Function.Injective ((functorCohomology F Y 0).map ((spaceToPair G).app P).op) := by
  have h : Mono ((hF.cochainSequence Y P).f.f 0) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (hF.shortExact_cochainSequence Y P) 0).mono_f
  exact (ModuleCat.mono_iff_injective _).1
    (HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (hF.cochainSequence Y P).f 0 (by simp))

/-- The connecting homomorphisms in all integral degrees. -/
def coδInt : ∀ q : ℤ, (absSub G).op ⋙ extendFunctorsByZero (functorCohomology F Y) q ⟶
    extendFunctorsByZero (functorCohomology F Y) (q + 1)
  | Int.ofNat n => hF.coδ Y n
  | Int.negSucc _ => 0

include hF in
theorem cohomology_map_eq {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q} (H : GHomotopic f₀ f₁) (n : ℕ) :
    (functorCohomology F Y n).map f₀.op = (functorCohomology F Y n).map f₁.op := by
  obtain ⟨f, rfl, rfl⟩ := H
  have := isIso_homCohomology_map Y P.cylinderProj (hF.cylinder P) n
  exact Quiver.Hom.op_inj (map_comp_eq_of_isIso (functorCohomology F Y n).rightOp P.cylinderProj
    (P.cylinderIncl_proj 0) (P.cylinderIncl_proj 1) (isIso_op _) f)

/-- **The equivariant cohomology theory of the complexes `Hom(F(X, A), Y)`.** -/
def cohomologyTheory : EquivariantCohomologyTheory G where
  h := extendFunctorsByZero (functorCohomology F Y)
  δ := hF.coδInt Y
  exact_pair
    | Int.ofNat n, P => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((hF.shortExact_cochainSequence Y P).homology_exact₁ n (n + 1) rfl)
    | Int.negSucc 0, P => exact_of_injective _
        ((functorCohomology F Y 0).map ((spaceToPair G).app P).op).hom.toAddMonoidHom
        PUnit.unit (fun _ => rfl) (hF.injective_cohomology_zero Y P)
    | Int.negSucc (_ + 1), _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_space
    | Int.ofNat n, P => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((hF.shortExact_cochainSequence Y P).homology_exact₂ n)
    | Int.negSucc _, _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_sub
    | Int.ofNat n, P => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((hF.shortExact_cochainSequence Y P).homology_exact₃ n (n + 1) rfl)
    | Int.negSucc _, _ => fun _ =>
      ⟨fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩, fun _ => rfl⟩
  homotopy q _ _ _ _ H := match q with
    | Int.ofNat n => hF.cohomology_map_eq Y H n
    | Int.negSucc _ => rfl
  excision
    | Int.ofNat n, P, A, hA, h => (ConcreteCategory.isIso_iff_bijective _).1
        (isIso_homCohomology_map Y _ (hF.excision P A hA h) n)
    | Int.negSucc _, _, _, _, _ => Function.bijective_id

end SplitHomologicalFunctor

omit [Linear ℤ C] in
/-- Additive functors preserve split homological functors. -/
theorem SplitHomologicalFunctor.map (hF : SplitHomologicalFunctor F) {D : Type*} [Category* D]
    [Abelian D] (U : C ⥤ D) [U.Additive] :
    SplitHomologicalFunctor (F ⋙ U.mapHomologicalComplex _) := by
  have h0 : ∀ P : GSpacePair G, (F ⋙ U.mapHomologicalComplex _).map P.inclMap ≫
      (F ⋙ U.mapHomologicalComplex _).map P.toPairMap = 0 := fun P => by
    have h := congrArg (U.mapHomologicalComplex _).map (hF.comp_zero P)
    rw [Functor.map_comp, Functor.map_zero] at h
    exact h
  have h1 : ∀ {P Q : GSpacePair G} (h : P ⟶ Q),
      HomologicalComplex.homotopyEquivalences _ _ (F.map h) →
      HomologicalComplex.homotopyEquivalences _ _ ((F ⋙ U.mapHomologicalComplex _).map h) := by
    rintro P Q h ⟨e, he⟩
    exact ⟨U.mapHomotopyEquiv e, congrArg (U.mapHomologicalComplex _).map he⟩
  exact ⟨h0, fun P n => ⟨(hF.splitting P n).some.map U⟩, fun P => h1 _ (hF.cylinder P),
    fun P A hA h => h1 _ (hF.excision P A hA h)⟩

end HomCochains

/-- The chain functors over the orbits form a split homological functor. -/
theorem splitHomologicalFunctor_orbitSystem [Finite G] :
    SplitHomologicalFunctor (orbitSystem G) where
  comp_zero := orbitSystem_incl_toPair
  splitting P n := ⟨orbitSystemSplitting P n⟩
  cylinder P := MackeyFunctor.homotopyEquivalences_orbitSystem_map P.cylinderProj
    fun S => MackeyFunctor.isIso_fixedPairMap_cylinderProj P S.obj
  excision P A hA h := MackeyFunctor.homotopyEquivalences_orbitSystem_map (P.exciseIncl A hA)
    (MackeyFunctor.isIso_fixedPairMap_exciseIncl P A hA h)

namespace CoefficientSystem

/-- A homomorphism on a module as a morphism on the same module in a larger universe. -/
def ofDown {A : ModuleCat.{u} ℤ} {B : ModuleCat.{max u w} ℤ} (f : A →+ B) :
    (ModuleCat.uliftFunctor.{w, u} ℤ).obj A ⟶ B :=
  @ModuleCat.ofHom ℤ _ (ULift.{w} A) B _ ULift.module' _ B.isModule
    (@LinearMap.comp ℤ ℤ ℤ (ULift.{w} A) A B _ _ _ _ _ _ ULift.module' A.isModule B.isModule
      _ _ _ _ (functorIntLinear f) (@LinearEquiv.toLinearMap ℤ ℤ _ _ _ _ _ _ _ _ _ _
        ULift.module' A.isModule ULift.moduleEquiv))

theorem ofDown_up {A : ModuleCat.{u} ℤ} {B : ModuleCat.{max u w} ℤ} (f : A →+ B) (x : A) :
    ofDown.{u, w} f (ULift.up x) = f x := rfl

/-- The passage to a larger universe for functors on the orbits. -/
abbrev orbitLift : ((OrbitSets G)ᵒᵖ ⥤ ModuleCat.{u} ℤ) ⥤
    ((OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w} ℤ) :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.uliftFunctor.{w, u} ℤ)

variable (G) in
/-- The chain functors over the orbits in a larger universe. -/
def liftedSystem : GSpacePair G ⥤ ChainComplex ((OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w} ℤ) ℕ :=
  orbitSystem G ⋙ (orbitLift.{u, w} (G := G)).mapHomologicalComplex _

variable (M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w} ℤ)

/-- The cochain complex `Hom(C_*(Hom_G(?, X), Hom_G(?, A)), M(?))` over the transitive `G`-sets. -/
abbrev cochains : (GSpacePair G)ᵒᵖ ⥤ CochainComplex (ModuleCat.{max (u + 1) w} ℤ) ℕ :=
  functorCochains (liftedSystem.{u, w} G) M

variable [Finite G]

variable (G) in
theorem splitHomologicalFunctor_liftedSystem : SplitHomologicalFunctor (liftedSystem.{u, w} G) :=
  splitHomologicalFunctor_orbitSystem.map orbitLift.{u, w}

/-- **The equivariant cohomology theory with coefficients in `M`.** -/
def cohomologyTheory : EquivariantCohomologyTheory.{u, max (u + 1) w} G :=
  (splitHomologicalFunctor_liftedSystem G).cohomologyTheory M

/-! ### The values of a cochain -/

omit [Finite G]

variable {M} {P Q : GSpacePair G} {n : ℕ}

/-- The homomorphism `C_n(Hom_G(S, X), Hom_G(S, A)) → M(S)` of a cochain. -/
def component (z : ((cochains M).obj (op P)).X n) (S : OrbitSets G) :
    (((bredonSystem G).obj P).X n).obj (op S.obj) →+ M.obj (op S) where
  toFun y := NatTrans.app (show ((liftedSystem.{u, w} G).obj P).X n ⟶ M from z) (op S) (ULift.up y)
  map_zero' := map_zero
    (NatTrans.app (show ((liftedSystem.{u, w} G).obj P).X n ⟶ M from z) (op S)).hom
  map_add' x y := map_add
    (NatTrans.app (show ((liftedSystem.{u, w} G).obj P).X n ⟶ M from z) (op S)).hom
    (ULift.up x) (ULift.up y)

/-- The value of a cochain on a `G`-map from a transitive `G`-set to the singular simplices. -/
def val (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) :
    ((cochains M).obj (op P)).X n →+ M.obj (op S) where
  toFun z := component z S (bredonGen P n S.obj α)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_ext {z z' : ((cochains M).obj (op P)).X n} (h : ∀ S α, val S α z = val S α z') :
    z = z' := by
  refine NatTrans.ext (funext fun S => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨x⟩ := x
  exact DFunLike.congr_fun (f := component z S.unop) (g := component z' S.unop)
    (bredon_hom_ext fun α => h S.unop α) x

theorem val_eq_zero {S : OrbitSets G} {α : S.obj.V →[G] P.Simplex n}
    (h : ∀ s, α s ∈ P.simplexSub n) (z : ((cochains M).obj (op P)).X n) : val S α z = 0 :=
  (congrArg (component z S) (bredonGen_eq_zero h)).trans (map_zero _)

theorem val_comp {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n)
    (z : ((cochains M).obj (op P)).X n) :
    val S (α.comp (BurnsideCat.toHom f.hom)) z = M.map f.op (val T α z) := by
  refine (congrArg (component z S) (bredonGen_map f.hom α)).symm.trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.naturality (show ((liftedSystem.{u, w} G).obj P).X n ⟶
    M from z) f.op) (ULift.up (bredonGen P n T.obj α))

theorem val_map (h : P ⟶ Q) (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n)
    (z : ((cochains M).obj (op Q)).X n) :
    val S α (((cochains M).map h.op).f n z) = val S ((simplexMap h n).comp α) z :=
  congrArg (component z S) (bredonGen_mapPair h α)

theorem val_d (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex (n + 1))
    (z : ((cochains M).obj (op P)).X n) :
    val S α (((cochains M).obj (op P)).d n (n + 1) z) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • val S ((P.face n i).comp α) z := by
  refine (congrArg (component z S) (bredonGen_d α)).trans ?_
  exact (map_sum (component z S) _ _).trans
    (Finset.sum_congr rfl fun i _ => map_zsmul (component z S) _ _)

variable (φ : ∀ S : OrbitSets G, (S.obj.V →[G] P.Simplex n) → M.obj (op S))
  (hφ : ∀ S α, (∀ s, α s ∈ P.simplexSub n) → φ S α = 0)
  (hn : ∀ {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n),
    φ S (α.comp (BurnsideCat.toHom f.hom)) = M.map f.op (φ T α))

/-- **The cochain with prescribed values.** -/
def cochainMk : ((cochains M).obj (op P)).X n :=
  show ((liftedSystem.{u, w} G).obj P).X n ⟶ M from
  { app := fun S => ofDown (A := (((bredonSystem G).obj P).X n).obj (op S.unop.obj))
      (bredonLift (φ S.unop) (hφ S.unop))
    naturality := fun S T f => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨x⟩ := x
      refine DFunLike.congr_fun (f := (bredonLift (φ T.unop) (hφ T.unop)).comp
          ((((bredonSystem G).obj P).X n).map f.unop.hom.op).hom.toAddMonoidHom)
        (g := (M.map f).hom.toAddMonoidHom.comp (bredonLift (φ S.unop) (hφ S.unop)))
        (bredon_hom_ext (P := P) (n := n) (S := S.unop.obj) fun α => ?_) x
      refine (congrArg (bredonLift (φ T.unop) (hφ T.unop)) (bredonGen_map f.unop.hom α)).trans ?_
      refine (bredonLift_gen _ _ _).trans ((hn f.unop α).trans ?_)
      exact (congrArg (M.map f) (bredonLift_gen (φ S.unop) (hφ S.unop) α)).symm }

theorem val_cochainMk (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) :
    val S α (cochainMk φ hφ hn) = φ S α :=
  bredonLift_gen (φ S) (hφ S) α

end CoefficientSystem

end TopComb
