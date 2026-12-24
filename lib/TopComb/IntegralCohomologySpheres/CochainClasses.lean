module

public import TopComb.Cohomology.PeriodicExtensions.CocycleClass
public import TopComb.GCW.CellularComparison.CycleClasses
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import all TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

/-!
# Classes of integral cocycles

For a chain complex `C` of abelian groups, `TopComb.CochainClasses.cls f` is the class in
`Hⁿ(Hom(C, ℤ))` of a cocycle `f : Cₙ → ℤ`. We record the effect of chain maps, the connecting
homomorphism and the evaluation on cycles, and the description of the cochains on the base of a
quotient covering as the invariant cochains on the total space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti TopComb.PeriodicExtensions

namespace TopComb.CochainClasses

attribute [local instance 2000] ModuleCat.instLinear

local notation "A" => ModuleCat.of ℤ ℤ

section Complexes

variable {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n : ℕ}

/-- The class in `Hⁿ(Hom(C, ℤ))` of a cocycle `f : Cₙ → ℤ`. -/
def cls (f : C.X n ⟶ A) (hf : C.d (n + 1) n ≫ f = 0) : (C.linearYonedaObj ℤ A).homology n :=
  (C.linearYonedaObj ℤ A).homologyπ n
    ((C.linearYonedaObj ℤ A).cyclesMk f (n + 1) (by simp) hf)

theorem iCycles_cyclesMk (f : C.X n ⟶ A) (hf : C.d (n + 1) n ≫ f = 0) :
    (C.linearYonedaObj ℤ A).iCycles n
      ((C.linearYonedaObj ℤ A).cyclesMk f (n + 1) (by simp) hf) = f :=
  (C.linearYonedaObj ℤ A).i_cyclesMk f (n + 1) (by simp) hf

theorem cyclesMk_unique (f : C.X n ⟶ A) (hf : C.d (n + 1) n ≫ f = 0)
    (z : (C.linearYonedaObj ℤ A).cycles n) (hz : (C.linearYonedaObj ℤ A).iCycles n z = f) :
    (C.linearYonedaObj ℤ A).cyclesMk f (n + 1) (by simp) hf = z :=
  (ModuleCat.mono_iff_injective ((C.linearYonedaObj ℤ A).iCycles n)).mp inferInstance
    ((iCycles_cyclesMk f hf).trans hz.symm)

theorem cls_surjective (x : (C.linearYonedaObj ℤ A).homology n) :
    ∃ (f : C.X n ⟶ A) (hf : C.d (n + 1) n ≫ f = 0), cls f hf = x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((C.linearYonedaObj ℤ A).homologyπ n)).mp
    inferInstance x
  exact ⟨(C.linearYonedaObj ℤ A).iCycles n z,
    TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z,
    congrArg _ (cyclesMk_unique _ _ z rfl)⟩

theorem cls_eq_zero_iff (f : C.X (n + 1) ⟶ A) (hf : C.d (n + 2) (n + 1) ≫ f = 0) :
    cls f hf = 0 ↔ ∃ g : C.X n ⟶ A, C.d (n + 1) n ≫ g = f := by
  constructor
  · intro h
    have hex : (ShortComplex.mk ((C.linearYonedaObj ℤ A).toCycles n (n + 1))
        ((C.linearYonedaObj ℤ A).homologyπ (n + 1)) (by simp)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _
        ((C.linearYonedaObj ℤ A).homologyIsCokernel n (n + 1) (by simp))
    obtain ⟨g, hg⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex _ h
    refine ⟨g, ?_⟩
    have := congrArg ((C.linearYonedaObj ℤ A).iCycles (n + 1)) hg
    exact (TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply n (n + 1) g).symm.trans
      (this.trans (iCycles_cyclesMk f hf))
  · rintro ⟨g, rfl⟩
    refine (congrArg _ (cyclesMk_unique _ _ _
      (TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply n (n + 1) g))).trans ?_
    exact TauCeti.ChainComplex.linearYonedaObj_homologyπ_toCycles_apply n (n + 1) g

theorem cls_congr {f g : C.X n ⟶ A} (hf : C.d (n + 1) n ≫ f = 0) (h : f = g) :
    cls f hf = cls g (h ▸ hf) := by
  subst h
  rfl

theorem cls_add (f g : C.X n ⟶ A) (hf : C.d (n + 1) n ≫ f = 0) (hg : C.d (n + 1) n ≫ g = 0)
    (hfg : C.d (n + 1) n ≫ (f + g) = 0) : cls (f + g) hfg = cls f hf + cls g hg := by
  refine (congrArg _ (cyclesMk_unique _ _ (_ + _) ?_)).trans (map_add _ _ _)
  exact (map_add _ _ _).trans (congrArg₂ _ (iCycles_cyclesMk f hf) (iCycles_cyclesMk g hg))

/-- Cohomologous cocycles have the same class. -/
theorem cls_add_d (f : C.X (n + 1) ⟶ A) (hf : C.d (n + 2) (n + 1) ≫ f = 0) (g : C.X n ⟶ A)
    (hg : C.d (n + 2) (n + 1) ≫ (f + C.d (n + 1) n ≫ g) = 0) :
    cls (f + C.d (n + 1) n ≫ g) hg = cls f hf := by
  have h₀ : C.d (n + 2) (n + 1) ≫ C.d (n + 1) n ≫ g = 0 := by
    rw [C.d_comp_d_assoc, zero_comp]
  rw [cls_add _ _ hf h₀, (cls_eq_zero_iff _ h₀).2 ⟨g, rfl⟩, add_zero]

/-- Chain maps act on classes by composition. -/
theorem map_cls (φ : C ⟶ D) (f : D.X n ⟶ A) (hf : D.d (n + 1) n ≫ f = 0)
    (hf' : C.d (n + 1) n ≫ φ.f n ≫ f = 0) :
    homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor ℤ A).map φ.op) n (cls f hf) =
      cls (φ.f n ≫ f) hf' := by
  refine (ConcreteCategory.congr_hom (homologyπ_naturality
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ A).map φ.op) n) _).trans
    ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (cyclesMk_unique _ _ _ ?_).symm))
  refine (ConcreteCategory.congr_hom (cyclesMap_i
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ A).map φ.op) n) _).trans ?_
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg (φ.f n ≫ ·) (iCycles_cyclesMk f hf))

end Complexes

section Spaces

variable {X : TopCat.{0}} {n : ℕ}

/-- The evaluation of the class of a cocycle on the class of a cycle. -/
theorem kronecker_cls (f : ((singularChains ℤ).obj X).X n ⟶ A)
    (hf : ((singularChains ℤ).obj X).d (n + 1) n ≫ f = 0)
    {z : ((singularChains ℤ).obj X).X n} {x : ((singularChains ℤ).obj X).homology n}
    (h : IsCycleOfClass ((singularChains ℤ).obj X) n z x) :
    X.singularKronecker (R := A) (M := A) ℤ n (cls f hf) x = f z := by
  obtain ⟨y, rfl, rfl⟩ := h
  refine (ConcreteCategory.congr_hom (X.singularKronecker_homologyπ (R := A) (M := A) ℤ n
    (((singularChains ℤ).obj X).linearYonedaObj ℤ A |>.cyclesMk f (n + 1) (by simp) hf)) y).trans ?_
  exact congrArg (fun t : ((singularChains ℤ).obj X).X n ⟶ A ↦
    t (((singularChains ℤ).obj X).iCycles n y)) (iCycles_cyclesMk f hf)

end Spaces

section Coverings

variable {E B : TopCat.{0}} {p : E ⟶ B} {G : Type} [Group G] [MulAction G E]
  [ContinuousConstSMul G E] (hG : IsQuotientCoveringMap p G) {n : ℕ}

include hG

omit [ContinuousConstSMul G E] in
/-- Two cochains on the base of a quotient covering agree if they agree on the images of the
chains of the total space. -/
theorem cochain_ext {f g : ((singularChains ℤ).obj B).X n ⟶ A}
    (h : ∀ s, f (((singularChains ℤ).map p).f n s) = g (((singularChains ℤ).map p).f n s)) :
    f = g := by
  let e := HomologicalComplex.Hom.isoApp (hG.singularCochainComplexIsoLinearYonedaObj ℤ ℤ) n
  refine (ModuleCat.mono_iff_injective e.hom).1 inferInstance ?_
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun s ↦ ?_))
  exact (hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply ℤ ℤ n f s).trans
    ((h s).trans (hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply ℤ ℤ n g s).symm)

/-- An invariant cochain on the total space of a quotient covering descends to the base. -/
theorem exists_descend (φ : (singularChainsRep ℤ E G).X n ⟶ Rep.trivial ℤ G ℤ) :
    ∃ f : ((singularChains ℤ).obj B).X n ⟶ A,
      ∀ s, f (((singularChains ℤ).map p).f n s) = φ.hom s :=
  ⟨(hG.singularCochainComplexIsoLinearYonedaObj ℤ ℤ).inv.f n φ,
    fun s ↦ hG.singularCochainComplexIsoLinearYonedaObj_inv_f_hom_apply ℤ ℤ n s φ⟩

/-- A cochain on the base of a quotient covering gives an invariant cochain on the total space. -/
theorem exists_pullback (f : ((singularChains ℤ).obj B).X n ⟶ A) :
    ∃ φ : (singularChainsRep ℤ E G).X n ⟶ Rep.trivial ℤ G ℤ,
      ∀ s, φ.hom s = f (((singularChains ℤ).map p).f n s) :=
  ⟨(hG.singularCochainComplexIsoLinearYonedaObj ℤ ℤ).hom.f n f,
    fun s ↦ hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply ℤ ℤ n f s⟩

end Coverings

section Classifying

variable (G : Type) [Group G] {n : ℕ}

/-- The projection of the universal space. -/
abbrev proj : TopCat.of (universalGSpace G) ⟶ TopCat.of (classifyingSpace G) :=
  TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩

/-- The projective resolution of `ℤ` by the singular chains of the universal space. -/
abbrev chainResolution : ProjectiveResolution (Rep.trivial ℤ G ℤ) :=
  singularChainsResolution ℤ (TopCat.of (universalGSpace G)) G

/-- **The class in group cohomology of a cocycle on the classifying space** is the class of the
invariant cocycle on the universal space. -/
theorem classifying_cls (f : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X n ⟶ A)
    (hf : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 1) n ≫ f = 0)
    (φ : (chainResolution G).complex.X n ⟶ Rep.trivial ℤ G ℤ)
    (hφ : (chainResolution G).complex.d (n + 1) n ≫ φ = 0)
    (h : ∀ s : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X n,
      φ.hom s = f (((singularChains ℤ).map (proj G)).f n s)) :
    (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ n).hom (cls f hf) =
      groupClass (chainResolution G) φ hφ := by
  let hG := isQuotientCoveringMap_classifyingSpaceProj G
  let e := (hG.singularCochainComplexIsoLinearYonedaObj (E := TopCat.of (universalGSpace G))
    (p := proj G) ℤ ℤ).hom
  have h₁ : e.f n f = φ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext
    fun s ↦ (hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply
      (E := TopCat.of (universalGSpace G)) (p := proj G) ℤ ℤ n f s).trans (h s).symm))
  have h₂ : homologyMap e n (cls f hf) = cocycleClass (chainResolution G).complex φ hφ := by
    refine (ConcreteCategory.congr_hom (homologyπ_naturality e n) _).trans
      ((ConcreteCategory.comp_apply _ _ _).trans
        (congrArg _ (PeriodicExtensions.cyclesMk_unique _ _ _ _ ?_).symm))
    refine (ConcreteCategory.congr_hom (cyclesMap_i e n) _).trans ?_
    exact (ConcreteCategory.comp_apply _ _ _).trans
      ((congrArg (e.f n) (iCycles_cyclesMk f hf)).trans h₁)
  have h₃ := hG.singularCohomologyIsoGroupCohomology_hom_eq
    (E := TopCat.of (universalGSpace G)) (p := proj G) ℤ ℤ n
  have h₄ : (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ n).hom =
      homologyMap e n ≫ (groupCohomologyIso _ n (chainResolution G)).inv := h₃
  rw [h₄]
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ h₂)

end Classifying

end TopComb.CochainClasses
