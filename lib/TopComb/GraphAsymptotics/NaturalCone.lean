module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Refinements
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber

/-!
# Mapping cones of natural transformations between exact functors

Let `φ : T ⟶ U` be a natural transformation between additive functors `𝒜 ⥤ ℬ` of abelian categories.
For a chain complex `C` in `𝒜` let `K(C)` be the mapping cone of the chain map `T(C) ⟶ U(C)`. This
module has the general properties of the functor `K`.

## Main definitions

* `TopComb.GraphAsymptotics.natCone φ`: the functor `K` from chain complexes in `𝒜` to chain
  complexes in `ℬ`.
* `TopComb.GraphAsymptotics.natConeι`, `TopComb.GraphAsymptotics.natConeδ`: the maps
  `U(H_i(C)) ⟶ H_i(K(C))` and `H_{i+1}(K(C)) ⟶ T(H_i(C))`. Both are natural in `C`.

## Main results

* `TopComb.GraphAsymptotics.shortExact_coneShort`: mapping cones of short exact sequences of chain
  maps form a short exact sequence; `TopComb.GraphAsymptotics.shortExact_natCone`: the functor `K`
  is exact.
* `TopComb.GraphAsymptotics.quasiIso_coneMap_of_iso`: if a chain map is the restriction of another
  one such that the induced map of the quotients is an isomorphism, then the two mapping cones are
  quasi-isomorphic.
* `TopComb.GraphAsymptotics.quasiIso_natCone_map`: `K` preserves quasi-isomorphisms.
* `TopComb.GraphAsymptotics.natCone_exact₁`, `TopComb.GraphAsymptotics.natCone_exact₂`,
  `TopComb.GraphAsymptotics.natCone_exact₃`, `TopComb.GraphAsymptotics.epi_natConeι_zero`: **the
  long exact sequence** `⋯ ⟶ T(H_i(C)) ⟶ U(H_i(C)) ⟶ H_i(K(C)) ⟶ T(H_{i-1}(C)) ⟶ U(H_{i-1}(C)) ⟶ ⋯`,
  in which the maps `T(H_i(C)) ⟶ U(H_i(C))` are given by `φ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace TopComb.GraphAsymptotics

universe v v' u u'

theorem chainRel (j : ℕ) : ∃ i, (ComplexShape.down ℕ).Rel i j := ⟨j + 1, rfl⟩

section Cone

variable {ℬ : Type u} [Category.{v} ℬ] [Abelian ℬ] {F G F' G' F'' G'' : ChainComplex ℬ ℕ}
  {f : F ⟶ G} {f' : F' ⟶ G'} {f'' : F'' ⟶ G''}

/-- The map of mapping cones of a commutative square of chain maps. -/
abbrev coneMap (f : F ⟶ G) (f' : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G') (h : a ≫ f' = f ≫ b) :
    homotopyCofiber f ⟶ homotopyCofiber f' :=
  mapArrowHom f f' chainRel (Arrow.homMk a b h)

theorem coneMap_comp {a : F ⟶ F'} {b : G ⟶ G'} (h : a ≫ f' = f ≫ b) {a' : F' ⟶ F''} {b' : G' ⟶ G''}
    (h' : a' ≫ f'' = f' ≫ b') : coneMap f f' a b h ≫ coneMap f' f'' a' b' h' =
      coneMap f f'' (a ≫ a') (b ≫ b') (by rw [Category.assoc, h', reassoc_of% h]) :=
  (mapArrowHom_comp f f' f'' chainRel _ _).symm

@[reassoc]
theorem inr_coneMap {a : F ⟶ F'} {b : G ⟶ G'} (h : a ≫ f' = f ≫ b) :
    inr f ≫ coneMap f f' a b h = b ≫ inr f' := inr_mapArrowHom _ _ chainRel _

theorem coneMap_congr {a a' : F ⟶ F'} {b b' : G ⟶ G'} (h : a ≫ f' = f ≫ b) (ha : a = a')
    (hb : b = b') : coneMap f f' a b h = coneMap f f' a' b' (ha ▸ hb ▸ h) := by
  subst ha hb
  rfl

theorem coneMap_zero : coneMap f f' 0 0 (by simp) = 0 := by
  ext i
  by_cases hi : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
  · exact ext_from_X f _ i hi (by simp) (by simp)
  · exact ext_from_X' f i hi (by simp)

theorem coneMap_add {a a' : F ⟶ F'} {b b' : G ⟶ G'} (h : a ≫ f' = f ≫ b) (h' : a' ≫ f' = f ≫ b') :
    coneMap f f' (a + a') (b + b') (by simp [h, h']) =
      coneMap f f' a b h + coneMap f f' a' b' h' := by
  ext i
  by_cases hi : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
  · exact ext_from_X f _ i hi (by simp) (by simp)
  · exact ext_from_X' f i hi (by simp)

theorem quasiIso_coneMap {a : F ⟶ F'} {b : G ⟶ G'} (h : a ≫ f' = f ≫ b) (ha : QuasiIso a)
    (hb : QuasiIso b) : QuasiIso (coneMap f f' a b h) :=
  have : QuasiIso (Arrow.homMk a b h : Arrow.mk f ⟶ Arrow.mk f').left := ha
  have : QuasiIso (Arrow.homMk a b h : Arrow.mk f ⟶ Arrow.mk f').right := hb
  quasiIso_mapArrowHom f f' chainRel _

variable {S₁ S₂ : ShortComplex (ChainComplex ℬ ℕ)}

/-- The mapping cones of a morphism of short complexes of chain complexes. -/
abbrev coneShort (θ : S₁ ⟶ S₂) : ShortComplex (ChainComplex ℬ ℕ) :=
  ShortComplex.mk (coneMap θ.τ₁ θ.τ₂ S₁.f S₂.f θ.comm₁₂.symm)
    (coneMap θ.τ₂ θ.τ₃ S₁.g S₂.g θ.comm₂₃.symm) (by
      simp only [coneMap_comp, ShortComplex.zero, coneMap_zero])

/-- **Mapping cones of short exact sequences.** -/
theorem shortExact_coneShort (θ : S₁ ⟶ S₂) (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) :
    (coneShort θ).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i => ?_
  have h₁' := (shortExact_iff_degreewise_shortExact S₁).1 h₁
  have h₂' := (shortExact_iff_degreewise_shortExact S₂).1 h₂
  have m₁ : ∀ j, Mono (S₁.f.f j) := fun j => (h₁' j).mono_f
  have m₂ : ∀ j, Mono (S₂.f.f j) := fun j => (h₂' j).mono_f
  have e₁ : ∀ j, Epi (S₁.g.f j) := fun j => (h₁' j).epi_g
  have e₂ : ∀ j, Epi (S₂.g.f j) := fun j => (h₂' j).epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    replace hx : x ≫ (coneMap θ.τ₂ θ.τ₃ S₁.g S₂.g θ.comm₂₃.symm).f i = 0 := hx
    have hx₂ : (x ≫ sndX θ.τ₂ i) ≫ S₂.g.f i = 0 := by
      have := hx =≫ sndX θ.τ₃ i
      simpa using this
    obtain ⟨A', π, _, y, hy⟩ := (h₂' i).exact.exact_up_to_refinements _ hx₂
    by_cases hi : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
    · have hx₁ : (x ≫ fstX θ.τ₂ i _ hi) ≫ S₁.g.f _ = 0 := by
        have := hx =≫ fstX θ.τ₃ i _ hi
        simpa using this
      obtain ⟨A'', π', _, z, hz⟩ :=
        (h₁' _).exact.exact_up_to_refinements (π ≫ x ≫ fstX θ.τ₂ i _ hi) (by simpa using π ≫= hx₁)
      refine ⟨A'', π' ≫ π, inferInstance,
        z ≫ inlX θ.τ₁ _ i hi + π' ≫ y ≫ inrX θ.τ₁ i, ext_to_X θ.τ₂ i _ hi ?_ ?_⟩
      · simpa using hz
      · simpa using π' ≫= hy
    · refine ⟨A', π, inferInstance, y ≫ inrX θ.τ₁ i, ext_to_X' θ.τ₂ i hi ?_⟩
      simpa using hy
  · have : Mono ((Arrow.homMk S₁.f S₂.f θ.comm₁₂.symm : Arrow.mk θ.τ₁ ⟶ Arrow.mk θ.τ₂).left.f
        ((ComplexShape.down ℕ).next i)) := m₁ _
    have : Mono ((Arrow.homMk S₁.f S₂.f θ.comm₁₂.symm : Arrow.mk θ.τ₁ ⟶ Arrow.mk θ.τ₂).right.f i) :=
      m₂ _
    exact mono_mapArrowHom_f _ _ chainRel _ i
  · change Epi ((coneMap θ.τ₂ θ.τ₃ S₁.g S₂.g θ.comm₂₃.symm).f i)
    rw [Preadditive.epi_iff_cancel_zero]
    intro A x hx
    have h2 : inrX θ.τ₃ i ≫ x = 0 := by
      rw [← cancel_epi (S₂.g.f i), comp_zero]
      simpa using inrX θ.τ₂ i ≫= hx
    by_cases hi : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
    · refine ext_from_X _ _ i hi ?_ (by rw [h2, comp_zero])
      rw [← cancel_epi (S₁.g.f _), comp_zero, comp_zero]
      simpa using inlX θ.τ₂ _ i hi ≫= hx
    · exact ext_from_X' _ i hi (by rw [h2, comp_zero])

/-- The mapping cone of an isomorphism is acyclic. -/
theorem acyclic_cone_of_isIso (f : F ⟶ G) [IsIso f] : (homotopyCofiber f).Acyclic := by
  let e : homotopyCofiber (𝟙 F) ≅ homotopyCofiber f :=
    mapArrowIso (𝟙 F) f chainRel (Arrow.isoMk (Iso.refl F) (asIso f) (by simp))
  exact fun i => (acyclic_id F chainRel i).of_iso e

/-- **The mapping cone of a restriction.** If the chain map `θ.τ₁` is the restriction of the chain
map `θ.τ₂` and the induced map of the quotients is an isomorphism, then the mapping cones of the two
chain maps are quasi-isomorphic. -/
theorem quasiIso_coneMap_of_iso (θ : S₁ ⟶ S₂) (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    [IsIso θ.τ₃] : QuasiIso (coneMap θ.τ₁ θ.τ₂ S₁.f S₂.f θ.comm₁₂.symm) :=
  (shortExact_coneShort θ h₁ h₂).quasiIso_f_iff.2 (acyclic_cone_of_isIso θ.τ₃)

end Cone

/-! ### The functor -/

variable {𝒜 : Type u'} [Category.{v'} 𝒜] [Abelian 𝒜] {ℬ : Type u} [Category.{v} ℬ] [Abelian ℬ]
  {T U : 𝒜 ⥤ ℬ} [T.Additive] [U.Additive] (φ : T ⟶ U)

/-- The chain map `T(C) ⟶ U(C)`. -/
abbrev natChainMap (C : ChainComplex 𝒜 ℕ) :
    (T.mapHomologicalComplex _).obj C ⟶ (U.mapHomologicalComplex _).obj C :=
  (NatTrans.mapHomologicalComplex φ _).app C

/-- **The mapping cone of a natural transformation** `φ : T ⟶ U`: the functor that sends a chain
complex `C` to the mapping cone of `T(C) ⟶ U(C)`. -/
def natCone : ChainComplex 𝒜 ℕ ⥤ ChainComplex ℬ ℕ where
  obj C := homotopyCofiber (natChainMap φ C)
  map {C D} f := coneMap _ _ ((T.mapHomologicalComplex _).map f) ((U.mapHomologicalComplex _).map f)
    (NatTrans.mapHomologicalComplex_naturality φ f)
  map_id C := by
    refine Eq.trans ?_ (mapArrowHom_id (natChainMap φ C) chainRel)
    exact coneMap_congr _ ((T.mapHomologicalComplex _).map_id C)
      ((U.mapHomologicalComplex _).map_id C)
  map_comp f g := by
    refine Eq.trans ?_ (coneMap_comp _ _).symm
    exact coneMap_congr _ ((T.mapHomologicalComplex _).map_comp f g)
      ((U.mapHomologicalComplex _).map_comp f g)

instance : (natCone φ).Additive where
  map_add {C D f g} := by
    refine Eq.trans ?_ (coneMap_add _ _)
    exact coneMap_congr _ (T.mapHomologicalComplex _).map_add (U.mapHomologicalComplex _).map_add

section Exact

variable [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U]

omit [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] in
theorem shortExact_mapHomologicalComplex {S : ShortComplex (ChainComplex 𝒜 ℕ)} (hS : S.ShortExact) :
    (S.map (T.mapHomologicalComplex _)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun i =>
    ((shortExact_iff_degreewise_shortExact S).1 hS i).map_of_exact T

/-- **Exactness.** If `T` and `U` are exact, then so is `natCone φ`. -/
theorem shortExact_natCone {S : ShortComplex (ChainComplex 𝒜 ℕ)} (hS : S.ShortExact) :
    (S.map (natCone φ)).ShortExact :=
  shortExact_coneShort (S₁ := S.map (T.mapHomologicalComplex _))
    (S₂ := S.map (U.mapHomologicalComplex _))
    (S.mapNatTrans (NatTrans.mapHomologicalComplex φ _)) (shortExact_mapHomologicalComplex hS)
    (shortExact_mapHomologicalComplex hS)

/-- `natCone φ` preserves quasi-isomorphisms if `T` and `U` are exact. -/
theorem quasiIso_natCone_map {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D) (hf : QuasiIso f) :
    QuasiIso ((natCone φ).map f) :=
  quasiIso_coneMap _ (quasiIso_map_of_preservesHomology f T) (quasiIso_map_of_preservesHomology f U)

/-! ### The long exact sequence -/

variable (C : ChainComplex 𝒜 ℕ)

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] in
theorem idShort_shortExact :
    (coneShortComplex (𝟙 ((T.mapHomologicalComplex _).obj C)) chainRel).ShortExact :=
  coneShortComplex_shortExact _ chainRel

/-- The mapping cone of `T(C) ⟶ 0` has the homology of `T(C)`, shifted by one degree. -/
def coneZeroIso (i : ℕ) :
    (homotopyCofiber (0 : (T.mapHomologicalComplex _).obj C ⟶ 0)).homology (i + 1) ≅
      ((T.mapHomologicalComplex (.down ℕ)).obj C).homology i :=
  have h := (acyclic_id ((T.mapHomologicalComplex (.down ℕ)).obj C) chainRel)
  have := (idShort_shortExact C (T := T)).isIso_δ (i + 1) i rfl (h _).isZero_homology
    (h _).isZero_homology
  asIso ((idShort_shortExact C (T := T)).δ (i + 1) i rfl)

/-- An exact functor commutes with homology. -/
def homologyObjIso (T : 𝒜 ⥤ ℬ) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (C : ChainComplex 𝒜 ℕ) (i : ℕ) :
    ((T.mapHomologicalComplex (.down ℕ)).obj C).homology i ≅ T.obj (C.homology i) :=
  (C.sc i).mapHomologyIso T

/-- The inclusion of `U(C)` into the mapping cone `K(C)`. -/
def natConeInr : (U.mapHomologicalComplex _).obj C ⟶ (natCone φ).obj C := inr (natChainMap φ C)

/-- The map of the mapping cone `K(C)` to the mapping cone of `T(C) ⟶ 0`. -/
def natConeFst : (natCone φ).obj C ⟶ homotopyCofiber (0 : (T.mapHomologicalComplex _).obj C ⟶ 0) :=
  (coneShortComplex (natChainMap φ C) chainRel).g

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] in
@[reassoc]
theorem natConeInr_fst : natConeInr φ C ≫ natConeFst φ C = 0 :=
  (coneShortComplex (natChainMap φ C) chainRel).zero

/-- The short exact sequence `0 ⟶ U(C) ⟶ K(C) ⟶ cone(T(C) ⟶ 0) ⟶ 0`. -/
abbrev natConeShort : ShortComplex (ChainComplex ℬ ℕ) :=
  ShortComplex.mk (natConeInr φ C) (natConeFst φ C) (natConeInr_fst φ C)

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] in
theorem natConeShort_shortExact : (natConeShort φ C).ShortExact :=
  coneShortComplex_shortExact _ chainRel

/-- The map `U(H_i(C)) ⟶ H_i(K(C))` for the mapping cone `K(C)` of `T(C) ⟶ U(C)`. -/
def natConeι (i : ℕ) : U.obj (C.homology i) ⟶ ((natCone φ).obj C).homology i :=
  (homologyObjIso U C i).inv ≫
    homologyMap (natConeInr φ C) i

/-- The map `H_{i+1}(K(C)) ⟶ T(H_i(C))` for the mapping cone `K(C)` of `T(C) ⟶ U(C)`. -/
def natConeδ (i : ℕ) : ((natCone φ).obj C).homology (i + 1) ⟶ T.obj (C.homology i) :=
  homologyMap (natConeFst φ C) (i + 1) ≫ (coneZeroIso C i).hom ≫
    (homologyObjIso T C i).hom

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] in
private theorem δ_eq (i : ℕ) :
    (natConeShort_shortExact φ C).δ (i + 1) i rfl =
      (coneZeroIso C i).hom ≫ homologyMap (natChainMap φ C) i := by
  let S₁ := coneShortComplex (𝟙 ((T.mapHomologicalComplex (.down ℕ)).obj C)) chainRel
  let S₂ := coneShortComplex (natChainMap φ C) chainRel
  let θ : S₁ ⟶ S₂ :=
    { τ₁ := natChainMap φ C
      τ₂ := coneMap _ _ (𝟙 _) (natChainMap φ C) rfl
      τ₃ := 𝟙 _
      comm₁₂ := (inr_coneMap _).symm
      comm₂₃ := by
        rw [Category.comp_id]
        exact (coneMap_comp _ _).trans (coneMap_congr _ (Category.id_comp _) comp_zero) }
  have h := HomologySequence.δ_naturality θ (idShort_shortExact C (T := T))
    (coneShortComplex_shortExact (natChainMap φ C) chainRel) (i + 1) i rfl
  rw [homologyMap_id, Category.id_comp] at h
  exact h.symm

theorem homologyObjIso_naturality {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D) (i : ℕ) :
    homologyMap ((T.mapHomologicalComplex (.down ℕ)).map f) i ≫ (homologyObjIso T D i).hom =
      (homologyObjIso T C i).hom ≫ T.map (homologyMap f i) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor 𝒜 (.down ℕ) i).map f) T

theorem app_homology_eq (i : ℕ) : φ.app (C.homology i) = (homologyObjIso T C i).inv ≫
    homologyMap (natChainMap φ C) i ≫ (homologyObjIso U C i).hom :=
  NatTrans.app_homology φ (C.sc i)

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
theorem coneZeroIso_naturality {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D) (i : ℕ) :
    homologyMap (coneMap (0 : (T.mapHomologicalComplex _).obj C ⟶ 0) 0
      ((T.mapHomologicalComplex _).map f) 0 (by simp)) (i + 1) ≫ (coneZeroIso D i).hom =
        (coneZeroIso C i).hom ≫ homologyMap ((T.mapHomologicalComplex (.down ℕ)).map f) i := by
  let S₁ := coneShortComplex (𝟙 ((T.mapHomologicalComplex (.down ℕ)).obj C)) chainRel
  let S₂ := coneShortComplex (𝟙 ((T.mapHomologicalComplex (.down ℕ)).obj D)) chainRel
  let g := (T.mapHomologicalComplex (.down ℕ)).map f
  let θ : S₁ ⟶ S₂ :=
    { τ₁ := g
      τ₂ := coneMap _ _ g g (by simp)
      τ₃ := coneMap _ _ g 0 (by simp)
      comm₁₂ := (inr_coneMap _).symm
      comm₂₃ := (coneMap_comp _ _).trans ((coneMap_congr _ (by simp) (by simp)).trans
        (coneMap_comp _ _).symm) }
  exact (HomologySequence.δ_naturality θ (idShort_shortExact C (T := T))
    (idShort_shortExact D (T := T)) (i + 1) i rfl).symm

variable {C} in
omit [PreservesFiniteLimits U] [PreservesFiniteColimits U] in
/-- The map `H_{i+1}(K(C)) ⟶ T(H_i(C))` is natural in `C`. -/
@[reassoc]
theorem natConeδ_naturality {D : ChainComplex 𝒜 ℕ} (f : C ⟶ D) (i : ℕ) :
    homologyMap ((natCone φ).map f) (i + 1) ≫ natConeδ φ D i =
      natConeδ φ C i ≫ T.map (homologyMap f i) := by
  have h : (natCone φ).map f ≫ natConeFst φ D = natConeFst φ C ≫
        coneMap 0 0 ((T.mapHomologicalComplex _).map f) 0 (by simp) :=
    (coneMap_comp _ _).trans
      ((coneMap_congr _ ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp)).trans
        (coneMap_comp _ _).symm)
  simp only [natConeδ, Category.assoc]
  rw [← homologyObjIso_naturality, ← reassoc_of% (coneZeroIso_naturality (T := T) f i),
    ← homologyMap_comp_assoc, ← homologyMap_comp_assoc, h]

variable {C} in
omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
/-- The map `U(H_i(C)) ⟶ H_i(K(C))` is natural in `C`. -/
@[reassoc]
theorem natConeι_naturality {D : ChainComplex 𝒜 ℕ} (f : C ⟶ D) (i : ℕ) :
    natConeι φ C i ≫ homologyMap ((natCone φ).map f) i =
      U.map (homologyMap f i) ≫ natConeι φ D i := by
  have h : natConeInr φ C ≫ (natCone φ).map f =
      (U.mapHomologicalComplex _).map f ≫ natConeInr φ D := inr_coneMap _
  have h2 := homologyObjIso_naturality (T := U) f i
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h2
  simp only [natConeι, Category.assoc]
  rw [← homologyMap_comp, h, homologyMap_comp, reassoc_of% h2]

@[reassoc]
theorem natConeδ_comp (i : ℕ) : natConeδ φ C i ≫ φ.app (C.homology i) = 0 := by
  have h := (natConeShort_shortExact φ C).comp_δ (i + 1) i rfl
  rw [δ_eq] at h
  simp only [natConeδ, app_homology_eq, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h, zero_comp]

@[reassoc]
theorem comp_natConeι (i : ℕ) : φ.app (C.homology i) ≫ natConeι φ C i = 0 := by
  have h := (natConeShort_shortExact φ C).δ_comp (i + 1) i rfl
  rw [δ_eq, Category.assoc, ← Iso.eq_inv_comp, comp_zero] at h
  simp only [natConeι, app_homology_eq, Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, comp_zero]

@[reassoc]
theorem natConeι_comp (i : ℕ) : natConeι φ C (i + 1) ≫ natConeδ φ C i = 0 := by
  simp only [natConeι, natConeδ, Category.assoc]
  rw [← homologyMap_comp_assoc, natConeInr_fst, homologyMap_zero, zero_comp, comp_zero]

/-- **The long exact sequence**, exactness of `H_{i+1}(K(C)) ⟶ T(H_i(C)) ⟶ U(H_i(C))`. -/
theorem natCone_exact₁ (i : ℕ) :
    (ShortComplex.mk (natConeδ φ C i) (φ.app (C.homology i)) (natConeδ_comp φ C i)).Exact := by
  refine ShortComplex.exact_of_iso
    (S₁ := .mk _ _ ((natConeShort_shortExact φ C).comp_δ (i + 1) i rfl))
    (ShortComplex.isoMk (Iso.refl _) (coneZeroIso C i ≪≫ homologyObjIso T C i)
      (homologyObjIso U C i) ?_ ?_)
    ((natConeShort_shortExact φ C).homology_exact₃ (i + 1) i rfl)
  · simp [natConeδ]
  · simp [app_homology_eq, δ_eq]

/-- **The long exact sequence**, exactness of `T(H_i(C)) ⟶ U(H_i(C)) ⟶ H_i(K(C))`. -/
theorem natCone_exact₂ (i : ℕ) :
    (ShortComplex.mk (φ.app (C.homology i)) (natConeι φ C i) (comp_natConeι φ C i)).Exact := by
  refine ShortComplex.exact_of_iso
    (S₁ := .mk _ _ ((natConeShort_shortExact φ C).δ_comp (i + 1) i rfl))
    (ShortComplex.isoMk (coneZeroIso C i ≪≫ homologyObjIso T C i) (homologyObjIso U C i)
      (Iso.refl _) ?_ ?_)
    ((natConeShort_shortExact φ C).homology_exact₁ (i + 1) i rfl)
  · simp [app_homology_eq, δ_eq]
  · simp [natConeι]

/-- **The long exact sequence**, exactness of `U(H_{i+1}(C)) ⟶ H_{i+1}(K(C)) ⟶ T(H_i(C))`. -/
theorem natCone_exact₃ (i : ℕ) :
    (ShortComplex.mk (natConeι φ C (i + 1)) (natConeδ φ C i) (natConeι_comp φ C i)).Exact := by
  refine ShortComplex.exact_of_iso
    (S₁ := .mk (homologyMap (natConeShort φ C).f (i + 1)) (homologyMap (natConeShort φ C).g (i + 1))
      (by rw [← homologyMap_comp, ShortComplex.zero, homologyMap_zero]))
    (ShortComplex.isoMk (homologyObjIso U C (i + 1)) (Iso.refl _)
      (coneZeroIso C i ≪≫ homologyObjIso T C i) ?_ ?_)
    ((natConeShort_shortExact φ C).homology_exact₂ (i + 1))
  · simp [natConeι]
  · simp [natConeδ]

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
/-- **The long exact sequence**, the end `U(H_0(C)) ⟶ H_0(K(C)) ⟶ 0`. -/
theorem epi_natConeι_zero : Epi (natConeι φ C 0) := by
  have h : IsZero ((natConeShort φ C).X₃.homology 0) := by
    refine (exactAt_iff_isZero_homology _ _).1 (ExactAt.of_isZero ?_)
    refine (IsZero.iff_id_eq_zero _).2
      (ext_from_X' (0 : (T.mapHomologicalComplex (.down ℕ)).obj C ⟶ 0) 0 (fun h => ?_) ?_)
    · rw [ChainComplex.next_nat_zero] at h
      exact Nat.succ_ne_zero 0 h
    · exact ((eval ℬ (.down ℕ) 0).map_isZero (isZero_zero _)).eq_of_src _ _
  have : Epi (homologyMap (natConeInr φ C) 0) :=
    ((natConeShort_shortExact φ C).homology_exact₂ 0).epi_f (h.eq_of_tgt _ _)
  exact epi_comp _ _

end Exact

end TopComb.GraphAsymptotics
