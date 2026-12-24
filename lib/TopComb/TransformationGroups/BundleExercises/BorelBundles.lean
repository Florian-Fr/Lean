module

public import TopComb.TransformationGroups.BundleExercises.FreeBaseEquivalence
public import TopComb.TransformationGroups.BundleExercises.ChangeOfGroups
public import TopComb.TransformationGroups.BorelComparisonFiber

/-!
# The Borel construction of a `(Γ, G)`-bundle

For a numerable `(Γ, G)`-bundle `p : E → B`, `Γ` a compact Lie group, the map
`EΓ ×_Γ E → EΓ ×_Γ B` is a numerable principal `G`-bundle, as in (8.22), Exercise 9 (ii), of
Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987).

* `borelStructureAction`: the action `g [e, x] = [e, g x]` of `G` on `EΓ ×_Γ E`;
* `isNumerable_borelBundle`: `EΓ ×_Γ E → EΓ ×_Γ B` is a numerable principal `G`-bundle;
* `TwistedBundleMap.borel_smul`, `TwistedBundleMap.borel_proj`: a bundle map induces a bundle map of
  the Borel constructions, and `TwistedBundleMap.exists_borel_homeomorph`: the Borel construction of
  an induced bundle is the bundle induced from the Borel construction;
* `EquivariantPrincipalBundle.borelFunctor`: for a fixed base the construction is a functor.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function CategoryTheory TauCeti

namespace TopComb

open TwistedBundle MilnorJoin

/-- The action of `G` on `Z × E` through the second factor. -/
abbrev sndFactorAction (G Z E : Type*) [Group G] [MulAction G E] : MulAction G (Z × E) where
  smul g z := (z.1, g • z.2)
  one_smul z := Prod.ext rfl (one_smul G z.2)
  mul_smul g h z := Prod.ext rfl (mul_smul g h z.2)

section Borel

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E]
  [MulAction Γ B] {p : E → B}

/-- The action `g [e, x] = [e, g x]` of `G` on `EΓ ×_Γ E`, if the actions of `G` and `Γ` on `E`
commute. -/
abbrev borelStructureAction (hc : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) :
    MulAction G (BorelComparison.P Γ E) where
  smul g := Quotient.map (fun z => (z.1, g • z.2)) (by
    rintro _ z ⟨γ, rfl⟩
    exact ⟨γ, Prod.ext rfl (hc γ g z.2)⟩)
  one_smul := by
    rintro ⟨z⟩
    exact congrArg (BalancedProduct.mk Γ z.1) (one_smul G z.2)
  mul_smul g h := by
    rintro ⟨z⟩
    exact congrArg (BalancedProduct.mk Γ z.1) (mul_smul g h z.2)

omit [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace E] in
/-- The formula `g [e, x] = [e, g x]`. -/
theorem borelStructure_smul_mk (hc : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x))
    (g : G) (e : MilnorJoin Γ) (x : E) :
    letI := borelStructureAction hc
    g • (BalancedProduct.mk Γ e x : BorelComparison.P Γ E) = BalancedProduct.mk Γ e (g • x) :=
  rfl

/-- The projection of a `(Γ, α, G)`-bundle as a `Γ`-map. -/
def IsTwistedBundle.projMap {α : Γ →* MulAut G} (h : IsTwistedBundle α p) : EquivariantMap Γ E B :=
  ⟨⟨p, h.principal.continuous_proj⟩, h.proj_smul⟩

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G]

/-- **Products with a `Γ`-space.** If `E → B` is a numerable `(Γ, G)`-bundle and `Z` a `Γ`-space,
then `Z × E → Z × B` is a numerable `(Γ, G)`-bundle. -/
theorem IsTwistedBundle.exists_isNumerable_prodSpace {Z : Type*} [TopologicalSpace Z]
    [MulAction Γ Z] [ContinuousSMul Γ Z] (h : IsTwistedBundle (1 : Γ →* MulAut G) p)
    (hn : h.IsNumerable) :
    letI := sndFactorAction G Z E
    ∃ h' : IsTwistedBundle (1 : Γ →* MulAut G) (Prod.map id p : Z × E → Z × B),
      h'.IsNumerable := by
  let := sndFactorAction G Z E
  have := h.continuous_fiber
  have := h.continuous_total
  have : ContinuousSMul G (Z × E) := ⟨(continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  have ht (γ : Γ) (g : G) (z : Z × E) : γ • (g • z) = (1 : Γ →* MulAut G) γ g • (γ • z) :=
    Prod.ext rfl (h.twist γ g z.2)
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G)) (Z × E) := by
    let := semidirectAction ht
    let := h.action
    exact (h.isNumerable_iff_isFamilyNumerable.1 hn).comap
      ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩
  have h' : IsTwistedBundle (1 : Γ →* MulAut G) (Prod.map id p : Z × E → Z × B) := by
    refine isTwistedBundle_of_isFamilyNumerable ht (continuous_trivialTwist Γ G)
      (IsOpenQuotientMap.id.prodMap h.principal.isOpenQuotientMap) (fun g z => ?_)
      (fun x y hxy => ?_) (fun γ z => ?_) hnum
    · exact Prod.ext rfl (h.principal.proj_smul g z.2)
    · obtain ⟨g, hg⟩ := h.principal.exists_smul_eq (congrArg Prod.snd hxy)
      exact ⟨g, Prod.ext (congrArg Prod.fst hxy :) hg⟩
    · exact Prod.ext rfl (h.proj_smul γ z.2)
  exact ⟨h', h'.isNumerable_iff_isFamilyNumerable.2 hnum⟩

variable [CompactSpace Γ]

/-- **The Borel construction of a bundle** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 9 (ii)). If `E → B` is a numerable `(Γ, G)`-bundle, then `EΓ ×_Γ E → EΓ ×_Γ B` is a
numerable principal `G`-bundle. -/
theorem isNumerable_borelBundle (h : IsTwistedBundle (1 : Γ →* MulAut G) p) (hn : h.IsNumerable) :
    letI := borelStructureAction h.twist
    ContinuousSMul G (BorelComparison.P Γ E) ∧
      HasEquivariantCharts G (BorelComparison.map h.projMap) ∧
        IsNumerablePrincipal G (BorelComparison.P Γ E) := by
  let := sndFactorAction G (MilnorJoin Γ) E
  obtain ⟨h', hn'⟩ := h.exists_isNumerable_prodSpace (Z := MilnorJoin Γ) hn
  let D := EquivariantPrincipalBundle.orbitBundle (Γ := Γ) BorelComparison.prod_principal
    { Total := MilnorJoin Γ × E, proj := Prod.map id p, isBundle := h', numerable := hn' }
  exact ⟨D.continuousSMul, D.charts, D.numerable⟩

end Borel

/-! ### Naturality -/

section Natural

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Γ E]
  [MulAction Γ B] [TopologicalSpace E'] [TopologicalSpace B'] [MulAction G E'] [MulAction Γ E']
  [MulAction Γ B'] {p : E → B} {p' : E' → B'}

namespace TwistedBundleMap

/-- The map of the total spaces of a bundle map as a `Γ`-map. -/
def totalMap (φ : TwistedBundleMap Γ G p p') : EquivariantMap Γ E E' := ⟨φ.total, φ.map_right⟩

/-- The map of the bases of a bundle map as a `Γ`-map. -/
def baseMap (φ : TwistedBundleMap Γ G p p') : EquivariantMap Γ B B' := ⟨φ.base, φ.map_base⟩

variable (φ : TwistedBundleMap Γ G p p')

omit [TopologicalSpace G] in
/-- The map `EΓ ×_Γ E → EΓ ×_Γ E'` given by a bundle map commutes with `G`. -/
theorem borel_smul (hc : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x))
    (hc' : ∀ (γ : Γ) (g : G) (x : E'), γ • (g • x) = g • (γ • x)) (g : G)
    (z : BorelComparison.P Γ E) :
    letI := borelStructureAction hc
    letI := borelStructureAction hc'
    BorelComparison.map φ.totalMap (g • z) = g • BorelComparison.map φ.totalMap z := by
  induction z using Quotient.inductionOn with | h z =>
  exact congrArg (BalancedProduct.mk Γ z.1) (φ.map_left g z.2)

/-- The map `EΓ ×_Γ E → EΓ ×_Γ E'` given by a bundle map lies over the map
`EΓ ×_Γ B → EΓ ×_Γ B'`. -/
theorem borel_proj (h : IsTwistedBundle (1 : Γ →* MulAut G) p)
    (h' : IsTwistedBundle (1 : Γ →* MulAut G) p') (z : BorelComparison.P Γ E) :
    BorelComparison.map h'.projMap (BorelComparison.map φ.totalMap z) =
      BorelComparison.map φ.baseMap (BorelComparison.map h.projMap z) := by
  induction z using Quotient.inductionOn with | h z =>
  exact congrArg (BalancedProduct.mk Γ z.1) (φ.proj z.2)

/-- **The Borel construction commutes with induced bundles** (tom Dieck, *Transformation Groups*,
(8.22), Exercise 9 (ii)). For a bundle map from `E → B` to `E' → B'` over `f : B → B'`, the bundle
`EΓ ×_Γ E` is isomorphic to the bundle induced from `EΓ ×_Γ E'` by the map
`EΓ ×_Γ f : EΓ ×_Γ B → EΓ ×_Γ B'`. -/
theorem exists_borel_homeomorph [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ]
    (h : IsTwistedBundle (1 : Γ →* MulAut G) p) (h' : IsTwistedBundle (1 : Γ →* MulAut G) p')
    (hn : h.IsNumerable) (hn' : h'.IsNumerable) :
    letI := borelStructureAction h.twist
    letI := borelStructureAction h'.twist
    letI := InducedBundle.mulAction (f := BorelComparison.map φ.baseMap)
      (isNumerable_borelBundle h' hn').2.1.proj_smul
    ∃ e : BorelComparison.P Γ E ≃ₜ
        InducedBundle (BorelComparison.map h'.projMap) (BorelComparison.map φ.baseMap),
      (∀ (g : G) z, e (g • z) = g • e z) ∧ ∀ z, (e z).proj = BorelComparison.map h.projMap z ∧
        (e z).toTotal = BorelComparison.map φ.totalMap z := by
  let := borelStructureAction h.twist
  let := borelStructureAction h'.twist
  let := InducedBundle.mulAction (f := BorelComparison.map φ.baseMap)
      (isNumerable_borelBundle h' hn').2.1.proj_smul
  obtain ⟨Φ, h1, h2⟩ := (isNumerable_borelBundle h' hn').2.1.isHomeomorph_toInducedBundle
    (isNumerable_borelBundle h hn).2.1 (BorelComparison.map φ.baseMap).continuous
    ⟨BorelComparison.map φ.totalMap, φ.borel_smul h.twist h'.twist⟩ (φ.borel_proj h h')
  exact ⟨h2.homeomorph, Φ.map_smul, h1⟩

end TwistedBundleMap

end Natural

/-! ### The functor for a fixed base -/

namespace EquivariantPrincipalBundle

universe uΓ uG u v

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {B : Type v} [TopologicalSpace B] [MulAction Γ B] [IsTopologicalGroup Γ] [IsTopologicalGroup G]
  [CompactSpace Γ]

/-- **The functor `(E → B) ↦ (EΓ ×_Γ E → EΓ ×_Γ B)`** from numerable `(Γ, G)`-bundles over `B` to
numerable principal `G`-bundles over `EΓ ×_Γ B`. -/
def borelFunctor : EquivariantPrincipalBundle.{uΓ, uG, u, v} Γ G B ⥤
    NumerablePrincipalBundle.{uG, max uΓ u, max uΓ v} G (BorelComparison.P Γ B) where
  obj E :=
    letI := borelStructureAction E.isBundle.twist
    { Total := BorelComparison.P Γ E.Total
      continuousSMul := (isNumerable_borelBundle E.isBundle E.numerable).1
      proj := BorelComparison.map E.isBundle.projMap
      charts := (isNumerable_borelBundle E.isBundle E.numerable).2.1
      numerable := (isNumerable_borelBundle E.isBundle E.numerable).2.2 }
  map {E E'} f := ⟨BorelComparison.map ⟨f.toMap, f.map_act⟩, by
      rintro g ⟨z⟩
      exact congrArg (BalancedProduct.mk Γ z.1) (f.map_smul g z.2), by
      rintro ⟨z⟩
      exact congrArg (BalancedProduct.mk Γ z.1) (f.proj_eq z.2)⟩
  map_id E := NumerablePrincipalBundle.hom_ext (by rintro ⟨z⟩; rfl)
  map_comp f g := NumerablePrincipalBundle.hom_ext (by rintro ⟨z⟩; rfl)

end EquivariantPrincipalBundle

end TopComb
