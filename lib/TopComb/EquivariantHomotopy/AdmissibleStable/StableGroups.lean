module

public import TopComb.EquivariantHomotopy.AdmissibleStable.LimitsOver
public import TopComb.EquivariantHomotopy.StableTheory.StableHom

/-!
# Stable groups of equivariant maps over a class of representations

Let `G` be a group and `𝒜` a class of complex representations of `G`
(`TopComb.AdmissibleReps`), for example the class of the continuous representations of a compact Lie
group. For pointed `G`-spaces `X` and `Y` the sets `[S^V ∧ X, S^V ∧ Y]⁰_G` with the stabilization
maps form an additive direct system (`TopComb.stableMapSystem`), and

* `TopComb.StableClassesOver 𝒜 hx₀ hy₀` is **the abelian group `ω₀ᴳ(X; Y)`**, the direct limit over
  the representations `V` of the class `𝒜` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
  p. 140).
* `TopComb.stableClassOver hV c` is the element represented by `c ∈ [S^V ∧ X, S^V ∧ Y]⁰_G`, `V ∈ 𝒜`.
  Two classes represent the same element if and only if they become equal after stabilization in the
  class `𝒜` (`TopComb.stableClassOver_eq_iff`).
* `TopComb.StableClassesOver.mapHom α β` is the homomorphism of pointed `G`-maps `α : X' → X` and
  `β : Y → Y'`; it depends only on the homotopy classes.
* `TopComb.StableClassesOver.inclusion` is the homomorphism for classes `𝒜 ≤ ℬ`, and
  `TopComb.StableClassesOver.topEquiv` is the isomorphism with `TopComb.StableClasses` for the class
  of all representations.
* `TopComb.StableClassesOver.discreteEquiv`: for a discrete group `G`, for example a finite one, the
  group over the continuous representations is `TopComb.StableClasses`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem

variable {G : Type v} [Group G]
  {X X' X'' Y Y' Y'' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} [TopologicalSpace X''] [MulAction G X'']
  {x₀'' : X''} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace Y'] [MulAction G Y']
  {y₀' : Y'} [TopologicalSpace Y''] [MulAction G Y''] {y₀'' : Y''}

/-- The stabilization map of an isomorphism `U ⊕ V ≅ W` depends only on `V` and `W`. -/
theorem stab_eq_of_iso {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}
    {U U' V W : ComplexRep G} (k : U.Iso U') (e : (U.prod V).Iso W) (e' : (U'.prod V).Iso W)
    (c : RepClasses hx₀ hy₀ V) :
    stab e.toEquiv e.map_smul c = stab e'.toEquiv e'.map_smul c := by
  let e'' : (U'.prod V).Iso W := (k.symm.prod (.refl V)).trans e
  have h : ∀ (u : U) (v : V), e.toEquiv (u, v) = e''.toEquiv (k.toEquiv u, v) := fun u v ↦
    congrArg (fun u ↦ e.toEquiv (u, v)) (k.toEquiv.symm_apply_apply u).symm
  exact (stabClasses_congr e.real e.map_smul e''.real e''.map_smul (fun u ↦ ⟨k.toEquiv u, h u⟩)
    c).trans (stabClasses_eq_of_complex e''.toEquiv e'.toEquiv e''.map_smul e'.map_smul c)

/-- **The direct system** of the sets `[S^V ∧ X, S^V ∧ Y]⁰_G` and the stabilization maps `b_{W,V}`
(T. tom Dieck, *Transformation Groups*, p. 140). -/
def stableMapSystem (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    AdditiveSystem G where
  obj V := RepClasses hx₀ hy₀ V
  map e c := stab e.toEquiv e.map_smul c
  map_iso := stab_eq_of_iso
  map_map ψ φ c := stab_stab ψ.map_smul φ.map_smul c
  group V := inferInstanceAs (AddCommGroup (RepClasses hx₀ hy₀ (TrivialLine G × V)))
  map_add e c d := stab_add e.map_smul c d

/-- **The abelian group `ω₀ᴳ(X; Y)` over a class of representations** (T. tom Dieck,
*Transformation Groups*, p. 140): the direct limit of the sets `[S^V ∧ X, S^V ∧ Y]⁰_G` over the
complex representations `V` of the class `𝒜`. For a compact Lie group `𝒜` is the class of the
continuous representations. -/
def StableClassesOver (𝒜 : AdmissibleReps G) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) : Type _ :=
  (stableMapSystem hx₀ hy₀).LimitOver 𝒜

variable {𝒜 ℬ 𝒞 : AdmissibleReps G} {U U' V V' W : ComplexRep G}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hx₀' : ∀ g : G, g • x₀' = x₀'} {hx₀'' : ∀ g : G, g • x₀'' = x₀''}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {hy₀' : ∀ g : G, g • y₀' = y₀'} {hy₀'' : ∀ g : G, g • y₀'' = y₀''}

instance : AddCommGroup (StableClassesOver 𝒜 hx₀ hy₀) :=
  inferInstanceAs (AddCommGroup ((stableMapSystem hx₀ hy₀).LimitOver 𝒜))

/-- **The element of `ω₀ᴳ(X; Y)` represented by** an element of `[S^V ∧ X, S^V ∧ Y]⁰_G`, `V ∈ 𝒜`. -/
def stableClassOver (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V) : StableClassesOver 𝒜 hx₀ hy₀ :=
  clsOver (T := (stableMapSystem hx₀ hy₀).toStableSystem) hV c

/-- Two classes represent the same stable map if and only if they agree after stabilization in the
class `𝒜`. -/
theorem stableClassOver_eq_iff {hV : V ∈ 𝒜} {hV' : V' ∈ 𝒜} {c : RepClasses hx₀ hy₀ V}
    {d : RepClasses hx₀ hy₀ V'} : stableClassOver hV c = stableClassOver hV' d ↔
      ∃ (U U' W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W) (e' : (U'.prod V').Iso W),
        stab e.toEquiv e.map_smul c = stab e'.toEquiv e'.map_smul d :=
  clsOver_eq_iff (T := (stableMapSystem hx₀ hy₀).toStableSystem)

/-- A class and its stabilizations represent the same stable map. -/
theorem stableClassOver_stab (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (c : RepClasses hx₀ hy₀ V) :
    stableClassOver hW (stab e.toEquiv e.map_smul c) = stableClassOver (right_mem e hW) c :=
  clsOver_map (T := (stableMapSystem hx₀ hy₀).toStableSystem) hW e c

@[elab_as_elim]
theorem stableClassOver_induction {p : StableClassesOver 𝒜 hx₀ hy₀ → Prop}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V), p (stableClassOver hV c))
    (z) : p z :=
  limitOver_induction (T := (stableMapSystem hx₀ hy₀).toStableSystem) h z

/-- Two stable maps are represented over a common representation `ℂ ⊕ V`, `V ∈ 𝒜`. -/
theorem exists_stableClassOver_eq₂ (z z' : StableClassesOver 𝒜 hx₀ hy₀) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c c' : RepClasses hx₀ hy₀ ((line G).prod V)),
      stableClassOver (line_prod_mem hV) c = z ∧ stableClassOver (line_prod_mem hV) c' = z' :=
  exists_clsOver_eq₂ (T := (stableMapSystem hx₀ hy₀).toStableSystem) line_mem z z'

/-- **The map** `[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G → ω₀ᴳ(X; Y)` **is additive.** -/
theorem stableClassOver_add (hV : V ∈ 𝒜) (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    (stableClassOver (V := (line G).prod V) (line_prod_mem hV) (c + d) :
      StableClassesOver 𝒜 hx₀ hy₀) =
        stableClassOver (V := (line G).prod V) (line_prod_mem hV) c +
          stableClassOver (V := (line G).prod V) (line_prod_mem hV) d :=
  clsOver_add (T := stableMapSystem hx₀ hy₀) _ c d

/-- The constant map represents `0`. -/
theorem stableClassOver_zeroClass (hV : V ∈ 𝒜) :
    (stableClassOver hV (zeroClass Smash.base Smash.smul_base) : StableClassesOver 𝒜 hx₀ hy₀) =
      0 := by
  let e : ((line G).prod V).Iso ((line G).prod V) := .refl _
  rw [← stableClassOver_stab (line_prod_mem hV) e]
  refine (congrArg _ (stabClasses_zeroClass _ e.map_smul)).trans ?_
  exact clsOver_zero (T := stableMapSystem hx₀ hy₀) (line_prod_mem hV)

/-- Homomorphisms on `ω₀ᴳ(X; Y)` agree if they agree on representatives. -/
theorem stableClassesOver_hom_ext {B : Type*} [AddCommGroup B]
    {f g : StableClassesOver 𝒜 hx₀ hy₀ →+ B}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V),
      f (stableClassOver hV c) = g (stableClassOver hV c)) : f = g :=
  limitOver_hom_ext (T := stableMapSystem hx₀ hy₀) h

/-! ### Functoriality in the spaces -/

theorem repClassesMap_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V]
    (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    (repClassesMap (TrivialLine G × V) α β (c + d) : RepClasses hx₀' hy₀' (TrivialLine G × V)) =
      repClassesMap (TrivialLine G × V) α β c + repClassesMap (TrivialLine G × V) α β d := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (comp_pinchAdd_comp (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base
        Smash.smul_base (repSmashMap hy₀ hy₀' _ β) α f g)

variable (hx₀ hx₀' hy₀ hy₀') in
/-- The morphism of systems given by pointed `G`-maps `α : X' → X` and `β : Y → Y'`. -/
def stableMapSystemMap (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    AdditiveSystem.Hom (stableMapSystem hx₀ hy₀) (stableMapSystem hx₀' hy₀') where
  app V c := repClassesMap V α β c
  app_map e c := (stabClasses_repClassesMap e.real e.map_smul α β c).symm
  app_add _ c d := repClassesMap_add α β c d

namespace StableClassesOver

/-- **The homomorphism `ω₀ᴳ(X; Y) → ω₀ᴳ(X'; Y')`** of pointed `G`-maps `α : X' → X` and
`β : Y → Y'`. -/
def mapHom (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver 𝒜 hx₀' hy₀' :=
  (stableMapSystemMap hx₀ hx₀' hy₀ hy₀' α β).lim 𝒜

@[simp]
theorem mapHom_stableClassOver (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V) :
    (mapHom α β (stableClassOver hV c) : StableClassesOver 𝒜 hx₀' hy₀') =
      stableClassOver hV (repClassesMap V α β c) :=
  AdditiveSystem.Hom.lim_clsOver (stableMapSystemMap hx₀ hx₀' hy₀ hy₀' α β) hV c

theorem mapHom_id : mapHom (.id G x₀) (.id G y₀) =
    AddMonoidHom.id (StableClassesOver 𝒜 hx₀ hy₀) :=
  stableClassesOver_hom_ext fun _ hV c ↦ (mapHom_stableClassOver _ _ hV c).trans
    (congrArg _ (repClassesMap_id c))

theorem mapHom_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X'' X' x₀'' x₀')
    (β' : PointedEquivariantMap G Y' Y'' y₀' y₀'') (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapHom α' β' (mapHom α β z : StableClassesOver 𝒜 hx₀' hy₀') :
      StableClassesOver 𝒜 hx₀'' hy₀'') = mapHom (α.comp α') (β'.comp β) z := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [mapHom_stableClassOver, mapHom_stableClassOver, mapHom_stableClassOver,
    repClassesMap_repClassesMap]

theorem mapHom_comp (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X'' X' x₀'' x₀')
    (β' : PointedEquivariantMap G Y' Y'' y₀' y₀'') :
    (mapHom α' β' : StableClassesOver 𝒜 hx₀' hy₀' →+ StableClassesOver 𝒜 hx₀'' hy₀'').comp
      (mapHom α β : StableClassesOver 𝒜 hx₀ hy₀ →+ _) = mapHom (α.comp α') (β'.comp β) :=
  AddMonoidHom.ext (mapHom_mapHom α β α' β')

/-- The induced homomorphisms depend only on the homotopy classes. -/
theorem mapHom_congr {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') :
    (mapHom α β : StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver 𝒜 hx₀' hy₀') = mapHom α' β' :=
  stableClassesOver_hom_ext fun V hV c ↦ by
    rw [mapHom_stableClassOver, mapHom_stableClassOver, repClassesMap_congr hα hβ]

/-- The constant map `Y → Y'` induces zero. -/
theorem mapHom_const_right (α : PointedEquivariantMap G X' X x₀' x₀) :
    (mapHom α (.const y₀ hy₀') : StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver 𝒜 hx₀' hy₀') =
      0 := by
  refine stableClassesOver_hom_ext fun V hV c ↦ ?_
  rw [mapHom_stableClassOver, AddMonoidHom.zero_apply, ← stableClassOver_zeroClass hV]
  refine congrArg _ ?_
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_const]
    rfl

/-- The constant map `X' → X` induces zero. -/
theorem mapHom_const_left (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    (mapHom (.const x₀' hx₀) β : StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver 𝒜 hx₀' hy₀') =
      0 := by
  refine stableClassesOver_hom_ext fun V hV c ↦ ?_
  rw [mapHom_stableClassOver, AddMonoidHom.zero_apply, ← stableClassOver_zeroClass hV]
  refine congrArg _ ?_
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk ?_
    rw [repSmashMap_const]
    exact Smash.map_ext fun _ _ ↦ (congrArg _ f.2).trans (repSmashMap hy₀ hy₀' V β).2

/-- The isomorphism of groups given by pointed `G`-homotopy equivalences `α : X' → X` and
`β : Y → Y'` with homotopy inverses `α'` and `β'`. -/
def mapAddEquiv (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (α' : PointedEquivariantMap G X X' x₀ x₀') (β' : PointedEquivariantMap G Y' Y y₀' y₀)
    (hα : PointedEquivariantHomotopic (α.comp α') (.id G x₀))
    (hα' : PointedEquivariantHomotopic (α'.comp α) (.id G x₀'))
    (hβ : PointedEquivariantHomotopic (β'.comp β) (.id G y₀))
    (hβ' : PointedEquivariantHomotopic (β.comp β') (.id G y₀')) :
    StableClassesOver 𝒜 hx₀ hy₀ ≃+ StableClassesOver 𝒜 hx₀' hy₀' :=
  { mapHom α β with
    invFun := mapHom α' β'
    left_inv := fun z ↦ (mapHom_mapHom α β α' β' z).trans
      ((DFunLike.congr_fun (mapHom_congr hα hβ) z).trans (DFunLike.congr_fun mapHom_id z))
    right_inv := fun z ↦ (mapHom_mapHom α' β' α β z).trans
      ((DFunLike.congr_fun (mapHom_congr hα' hβ') z).trans (DFunLike.congr_fun mapHom_id z)) }

theorem mapAddEquiv_apply (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X X' x₀ x₀')
    (β' : PointedEquivariantMap G Y' Y y₀' y₀) (hα hα' hβ hβ')
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapAddEquiv α β α' β' hα hα' hβ hβ' z : StableClassesOver 𝒜 hx₀' hy₀') = mapHom α β z := rfl

theorem _root_.TopComb.PointedEquivariantHomotopic.id_of_forall
    {f : PointedEquivariantMap G X X x₀ x₀} (h : ∀ x, f.1 x = x) :
    PointedEquivariantHomotopic f (.id G x₀) :=
  (Subtype.ext (EquivariantMap.ext h) : f = .id G x₀) ▸ .refl _

/-- The isomorphism of groups given by pointed `G`-homeomorphisms `α : X' → X` and `β : Y → Y'`
with inverses `α'` and `β'`. -/
def homeoEquiv (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (α' : PointedEquivariantMap G X X' x₀ x₀') (β' : PointedEquivariantMap G Y' Y y₀' y₀)
    (hα : ∀ x, α.1 (α'.1 x) = x) (hα' : ∀ x, α'.1 (α.1 x) = x) (hβ : ∀ y, β'.1 (β.1 y) = y)
    (hβ' : ∀ y, β.1 (β'.1 y) = y) : StableClassesOver 𝒜 hx₀ hy₀ ≃+ StableClassesOver 𝒜 hx₀' hy₀' :=
  mapAddEquiv α β α' β' (.id_of_forall hα) (.id_of_forall hα') (.id_of_forall hβ)
    (.id_of_forall hβ')

theorem homeoEquiv_apply (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X X' x₀ x₀')
    (β' : PointedEquivariantMap G Y' Y y₀' y₀) (hα hα' hβ hβ')
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (homeoEquiv α β α' β' hα hα' hβ hβ' z : StableClassesOver 𝒜 hx₀' hy₀') = mapHom α β z := rfl

/-! ### Change of the class of representations -/

/-- **The homomorphism** from the stable maps over `𝒜` to the stable maps over a larger
class `ℬ`. -/
def inclusion (h : 𝒜 ≤ ℬ) : StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver ℬ hx₀ hy₀ :=
  (stableMapSystem hx₀ hy₀).inclusion h

@[simp]
theorem inclusion_stableClassOver (h : 𝒜 ≤ ℬ) (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V) :
    inclusion h (stableClassOver hV c) = stableClassOver (h hV) c :=
  inclusion_clsOver (T := stableMapSystem hx₀ hy₀) h hV c

theorem inclusion_mapHom (h : 𝒜 ≤ ℬ) (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClassesOver 𝒜 hx₀ hy₀) :
    inclusion h (mapHom α β z : StableClassesOver 𝒜 hx₀' hy₀') = mapHom α β (inclusion h z) :=
  inclusion_lim (stableMapSystemMap hx₀ hx₀' hy₀ hy₀' α β) h z

variable (𝒜 hx₀ hy₀) in
/-- **The homomorphism** from the stable maps over a class of representations to the stable maps
over all representations. -/
def toStableClasses : StableClassesOver 𝒜 hx₀ hy₀ →+ StableClasses hx₀ hy₀ :=
  liftHom (T := stableMapSystem hx₀ hy₀) (fun V _ (c : RepClasses hx₀ hy₀ V) ↦ stableClass c)
    (fun _ _ e c ↦ stableClass_stab e.map_smul c) fun _ _ c d ↦ stableClass_add c d

@[simp]
theorem toStableClasses_stableClassOver (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V) :
    toStableClasses 𝒜 hx₀ hy₀ (stableClassOver hV c) = stableClass c :=
  liftHom_clsOver (T := stableMapSystem hx₀ hy₀)
    (fun V _ (c : RepClasses hx₀ hy₀ V) ↦ stableClass c) _ _ hV c

theorem toStableClasses_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClassesOver 𝒜 hx₀ hy₀) :
    toStableClasses 𝒜 hx₀' hy₀' (mapHom α β z) =
      StableClasses.mapHom α β (toStableClasses 𝒜 hx₀ hy₀ z) := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [mapHom_stableClassOver, toStableClasses_stableClassOver, toStableClasses_stableClassOver]
  exact (StableClasses.map_stableClass_of α β c).symm

theorem bijective_toStableClasses_top : Function.Bijective (toStableClasses ⊤ hx₀ hy₀) := by
  refine ⟨fun z w h ↦ ?_, fun z ↦ ?_⟩
  · induction z using stableClassOver_induction with | _ V hV c
    induction w using stableClassOver_induction with | _ V' hV' d
    rw [toStableClasses_stableClassOver, toStableClasses_stableClassOver] at h
    obtain ⟨L, U, U', φ, hφ, φ', hφ', h⟩ := stableClass_eq_iff.1 h
    let e : (U.toRep.prod V).Iso L.toRep := ⟨φ, hφ⟩
    let e' : (U'.toRep.prod V').Iso L.toRep := ⟨φ', hφ'⟩
    exact stableClassOver_eq_iff.2 ⟨_, _, L.toRep, mem_top _, e, e', h⟩
  · have key : ∀ (V : ComplexRep G) (c : RepClasses hx₀ hy₀ V),
        ∃ z, toStableClasses ⊤ hx₀ hy₀ z = stableClass c := fun V c ↦
      ⟨stableClassOver (mem_top V) c, toStableClasses_stableClassOver _ c⟩
    obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    exact key ⟨M.Space⟩ c

/-- **The comparison**: over the class of all representations the group is
`TopComb.StableClasses`. -/
def topEquiv : StableClassesOver ⊤ hx₀ hy₀ ≃+ StableClasses hx₀ hy₀ :=
  AddEquiv.ofBijective _ bijective_toStableClasses_top

@[simp]
theorem topEquiv_stableClassOver (hV : V ∈ (⊤ : AdmissibleReps G)) (c : RepClasses hx₀ hy₀ V) :
    topEquiv (stableClassOver hV c) = stableClass c := toStableClasses_stableClassOver hV c

variable [TopologicalSpace G]

theorem bijective_toStableClasses_continuous [DiscreteTopology G] :
    Function.Bijective (toStableClasses (continuous G) hx₀ hy₀) := by
  rw [continuous_eq_top]
  exact bijective_toStableClasses_top

/-- **The comparison for discrete groups**: for a discrete group `G`, in particular for a finite
group, the group over the continuous representations is `TopComb.StableClasses`. -/
def discreteEquiv [DiscreteTopology G] :
    StableClassesOver (continuous G) hx₀ hy₀ ≃+ StableClasses hx₀ hy₀ :=
  AddEquiv.ofBijective _ bijective_toStableClasses_continuous

@[simp]
theorem discreteEquiv_stableClassOver [DiscreteTopology G] (hV : V ∈ continuous G)
    (c : RepClasses hx₀ hy₀ V) : discreteEquiv (stableClassOver hV c) = stableClass c :=
  toStableClasses_stableClassOver hV c

theorem discreteEquiv_mapHom [DiscreteTopology G] (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (z : StableClassesOver (continuous G) hx₀ hy₀) :
    discreteEquiv (mapHom α β z : StableClassesOver (continuous G) hx₀' hy₀') =
      StableClasses.mapHom α β (discreteEquiv z) := toStableClasses_mapHom α β z

end StableClassesOver

end TopComb
