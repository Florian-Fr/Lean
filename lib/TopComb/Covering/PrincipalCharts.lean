module

public import TopComb.TransformationGroups.ReductionHomotopyProduct
public import TopComb.TransformationGroups.SecondClassificationSections
public import TopComb.TransformationGroups.TwistedTransport

/-!
# Principal bundles of discrete groups and coverings

For a discrete group `Γ` a principal `Γ`-bundle is the same as a covering whose fibres are the
orbits of an action of `Γ` for which each point has a neighbourhood that is disjoint from its
translates. The first description is `TopComb.HasEquivariantCharts Γ p`: local trivializations
`Γ × U ≅ p⁻¹(U)` which are equivariant. The second is `IsQuotientCoveringMap p Γ`.

* `TopComb.hasEquivariantCharts_iff_isQuotientCoveringMap`: the two descriptions agree;
* `IsFreeAction.isQuotientCoveringMap_of_finite`: a free action of a finite group on a
  Hausdorff space gives a principal bundle over the orbit space;
* `TopComb.BundlesIso`: isomorphism of spaces with a group action over a base space;
* `TopComb.HasEquivariantCharts.bundlesIso_inducedBundle`: a map of principal bundles identifies the
  source with an induced bundle;
* `TopComb.HasEquivariantCharts.bundlesIso_of_homotopic_of_discrete`: the pullbacks of a
  principal bundle of a discrete group along homotopic maps are isomorphic, for all base spaces;
* `TopComb.HasEquivariantCharts.bundlesIso_of_homotopic`: the same for every topological
  group and pullbacks to a paracompact Hausdorff space;
* `TopComb.HasEquivariantCharts.exists_homeomorph_prod_of_contractibleSpace_of_discrete`: a
  principal bundle of a discrete group over a contractible space is trivial.
-/

@[expose] public section

open Set Topology Function MulAction
open scoped unitInterval

namespace TopComb

/-! ### Equivariant charts and coverings -/

section Charts

variable {Γ E B : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace E]
  [TopologicalSpace B] [MulAction Γ E] {p : E → B}

/-- A principal bundle of a discrete group is a covering whose fibres are the orbits, and each point
of the total space has a neighbourhood which is disjoint from its translates. -/
theorem HasEquivariantCharts.isQuotientCoveringMap (h : HasEquivariantCharts Γ p) :
    IsQuotientCoveringMap p Γ where
  toIsQuotientMap := h.isOpenQuotientMap.isQuotientMap
  toContinuousConstSMul := by
    have := h.continuousSMul
    infer_instance
  apply_eq_iff_mem_orbit {x y} := by
    rw [eq_comm, h.proj_eq_iff]
    rfl
  disjoint x := by
    obtain ⟨φ, hφ, hx⟩ := h.exists_chart (p x)
    let U : Set E := (fun z ↦ φ z) '' ({(φ.inv x hx).1} ×ˢ univ)
    have hU : IsOpen U := by
      have h₁ := φ.toHomeomorph.isOpenMap _
        ((isOpen_discrete {(φ.inv x hx).1}).prod (isOpen_univ (X := φ.base)))
      have h₂ := (φ.isOpen_base.preimage h.continuous_proj).isOpenMap_subtype_val _ h₁
      rwa [image_image] at h₂
    refine ⟨U, hU.mem_nhds ⟨φ.inv x hx, ⟨rfl, mem_univ _⟩, φ.apply_inv x hx⟩, ?_⟩
    rintro g ⟨_, ⟨_, ⟨⟨a, u⟩, ⟨ha, -⟩, rfl⟩, rfl⟩, ⟨b, v⟩, ⟨hb, -⟩, hab⟩
    obtain rfl : a = _ := ha
    obtain rfl : b = _ := hb
    have h₁ : φ ((φ.inv x hx).1, v) = φ (g * (φ.inv x hx).1, u) := hab.trans (hφ _ _ _).symm
    have h₂ := φ.toHomeomorph.injective (Subtype.ext h₁)
    exact (mul_eq_right.1 (congrArg Prod.fst h₂).symm)

/-- A covering whose fibres are the orbits of an action of the discrete group `Γ`, and whose total
space has neighbourhoods which are disjoint from their translates, is a principal `Γ`-bundle. -/
theorem _root_.IsQuotientCoveringMap.hasEquivariantCharts (h : IsQuotientCoveringMap p Γ) :
    HasEquivariantCharts Γ p := by
  have := h.continuous_const_smul
  have : ContinuousSMul Γ E :=
    ⟨continuous_prod_of_discrete_left.2 fun g ↦ h.continuous_const_smul g⟩
  have hfree : ∀ (k : Γ) (x : E), k • x = x → k = 1 := fun k x hx ↦ by
    have := h.isCancelSMul
    exact isCancelSMul_iff_eq_one_of_smul_eq.1 this k x hx
  refine hasEquivariantCharts_of_localSection h.isOpenQuotientMap.continuous
    (fun k x ↦ h.map_smul k) (fun x y hxy ↦ h.apply_eq_iff_mem_orbit.1 hxy.symm) hfree ?_ ?_
  · -- the translation function is locally constant
    rw [continuous_discrete_rng]
    refine fun g ↦ isOpen_iff_mem_nhds.2 ?_
    rintro ⟨⟨x, y⟩, k, hk⟩ hg
    obtain rfl : k = g := (translationFunction_eq hfree hk).symm.trans hg
    obtain ⟨U, hU, hUd⟩ := h.disjoint x
    have hU' : (k⁻¹ • ·) ⁻¹' U ∈ 𝓝 y := by
      refine (continuous_const_smul k⁻¹).continuousAt.preimage_mem_nhds ?_
      rwa [← show k • x = y from hk, inv_smul_smul]
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (prod_mem_nhds hU hU')) ?_
    rintro ⟨⟨a, b⟩, l, hl⟩ ⟨ha, hb⟩
    refine translationFunction_eq hfree (g := k) ?_
    have h₁ : k⁻¹ * l = 1 := hUd _ ⟨k⁻¹ • b, ⟨a, ha, by
      change (k⁻¹ * l) • a = k⁻¹ • b
      rw [mul_smul]
      exact congrArg _ hl⟩, hb⟩
    rwa [inv_mul_eq_one.1 h₁]
  · intro b
    obtain ⟨x, rfl⟩ := h.surjective b
    obtain ⟨e, he, rfl⟩ := IsQuotientCoveringMap.isLocalHomeomorph _ _ h x
    exact ⟨e.target, e.open_target, e.map_source he, fun u ↦ e.symm u.1,
      e.continuousOn_symm.domRestrict, fun u ↦ e.right_inv u.2⟩

/-- **Principal bundles of discrete groups are coverings.** For a discrete group `Γ` which acts on
the space `E`, a map `p : E → B` has equivariant local trivializations `Γ × U ≅ p⁻¹(U)` if and only
if it is a covering whose fibres are the orbits and each point of `E` has a neighbourhood which is
disjoint from its translates. -/
theorem hasEquivariantCharts_iff_isQuotientCoveringMap :
    HasEquivariantCharts Γ p ↔ IsQuotientCoveringMap p Γ :=
  ⟨fun h ↦ h.isQuotientCoveringMap, fun h ↦ h.hasEquivariantCharts⟩

end Charts

/-! ### Free actions of finite groups -/

/-- A free action of a finite group by continuous maps of a Hausdorff space gives a covering over
the orbit space. -/
theorem _root_.IsFreeAction.isQuotientCoveringMap_of_finite {Γ X : Type*} [Group Γ] [Finite Γ]
    [TopologicalSpace X] [T2Space X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (h : IsFreeAction Γ X) : IsQuotientCoveringMap (Quotient.mk (orbitRel Γ X)) Γ := by
  refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun x ↦ ?_
  have h₁ : ∀ g : {g : Γ // g ≠ 1}, ∃ U ∈ 𝓝 x, Disjoint ((g.1 • ·) '' U) U := by
    intro g
    have hne : g.1 • x ≠ x := fun hx ↦ g.2 (h.eq_one_of_smul_eq hx)
    obtain ⟨V, W, hV, hW, hxV, hxW, hd⟩ := t2_separation hne
    refine ⟨(g.1 • ·) ⁻¹' V ∩ W, Filter.inter_mem
      ((continuous_const_smul g.1).continuousAt.preimage_mem_nhds (hV.mem_nhds hxV))
      (hW.mem_nhds hxW), hd.mono ?_ inter_subset_right⟩
    exact (image_mono inter_subset_left).trans (image_preimage_subset _ _)
  choose U hU hUd using h₁
  refine ⟨⋂ g, U g, Filter.iInter_mem.2 hU, fun g hg ↦ ?_⟩
  by_contra hne
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hg
  exact disjoint_left.1 (hUd ⟨g, hne⟩) ⟨y, mem_iInter.1 hy _, rfl⟩ (mem_iInter.1 hy' _)

/-! ### Isomorphisms over the base -/

/-- Two spaces `E`, `E'` with actions of `G` and maps `p : E → B`, `p' : E' → B` are **isomorphic
over `B`** if there is an equivariant homeomorphism `E ≅ E'` which is compatible with the maps to
`B`. -/
def BundlesIso (G : Type*) {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [SMul G E]
    [SMul G E'] (p : E → B) (p' : E' → B) : Prop :=
  ∃ e : E ≃ₜ E', (∀ x, p' (e x) = p x) ∧ ∀ (g : G) x, e (g • x) = g • e x

namespace BundlesIso

variable {G E E' E'' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace E'']
  [SMul G E] [SMul G E'] [SMul G E''] {p : E → B} {p' : E' → B} {p'' : E'' → B}

/-- Isomorphism over the base is reflexive. -/
theorem refl (G : Type*) [SMul G E] (p : E → B) : BundlesIso G p p :=
  ⟨.refl E, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Isomorphism over the base is symmetric. -/
theorem symm (h : BundlesIso G p p') : BundlesIso G p' p := by
  obtain ⟨e, he, heG⟩ := h
  refine ⟨e.symm, fun x ↦ ?_, fun g x ↦ e.injective ?_⟩
  · rw [← he, e.apply_symm_apply]
  · rw [heG, e.apply_symm_apply, e.apply_symm_apply]

/-- Isomorphism over the base is transitive. -/
theorem trans (h : BundlesIso G p p') (h' : BundlesIso G p' p'') : BundlesIso G p p'' := by
  obtain ⟨e, he, heG⟩ := h
  obtain ⟨e', he', heG'⟩ := h'
  exact ⟨e.trans e', fun x ↦ (he' _).trans (he x), fun g x ↦
    (congrArg e' (heG g x)).trans (heG' g _)⟩

end BundlesIso

/-! ### Maps of principal bundles and pullbacks -/

namespace HasEquivariantCharts

variable {G E B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] {p : E → B}

/-- **A map of principal bundles is a pullback.** If `F : Y → E` is an equivariant map of the total
spaces of principal `G`-bundles over the map `f : C → B` of the base spaces, then `y ↦ (q y, F y)`
is an equivariant homeomorphism over `C` from `Y` to the bundle induced by `f`. -/
theorem exists_inducedBundle_homeomorph (h : HasEquivariantCharts G p) {C Y : Type*}
    [TopologicalSpace C] [TopologicalSpace Y] [MulAction G Y] {q : Y → C}
    (hq : HasEquivariantCharts G q) (f : C(C, B)) (F : EquivariantMap G Y E)
    (hF : ∀ y, p (F y) = f (q y)) :
    ∃ e : Y ≃ₜ InducedBundle p f, ∀ y, (e y).1 = (q y, F y) := by
  let := InducedBundle.mulAction (f := f) h.proj_smul
  obtain ⟨Φ, hΦ, hΦ'⟩ := h.isHomeomorph_toInducedBundle hq f.continuous F hF
  exact ⟨hΦ'.homeomorph, fun y ↦ Prod.ext (hΦ y).1 (hΦ y).2⟩

/-- A map of principal bundles identifies the source with the bundle induced by the map of the base
spaces, up to isomorphism over the base. -/
theorem bundlesIso_inducedBundle (h : HasEquivariantCharts G p) {C Y : Type*}
    [TopologicalSpace C] [TopologicalSpace Y] [MulAction G Y] {q : Y → C}
    (hq : HasEquivariantCharts G q) (f : C(C, B)) (F : EquivariantMap G Y E)
    (hF : ∀ y, p (F y) = f (q y)) :
    letI := InducedBundle.mulAction (f := f) h.proj_smul
    BundlesIso G q (InducedBundle.proj : InducedBundle p f → C) := by
  let := InducedBundle.mulAction (f := f) h.proj_smul
  obtain ⟨Φ, hΦ, hΦ'⟩ := h.isHomeomorph_toInducedBundle hq f.continuous F hF
  exact ⟨hΦ'.homeomorph, fun y ↦ (hΦ y).1, Φ.map_smul⟩

omit [IsTopologicalGroup G] in
/-- **Homotopic maps have isomorphic pullbacks, for discrete groups.** Let `p : E → B` be a
principal bundle of a discrete group and let `f₀, f₁ : C → B` be homotopic maps of an arbitrary
space `C`. Then the induced bundles over `C` are isomorphic over `C`. -/
theorem bundlesIso_of_homotopic_of_discrete [DiscreteTopology G]
    (h : HasEquivariantCharts G p) {C : Type*} [TopologicalSpace C] {f₀ f₁ : C(C, B)}
    (H : f₀.Homotopic f₁) :
    letI := InducedBundle.mulAction (f := f₀) h.proj_smul
    letI := InducedBundle.mulAction (f := f₁) h.proj_smul
    BundlesIso G (InducedBundle.proj : InducedBundle p f₀ → C)
      (InducedBundle.proj : InducedBundle p f₁ → C) := by
  obtain ⟨H⟩ := H
  let : MulAction Unit E := { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  let : MulAction Unit B := { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  let : MulAction Unit C := { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have : ContinuousSMul Unit C := ⟨continuous_snd⟩
  have ht : IsTwistedBundle (1 : Unit →* MulAut G) p :=
    { continuous_aut := continuous_snd
      principal := h
      continuous_fiber := h.continuousSMul
      continuous_total := ⟨continuous_snd⟩
      continuous_base := ⟨continuous_snd⟩
      proj_smul := fun _ _ ↦ rfl
      twist := fun _ _ _ ↦ rfl }
  obtain ⟨e, he, heG, -⟩ := ht.pullbacksIso_of_discrete
    ⟨fun z ↦ H (z.2, z.1), H.continuous.comp continuous_swap⟩ fun _ _ _ ↦ rfl
  let r₀ : InducedBundle p f₀ ≃ₜ InducedBundle p fun y ↦ H (0, y) :=
    Homeomorph.setCongr (s := {z : C × E | f₀ z.1 = p z.2})
      (t := {z : C × E | H (0, z.1) = p z.2}) (Set.ext fun z ↦ by
      change f₀ z.1 = p z.2 ↔ H (0, z.1) = p z.2
      rw [H.apply_zero])
  let r₁ : (InducedBundle p fun y ↦ H (1, y)) ≃ₜ InducedBundle p f₁ :=
    Homeomorph.setCongr (s := {z : C × E | H (1, z.1) = p z.2})
      (t := {z : C × E | f₁ z.1 = p z.2}) (Set.ext fun z ↦ by
      change H (1, z.1) = p z.2 ↔ f₁ z.1 = p z.2
      rw [H.apply_one])
  refine ⟨(r₀.trans e).trans r₁, fun z ↦ he (r₀ z), fun g z ↦ Subtype.ext ?_⟩
  exact congrArg (fun z ↦ z.1) (heG g (r₀ z))

/-- **Homotopic maps have isomorphic pullbacks.** Let `p : E → B` be a principal `G`-bundle for a
topological group `G` and let `f₀, f₁ : C → B` be homotopic maps of a paracompact Hausdorff space
`C`. Then the induced bundles over `C` are isomorphic over `C`. -/
theorem bundlesIso_of_homotopic (h : HasEquivariantCharts G p) {C : Type*} [TopologicalSpace C]
    [T2Space C] [ParacompactSpace C] {f₀ f₁ : C(C, B)} (H : f₀.Homotopic f₁) :
    letI := InducedBundle.mulAction (f := f₀) h.proj_smul
    letI := InducedBundle.mulAction (f := f₁) h.proj_smul
    BundlesIso G (InducedBundle.proj : InducedBundle p f₀ → C)
      (InducedBundle.proj : InducedBundle p f₁ → C) := by
  obtain ⟨H⟩ := H
  let : MulAction G (InducedBundle p f₀) := InducedBundle.mulAction h.proj_smul
  let K : C × I → B := fun z ↦ H (z.2, z.1)
  have hK : Continuous K := H.continuous.comp continuous_swap
  let : MulAction G (InducedBundle p K) := InducedBundle.mulAction h.proj_smul
  obtain ⟨Ψ, hΨ, hΨG⟩ := exists_homeomorph_bottom_prod (h.inducedBundle hK)
  -- the map of the bundle over `f₀` to `E` over `f₁` given by the end of the homotopy
  let j : C(InducedBundle p f₀, {z : InducedBundle p K // z.1.1.2 = 0}) :=
    ⟨fun z ↦ ⟨⟨((z.1.1, 0), z.1.2), by
      change H (0, z.1.1) = p z.1.2
      rw [H.apply_zero]; exact z.2⟩, rfl⟩, by fun_prop⟩
  let F : EquivariantMap G (InducedBundle p f₀) E :=
    { toFun z := (Ψ (j z, 1)).1.2
      continuous_toFun := by fun_prop
      map_smul' g z := by
        have h₁ := hΨG g (j z) 1
        exact congrArg (fun z ↦ z.1.2) h₁ }
  refine h.bundlesIso_inducedBundle (h.inducedBundle f₀.continuous) f₁ F fun z ↦ ?_
  have h₁ := (Ψ (j z, 1)).2
  have h₂ := hΨ (j z) 1
  change (Ψ (j z, 1)).1.1 = (z.1.1, 1) at h₂
  refine h₁.symm.trans ?_
  rw [h₂]
  exact H.apply_one _

omit [IsTopologicalGroup G] in
/-- **Principal bundles over contractible spaces are trivial**, for a discrete group and without a
further condition on the base: there is an equivariant homeomorphism `E ≃ B × G` over `B`, where `G`
acts on the second factor by left multiplication. -/
theorem exists_homeomorph_prod_of_contractibleSpace_of_discrete [DiscreteTopology G]
    [ContractibleSpace B] (h : HasEquivariantCharts G p) :
    ∃ e : E ≃ₜ B × G, (∀ x, (e x).1 = p x) ∧ ∀ (g : G) x, e (g • x) = (p x, g * (e x).2) := by
  obtain ⟨b₀, hb₀⟩ := id_nullhomotopic B
  let : MulAction G (InducedBundle p (ContinuousMap.id B)) := InducedBundle.mulAction h.proj_smul
  let : MulAction G (InducedBundle p (ContinuousMap.const B b₀)) :=
    InducedBundle.mulAction h.proj_smul
  obtain ⟨e, he, heG⟩ := h.bundlesIso_of_homotopic_of_discrete hb₀
  obtain ⟨φ, hφ, hb⟩ := h.exists_chart b₀
  let e₀ : E ≃ₜ InducedBundle p (ContinuousMap.id B) :=
    { toFun e := ⟨(p e, e), rfl⟩
      invFun z := z.1.2
      left_inv _ := rfl
      right_inv z := Subtype.ext (Prod.ext z.2.symm rfl)
      continuous_toFun := by have := h.continuous_proj; fun_prop
      continuous_invFun := by fun_prop }
  have hmem (z : InducedBundle p (ContinuousMap.const B b₀)) : p z.1.2 ∈ φ.base := z.2 ▸ hb
  let e₁ : InducedBundle p (ContinuousMap.const B b₀) ≃ₜ B × G :=
    { toFun z := (z.1.1, (φ.inv z.1.2 (hmem z)).1)
      invFun z := ⟨(z.1, φ (z.2, ⟨b₀, hb⟩)), (φ.proj_apply (z.2, ⟨b₀, hb⟩)).symm⟩
      left_inv z := by
        refine Subtype.ext (Prod.ext rfl ?_)
        have hz := hmem z
        have h1 : (⟨b₀, hb⟩ : φ.base) = (φ.inv z.1.2 hz).2 :=
          Subtype.ext (z.2.trans (φ.coe_inv_snd _ hz).symm)
        exact (congrArg (fun b ↦ φ ((φ.inv z.1.2 hz).1, b)) h1).trans (φ.apply_inv _ hz)
      right_inv z := Prod.ext rfl (congrArg Prod.fst (φ.inv_apply (z.2, ⟨b₀, hb⟩) _))
      continuous_toFun := by
        refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_fst.comp
          (φ.continuous_inv.comp (f := fun z : InducedBundle p (ContinuousMap.const B b₀) ↦
            (⟨z.1.2, hmem z⟩ : p ⁻¹' φ.base)) ?_))
        exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine (continuous_fst.prodMk (φ.continuous_apply.comp ?_)).subtype_mk _
        exact continuous_snd.prodMk continuous_const }
  refine ⟨(e₀.trans e).trans e₁, fun x ↦ he (e₀ x), fun g x ↦ ?_⟩
  have h1 : e₀ (g • x) = g • e₀ x := Subtype.ext (Prod.ext (h.proj_smul g x) rfl)
  have h2 (z : InducedBundle p (ContinuousMap.const B b₀)) :
      e₁ (g • z) = ((e₁ z).1, g * (e₁ z).2) := by
    refine Prod.ext rfl ?_
    have hz := hmem z
    have hgz : p (g • z.1.2) ∈ φ.base := (h.proj_smul g _).symm ▸ hz
    change (φ.inv (g • z.1.2) hgz).1 = g * (φ.inv z.1.2 hz).1
    refine congrArg Prod.fst ((φ.inv_eq_iff hgz (z := (g * (φ.inv z.1.2 hz).1,
      (φ.inv z.1.2 hz).2))).2 ?_)
    exact (hφ g _ _).trans (congrArg (g • ·) (φ.apply_inv _ hz))
  have h3 : e₁ (e (e₀ (g • x))) = ((e₁ (e (e₀ x))).1, g * (e₁ (e (e₀ x))).2) := by
    rw [h1, heG, h2]
  exact h3.trans (Prod.ext (he (e₀ x)) rfl)

end HasEquivariantCharts

end TopComb
