module

public import TopComb.TransformationGroups.AssociatedBundle
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Translation functions and maps of principal bundles

Point-set facts on principal bundles from T. tom Dieck, *Transformation Groups* (de Gruyter,
1987), Section I.8 (pp. 54–56). Principal bundles are given with a left action of the structure
group `G` and equivariant charts `G × U ≅ p⁻¹(U)` (`TopComb.HasEquivariantCharts`).

* `translationDomain G E`, `translationFunction`: for an action of `G` on `E`, the set
  `C(E) = {(x, g x)}` and the translation function `τ_E : C(E) → G`, `(x, g x) ↦ g`, of a free
  action; `HasEquivariantCharts.continuous_translationFunction`: `τ_E` is continuous on the total
  space of a principal bundle.
* `isHomeomorph_of_continuous_translationFunction`: an equivariant map `f : X → Y` over `B`,
  where `X → B` and `Y → B` induce homeomorphisms `X / G ≅ B ≅ Y / G` and the action on `Y` is
  free with continuous translation function, is a homeomorphism.
* `InducedBundle p f`: the bundle `{(c, x) | f c = p x}` induced from `p : E → B` by `f : C → B`;
  `HasEquivariantCharts.inducedBundle`: it is a principal bundle.
* `HasEquivariantCharts.isHomeomorph_toInducedBundle`: a bundle map `F : Y → E` over `f`
  identifies `Y` with the induced bundle.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction Filter

namespace TopComb

/-! ### The translation function -/

section Translation

variable (G E : Type*) [Group G] [MulAction G E]

/-- The set `C(E) = {(x, g x) | x ∈ E, g ∈ G}` of pairs of points in one orbit (tom Dieck,
*Transformation Groups*, p. 55). -/
def translationDomain : Set (E × E) :=
  {z | ∃ g : G, g • z.1 = z.2}

variable {G E}

/-- The translation function `τ_E : C(E) → G`, `(x, g x) ↦ g` (tom Dieck, *Transformation
Groups*, p. 55). For a free action the element `g` is unique (`translationFunction_eq`). -/
def translationFunction (z : translationDomain G E) : G :=
  Classical.choose z.2

theorem translationFunction_smul (z : translationDomain G E) :
    translationFunction z • (z : E × E).1 = (z : E × E).2 :=
  Classical.choose_spec z.2

/-- For a free action, `τ_E(x, g x) = g`. -/
theorem translationFunction_eq (hfree : ∀ (g : G) (x : E), g • x = x → g = 1)
    {z : translationDomain G E} {g : G} (hg : g • (z : E × E).1 = (z : E × E).2) :
    translationFunction z = g := by
  have h := (translationFunction_smul z).trans hg.symm
  rw [← inv_smul_eq_iff, smul_smul] at h
  exact (inv_mul_eq_one.1 (hfree _ _ h)).symm

end Translation

/-! ### Continuity of the translation function -/

section Continuity

variable {G E B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] {p : E → B}

open scoped Classical in
/-- The coordinate in `G` of a point over the domain of a chart (and `1` elsewhere). -/
def BundleChart.groupCoord [One G] (φ : BundleChart G p) (x : E) : G :=
  if hx : p x ∈ φ.base then (φ.inv x hx).1 else 1

omit [IsTopologicalGroup G] [MulAction G E] in
theorem BundleChart.continuousOn_groupCoord (φ : BundleChart G p) :
    ContinuousOn φ.groupCoord (p ⁻¹' φ.base) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_fst.comp φ.continuous_inv using 1
  funext x
  simp only [Set.domRestrict, BundleChart.groupCoord, comp_apply]
  split_ifs with hx
  · rfl
  · exact absurd x.2 hx

omit [IsTopologicalGroup G] in
theorem BundleChart.IsEquivariant.groupCoord_smul {φ : BundleChart G p} (hφ : φ.IsEquivariant)
    {x : E} (hx : p x ∈ φ.base) : φ.groupCoord x • φ (1, (φ.inv x hx).2) = x := by
  simp only [BundleChart.groupCoord, hx, dite_true]
  rw [← hφ, mul_one, Prod.mk.eta, φ.apply_inv]

namespace HasEquivariantCharts

/-- **The translation function is continuous** on the total space of a principal bundle (tom
Dieck, *Transformation Groups*, Proposition I.(8.3)): over the domain of a chart,
`τ(φ(k, u), φ(k', u)) = k' k⁻¹`. -/
theorem continuous_translationFunction (h : HasEquivariantCharts G p) :
    Continuous (translationFunction (G := G) (E := E)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨x, y⟩, g, hg⟩
  obtain ⟨φ, hφ, hx⟩ := h.exists_chart (p x)
  have hy : p y ∈ φ.base := by
    simp only at hg
    rw [← hg, h.proj_smul]
    exact hx
  have hpo : IsOpen (p ⁻¹' φ.base) := φ.isOpen_base.preimage h.continuous_proj
  let S : Set (translationDomain G E) :=
    {z | p (z : E × E).1 ∈ φ.base ∧ p (z : E × E).2 ∈ φ.base}
  have hS : IsOpen S :=
    (hpo.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hpo.preimage (continuous_snd.comp continuous_subtype_val))
  have heq : ∀ z ∈ S, translationFunction z =
      φ.groupCoord (z : E × E).2 * (φ.groupCoord (z : E × E).1)⁻¹ := by
    rintro ⟨⟨z₁, z₂⟩, g', hg'⟩ ⟨h₁, h₂⟩
    simp only at hg' h₁ h₂ ⊢
    refine translationFunction_eq (fun _ _ => h.eq_one_of_smul_eq) ?_
    have hu : (φ.inv z₁ h₁).2 = (φ.inv z₂ h₂).2 := by
      ext
      rw [φ.coe_inv_snd, φ.coe_inv_snd, ← hg', h.proj_smul]
    calc (φ.groupCoord z₂ * (φ.groupCoord z₁)⁻¹) • z₁
        = (φ.groupCoord z₂ * (φ.groupCoord z₁)⁻¹) •
            (φ.groupCoord z₁ • φ (1, (φ.inv z₁ h₁).2)) := by
          rw [hφ.groupCoord_smul h₁]
      _ = φ.groupCoord z₂ • φ (1, (φ.inv z₂ h₂).2) := by
          rw [smul_smul, inv_mul_cancel_right, hu]
      _ = z₂ := hφ.groupCoord_smul h₂
  refine ContinuousAt.congr ?_ (eventuallyEq_of_mem (hS.mem_nhds ⟨hx, hy⟩)
    fun z hz => (heq z hz).symm)
  have hcx : ContinuousAt φ.groupCoord x := φ.continuousOn_groupCoord.continuousAt
    (hpo.mem_nhds hx)
  have hcy : ContinuousAt φ.groupCoord y := φ.continuousOn_groupCoord.continuousAt
    (hpo.mem_nhds hy)
  exact (hcy.comp_of_eq (continuous_snd.comp continuous_subtype_val).continuousAt rfl).mul
    (hcx.comp_of_eq (continuous_fst.comp continuous_subtype_val).continuousAt rfl).inv

end HasEquivariantCharts

end Continuity

/-! ### Maps over a base -/

section OverBase

variable {G X Y B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace B] [MulAction G X] [MulAction G Y]

omit [TopologicalSpace G] in
theorem eq_iff_exists_smul_of_orbitHomeomorph {p : X → B}
    (hp : ∃ e : orbitRel.Quotient G X ≃ₜ B, ∀ x, e (Quotient.mk _ x) = p x) {x x' : X} :
    p x = p x' ↔ ∃ g : G, g • x = x' := by
  obtain ⟨e, he⟩ := hp
  rw [← he, ← he, e.injective.eq_iff, Quotient.eq, orbitRel_apply, mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

omit [TopologicalSpace G] in
theorem isOpenMap_of_orbitHomeomorph [ContinuousConstSMul G X] {p : X → B}
    (hp : ∃ e : orbitRel.Quotient G X ≃ₜ B, ∀ x, e (Quotient.mk _ x) = p x) : IsOpenMap p := by
  obtain ⟨e, he⟩ := hp
  have : p = e ∘ Quotient.mk _ := funext fun x => (he x).symm
  rw [this]
  exact e.isOpenMap.comp isOpenQuotientMap_quotientMk.isOpenMap

/-- **Maps over a base are homeomorphisms** (tom Dieck, *Transformation Groups*, Proposition
I.(8.4)). Let `p : X → B` and `q : Y → B` induce homeomorphisms `X / G ≅ B ≅ Y / G`, let the
action on `Y` be free with continuous translation function `τ_Y`, and let `f : X → Y` be an
equivariant map over `B`. Then `f` is a homeomorphism. -/
theorem isHomeomorph_of_continuous_translationFunction [IsTopologicalGroup G]
    [ContinuousSMul G X] {p : X → B} {q : Y → B}
    (hp : ∃ e : orbitRel.Quotient G X ≃ₜ B, ∀ x, e (Quotient.mk _ x) = p x)
    (hq : ∃ e : orbitRel.Quotient G Y ≃ₜ B, ∀ y, e (Quotient.mk _ y) = q y)
    (hY : ∀ (g : G) (y : Y), g • y = y → g = 1) (f : EquivariantMap G X Y)
    (hf : ∀ x, q (f x) = p x) (hτ : Continuous (translationFunction (G := G) (E := Y))) :
    IsHomeomorph f := by
  have hqfib := fun {y y' : Y} => eq_iff_exists_smul_of_orbitHomeomorph hq (x := y) (x' := y')
  have hpfib := fun {x x' : X} => eq_iff_exists_smul_of_orbitHomeomorph hp (x := x) (x' := x')
  have hinj : Injective f := fun x x' hxx' => by
    obtain ⟨g, rfl⟩ := (hpfib (x := x) (x' := x')).1 (by rw [← hf x, ← hf x', hxx'])
    rw [f.map_smul] at hxx'
    rw [hY g _ hxx'.symm, one_smul]
  have hsurj : Surjective f := fun y => by
    obtain ⟨e, he⟩ := hp
    obtain ⟨b, hb⟩ := e.surjective (q y)
    induction b using Quotient.inductionOn with
    | h x =>
      obtain ⟨g, hg⟩ := hqfib.1 (show q (f x) = q y by rw [hf, ← he, hb])
      exact ⟨g • x, by rw [f.map_smul, hg]⟩
  have hpo : IsOpenMap p := isOpenMap_of_orbitHomeomorph hp
  refine ⟨f.continuous, fun U hU => isOpen_iff_mem_nhds.2 ?_, ⟨hinj, hsurj⟩⟩
  rintro _ ⟨x, hxU, rfl⟩
  -- open `N ∋ 1` and `V ∋ x` with `N V ⊆ U`
  have h1 : (fun z : G × X => z.1 • z.2) ⁻¹' U ∈ 𝓝 ((1 : G), x) :=
    continuous_smul.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
  obtain ⟨N, V, hNo, hN1, hVo, hxV, hNV⟩ := mem_nhds_prod_iff'.1 h1
  -- open `W ∋ f x` with `τ_Y((W × W) ∩ C(Y)) ⊆ N`
  have hd : (f x, f x) ∈ translationDomain G Y := ⟨1, one_smul _ _⟩
  have hτ1 : translationFunction (⟨_, hd⟩ : translationDomain G Y) = 1 :=
    translationFunction_eq hY (one_smul _ _)
  have h2 : ∀ᶠ z in 𝓝 (⟨_, hd⟩ : translationDomain G Y), translationFunction z ∈ N :=
    hτ.continuousAt.preimage_mem_nhds (by rw [hτ1]; exact hNo.mem_nhds hN1)
  rw [nhds_subtype, eventually_comap] at h2
  obtain ⟨W₁, W₂, hW₁o, hW₁, hW₂o, hW₂, hW⟩ := mem_nhds_prod_iff'.1 h2
  set W := W₁ ∩ W₂
  have hWo : IsOpen W := hW₁o.inter hW₂o
  set V₁ := V ∩ f ⁻¹' W
  have hV₁o : IsOpen V₁ := hVo.inter (hWo.preimage f.continuous)
  have hxV₁ : x ∈ V₁ := ⟨hxV, hW₁, hW₂⟩
  set W' := W ∩ q ⁻¹' (p '' V₁)
  obtain ⟨e, he⟩ := hq
  have hqc : Continuous q := by
    have : q = e ∘ Quotient.mk _ := funext fun y => (he y).symm
    rw [this]
    exact e.continuous.comp continuous_quotient_mk'
  have hW'o : IsOpen W' := hWo.inter ((hpo _ hV₁o).preimage hqc)
  refine Filter.mem_of_superset (hW'o.mem_nhds ⟨⟨hW₁, hW₂⟩, x, hxV₁, (hf x).symm⟩) ?_
  rintro z ⟨hzW, u, ⟨huV, hfuW⟩, hpu⟩
  obtain ⟨g, hg⟩ := hqfib.1 (show q (f u) = q z by rw [hf, hpu])
  have hgN : g ∈ N := by
    have := hW (show (f u, z) ∈ W₁ ×ˢ W₂ from ⟨hfuW.1, hzW.2⟩) ⟨(f u, z), g, hg⟩ rfl
    rwa [translationFunction_eq hY hg] at this
  exact ⟨g • u, hNV (show (g, u) ∈ N ×ˢ V from ⟨hgN, huV⟩), by rw [f.map_smul, hg]⟩

end OverBase

/-! ### Induced bundles -/

section Induced

variable {G E B C : Type*}

/-- The bundle induced from `p : E → B` by `f : C → B` (tom Dieck, *Transformation Groups*,
display I.(8.5)): the subspace `{(c, x) | f c = p x}` of `C × E`, with `G` acting on `E`. -/
abbrev InducedBundle (p : E → B) (f : C → B) : Type _ :=
  {z : C × E // f z.1 = p z.2}

namespace InducedBundle

variable {p : E → B} {f : C → B}

/-- The projection of the induced bundle to `C`. -/
def proj (z : InducedBundle p f) : C :=
  z.1.1

/-- The map of the induced bundle to `E`. -/
def toTotal (z : InducedBundle p f) : E :=
  z.1.2

theorem proj_eq (z : InducedBundle p f) : f (proj z) = p (toTotal z) :=
  z.2

@[ext]
theorem ext {z z' : InducedBundle p f} (h₁ : proj z = proj z') (h₂ : toTotal z = toTotal z') :
    z = z' :=
  Subtype.ext (Prod.ext h₁ h₂)

variable [TopologicalSpace E] [TopologicalSpace C]

theorem continuous_proj : Continuous (proj : InducedBundle p f → C) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_toTotal : Continuous (toTotal : InducedBundle p f → E) :=
  continuous_snd.comp continuous_subtype_val

/-- The action of `G` on the second coordinate of the induced bundle. -/
abbrev mulAction [Group G] [MulAction G E] (hp : ∀ (g : G) (x : E), p (g • x) = p x) :
    MulAction G (InducedBundle p f) where
  smul g z := ⟨(z.1.1, g • z.1.2), by rw [hp]; exact z.2⟩
  one_smul z := Subtype.ext (Prod.ext rfl (one_smul G z.1.2))
  mul_smul g g' z := Subtype.ext (Prod.ext rfl (mul_smul g g' z.1.2))

end InducedBundle

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace C] [MulAction G E]

/-- The chart of the induced bundle over `f⁻¹(U)` from a chart of `p` over `U`. -/
def BundleChart.induced {p : E → B} {f : C → B} (hf : Continuous f) (φ : BundleChart G p) :
    @BundleChart _ _ _ _ G _ (InducedBundle.proj : InducedBundle p f → C) :=
  { base := f ⁻¹' φ.base
    isOpen_base := φ.isOpen_base.preimage hf
    toHomeomorph :=
      { toFun := fun z => ⟨⟨((z.2 : C), φ (z.1, ⟨f z.2, z.2.2⟩)), by
          simp only; rw [φ.proj_apply]⟩, z.2.2⟩
        invFun := fun w => ((φ.inv (InducedBundle.toTotal w.1)
            (by rw [← InducedBundle.proj_eq w.1]; exact w.2)).1, ⟨InducedBundle.proj w.1, w.2⟩)
        left_inv := fun z => by
          refine Prod.ext ?_ rfl
          simp only [InducedBundle.toTotal]
          rw [φ.inv_apply]
        right_inv := fun w => by
          refine Subtype.ext (InducedBundle.ext rfl ?_)
          change φ (_, _) = InducedBundle.toTotal w.1
          have hw : p (InducedBundle.toTotal w.1) ∈ φ.base := by
            rw [← InducedBundle.proj_eq w.1]; exact w.2
          have hs : (⟨f (InducedBundle.proj w.1), w.2⟩ : φ.base) =
              (φ.inv (InducedBundle.toTotal w.1) hw).2 := by
            ext; rw [φ.coe_inv_snd]; exact InducedBundle.proj_eq w.1
          rw [hs, Prod.mk.eta, φ.apply_inv]
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_snd).prodMk
              (φ.continuous_apply.comp (continuous_fst.prodMk
                ((hf.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))) _) _
        continuous_invFun := by
          refine Continuous.prodMk ?_ ?_
          · exact continuous_fst.comp (φ.continuous_inv.comp (Continuous.subtype_mk
              (InducedBundle.continuous_toTotal.comp continuous_subtype_val)
              (fun w => show p (InducedBundle.toTotal w.1) ∈ φ.base from
                (InducedBundle.proj_eq w.1) ▸ w.2)))
          · exact (InducedBundle.continuous_proj.comp continuous_subtype_val).subtype_mk _ }
    proj_toHomeomorph := fun _ => rfl }

namespace HasEquivariantCharts

variable {p : E → B} (h : HasEquivariantCharts G p)
include h

omit [IsTopologicalGroup G] in
/-- **Induced bundles are principal bundles** (tom Dieck, *Transformation Groups*, display
I.(8.5)): for a principal bundle `p : E → B` and a map `f : C → B`, the projection
`{(c, x) | f c = p x} → C` is a principal bundle, with the action of `G` on the second
coordinate. -/
theorem inducedBundle {f : C → B} (hf : Continuous f) :
    letI := InducedBundle.mulAction (f := f) h.proj_smul
    HasEquivariantCharts G (InducedBundle.proj : InducedBundle p f → C) := by
  let := InducedBundle.mulAction (f := f) h.proj_smul
  refine ⟨InducedBundle.continuous_proj, fun c => ?_⟩
  obtain ⟨φ, hφ, hc⟩ := h.exists_chart (f c)
  refine ⟨φ.induced hf, fun g k u => ?_, hc⟩
  refine InducedBundle.ext rfl ?_
  exact hφ g k _

/-- **Bundle maps are induced** (tom Dieck, *Transformation Groups*, Proposition I.(8.6)). Let
`q : Y → C` and `p : E → B` be principal bundles and `F : Y → E` an equivariant map over
`f : C → B`. Then the canonical map `Y → f*E`, `y ↦ (q y, F y)`, into the induced bundle is an
equivariant homeomorphism. -/
theorem isHomeomorph_toInducedBundle {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    {q : Y → C} (hq : HasEquivariantCharts G q) {f : C → B} (hf : Continuous f)
    (F : EquivariantMap G Y E) (hF : ∀ y, p (F y) = f (q y)) :
    letI := InducedBundle.mulAction (f := f) h.proj_smul
    ∃ Φ : EquivariantMap G Y (InducedBundle p f), (∀ y, InducedBundle.proj (Φ y) = q y ∧
      InducedBundle.toTotal (Φ y) = F y) ∧ IsHomeomorph Φ := by
  let := InducedBundle.mulAction (f := f) h.proj_smul
  have hI := h.inducedBundle hf
  let Φ : EquivariantMap G Y (InducedBundle p f) :=
    ⟨⟨fun y => ⟨(q y, F y), (hF y).symm⟩, Continuous.subtype_mk
      (hq.continuous_proj.prodMk F.continuous) _⟩,
      fun g y => InducedBundle.ext (hq.proj_smul g y) (F.map_smul g y)⟩
  refine ⟨Φ, fun _ => ⟨rfl, rfl⟩, ?_⟩
  have := hq.continuousSMul
  exact isHomeomorph_of_continuous_translationFunction (q := InducedBundle.proj)
    ⟨hq.orbitHomeomorph, hq.orbitHomeomorph_mk⟩ ⟨hI.orbitHomeomorph, hI.orbitHomeomorph_mk⟩
    (fun _ _ => hI.eq_one_of_smul_eq) Φ (fun _ => rfl) hI.continuous_translationFunction

end HasEquivariantCharts

end Induced

end TopComb
