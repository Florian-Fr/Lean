module

public import TopComb.TransformationGroups.StructureBundle
public import TopComb.TransformationGroups.TwistedProduct

/-!
# Associated bundles

Associated bundles of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Chapter II, Section 2 (Theorem II.2.4, Lemma II.2.5, Theorem II.2.6).

Let `p : X → B` be a principal `K`-bundle, given by an action of `K` on `X` with equivariant
charts `K × U ≅ p⁻¹(U)` (`TopComb.HasEquivariantCharts`). For a `K`-space `F`, the twisted product
`F ×_K X` is TauCeti's balanced product `TauCeti.BalancedProduct K F X` (a right action of `K` on
`F` is read as the left action `k • f = f k⁻¹`), and `π = TopComb.balancedProj K F p` is the map
`[f, x] ↦ p x`.

* `HasEquivariantCharts.balancedChart`: the chart `F × U ≅ π⁻¹(U)`, `(f, u) ↦ [f, φ(e, u)]`, of
  an equivariant chart `φ`; `HasEquivariantCharts.isStructureBundle_balanced`: these charts make
  `π` a bundle with fiber `F` and structure group `K` (Theorem II.2.4).
* `HasEquivariantCharts.pullbackHomeomorph`: `F × X` is the fibered product of `p` and `π`
  (Lemma II.2.5).
* `HasEquivariantCharts.equivariantMapEquivSection`: equivariant maps `X → Y` correspond to
  sections of `Y ×_K X → B` (Theorem II.2.6).
* `BundleChart.sectionEquiv`: over a subset of the domain of a chart, sections correspond to maps
  into the fiber.
-/

@[expose] public section

noncomputable section

open Set Topology Function TauCeti

namespace TopComb

/-! ### Homeomorphisms from quotient maps -/

section QuotientHomeomorph

variable {Y Z A : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace A]

/-- A homeomorphism `A ≅ Z` from a quotient map `q : Y → Z`, a map `a : A → Z` and a map
`b : Y → A` constant on the fibers of `q` with `a ∘ b = q` and, for every `x ∈ A`, a point `y`
with `b y = x` and `q y = a x`. -/
def homeomorphOfIsQuotientMap {q : Y → Z} (hq : IsQuotientMap q) {a : A → Z} (ha : Continuous a)
    {b : Y → A} (hb : Continuous b) (hfac : ∀ y y', q y = q y' → b y = b y')
    (hab : ∀ y, a (b y) = q y) (hba : ∀ x, ∃ y, b y = x ∧ q y = a x) : A ≃ₜ Z where
  toFun := a
  invFun z := b (surjInv hq.surjective z)
  left_inv x := by
    obtain ⟨y, rfl, hqy⟩ := hba x
    exact hfac _ _ ((surjInv_eq hq.surjective _).trans hqy.symm)
  right_inv z := by
    simp only
    rw [hab, surjInv_eq hq.surjective]
  continuous_toFun := ha
  continuous_invFun := by
    rw [hq.continuous_iff]
    exact hb.congr fun y => hfac _ _ (surjInv_eq hq.surjective (q y)).symm

theorem homeomorphOfIsQuotientMap_apply {q : Y → Z} (hq : IsQuotientMap q) {a : A → Z}
    (ha : Continuous a) {b : Y → A} (hb : Continuous b) (hfac : ∀ y y', q y = q y' → b y = b y')
    (hab : ∀ y, a (b y) = q y) (hba : ∀ x, ∃ y, b y = x ∧ q y = a x) (x : A) :
    homeomorphOfIsQuotientMap hq ha hb hfac hab hba x = a x :=
  rfl

end QuotientHomeomorph

/-! ### The projection of a twisted product -/

variable {K F X B : Type*} [Group K] [MulAction K F] [MulAction K X]

variable (K F) in
/-- The projection `π : F ×_K X → B`, `[f, x] ↦ p x`, of the twisted product, for a map `p`
constant on the orbits of `X` (`balancedProj_mk`). -/
def balancedProj (p : X → B) (z : BalancedProduct K F X) : B :=
  p z.out.2

theorem balancedProj_mk {p : X → B} (hp : ∀ (g : K) (x : X), p (g • x) = p x) (f : F) (x : X) :
    balancedProj K F p (BalancedProduct.mk K f x) = p x := by
  obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel K (F × X)) (f, x)
  show p (Quotient.out (Quotient.mk (MulAction.orbitRel K (F × X)) (f, x))).2 = p x
  rw [← hg]
  exact hp g x

theorem balancedProj_comp_mk {p : X → B} (hp : ∀ (g : K) (x : X), p (g • x) = p x) :
    balancedProj K F p ∘ Quotient.mk (MulAction.orbitRel K (F × X)) = p ∘ Prod.snd := by
  funext q
  exact balancedProj_mk hp q.1 q.2

/-- Two classes `[f, x]` and `[f', x]` agree only for `f = f'` when the action on `X` is free. -/
theorem eq_of_balancedProduct_mk_eq_of_free (hfree : ∀ (g : K) (x : X), g • x = x → g = 1)
    {f f' : F} {x : X} (h : BalancedProduct.mk K f x = BalancedProduct.mk K f' x) : f = f' := by
  obtain ⟨g, hgf, hgx⟩ := BalancedProduct.mk_eq_mk_iff.mp h
  rw [hfree g x hgx, one_smul] at hgf
  exact hgf.symm

/-- `[f, k x] = [k⁻¹ f, x]`. -/
theorem balancedProduct_mk_smul_right (k : K) (f : F) (x : X) :
    BalancedProduct.mk K f (k • x) = BalancedProduct.mk K (k⁻¹ • f) x := by
  rw [BalancedProduct.mk_smul_left, inv_inv]

variable [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace B]

theorem continuous_balancedProj [ContinuousConstSMul K F] [ContinuousConstSMul K X] {p : X → B}
    (hp : ∀ (g : K) (x : X), p (g • x) = p x) (hpc : Continuous p) :
    Continuous (balancedProj K F p) := by
  rw [isOpenQuotientMap_balancedProduct_mk.isQuotientMap.continuous_iff, balancedProj_comp_mk hp]
  exact hpc.comp continuous_snd

/-! ### Principal bundles with equivariant charts -/

namespace HasEquivariantCharts

variable [TopologicalSpace K] {p : X → B} (h : HasEquivariantCharts K p)
include h

/-- The action of `K` on the total space of a principal bundle with equivariant charts is
continuous (it is the action of Theorem II.1.1 of Bredon, *Introduction to Compact
Transformation Groups*). -/
theorem continuousSMul [IsTopologicalGroup K] : ContinuousSMul K X := by
  have hP := h.isPrincipalBundle
  have ha := hP.chartSMul_unique (G := K) (fun g x => g • x)
    fun φ hφ g k u => (hφ g k u).symm
  refine ⟨?_⟩
  have := hP.continuous_chartSMul (G := K) fun g f k => mul_assoc g f k
  rw [← ha] at this
  exact this

omit h in
/-- Two equivariant charts over `U` differ by a map `θ : U → K`: `φ₂(e, u) = θ(u) φ₁(e, u)`. -/
theorem exists_transition_one {φ₁ φ₂ : BundleChart K p} (U : Set B) (h₁ : U ⊆ φ₁.base)
    (h₂ : U ⊆ φ₂.base) (hφ₁ : φ₁.IsEquivariant) :
    ∃ θ : C(U, K), ∀ u : U, φ₂ (1, inclusion h₂ u) = θ u • φ₁ (1, inclusion h₁ u) := by
  have hm : ∀ u : U, p (φ₂ (1, inclusion h₂ u)) ∈ φ₁.base := fun u => by
    rw [φ₂.proj_apply]; exact h₁ u.2
  refine ⟨⟨fun u => (φ₁.inv _ (hm u)).1, ?_⟩, fun u => ?_⟩
  · exact continuous_fst.comp (φ₁.continuous_inv.comp
      (f := fun u : U => (⟨φ₂ (1, inclusion h₂ u), hm u⟩ : ↥(p ⁻¹' φ₁.base)))
      ((φ₂.continuous_apply.comp (continuous_const.prodMk (continuous_inclusion h₂))).subtype_mk
        _))
  · have h2 : (φ₁.inv _ (hm u)).2 = inclusion h₁ u := by
      ext; rw [φ₁.coe_inv_snd, φ₂.proj_apply]
    show _ = (φ₁.inv _ (hm u)).1 • φ₁ (1, inclusion h₁ u)
    rw [← hφ₁.apply_eq, ← h2, Prod.mk.eta, φ₁.apply_inv]

omit [TopologicalSpace F] in
theorem proj_balancedProj_mk (f : F) (x : X) :
    balancedProj K F p (BalancedProduct.mk K f x) = p x :=
  balancedProj_mk h.proj_smul f x

variable [IsTopologicalGroup K] [ContinuousSMul K F]

theorem continuous_balancedProj : Continuous (balancedProj K F p) :=
  have := h.continuousSMul
  TopComb.continuous_balancedProj h.proj_smul h.continuous_proj

/-- The homeomorphism `F × U ≅ π⁻¹(U)`, `(f, u) ↦ [f, φ(e, u)]`, defined by an equivariant chart
`φ` of `p`. -/
def balancedChartHomeomorph (φ : BundleChart K p) (hφ : φ.IsEquivariant) :
    F × φ.base ≃ₜ balancedProj K F p ⁻¹' φ.base := by
    have := h.continuousSMul
    have hU : IsOpen (balancedProj K F p ⁻¹' φ.base) :=
      φ.isOpen_base.preimage h.continuous_balancedProj
    have hq := isOpenQuotientMap_balancedProduct_mk (G := K) (X := F) (Y := X)
      |>.isQuotientMap.restrictPreimage_isOpen hU
    have hmem : ∀ w : ↥(Quotient.mk (MulAction.orbitRel K (F × X)) ⁻¹'
        (balancedProj K F p ⁻¹' φ.base)), p (w : F × X).2 ∈ φ.base := fun w => by
      have := w.2
      simp only [mem_preimage] at this
      rwa [← h.proj_balancedProj_mk (w : F × X).1 (w : F × X).2]
    have ha : ∀ z : F × φ.base,
        BalancedProduct.mk K z.1 (φ (1, z.2)) ∈ balancedProj K F p ⁻¹' φ.base := fun z => by
      rw [mem_preimage, h.proj_balancedProj_mk, φ.proj_apply]; exact z.2.2
    refine homeomorphOfIsQuotientMap hq
      (a := fun z : F × φ.base => ⟨BalancedProduct.mk K z.1 (φ (1, z.2)), ha z⟩)
      ((continuous_quotient_mk'.comp (continuous_fst.prodMk
        (φ.continuous_apply.comp (continuous_const.prodMk continuous_snd)))).subtype_mk ha)
      (b := fun w => ((φ.inv _ (hmem w)).1⁻¹ • (w : F × X).1, (φ.inv _ (hmem w)).2))
      ?_ ?_ ?_ ?_
    · have hc : Continuous fun w : ↥(Quotient.mk (MulAction.orbitRel K (F × X)) ⁻¹'
          (balancedProj K F p ⁻¹' φ.base)) => φ.inv _ (hmem w) :=
        φ.continuous_inv.comp (f := fun w : ↥(Quotient.mk (MulAction.orbitRel K (F × X)) ⁻¹'
          (balancedProj K F p ⁻¹' φ.base)) => (⟨(w : F × X).2, hmem w⟩ : ↥(p ⁻¹' φ.base)))
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      exact ((continuous_fst.comp hc).inv.smul (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp hc)
    · rintro ⟨⟨f, x⟩, hw⟩ ⟨⟨f', x'⟩, hw'⟩ hww
      have hww' : BalancedProduct.mk K f x = BalancedProduct.mk K f' x' :=
        congrArg Subtype.val hww
      obtain ⟨g, rfl, rfl⟩ := BalancedProduct.mk_eq_mk_iff.mp hww'
      obtain ⟨z, rfl⟩ := φ.exists_apply_eq x' (hmem ⟨⟨f', x'⟩, hw'⟩)
      have hgz : g • φ z = φ (g * z.1, z.2) := (hφ g z.1 z.2).symm
      simp only [hgz, BundleChart.inv_apply, Prod.mk.injEq, and_true]
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
    · rintro ⟨⟨f, x⟩, hw⟩
      apply Subtype.ext
      have hx := φ.apply_inv x (hmem ⟨⟨f, x⟩, hw⟩)
      show BalancedProduct.mk K _ _ = BalancedProduct.mk K f x
      conv_rhs => rw [← hx, ← Prod.mk.eta (p := φ.inv x _), hφ.apply_eq,
        balancedProduct_mk_smul_right]
    · rintro ⟨f, u⟩
      have hw : Quotient.mk (MulAction.orbitRel K (F × X)) (f, φ (1, u)) ∈
          balancedProj K F p ⁻¹' φ.base := by
        show balancedProj K F p (BalancedProduct.mk K f (φ (1, u))) ∈ φ.base
        rw [h.proj_balancedProj_mk, φ.proj_apply]
        exact u.2
      refine ⟨⟨(f, φ (1, u)), hw⟩, ?_, rfl⟩
      show ((φ.inv (φ (1, u)) _).1⁻¹ • f, (φ.inv (φ (1, u)) _).2) = (f, u)
      rw [φ.inv_apply, inv_one, one_smul]

theorem balancedChartHomeomorph_apply (φ : BundleChart K p) (hφ : φ.IsEquivariant)
    (z : F × φ.base) :
    (h.balancedChartHomeomorph φ hφ z : BalancedProduct K F X) =
      BalancedProduct.mk K z.1 (φ (1, z.2)) :=
  rfl

/-- The chart `F × U ≅ π⁻¹(U)`, `(f, u) ↦ [f, φ(e, u)]`, of the twisted product `F ×_K X → B`
defined by an equivariant chart `φ` of `p` (Theorem II.2.4 of Bredon, *Introduction to Compact
Transformation Groups*). -/
def balancedChart (φ : BundleChart K p) (hφ : φ.IsEquivariant) :
    BundleChart F (balancedProj K F p) where
  base := φ.base
  isOpen_base := φ.isOpen_base
  toHomeomorph := h.balancedChartHomeomorph φ hφ
  proj_toHomeomorph z := by
    rw [h.balancedChartHomeomorph_apply, h.proj_balancedProj_mk, φ.proj_apply]

theorem balancedChart_apply (φ : BundleChart K p) (hφ : φ.IsEquivariant)
    (z : F × φ.base) :
    BundleChart.toFun (h.balancedChart (F := F) φ hφ) z = BalancedProduct.mk K z.1 (φ (1, z.2)) :=
  rfl

theorem balancedChart_base (φ : BundleChart K p) (hφ : φ.IsEquivariant) :
    (h.balancedChart (F := F) φ hφ).base = φ.base :=
  rfl

omit h [IsTopologicalGroup K] [ContinuousSMul K F] in
variable (F) in
/-- The charts of the associated bundle `F ×_K X → B` (Theorem II.2.4 of Bredon, *Introduction to
Compact Transformation Groups*): the restrictions of the charts `(f, u) ↦ [f, φ(e, u)]` of the
equivariant charts `φ` of `p`. -/
def balancedCharts : Set (BundleChart F (balancedProj K F p)) :=
  {ψ | ∃ (φ : BundleChart K p) (_ : φ.IsEquivariant) (hb : ψ.base ⊆ φ.base),
    ∀ (f : F) (u : ψ.base), ψ (f, u) = BalancedProduct.mk K f (φ (1, inclusion hb u))}

theorem balancedChart_mem (φ : BundleChart K p) (hφ : φ.IsEquivariant) :
    h.balancedChart (F := F) φ hφ ∈ balancedCharts F :=
  ⟨φ, hφ, subset_rfl, fun _ _ => rfl⟩

/-- **The associated bundle** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.2.4 (p. 74)). For a principal `K`-bundle `p : X → B` with equivariant charts and a
`K`-space `F` (a right `K`-space through `f k = k⁻¹ f`), the projection `F ×_K X → B`,
`[f, x] ↦ p x`, is a bundle with fiber `F` and structure group `K`, with the charts
`(f, u) ↦ [f, φ(e, u)]` and their restrictions. -/
theorem isStructureBundle_balanced :
    IsStructureBundle (fun (f : F) (k : K) => k⁻¹ • f) (balancedProj K F p) (balancedCharts F) where
  continuous_proj := h.continuous_balancedProj
  exists_mem b := by
    obtain ⟨φ, hφ, hb⟩ := h.exists_chart b
    exact ⟨_, h.balancedChart_mem φ hφ, hb⟩
  restrict_mem := by
    rintro ψ ⟨φ, hφ, hb, hψ⟩ V hV hVU
    exact ⟨φ, hφ, hVU.trans hb, fun f u => hψ f ⟨u, hVU u.2⟩⟩
  exists_transition := by
    rintro ψ₁ ⟨φ₁, hφ₁, hb₁, hψ₁⟩ ψ₂ ⟨φ₂, -, hb₂, hψ₂⟩ hbase
    obtain ⟨θ, hθ⟩ := exists_transition_one ψ₂.base (hbase.ge.trans hb₁) hb₂ hφ₁
    refine ⟨θ, fun f u => ?_⟩
    rw [hψ₂, hψ₁, hθ, balancedProduct_mk_smul_right]

omit [IsTopologicalGroup K] [ContinuousSMul K F] [TopologicalSpace F] in
theorem eq_of_mk_eq {f f' : F} {x : X}
    (hff : BalancedProduct.mk K f x = BalancedProduct.mk K f' x) : f = f' :=
  eq_of_balancedProduct_mk_eq_of_free (fun _ _ => h.eq_one_of_smul_eq) hff

omit [IsTopologicalGroup K] [ContinuousSMul K F] [TopologicalSpace F] in
/-- The map `F × X → X ×_B (F ×_K X)`, `(f, x) ↦ (x, [f, x])`, is a bijection. -/
theorem bijective_pullbackMap :
    Bijective fun q : F × X => (⟨(q.2, BalancedProduct.mk K q.1 q.2),
      (h.proj_balancedProj_mk q.1 q.2).symm⟩ :
        {w : X × BalancedProduct K F X // p w.1 = balancedProj K F p w.2}) := by
  constructor
  · rintro ⟨f, x⟩ ⟨f', x'⟩ hq
    have h1 := congrArg (fun w => (w.1 : X × BalancedProduct K F X).1) hq
    simp only at h1
    subst h1
    have h2 := congrArg (fun w => (w.1 : X × BalancedProduct K F X).2) hq
    simp only at h2
    rw [h.eq_of_mk_eq h2]
  · rintro ⟨⟨x, z⟩, hw⟩
    obtain ⟨⟨f', x'⟩, rfl⟩ := Quotient.exists_rep z
    have hw' : p x' = p x := by
      rw [hw]
      exact (h.proj_balancedProj_mk f' x').symm
    obtain ⟨g, rfl⟩ := h.exists_smul_eq hw'
    refine ⟨(g • f', g • x'), Subtype.ext ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact Quotient.sound ⟨g, rfl⟩

/-- **The pull-back square** (Bredon, *Introduction to Compact Transformation Groups*,
Lemma II.2.5 (p. 75)). The map `F × X → X ×_B (F ×_K X)`, `(f, x) ↦ (x, [f, x])`, to the fibered
product of `p` and `π` is a homeomorphism. -/
def pullbackHomeomorph :
    F × X ≃ₜ {w : X × BalancedProduct K F X // p w.1 = balancedProj K F p w.2} := by
  have := h.continuousSMul
  let e := Equiv.ofBijective _ (h.bijective_pullbackMap (F := F))
  refine ⟨e, ?_, ?_⟩
  · exact ((continuous_snd.prodMk (continuous_quotient_mk'.comp continuous_id)).subtype_mk _)
  · refine continuous_of_forall_isOpen fun w₀ => ?_
    obtain ⟨φ, hφ, hw₀⟩ := h.exists_chart (p (w₀ : X × BalancedProduct K F X).1)
    let ψ := h.balancedChart (F := F) φ hφ
    let W : Set {w : X × BalancedProduct K F X // p w.1 = balancedProj K F p w.2} :=
      {w | p w.1.1 ∈ φ.base}
    have hs : IsOpen W :=
      φ.isOpen_base.preimage (h.continuous_proj.comp (continuous_fst.comp continuous_subtype_val))
    refine ⟨W, hs, hw₀, ?_⟩
    have hm1 : ∀ w : W, p w.1.1.1 ∈ φ.base := fun w => w.2
    have hm2 : ∀ w : W, balancedProj K F p w.1.1.2 ∈ ψ.base := fun w => by
      rw [← w.1.2]; exact w.2
    have hform : ∀ w, (W.domRestrict e.symm) w =
        ((φ.inv _ (hm1 w)).1 • (ψ.inv _ (hm2 w)).1, w.1.1.1) := by
      intro w
      simp only [domRestrict_apply]
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      obtain ⟨⟨⟨x, z⟩, hxz⟩, hx⟩ := w
      simp only [Equiv.ofBijective_apply, e]
      congr 1
      have h2 : (ψ.inv z (hm2 ⟨⟨(x, z), hxz⟩, hx⟩)).2 = (φ.inv x hx).2 := by
        ext; rw [ψ.coe_inv_snd, φ.coe_inv_snd]; exact hxz.symm
      have key : ∀ (k : K) (f : F) (v : φ.base), φ (k, v) = x → ψ (f, v) = z →
          BalancedProduct.mk K (k • f) x = z := by
        rintro k f v rfl rfl
        show _ = BalancedProduct.mk K f (φ (1, v))
        rw [hφ.apply_eq, balancedProduct_mk_smul_right, inv_smul_smul]
      exact (key (φ.inv x hx).1 (ψ.inv z (hm2 ⟨⟨(x, z), hxz⟩, hx⟩)).1 (φ.inv x hx).2
        (by rw [Prod.mk.eta, φ.apply_inv]) (by rw [← h2, Prod.mk.eta, ψ.apply_inv])).symm
    refine Continuous.congr ?_ fun w => (hform w).symm
    have hc1 : Continuous fun w : W => φ.inv _ (hm1 w) :=
      φ.continuous_inv.comp (f := fun w : W => (⟨w.1.1.1, hm1 w⟩ : ↥(p ⁻¹' φ.base)))
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    have hc2 : Continuous fun w : W => ψ.inv _ (hm2 w) :=
      ψ.continuous_inv.comp
        (f := fun w : W => (⟨w.1.1.2, hm2 w⟩ : ↥(balancedProj K F p ⁻¹' ψ.base)))
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    exact ((continuous_fst.comp hc1).smul (continuous_fst.comp hc2)).prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))

theorem pullbackHomeomorph_apply (f : F) (x : X) :
    (h.pullbackHomeomorph (f, x) : X × BalancedProduct K F X) = (x, BalancedProduct.mk K f x) :=
  rfl

theorem pullbackHomeomorph_symm_snd
    (w : {w : X × BalancedProduct K F X // p w.1 = balancedProj K F p w.2}) :
    (h.pullbackHomeomorph.symm w).2 = (w : X × BalancedProduct K F X).1 := by
  conv_rhs => rw [← h.pullbackHomeomorph.apply_symm_apply w]
  rfl

theorem mk_pullbackHomeomorph_symm
    (w : {w : X × BalancedProduct K F X // p w.1 = balancedProj K F p w.2}) :
    BalancedProduct.mk K (h.pullbackHomeomorph.symm w).1 (w : X × BalancedProduct K F X).1 =
      (w : X × BalancedProduct K F X).2 := by
  conv_rhs => rw [← h.pullbackHomeomorph.apply_symm_apply w]
  conv_lhs => rw [← h.pullbackHomeomorph_symm_snd w]
  rfl

section Section

variable (Y : Type*) [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]

omit [IsTopologicalGroup K] in
theorem isQuotientMap_proj : IsQuotientMap (⟨p, h.continuous_proj⟩ : C(X, B)) :=
  h.isOpenQuotientMap.isQuotientMap

omit h in
/-- The map `x ↦ [f x, x]` of `X` to `Y ×_K X`. -/
def graphMap (f : C(X, Y)) : C(X, BalancedProduct K Y X) :=
  ⟨fun x => BalancedProduct.mk K (f x) x,
    continuous_quotient_mk'.comp (f.continuous.prodMk continuous_id)⟩

omit [IsTopologicalGroup K] [ContinuousSMul K Y] in
theorem factorsThrough_graphMap (f : {f : C(X, Y) // ∀ (g : K) (x : X), f (g • x) = g • f x}) :
    FactorsThrough (graphMap (K := K) Y f.1) (⟨p, h.continuous_proj⟩ : C(X, B)) :=
  fun x x' hxx => by
    obtain ⟨g, rfl⟩ := h.exists_smul_eq hxx
    show _ = BalancedProduct.mk K (f.1 (g • x)) (g • x)
    rw [f.2]
    exact (Quotient.sound ⟨g, rfl⟩ : BalancedProduct.mk K (g • f.1 x) (g • x) = _).symm

/-- The map `p x ↦ [f x, x]` of `B` to `Y ×_K X` defined by an equivariant map `f : X → Y`. -/
def sectionMap (f : {f : C(X, Y) // ∀ (g : K) (x : X), f (g • x) = g • f x}) :
    C(B, BalancedProduct K Y X) :=
  h.isQuotientMap_proj.lift (graphMap (K := K) Y f.1) (h.factorsThrough_graphMap Y f)

omit [IsTopologicalGroup K] [ContinuousSMul K Y] in
theorem sectionMap_apply (f : {f : C(X, Y) // ∀ (g : K) (x : X), f (g • x) = g • f x})
    (x : X) : h.sectionMap Y f (p x) = BalancedProduct.mk K (f.1 x) x :=
  ContinuousMap.congr_fun (h.isQuotientMap_proj.lift_comp _ (h.factorsThrough_graphMap Y f)) x

omit [IsTopologicalGroup K] [ContinuousSMul K Y] in
theorem balancedProj_sectionMap (f : {f : C(X, Y) // ∀ (g : K) (x : X), f (g • x) = g • f x})
    (b : B) : balancedProj K Y p (h.sectionMap Y f b) = b := by
  obtain ⟨x, rfl⟩ := h.surjective b
  rw [h.sectionMap_apply, h.proj_balancedProj_mk]

/-- The map `X → Y` defined by a section `s` of `Y ×_K X → B`: `[f x, x] = s (p x)`, through the
pull-back square of Lemma II.2.5. -/
def mapOfSection (s : {s : C(B, BalancedProduct K Y X) // ∀ b, balancedProj K Y p (s b) = b}) :
    C(X, Y) :=
  ⟨fun x => (h.pullbackHomeomorph.symm ⟨(x, s.1 (p x)), (s.2 (p x)).symm⟩).1,
    continuous_fst.comp (h.pullbackHomeomorph.symm.continuous.comp
      ((continuous_id.prodMk (s.1.continuous.comp h.continuous_proj)).subtype_mk _))⟩

theorem mk_mapOfSection
    (s : {s : C(B, BalancedProduct K Y X) // ∀ b, balancedProj K Y p (s b) = b}) (x : X) :
    BalancedProduct.mk K (h.mapOfSection Y s x) x = s.1 (p x) :=
  h.mk_pullbackHomeomorph_symm ⟨(x, s.1 (p x)), (s.2 (p x)).symm⟩

theorem mapOfSection_smul
    (s : {s : C(B, BalancedProduct K Y X) // ∀ b, balancedProj K Y p (s b) = b}) (g : K) (x : X) :
    h.mapOfSection Y s (g • x) = g • h.mapOfSection Y s x := by
  apply h.eq_of_mk_eq (x := g • x)
  rw [h.mk_mapOfSection, h.proj_smul, ← h.mk_mapOfSection]
  exact (Quotient.sound ⟨g, rfl⟩ : BalancedProduct.mk K (g • _) (g • x) = _).symm

/-- **Equivariant maps and cross sections** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem II.2.6 (p. 76)). For a principal `K`-bundle `p : X → B` with equivariant charts
and a `K`-space `Y`, the equivariant maps `f : X → Y` correspond to the sections `f̄` of the
associated bundle `Y ×_K X → B`, characterized by `f̄ (p x) = [f x, x]`. -/
def equivariantMapEquivSection :
    {f : C(X, Y) // ∀ (g : K) (x : X), f (g • x) = g • f x} ≃
      {s : C(B, BalancedProduct K Y X) // ∀ b, balancedProj K Y p (s b) = b} where
  toFun f := ⟨h.sectionMap Y f, h.balancedProj_sectionMap Y f⟩
  invFun s := ⟨h.mapOfSection Y s, h.mapOfSection_smul Y s⟩
  left_inv f := Subtype.ext <| ContinuousMap.ext fun x => h.eq_of_mk_eq (x := x) <| by
    rw [h.mk_mapOfSection]
    exact h.sectionMap_apply Y f x
  right_inv s := Subtype.ext <| ContinuousMap.ext fun b => by
    obtain ⟨x, rfl⟩ := h.surjective b
    exact (h.sectionMap_apply Y _ x).trans (h.mk_mapOfSection Y s x)

theorem equivariantMapEquivSection_apply
    (f : {f : C(X, Y) // ∀ (g : K) (x : X), f (g • x) = g • f x}) (x : X) :
    (h.equivariantMapEquivSection Y f).1 (p x) = BalancedProduct.mk K (f.1 x) x :=
  h.sectionMap_apply Y f x

end Section

end HasEquivariantCharts

end TopComb
