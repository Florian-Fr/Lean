module

public import TopComb.TransformationGroups.PrincipalBundleMaps
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.OneTypeExtension
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Reduction of the structure group of a principal bundle

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter V, Section 3 (pp. 233–235): reductions of the structure group of a principal bundle and
the cross sections of the associated bundle with fiber the coset space.

Principal bundles are given with a left action of the structure group and equivariant charts
(`TopComb.HasEquivariantCharts`). Let `T` be a topological group, `S` a subgroup, and
`p_Y : Y → B` a principal `T`-bundle. The book uses the space `S\T` of right cosets with its right
action of `T`; read through inverses, this is the space `T ⧸ S` of left cosets with the left action
of `T` (`S t ↦ t⁻¹ S`). The associated bundle `(S\T) ×_T Y` is the balanced product
`(T ⧸ S) ×_T Y` (`TauCeti.BalancedProduct T (T ⧸ S) Y`), and the orbit `S y ∈ S\Y` corresponds to
the class `[eS, y]` (`TopComb.orbitBalancedHomeomorph`).

* `TopComb.hasEquivariantCharts_of_localSection`: a free action with continuous translation
  function and local cross sections of the projection is a principal bundle.
* `TopComb.IsReduction S p_X p_Y f`: an `S`-reduction `f : X → Y` of `Y` to the principal
  `S`-bundle `p_X : X → B`; `TopComb.AreEquivalentReductions S f f'`: equivalence of reductions.
* `TopComb.IsReduction.reductionSection`: the cross section `σ_f : B → (T ⧸ S) ×_T Y`,
  `p_X x ↦ [eS, f x]`, of a reduction.
* `TopComb.sectionSubMulAction`: for a cross section `σ`, the induced `S`-bundle
  `σ^* Y = {y | σ (p_Y y) = [eS, y]} ⊆ Y`, a principal `S`-bundle when `T → T ⧸ S` has local
  cross sections (`TopComb.hasEquivariantCharts_sectionSubMulAction`).
* `TopComb.exists_isReduction_reductionSection_eq`, `TopComb.reductionSection_eq_iff`:
  Theorem V.3.1, `f ↦ σ_f` is a one-to-one correspondence between equivalence classes of
  reductions and cross sections.
* `TopComb.exists_homotopy_reductionSection`: the remark after Theorem V.3.1, an equivariant
  homotopy over `B` of reductions induces a homotopy of cross sections.
* `TopComb.exists_localSection_coset_of_lieGroup_subgroup`: for a compact Lie subgroup `S`,
  `T → T ⧸ S` has local cross sections.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti

open scoped ContDiff

namespace TopComb

/-! ### Principal bundles from local cross sections -/

section LocalSections

variable {K X B : Type*} [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction K X] [ContinuousSMul K X] {p : X → B}

/-- The homeomorphism `K × U ≅ p⁻¹(U)`, `(k, u) ↦ k ρ(u)`, defined by a local cross section
`ρ : U → X` of `p`, for a free action whose orbits are the fibers of `p` and whose translation
function is continuous. -/
def sectionChartHomeomorph (hp : Continuous p) (hinv : ∀ (k : K) (x : X), p (k • x) = p x)
    (hfib : ∀ x y : X, p x = p y → ∃ k : K, k • x = y)
    (hfree : ∀ (k : K) (x : X), k • x = x → k = 1)
    (htrans : Continuous (translationFunction (G := K) (E := X)))
    (U : Set B) (ρ : U → X) (hρ : Continuous ρ) (hρp : ∀ u, p (ρ u) = u) :
    K × U ≃ₜ p ⁻¹' U :=
  have hm : ∀ z : K × U, p (z.1 • ρ z.2) ∈ U := fun z => by
    rw [hinv, hρp]; exact z.2.2
  have hb : Continuous fun x : p ⁻¹' U => (⟨p x, x.2⟩ : U) :=
    (hp.comp continuous_subtype_val).subtype_mk _
  { toFun := fun z => ⟨z.1 • ρ z.2, hm z⟩
    invFun := fun x => (translationFunction ⟨(ρ ⟨p x, x.2⟩, (x : X)), hfib _ _ (hρp _)⟩,
      ⟨p x, x.2⟩)
    left_inv := fun z => by
      have h2 : (⟨p (z.1 • ρ z.2), hm z⟩ : U) = z.2 :=
        Subtype.ext ((hinv _ _).trans (hρp _))
      refine Prod.ext (translationFunction_eq hfree ?_) h2
      show z.1 • ρ ⟨p (z.1 • ρ z.2), hm z⟩ = z.1 • ρ z.2
      rw [h2]
    right_inv := fun x => Subtype.ext (translationFunction_smul _)
    continuous_toFun := (continuous_fst.smul (hρ.comp continuous_snd)).subtype_mk _
    continuous_invFun := (htrans.comp (((hρ.comp hb).prodMk
      continuous_subtype_val).subtype_mk _)).prodMk hb }

theorem coe_sectionChartHomeomorph_apply (hp : Continuous p)
    (hinv : ∀ (k : K) (x : X), p (k • x) = p x)
    (hfib : ∀ x y : X, p x = p y → ∃ k : K, k • x = y)
    (hfree : ∀ (k : K) (x : X), k • x = x → k = 1)
    (htrans : Continuous (translationFunction (G := K) (E := X)))
    (U : Set B) (ρ : U → X) (hρ : Continuous ρ) (hρp : ∀ u, p (ρ u) = u) (z : K × U) :
    (sectionChartHomeomorph hp hinv hfib hfree htrans U ρ hρ hρp z : X) = z.1 • ρ z.2 :=
  rfl

/-- The chart `(k, u) ↦ k ρ(u)` defined by a local cross section `ρ : U → X` of `p`. -/
def sectionChart (hp : Continuous p) (hinv : ∀ (k : K) (x : X), p (k • x) = p x)
    (hfib : ∀ x y : X, p x = p y → ∃ k : K, k • x = y)
    (hfree : ∀ (k : K) (x : X), k • x = x → k = 1)
    (htrans : Continuous (translationFunction (G := K) (E := X)))
    (U : Set B) (hU : IsOpen U) (ρ : U → X) (hρ : Continuous ρ) (hρp : ∀ u, p (ρ u) = u) :
    BundleChart K p where
  base := U
  isOpen_base := hU
  toHomeomorph := sectionChartHomeomorph hp hinv hfib hfree htrans U ρ hρ hρp
  proj_toHomeomorph z := by
    rw [coe_sectionChartHomeomorph_apply, hinv, hρp]

/-- **Principal bundles from local cross sections.** Let `K` act freely on `X` with continuous
translation function, let `p : X → B` be a map whose fibers are the orbits, and suppose that every
point of `B` has an open neighborhood `U` with a cross section `ρ : U → X` of `p`. Then the charts
`(k, u) ↦ k ρ(u)` make `p` a principal `K`-bundle with the given action. -/
theorem hasEquivariantCharts_of_localSection (hp : Continuous p)
    (hinv : ∀ (k : K) (x : X), p (k • x) = p x)
    (hfib : ∀ x y : X, p x = p y → ∃ k : K, k • x = y)
    (hfree : ∀ (k : K) (x : X), k • x = x → k = 1)
    (htrans : Continuous (translationFunction (G := K) (E := X)))
    (hsec : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ ρ : U → X, Continuous ρ ∧ ∀ u, p (ρ u) = u) :
    HasEquivariantCharts K p where
  continuous_proj := hp
  exists_chart b := by
    obtain ⟨U, hU, hb, ρ, hρ, hρp⟩ := hsec b
    exact ⟨sectionChart hp hinv hfib hfree htrans U hU ρ hρ hρp,
      fun g k u => by
        simp only [BundleChart.coe_apply]
        exact mul_smul g k (ρ u), hb⟩

end LocalSections

/-! ### Reductions -/

section Reduction

variable {T : Type*} [Group T] [TopologicalSpace T] (S : Subgroup T)
  {X X' X'' Y B : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace Y] [TopologicalSpace B] [MulAction S X] [MulAction S X'] [MulAction S X'']
  [MulAction T Y]

/-- **`S`-reductions** (Bredon, *Introduction to Compact Transformation Groups*, Section V.3
(p. 233)). For a subgroup `S` of `T` and a map `p_Y : Y → B` (a principal `T`-bundle), an
`S`-reduction of `Y` to `p_X : X → B` is a principal `S`-bundle structure on `p_X` (given by the
action of `S` on `X` with equivariant charts) together with an `S`-equivariant map `f : X → Y`
over `B`. -/
structure IsReduction (pX : X → B) (pY : Y → B) (f : X → Y) : Prop where
  hasEquivariantCharts : HasEquivariantCharts S pX
  continuous : Continuous f
  proj_apply : ∀ x, pY (f x) = pX x
  map_smul : ∀ (s : S) (x : X), f (s • x) = (s : T) • f x

/-- **Equivalence of reductions** (Bredon, *Introduction to Compact Transformation Groups*,
Section V.3 (p. 234)). Two `S`-reductions `f : X → Y` and `f' : X' → Y` are equivalent if there is
an `S`-equivariant map `φ : X → X'` with `f' ∘ φ = f`. -/
def AreEquivalentReductions (f : X → Y) (f' : X' → Y) : Prop :=
  ∃ φ : C(X, X'), (∀ (s : S) (x : X), φ (s • x) = s • φ x) ∧ ∀ x, f' (φ x) = f x

variable {S}

omit [TopologicalSpace T] in
/-- `t • eS = eS` exactly for `t ∈ S`. -/
theorem smul_one_coset_eq_iff (t : T) : t • ((1 : T) : T ⧸ S) = ((1 : T) : T ⧸ S) ↔ t ∈ S :=
  smul_one_coe_eq_iff t

omit [TopologicalSpace T] [TopologicalSpace Y] in
/-- `[eS, s y] = [eS, y]` for `s ∈ S`. -/
theorem balancedProduct_mk_one_smul (s : S) (y : Y) :
    BalancedProduct.mk T ((1 : T) : T ⧸ S) ((s : T) • y) =
      BalancedProduct.mk T ((1 : T) : T ⧸ S) y := by
  rw [balancedProduct_mk_smul_right, (smul_one_coset_eq_iff _).2 (S.inv_mem s.2)]

variable {pX : X → B} {pX' : X' → B} {pX'' : X'' → B} {pY : Y → B} {f : X → Y} {f' : X' → Y}
  {f'' : X'' → Y}

namespace IsReduction

/-- The map `x ↦ [eS, f x]` of `X` to `(T ⧸ S) ×_T Y`. -/
def graph (hf : IsReduction S pX pY f) : C(X, BalancedProduct T (T ⧸ S) Y) :=
  ⟨fun x => BalancedProduct.mk T ((1 : T) : T ⧸ S) (f x),
    continuous_quotient_mk'.comp (continuous_const.prodMk hf.continuous)⟩

theorem factorsThrough (hf : IsReduction S pX pY f) :
    FactorsThrough hf.graph (⟨pX, hf.hasEquivariantCharts.continuous_proj⟩ : C(X, B)) :=
  fun x x' hxx => by
  obtain ⟨s, rfl⟩ := hf.hasEquivariantCharts.exists_smul_eq hxx
  show _ = BalancedProduct.mk T _ (f (s • x))
  rw [hf.map_smul, balancedProduct_mk_one_smul]
  rfl

/-- **The cross section of a reduction** (Bredon, *Introduction to Compact Transformation Groups*,
Section V.3 (p. 234)). For an `S`-reduction `f : X → Y`, the map `σ_f : B → (T ⧸ S) ×_T Y`,
`p_X x ↦ [eS, f x]` (the book's `B ≈ S\X → S\Y`). -/
def reductionSection (hf : IsReduction S pX pY f) : C(B, BalancedProduct T (T ⧸ S) Y) :=
  hf.hasEquivariantCharts.isQuotientMap_proj.lift hf.graph hf.factorsThrough

theorem reductionSection_apply (hf : IsReduction S pX pY f) (x : X) :
    hf.reductionSection (pX x) = BalancedProduct.mk T ((1 : T) : T ⧸ S) (f x) :=
  ContinuousMap.congr_fun (hf.hasEquivariantCharts.isQuotientMap_proj.lift_comp hf.graph
    hf.factorsThrough) x

/-- The map `σ_f` is a cross section of `(T ⧸ S) ×_T Y → B`. -/
theorem balancedProj_reductionSection (hY : HasEquivariantCharts T pY)
    (hf : IsReduction S pX pY f) (b : B) :
    balancedProj T (T ⧸ S) pY (hf.reductionSection b) = b := by
  obtain ⟨x, rfl⟩ := hf.hasEquivariantCharts.surjective b
  rw [reductionSection_apply, hY.proj_balancedProj_mk, hf.proj_apply]

end IsReduction

/-! ### The induced `S`-bundle of a cross section -/

variable (S) in
/-- For a cross section `σ` of `(T ⧸ S) ×_T Y → B`, the `S`-invariant subspace
`σ^* Y = {y | σ (p_Y y) = [eS, y]}` of `Y` (the book's bundle induced by `σ` from `Y → S\Y`). -/
def sectionSubMulAction (hY : HasEquivariantCharts T pY)
    (σ : B → BalancedProduct T (T ⧸ S) Y) : SubMulAction S Y where
  carrier := {y | σ (pY y) = BalancedProduct.mk T ((1 : T) : T ⧸ S) y}
  smul_mem' s y hy := by
    show σ (pY ((s : T) • y)) = BalancedProduct.mk T _ ((s : T) • y)
    rw [hY.proj_smul, balancedProduct_mk_one_smul]
    exact hy

theorem mem_sectionSubMulAction {hY : HasEquivariantCharts T pY}
    {σ : B → BalancedProduct T (T ⧸ S) Y} {y : Y} :
    y ∈ sectionSubMulAction S hY σ ↔ σ (pY y) = BalancedProduct.mk T ((1 : T) : T ⧸ S) y :=
  Iff.rfl

variable [IsTopologicalGroup T] (hY : HasEquivariantCharts T pY)
include hY

omit [IsTopologicalGroup T] in
/-- An element `t` with `t y = y'` for `y, y' ∈ σ^* Y` lies in `S`. -/
theorem mem_of_smul_mem_sectionSubMulAction {σ : B → BalancedProduct T (T ⧸ S) Y} {y : Y}
    (hy : y ∈ sectionSubMulAction S hY σ) {t : T} (hty : t • y ∈ sectionSubMulAction S hY σ) :
    t ∈ S := by
  rw [mem_sectionSubMulAction, hY.proj_smul, hy, balancedProduct_mk_smul_right] at hty
  have h1 := hY.eq_of_mk_eq hty
  rw [eq_comm, smul_one_coset_eq_iff] at h1
  simpa using S.inv_mem h1

/-- The translation function of `S` on `σ^* Y` is continuous. -/
theorem continuous_translationFunction_sectionSubMulAction
    (σ : B → BalancedProduct T (T ⧸ S) Y) :
    Continuous (translationFunction (G := S) (E := sectionSubMulAction S hY σ)) := by
  have hfY := fun t y => hY.eq_one_of_smul_eq (g := t) (x := y)
  let P := sectionSubMulAction S hY σ
  have hw0 : ∀ z : translationDomain S P,
      ((((z : P × P).1 : Y), ((z : P × P).2 : Y)) : Y × Y) ∈ translationDomain T Y := by
    rintro ⟨⟨x, y⟩, s, hs⟩
    exact ⟨(s : T), congrArg Subtype.val hs⟩
  let w : translationDomain S P → translationDomain T Y := fun z =>
    ⟨(((z : P × P).1 : Y), ((z : P × P).2 : Y)), hw0 z⟩
  have hw : Continuous w := ((continuous_subtype_val.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_subtype_val.comp (continuous_snd.comp
      continuous_subtype_val))).subtype_mk _
  have hmem : ∀ z, translationFunction (w z) ∈ S := fun z => by
    have h : translationFunction (w z) • ((z : P × P).1 : Y) = ((z : P × P).2 : Y) :=
      translationFunction_smul (w z)
    have h2 := (z : P × P).2.2
    rw [← h] at h2
    exact mem_of_smul_mem_sectionSubMulAction hY (z : P × P).1.2 h2
  have hfree : ∀ (s : S) (x : P), s • x = x → s = 1 := fun s x hsx =>
    Subtype.ext (hfY (s : T) (x : Y) (congrArg Subtype.val hsx))
  have heq : ∀ z, translationFunction z = (⟨translationFunction (w z), hmem z⟩ : S) := fun z =>
    translationFunction_eq hfree (Subtype.ext (translationFunction_smul (w z)))
  exact Continuous.congr ((hY.continuous_translationFunction.comp hw).subtype_mk hmem)
    fun z => (heq z).symm

/-- **The induced bundle `σ^* Y` is a principal `S`-bundle** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.3.1 (p. 235)). If `T → T ⧸ S` has local cross sections
(that is, it is a principal `S`-bundle), then for every cross section `σ` of `(T ⧸ S) ×_T Y → B`,
the projection `σ^* Y → B` is a principal `S`-bundle with the action of `S` on `σ^* Y ⊆ Y`. -/
theorem hasEquivariantCharts_sectionSubMulAction
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (σ : C(B, BalancedProduct T (T ⧸ S) Y)) (hσ : ∀ b, balancedProj T (T ⧸ S) pY (σ b) = b) :
    HasEquivariantCharts S fun y : sectionSubMulAction S hY σ => pY y := by
  have := hY.continuousSMul
  have hfY := fun t y => hY.eq_one_of_smul_eq (g := t) (x := y)
  refine hasEquivariantCharts_of_localSection (hY.continuous_proj.comp continuous_subtype_val)
    (fun s y => hY.proj_smul (s : T) (y : Y)) (fun y y' hyy => ?_)
    (fun s y hsy => Subtype.ext (hfY (s : T) (y : Y) (congrArg Subtype.val hsy)))
    (continuous_translationFunction_sectionSubMulAction hY σ) fun b₀ => ?_
  · obtain ⟨t, ht⟩ := hY.exists_smul_eq hyy
    have htS := mem_of_smul_mem_sectionSubMulAction hY y.2 (ht ▸ y'.2)
    exact ⟨⟨t, htS⟩, Subtype.ext ht⟩
  -- a chart `ψ` of `Y` and the coordinate `g : U → T ⧸ S` of `σ` in the associated chart
  obtain ⟨ψ, hψ, hb₀⟩ := hY.exists_chart b₀
  let χ := hY.balancedChart (F := T ⧸ S) ψ hψ
  have hσm : ∀ u : ψ.base, balancedProj T (T ⧸ S) pY (σ u) ∈ χ.base := fun u => by
    rw [hσ]; exact u.2
  let g : ψ.base → T ⧸ S := fun u => (χ.inv (σ u) (hσm u)).1
  have hg : Continuous g := continuous_fst.comp (χ.continuous_inv.comp
    (f := fun u : ψ.base => (⟨σ u, hσm u⟩ : ↥(balancedProj T (T ⧸ S) pY ⁻¹' χ.base)))
    ((σ.continuous.comp continuous_subtype_val).subtype_mk _))
  have hσg : ∀ u : ψ.base, σ u = BalancedProduct.mk T (g u) (ψ (1, u)) := fun u => by
    have h2 : (χ.inv (σ u) (hσm u)).2 = u := Subtype.ext (by
      rw [χ.coe_inv_snd, hσ])
    have h3 := χ.apply_inv (σ u) (hσm u)
    rw [← Prod.mk.eta (p := χ.inv (σ u) (hσm u)), h2] at h3
    exact h3.symm
  -- a local cross section `τ` of `T → T ⧸ S` near `g b₀`
  obtain ⟨V, hV, hgV, τ, hτ, hτq⟩ := hsec (g ⟨b₀, hb₀⟩)
  let U : Set B := Subtype.val '' (g ⁻¹' V)
  have hU : IsOpen U := ψ.isOpen_base.isOpenMap_subtype_val _ (hV.preimage hg)
  have hUb : ∀ u : U, (u : B) ∈ ψ.base := fun u => by
    obtain ⟨v, -, hv⟩ := u.2
    rw [← hv]; exact v.2
  have hUV : ∀ u : U, g ⟨u, hUb u⟩ ∈ V := fun u => by
    obtain ⟨v, hv1, hv2⟩ := u.2
    have : v = ⟨u, hUb u⟩ := Subtype.ext hv2
    rw [← this]; exact hv1
  have hcb : Continuous fun u : U => (⟨u, hUb u⟩ : ψ.base) :=
    continuous_subtype_val.subtype_mk _
  let ρY : U → Y := fun u => (τ ⟨g ⟨u, hUb u⟩, hUV u⟩)⁻¹ • ψ (1, ⟨u, hUb u⟩)
  have hρY : Continuous ρY :=
    ((hτ.comp ((hg.comp hcb).subtype_mk _)).inv).smul
      (ψ.continuous_apply.comp (continuous_const.prodMk hcb))
  have hρp : ∀ u : U, pY (ρY u) = u := fun u => by
    simp only [ρY]
    rw [hY.proj_smul, ψ.proj_apply]
  have hρm : ∀ u : U, ρY u ∈ sectionSubMulAction S hY σ := fun u => by
    rw [mem_sectionSubMulAction, hρp]
    simp only [ρY]
    rw [balancedProduct_mk_smul_right, inv_inv, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_one, hτq]
    exact hσg ⟨u, hUb u⟩
  exact ⟨U, hU, ⟨⟨b₀, hb₀⟩, hgV, rfl⟩, fun u => ⟨ρY u, hρm u⟩, hρY.subtype_mk _, hρp⟩

/-- The inclusion `σ^* Y → Y` is an `S`-reduction. -/
theorem isReduction_sectionSubMulAction
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (σ : C(B, BalancedProduct T (T ⧸ S) Y)) (hσ : ∀ b, balancedProj T (T ⧸ S) pY (σ b) = b) :
    IsReduction S (fun y : sectionSubMulAction S hY σ => pY y) pY
      (fun y : sectionSubMulAction S hY σ => (y : Y)) where
  hasEquivariantCharts := hasEquivariantCharts_sectionSubMulAction hY hsec σ hσ
  continuous := continuous_subtype_val
  proj_apply _ := rfl
  map_smul _ _ := rfl

/-- The cross section of the reduction `σ^* Y → Y` is `σ`. -/
theorem reductionSection_sectionSubMulAction
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (σ : C(B, BalancedProduct T (T ⧸ S) Y)) (hσ : ∀ b, balancedProj T (T ⧸ S) pY (σ b) = b) :
    (isReduction_sectionSubMulAction hY hsec σ hσ).reductionSection = σ := by
  ext b
  obtain ⟨y, rfl⟩ := (hasEquivariantCharts_sectionSubMulAction hY hsec σ hσ).surjective b
  rw [IsReduction.reductionSection_apply]
  exact y.2.symm

omit [IsTopologicalGroup T] in
/-- A reduction `f` with `σ_f = σ` is equivalent to the reduction `σ^* Y → Y`, by `x ↦ f x`. -/
theorem areEquivalentReductions_sectionSubMulAction (hf : IsReduction S pX pY f)
    {σ : B → BalancedProduct T (T ⧸ S) Y} (hσ : ⇑hf.reductionSection = σ) :
    AreEquivalentReductions S f fun y : sectionSubMulAction S hY σ => (y : Y) := by
  subst hσ
  have hm : ∀ x, f x ∈ sectionSubMulAction S hY hf.reductionSection := fun x => by
    rw [mem_sectionSubMulAction, hf.proj_apply, hf.reductionSection_apply]
  exact ⟨⟨fun x => ⟨f x, hm x⟩, hf.continuous.subtype_mk hm⟩,
    fun s x => Subtype.ext (hf.map_smul s x), fun x => rfl⟩

omit hY

/-- **Equivalences of reductions are homeomorphisms** (Bredon, *Introduction to Compact
Transformation Groups*, Section V.3 (p. 234)): the map `φ : X → X'` of an equivalence of
`S`-reductions covers the identity of `B`, hence is a homeomorphism. -/
theorem isHomeomorph_of_areEquivalentReductions (hf : IsReduction S pX pY f)
    (hf' : IsReduction S pX' pY f') (φ : C(X, X')) (hφ : ∀ (s : S) (x : X), φ (s • x) = s • φ x)
    (hφf : ∀ x, f' (φ x) = f x) : IsHomeomorph φ := by
  have hX := hf.hasEquivariantCharts
  have hX' := hf'.hasEquivariantCharts
  have := hX.continuousSMul
  exact isHomeomorph_of_continuous_translationFunction (G := S) (q := pX')
    ⟨hX.orbitHomeomorph, hX.orbitHomeomorph_mk⟩ ⟨hX'.orbitHomeomorph, hX'.orbitHomeomorph_mk⟩
    (fun _ _ => hX'.eq_one_of_smul_eq) ⟨φ, hφ⟩
    (fun x => by rw [← hf'.proj_apply, ← hf.proj_apply]; exact congrArg pY (hφf x))
    hX'.continuous_translationFunction

theorem AreEquivalentReductions.symm (hf : IsReduction S pX pY f)
    (hf' : IsReduction S pX' pY f') (h : AreEquivalentReductions S f f') :
    AreEquivalentReductions S f' f := by
  obtain ⟨φ, hφ, hφf⟩ := h
  let e := (isHomeomorph_of_areEquivalentReductions hf hf' φ hφ hφf).homeomorph φ
  refine ⟨⟨e.symm, e.symm.continuous⟩, fun s x => e.injective ?_, fun x => ?_⟩
  · show e (e.symm (s • x)) = e (e.symm x |> (s • ·))
    rw [e.apply_symm_apply]
    exact (congrArg (s • ·) (e.apply_symm_apply x)).symm.trans (hφ s _).symm
  · show f (e.symm x) = f' x
    conv_rhs => rw [← e.apply_symm_apply x]
    exact (hφf _).symm

omit [IsTopologicalGroup T] [TopologicalSpace T] [TopologicalSpace Y] [MulAction T Y] in
theorem AreEquivalentReductions.trans (h : AreEquivalentReductions S f f')
    (h' : AreEquivalentReductions S f' f'') : AreEquivalentReductions S f f'' := by
  obtain ⟨φ, hφ, hφf⟩ := h
  obtain ⟨φ', hφ', hφf'⟩ := h'
  exact ⟨φ'.comp φ, fun s x => by simp [hφ, hφ'], fun x => by simp [hφf', hφf]⟩

/-! ### Theorem V.3.1 -/

/-- **Reductions and cross sections, existence** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.3.1 (p. 234)). If `T → T ⧸ S` has local cross sections, every cross section `σ`
of `(T ⧸ S) ×_T Y → B` is the cross section `σ_f` of an `S`-reduction, namely of the inclusion
`σ^* Y → Y`. -/
theorem exists_isReduction_reductionSection_eq (hY : HasEquivariantCharts T pY)
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (σ : C(B, BalancedProduct T (T ⧸ S) Y)) (hσ : ∀ b, balancedProj T (T ⧸ S) pY (σ b) = b) :
    ∃ hf : IsReduction S (fun y : sectionSubMulAction S hY σ => pY y) pY
      (fun y : sectionSubMulAction S hY σ => (y : Y)), hf.reductionSection = σ :=
  ⟨isReduction_sectionSubMulAction hY hsec σ hσ,
    reductionSection_sectionSubMulAction hY hsec σ hσ⟩

/-- **Reductions and cross sections, uniqueness** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.3.1 (p. 234)). If `T → T ⧸ S` has local cross sections, two `S`-reductions of
`Y` have the same cross section `σ_f = σ_{f'}` exactly when they are equivalent. -/
theorem reductionSection_eq_iff (hY : HasEquivariantCharts T pY)
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (hf : IsReduction S pX pY f) (hf' : IsReduction S pX' pY f') :
    hf.reductionSection = hf'.reductionSection ↔ AreEquivalentReductions S f f' := by
  constructor
  · intro h
    have hσ := hf'.balancedProj_reductionSection hY
    have hP := isReduction_sectionSubMulAction hY hsec hf'.reductionSection hσ
    exact (areEquivalentReductions_sectionSubMulAction hY hf (congrArg DFunLike.coe h)).trans
      ((areEquivalentReductions_sectionSubMulAction hY hf' rfl).symm hf' hP)
  · rintro ⟨φ, -, hφf⟩
    ext b
    obtain ⟨x, rfl⟩ := hf.hasEquivariantCharts.surjective b
    have hpx : pX' (φ x) = pX x := by rw [← hf'.proj_apply, hφf, hf.proj_apply]
    rw [hf.reductionSection_apply, ← hpx, hf'.reductionSection_apply, hφf]

/-! ### Homotopies of reductions -/

omit [IsTopologicalGroup T] in
/-- **Homotopies of reductions induce homotopies of cross sections** (Bredon, *Introduction to
Compact Transformation Groups*, the remark after Theorem V.3.1 (p. 235), first part). Let
`F : X × I → Y` be an `S`-equivariant homotopy over `B` of maps `X → Y`, with `p_X : X → B` a
principal `S`-bundle. Then `(p_X x, t) ↦ [eS, F (x, t)]` is a well defined homotopy
`B × I → (T ⧸ S) ×_T Y`. -/
theorem exists_homotopy_reductionSection (hX : HasEquivariantCharts S pX)
    (F : C(X × unitInterval, Y)) (hF : ∀ (s : S) x t, F (s • x, t) = (s : T) • F (x, t)) :
    ∃ H : C(B × unitInterval, BalancedProduct T (T ⧸ S) Y),
      ∀ x t, H (pX x, t) = BalancedProduct.mk T ((1 : T) : T ⧸ S) (F (x, t)) := by
  have hq : IsQuotientMap (⟨Prod.map pX (id : unitInterval → unitInterval),
      hX.continuous_proj.prodMap continuous_id⟩ : C(X × unitInterval, B × unitInterval)) :=
    (hX.isOpenQuotientMap.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hfac : FactorsThrough
      (fun z : X × unitInterval => BalancedProduct.mk T ((1 : T) : T ⧸ S) (F z))
      (Prod.map pX (id : unitInterval → unitInterval)) := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ h
    simp only [Prod.map, Prod.mk.injEq, id] at h
    obtain ⟨hxx, rfl⟩ := h
    obtain ⟨s, rfl⟩ := hX.exists_smul_eq hxx
    show _ = BalancedProduct.mk T _ (F (s • x, t))
    rw [hF, balancedProduct_mk_one_smul]
  let g : C(X × unitInterval, BalancedProduct T (T ⧸ S) Y) :=
    ⟨fun z => BalancedProduct.mk T ((1 : T) : T ⧸ S) (F z),
      continuous_quotient_mk'.comp (continuous_const.prodMk F.continuous)⟩
  exact ⟨hq.lift g hfac, fun x t => ContinuousMap.congr_fun (hq.lift_comp g hfac) (x, t)⟩

end Reduction

/-! ### The coset bundle `T → T ⧸ S` -/

section Coset

variable {T : Type*} [Group T] [TopologicalSpace T] {S : Subgroup T}

/-- If `T → T ⧸ S` is a bundle with fiber `S` (for any right action of `S` on itself), it has
local cross sections `u ↦ φ(e, u)`. -/
theorem exists_localSection_of_isStructureBundle {r : S → S → S}
    {Φ : Set (BundleChart S (QuotientGroup.mk : T → T ⧸ S))}
    (hΦ : IsStructureBundle r QuotientGroup.mk Φ) (q : T ⧸ S) :
    ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u := by
  obtain ⟨φ, -, hq⟩ := hΦ.exists_mem q
  exact ⟨φ.base, φ.isOpen_base, hq, fun u => φ (1, u),
    φ.continuous_apply.comp (continuous_const.prodMk continuous_id), fun u => φ.proj_apply _⟩

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [ChartedSpace M T]
  [LieGroup I ∞ T] [CompactSpace T]

include I in
/-- For a closed subgroup `S` of a compact Lie group `T`, the projection `T → T ⧸ S` has local
cross sections, so the hypothesis of Theorem V.3.1 holds (Bredon, *Introduction to Compact
Transformation Groups*, the note before Theorem V.3.1 (p. 234), with Theorem II.5.8). -/
theorem exists_localSection_coset_of_lieGroup (hS : IsClosed (S : Set T)) (q : T ⧸ S) :
    ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u :=
  exists_localSection_of_lieGroup I S hS q

end Lie

end Coset

/-! ### Right cosets and compact Lie subgroups -/

section RightCosets

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] (S : Subgroup T)

/-- **Left and right cosets.** The homeomorphism `T ⧸ S ≅ S\T`, `t S ↦ S t⁻¹`, from the space of
left cosets to the orbit space of the action of `S` on `T` by left translation. -/
def cosetInvHomeomorph : T ⧸ S ≃ₜ orbitRel.Quotient S T where
  toFun := Quotient.lift (fun t : T => (Quotient.mk _ t⁻¹ : orbitRel.Quotient S T)) fun a b h =>
    Quotient.sound ⟨⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 h⟩, by
      show a⁻¹ * b * b⁻¹ = a⁻¹
      group⟩
  invFun := Quotient.lift (fun t : T => ((t⁻¹ : T) : T ⧸ S)) fun a b h => by
    obtain ⟨s, hs⟩ := h
    apply QuotientGroup.eq.2
    rw [← hs]
    show ((s : T) * b)⁻¹⁻¹ * b⁻¹ ∈ S
    simp [mul_assoc]
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H t => exact congrArg (fun x : T => (x : T ⧸ S)) (inv_inv t)
  right_inv o := by
    induction o using Quotient.inductionOn with
    | h t => exact congrArg (Quotient.mk _) (inv_inv t)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_inv)
  continuous_invFun := continuous_quot_lift _ (QuotientGroup.continuous_mk.comp continuous_inv)

omit [TopologicalSpace T] [IsTopologicalGroup T] in
theorem cosetInvHomeomorph_mk [TopologicalSpace T] [IsTopologicalGroup T] (t : T) :
    cosetInvHomeomorph S (t : T ⧸ S) = Quotient.mk (orbitRel S T) t⁻¹ :=
  rfl

end RightCosets

section CompactLieSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T] {S : Subgroup T}
  [ChartedSpace M S] [LieGroup I ∞ S] [CompactSpace S]

include I in
/-- For a subgroup `S` of a Hausdorff topological group `T` which is a compact Lie group, the
projection `T → T ⧸ S` has local cross sections, so the hypothesis of Theorem V.3.1 holds (Bredon,
*Introduction to Compact Transformation Groups*, the note before Theorem V.3.1 (p. 234), with
Theorem II.5.8): the free action of `S` on `T` by left translation is a principal bundle
`T → S\T`, and `S\T ≅ T ⧸ S` (`TopComb.cosetInvHomeomorph`). -/
theorem exists_localSection_coset_of_lieGroup_subgroup (q : T ⧸ S) :
    ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u := by
  have : CompletelyRegularSpace T :=
    @UniformSpace.toCompletelyRegularSpace T (IsTopologicalGroup.rightUniformSpace T)
  have hfree : ∀ (s : S) (t : T), s • t = t → s = 1 := fun s t h =>
    Subtype.ext (mul_right_cancel (h.trans (one_mul t).symm))
  let e := cosetInvHomeomorph S
  obtain ⟨φ, -, hq⟩ := (hasEquivariantCharts_of_lieGroup I hfree).exists_chart (e q)
  refine ⟨e ⁻¹' φ.base, φ.isOpen_base.preimage e.continuous, hq,
    fun u => (φ (1, ⟨e u, u.2⟩))⁻¹, ?_, fun u => e.injective ?_⟩
  · exact (φ.continuous_apply.comp (continuous_const.prodMk
      ((e.continuous.comp continuous_subtype_val).subtype_mk _))).inv
  · have h1 : Quotient.mk (orbitRel S T) (φ (1, ⟨e u, u.2⟩)) = e u := φ.proj_apply _
    rw [← h1, cosetInvHomeomorph_mk, inv_inv]

end CompactLieSubgroup

/-! ### The orbit space `S\Y` -/

section OrbitSpace

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] (S : Subgroup T)
  {Y : Type*} [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]

/-- The orbit `S t⁻¹ y` for a coset `q = t S`. -/
def cosetOrbit (q : T ⧸ S) (y : Y) : orbitRel.Quotient S Y :=
  Quotient.liftOn' q (fun t => Quotient.mk _ (t⁻¹ • y)) fun t t' h => by
    have h' : t⁻¹ * t' ∈ S := QuotientGroup.leftRel_apply.mp h
    refine Quotient.sound ⟨⟨t⁻¹ * t', h'⟩, ?_⟩
    show (t⁻¹ * t') • (t'⁻¹ • y) = t⁻¹ • y
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]

omit [TopologicalSpace T] [IsTopologicalGroup T] [TopologicalSpace Y] [ContinuousSMul T Y] in
theorem cosetOrbit_mk (t : T) (y : Y) :
    cosetOrbit S (t : T ⧸ S) y = Quotient.mk _ (t⁻¹ • y) :=
  rfl

theorem continuous_cosetOrbit : Continuous fun z : (T ⧸ S) × Y => cosetOrbit S z.1 z.2 := by
  have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : T → T ⧸ S) (id : Y → Y)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  rw [hq.continuous_iff]
  exact continuous_quotient_mk'.comp (continuous_fst.inv.smul continuous_snd)

/-- **The orbit space `S\Y` as an associated bundle** (Bredon, *Introduction to Compact
Transformation Groups*, Section V.3 (p. 234)). The map `S y ↦ [eS, y]` is a homeomorphism
`S\Y ≅ (T ⧸ S) ×_T Y` (the book's `S\Y ≈ (S\T) ×_T Y`, with `S\T` read as `T ⧸ S` through
`S t ↦ t⁻¹ S`). -/
def orbitBalancedHomeomorph : orbitRel.Quotient S Y ≃ₜ BalancedProduct T (T ⧸ S) Y where
  toFun := Quotient.lift (fun y => BalancedProduct.mk T ((1 : T) : T ⧸ S) y) fun a b h => by
    obtain ⟨s, rfl⟩ := h
    exact balancedProduct_mk_one_smul s b
  invFun := Quotient.lift (fun z : (T ⧸ S) × Y => cosetOrbit S z.1 z.2) fun a b h => by
    obtain ⟨t, rfl⟩ := h
    obtain ⟨q, y⟩ := b
    induction q using QuotientGroup.induction_on with | H t' =>
    show cosetOrbit S (t • (t' : T ⧸ S)) (t • y) = cosetOrbit S (t' : T ⧸ S) y
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, cosetOrbit_mk, cosetOrbit_mk, mul_inv_rev,
      mul_smul, inv_smul_smul]
  left_inv z := by
    induction z using Quotient.inductionOn with | h y =>
    show cosetOrbit S ((1 : T) : T ⧸ S) y = _
    rw [cosetOrbit_mk, inv_one, one_smul]
  right_inv z := by
    induction z using Quotient.inductionOn with | h z =>
    obtain ⟨q, y⟩ := z
    induction q using QuotientGroup.induction_on with | H t =>
    show BalancedProduct.mk T ((1 : T) : T ⧸ S) (t⁻¹ • y) = BalancedProduct.mk T (t : T ⧸ S) y
    rw [balancedProduct_mk_smul_right, inv_inv, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  continuous_toFun := continuous_quot_lift _
    (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_quot_lift _ (continuous_cosetOrbit S)

theorem orbitBalancedHomeomorph_mk (y : Y) :
    orbitBalancedHomeomorph S (Quotient.mk _ y) = BalancedProduct.mk T ((1 : T) : T ⧸ S) y :=
  rfl

end OrbitSpace

end TopComb
