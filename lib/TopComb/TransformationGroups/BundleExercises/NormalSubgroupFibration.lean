module

public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The fibration `BH → BG → B(G/H)` of a normal subgroup

Let `H` be a normal subgroup of `G`, `X` a universal principal `G/H`-space and `E` a universal
principal `G`-space. The group `G` acts diagonally on `X × E`. As in (8.22), Exercise 12, of
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987):

* `isUniversalPrincipal_quotientProd`: `X × E` is a universal principal `G`-space, so `(X × E)/G` is
  a model for `BG`;
* `isStructureBundle_quotientProd`: the map `(X × E)/G → X/(G/H)` induced by the projection is a
  fibre bundle with fibre `E/H` and structure group `G/H`;
* `quotientProdInclusion`: the inclusion `E/H → (X × E)/G` of the fibre over the orbit of a point
  `x₀`, and `isEmbedding_quotientProdInclusion`, `range_quotientProdInclusion`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti

namespace TopComb

open MilnorJoin

variable {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
  {X E : Type*} [MulAction (G ⧸ H) X] [MulAction G E]

/-- The diagonal action of `G` on `X × E`, for a `G/H`-space `X` and a `G`-space `E`. -/
abbrev quotientProdAction (H : Subgroup G) [H.Normal] (X E : Type*) [MulAction (G ⧸ H) X]
    [MulAction G E] : MulAction G (X × E) where
  smul g z := ((g : G ⧸ H) • z.1, g • z.2)
  one_smul z := Prod.ext (one_smul (G ⧸ H) z.1) (one_smul G z.2)
  mul_smul g g' z := Prod.ext (mul_smul (g : G ⧸ H) (g' : G ⧸ H) z.1) (mul_smul g g' z.2)

/-- The orbit space `(X × E)/G`. -/
abbrev QuotientProdOrbit (H : Subgroup G) [H.Normal] (X E : Type*) [MulAction (G ⧸ H) X]
    [MulAction G E] : Type _ :=
  letI := quotientProdAction H X E
  orbitRel.Quotient G (X × E)

/-- The class of `(x, e)` in `(X × E)/G`. -/
def quotientProdMk (H : Subgroup G) [H.Normal] {X E : Type*} [MulAction (G ⧸ H) X] [MulAction G E]
    (z : X × E) : QuotientProdOrbit H X E :=
  letI := quotientProdAction H X E
  Quotient.mk _ z

theorem quotientProdMk_surjective : Surjective (quotientProdMk H : X × E → _) :=
  Quotient.mk_surjective

theorem quotientProdMk_eq_iff {z z' : X × E} : quotientProdMk H z = quotientProdMk H z' ↔
    ∃ g : G, (g : G ⧸ H) • z'.1 = z.1 ∧ g • z'.2 = z.2 := by
  let := quotientProdAction H X E
  refine Quotient.eq.trans (exists_congr fun g => ?_)
  exact Prod.ext_iff

/-- The projection `(X × E)/G → X/(G/H)`, `[x, e] ↦ [x]`. For `X = E(G/H)` and `E = EG` this is the
map `BG → B(G/H)`. -/
def quotientProdProj (H : Subgroup G) [H.Normal] (X E : Type*) [MulAction (G ⧸ H) X]
    [MulAction G E] : QuotientProdOrbit H X E → orbitRel.Quotient (G ⧸ H) X :=
  letI := quotientProdAction H X E
  Quotient.lift (fun z => Quotient.mk _ z.1) (by
    rintro _ z ⟨g, rfl⟩
    exact Quotient.sound (mem_orbit z.1 (g : G ⧸ H)))

@[simp]
theorem quotientProdProj_mk (z : X × E) :
    quotientProdProj H X E (quotientProdMk H z) = Quotient.mk _ z.1 := rfl

variable [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace E]

/-- **`E(G/H) × EG` is a model for `EG`** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 12): for a contractible `G/H`-space `X` and a universal principal `G`-space `E`, the
product `X × E` with the diagonal action is a universal principal `G`-space. -/
theorem isUniversalPrincipal_quotientProd [IsTopologicalGroup G] [ContinuousSMul (G ⧸ H) X]
    [ContinuousSMul G E] (hX : ContractibleSpace X) (hE : IsUniversalPrincipal G E) :
    letI := quotientProdAction H X E
    IsUniversalPrincipal G (X × E) := by
  let := quotientProdAction H X E
  have : ContinuousSMul G (X × E) :=
    ⟨((QuotientGroup.continuous_mk.comp continuous_fst).smul
      (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  have hc := (isUniversalPrincipal_iff.1 hE).2
  exact isUniversalPrincipal_iff.2
    ⟨hE.1.comap ⟨Prod.snd, continuous_snd⟩ fun _ _ => rfl, inferInstance⟩

omit [TopologicalSpace G] in
theorem continuous_quotientProdMk : Continuous (quotientProdMk H : X × E → _) :=
  continuous_quotient_mk'

section Action

variable [ContinuousConstSMul G E]

omit [TopologicalSpace G] in
/-- The action of `G/H` on `E/H` is by homeomorphisms. -/
theorem continuousConstSMul_orbitQuotient :
    ContinuousConstSMul (G ⧸ H) (orbitRel.Quotient H E) := by
  refine ⟨fun q => ?_⟩
  induction q using QuotientGroup.induction_on with | H g =>
  exact isQuotientMap_quotient_mk'.continuous_iff.2
    (continuous_quotient_mk'.comp (continuous_const_smul g))

variable [ContinuousConstSMul (G ⧸ H) X]

omit [TopologicalSpace G] in
/-- **The orbit space `(X × E)/G` as an associated bundle**: `[x, e] ↦ [H e, x]` is a homeomorphism
`(X × E)/G ≅ (E/H) ×_{G/H} X`. -/
theorem exists_quotientProdHomeomorph :
    ∃ e : QuotientProdOrbit H X E ≃ₜ BalancedProduct (G ⧸ H) (orbitRel.Quotient H E) X,
      ∀ x y, e (quotientProdMk H (x, y)) = BalancedProduct.mk (G ⧸ H) (Quotient.mk _ y) x := by
  let := quotientProdAction H X E
  have := continuousConstSMul_orbitQuotient (H := H) (E := E)
  let f : X × E → BalancedProduct (G ⧸ H) (orbitRel.Quotient H E) X :=
    fun z => BalancedProduct.mk (G ⧸ H) (Quotient.mk _ z.2) z.1
  have hf : IsQuotientMap f := by
    have h1 : IsOpenQuotientMap fun z : X × E =>
        ((Quotient.mk (orbitRel H E) z.2, z.1) : orbitRel.Quotient H E × X) :=
      ((isOpenQuotientMap_quotientMk (Γ := H) (T := E)).prodMap IsOpenQuotientMap.id).comp
        (Homeomorph.prodComm X E).isOpenQuotientMap
    exact (isOpenQuotientMap_balancedProduct_mk (G := G ⧸ H) (X := orbitRel.Quotient H E)
      (Y := X)).isQuotientMap.comp h1.isQuotientMap
  refine ⟨orbitHomeomorphOfIsQuotientMap (G := G) hf (fun g z => ?_) fun z z' hz => ?_,
    fun _ _ => rfl⟩
  · exact Quotient.sound ⟨(g : G ⧸ H), rfl⟩
  · obtain ⟨q, h1, h2⟩ := BalancedProduct.mk_eq_mk_iff.1 hz
    induction q using QuotientGroup.induction_on with | H g =>
    obtain ⟨h, hh⟩ := Quotient.exact h1
    have hh' : (h : G) • z.2 = g • z'.2 := hh
    refine ⟨g⁻¹ * h, Prod.ext ?_ ?_⟩
    · change ((g⁻¹ * h : G) : G ⧸ H) • z.1 = z'.1
      have : ((g⁻¹ * h : G) : G ⧸ H) = ((g : G) : G ⧸ H)⁻¹ :=
        QuotientGroup.mk_mul_of_mem _ h.2
      rw [this, inv_smul_eq_iff]
      exact h2.symm
    · change (g⁻¹ * h : G) • z.2 = z'.2
      rw [mul_smul, hh', inv_smul_smul]

end Action

section Bundle

variable [IsTopologicalGroup G] [ContinuousSMul G E] [ContinuousSMul (G ⧸ H) X]

omit [ContinuousSMul (G ⧸ H) X] in
/-- The action of `G/H` on `E/H` is continuous. -/
theorem continuousSMul_orbitQuotient : ContinuousSMul (G ⧸ H) (orbitRel.Quotient H E) := by
  refine ⟨((QuotientGroup.isOpenQuotientMap_mk (N := H)).prodMap
    (isOpenQuotientMap_quotientMk (Γ := H) (T := E))).isQuotientMap.continuous_iff.2 ?_⟩
  exact continuous_quotient_mk'.comp continuous_smul

/-- **`BG → B(G/H)` is a fibre bundle** (tom Dieck, *Transformation Groups*, (8.22), Exercise 12):
for a principal `G/H`-bundle `X → X/(G/H)` and a `G`-space `E`, the map `(X × E)/G → X/(G/H)` is a
fibre bundle with fibre `E/H` and structure group `G/H`, with the induced action of `G/H` on `E/H`,
read as a right action `f q = q⁻¹ f`. -/
theorem isStructureBundle_quotientProd
    (hX : HasEquivariantCharts (G ⧸ H) (Quotient.mk (orbitRel (G ⧸ H) X))) :
    ∃ Φ, IsStructureBundle (fun (f : orbitRel.Quotient H E) (q : G ⧸ H) => q⁻¹ • f)
      (quotientProdProj H X E) Φ := by
  have := continuousSMul_orbitQuotient (H := H) (E := E)
  obtain ⟨e, he⟩ := exists_quotientProdHomeomorph (H := H) (X := X) (E := E)
  refine ⟨_, (hX.isStructureBundle_balanced (F := orbitRel.Quotient H E)).congrTotal e fun z => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := quotientProdMk_surjective z
  rw [he, hX.proj_balancedProj_mk]
  rfl

/-- The inclusion `E/H → (X × E)/G`, `H y ↦ [x₀, y]`, of the fibre over the orbit of `x₀`. For
`X = E(G/H)` and `E = EG` this is the map `BH → BG`. -/
def quotientProdInclusion (H : Subgroup G) [H.Normal] {X : Type*} (E : Type*)
    [MulAction (G ⧸ H) X] [MulAction G E] (x₀ : X) :
    orbitRel.Quotient H E → QuotientProdOrbit H X E :=
  Quotient.lift (fun y => quotientProdMk H (x₀, y)) (by
    rintro _ y ⟨h, rfl⟩
    refine quotientProdMk_eq_iff.2 ⟨h, ?_, rfl⟩
    rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2, one_smul])

omit [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace E] [IsTopologicalGroup G]
  [ContinuousSMul G E] [ContinuousSMul (G ⧸ H) X] in
/-- The image of the inclusion is the fibre of `(X × E)/G → X/(G/H)` over the orbit of `x₀`. -/
theorem range_quotientProdInclusion (x₀ : X) :
    range (quotientProdInclusion H E x₀) = quotientProdProj H X E ⁻¹' {Quotient.mk _ x₀} := by
  ext z
  constructor
  · rintro ⟨⟨y⟩, rfl⟩
    rfl
  · intro hz
    obtain ⟨⟨x, y⟩, rfl⟩ := quotientProdMk_surjective z
    obtain ⟨q, hq⟩ := Quotient.exact hz
    induction q using QuotientGroup.induction_on with | H g =>
    refine ⟨Quotient.mk _ (g⁻¹ • y), quotientProdMk_eq_iff.2 ⟨g⁻¹, ?_, rfl⟩⟩
    exact inv_smul_eq_iff.2 hq.symm

/-- The inclusion of the fibre `E/H` is a topological embedding. -/
theorem isEmbedding_quotientProdInclusion
    (hX : HasEquivariantCharts (G ⧸ H) (Quotient.mk (orbitRel (G ⧸ H) X))) (x₀ : X) :
    IsEmbedding (quotientProdInclusion H E x₀) := by
  have := continuousSMul_orbitQuotient (H := H) (E := E)
  obtain ⟨e, he⟩ := exists_quotientProdHomeomorph (H := H) (X := X) (E := E)
  obtain ⟨φ, hφ, hx⟩ := hX.exists_chart (Quotient.mk _ x₀)
  let u : φ.base := ⟨_, hx⟩
  obtain ⟨q, hq⟩ := hX.exists_smul_eq (φ.proj_apply (1, u))
  let ψ := hX.balancedChart (F := orbitRel.Quotient H E) φ hφ
  have h1 : IsEmbedding fun f : orbitRel.Quotient H E => ψ (f, u) :=
    IsEmbedding.subtypeVal.comp (ψ.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft u))
  have h2 : e ∘ quotientProdInclusion H E x₀ = (fun f => ψ (f, u)) ∘ (Homeomorph.smul q⁻¹) := by
    funext z
    induction z using Quotient.inductionOn with | h y =>
    change e (quotientProdMk H (x₀, y)) = BalancedProduct.mk (G ⧸ H) (q⁻¹ • _) (φ (1, u))
    rw [he, ← balancedProduct_mk_smul_right, hq]
  have h3 : IsEmbedding (e ∘ quotientProdInclusion H E x₀) :=
    h2 ▸ h1.comp (Homeomorph.smul q⁻¹).isEmbedding
  exact e.isEmbedding.of_comp_iff.1 h3

end Bundle

end TopComb
