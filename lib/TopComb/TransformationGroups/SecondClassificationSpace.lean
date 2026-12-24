module

public import TopComb.TransformationGroups.SecondClassificationProper

/-!
# The `G`-spaces `Y(ρ, (Q, f))`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(pp. 254–255). Let `G` be a compact Lie group, `H ⊆ K` closed subgroups, `π : G/H → G/K` the
canonical projection, `N = N(H)/H` and `S ⊆ N` the image of `N(H) ∩ N(K)`. Let `X` be a space with
a collar `c : B × [0, 2] → X` of its boundary, `X₁ = X - c(B × [0, 1))` and `B₁ = c(B × {1})`.

For a principal `N`-bundle `P → X₁` (the regular bundle `ρ = G/H ×_N P`), a principal `S`-bundle
`Q → B` and an `S`-reduction `f : Q → P|B₁` of `P|B₁ → B₁ ≅ B`, the `G`-space `Y(ρ, (Q, f))` over
`X` is `W(ρ, σ, ψ)` for the singular bundle `σ = G/K ×_S Q` over `B` and the equivariant map
`ψ = (π ×_S Q) ∘ f'⁻¹ : G/H ×_N P|B₁ → G/K ×_S Q`, `f' : G/H ×_S Q ≅ G/H ×_N P|B₁` the
homeomorphism induced by `f` (`TopComb.secondClassSpace`, `TopComb.secondClassSpaceOver`).

* `TopComb.bundleRestrict`, `TopComb.hasEquivariantCharts_bundleRestrict`: the restriction
  `P|j(B')` of a principal bundle along an embedding `j : B' → B`, a principal bundle over `B'`.
* `TopComb.balancedSpaceOver`: `G/J ×_L R` is a `G`-space over `R/L` with orbit type `G/J`, for a
  principal `L`-bundle `R` and a free action of `L` on `G/J` commuting with `G`.
* `TopComb.secondClassPsi_mk`: `ψ[gH, n f(q)] = [π(n⁻¹ gH), q]`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification TopComb.CompactOpenHomeomorph

namespace TopComb

open MappingCylinder

/-! ### Restriction of a principal bundle along an embedding -/

section Restrict

variable {K : Type*} [Group K] [TopologicalSpace K]
  {X B B' : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace B'] [MulAction K X]
  {p : X → B} (h : HasEquivariantCharts K p) (j : B' → B)

/-- **The restriction `X|j(B')`** of a principal bundle `p : X → B` to the image of `j : B' → B`:
the invariant subspace `p⁻¹(j(B'))`. -/
def bundleRestrict : SubMulAction K X where
  carrier := p ⁻¹' range j
  smul_mem' k x hx := by
    rw [mem_preimage, h.proj_smul]
    exact hx

omit [TopologicalSpace B'] in
theorem mem_bundleRestrict {x : X} : x ∈ bundleRestrict h j ↔ p x ∈ range j :=
  Iff.rfl

variable {j} (hj : IsEmbedding j)

/-- The projection `X|j(B') → B'`. -/
def bundleRestrictProj (x : bundleRestrict h j) : B' :=
  hj.toHomeomorph.symm ⟨p x, x.2⟩

theorem apply_bundleRestrictProj (x : bundleRestrict h j) : j (bundleRestrictProj h hj x) = p x :=
  congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨p x, x.2⟩)

theorem bundleRestrictProj_eq_iff {x : bundleRestrict h j} {b : B'} :
    bundleRestrictProj h hj x = b ↔ p x = j b := by
  rw [← apply_bundleRestrictProj h hj x]
  exact hj.injective.eq_iff.symm

theorem continuous_bundleRestrictProj : Continuous (bundleRestrictProj h hj) :=
  hj.toHomeomorph.symm.continuous.comp
    ((h.continuous_proj.comp continuous_subtype_val).subtype_mk _)

/-- **Restrictions of principal bundles.** For a principal `K`-bundle `p : X → B` and an
embedding `j : B' → B`, the restriction `X|j(B') → B'` is a principal `K`-bundle. -/
theorem hasEquivariantCharts_bundleRestrict [IsTopologicalGroup K] :
    HasEquivariantCharts K (bundleRestrictProj h hj) := by
  have := h.continuousSMul
  have : ContinuousSMul K (bundleRestrict h j) :=
    ⟨(continuous_smul.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hpp : ∀ x y : bundleRestrict h j,
      bundleRestrictProj h hj x = bundleRestrictProj h hj y → p x = p y := fun x y hxy => by
    rw [← apply_bundleRestrictProj h hj x, ← apply_bundleRestrictProj h hj y, hxy]
  have hfree : ∀ (k : K) (x : bundleRestrict h j), k • x = x → k = 1 := fun k x hkx =>
    h.eq_one_of_smul_eq (congrArg Subtype.val hkx)
  refine hasEquivariantCharts_of_localSection (continuous_bundleRestrictProj h hj)
    (fun k x => ?_) (fun x y hxy => ?_) hfree ?_ (fun b => ?_)
  · rw [bundleRestrictProj_eq_iff, apply_bundleRestrictProj h hj]
    exact h.proj_smul k x
  · obtain ⟨k, hk⟩ := h.exists_smul_eq (hpp x y hxy)
    exact ⟨k, Subtype.ext hk⟩
  · let ι : translationDomain K (bundleRestrict h j) → translationDomain K X := fun z =>
      ⟨((z.1.1 : X), (z.1.2 : X)), by
        obtain ⟨k, hk⟩ := z.2
        exact ⟨k, congrArg Subtype.val hk⟩⟩
    have hι : Continuous ι :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    have heq : translationFunction (G := K) (E := bundleRestrict h j) =
        translationFunction ∘ ι := funext fun z =>
      (translationFunction_eq (fun k x hkx => h.eq_one_of_smul_eq hkx)
        (congrArg Subtype.val (translationFunction_smul z))).symm
    rw [heq]
    exact h.continuous_translationFunction.comp hι
  · obtain ⟨φ, -, hb⟩ := h.exists_chart (j b)
    refine ⟨j ⁻¹' φ.base, φ.isOpen_base.preimage hj.continuous, hb,
      fun u => ⟨φ (1, ⟨j u, u.2⟩), by
        rw [mem_bundleRestrict, φ.proj_apply]
        exact ⟨u, rfl⟩⟩, ?_, fun u => ?_⟩
    · exact (φ.continuous_apply.comp (continuous_const.prodMk
        ((hj.continuous.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
    · rw [bundleRestrictProj_eq_iff]
      exact φ.proj_apply _

end Restrict

/-! ### The `G`-space `G/J ×_L R` over `R/L` -/

section BalancedSpaceOver

attribute [local instance] balancedProductSMulLeft

variable {G : Type*} [Group G] [TopologicalSpace G] {J : Subgroup G}
  {L : Type*} [Group L] [TopologicalSpace L] [MulAction L (G ⧸ J)] [SMulCommClass G L (G ⧸ J)]
  {R Z : Type*} [TopologicalSpace R] [TopologicalSpace Z] [MulAction L R] {pR : R → Z}
  (hR : HasEquivariantCharts L pR)

include hR

omit [TopologicalSpace G] in
theorem balancedProj_smul (g : G) (z : BalancedProduct L (G ⧸ J) R) :
    balancedProj L (G ⧸ J) pR (g • z) = balancedProj L (G ⧸ J) pR z := by
  induction z using Quotient.inductionOn with
  | h z =>
  change balancedProj L (G ⧸ J) pR (BalancedProduct.mk L (g • z.1) z.2) =
    balancedProj L (G ⧸ J) pR (BalancedProduct.mk L z.1 z.2)
  rw [hR.proj_balancedProj_mk, hR.proj_balancedProj_mk]

omit [TopologicalSpace G] in
theorem exists_smul_eq_of_balancedProj_eq {z z' : BalancedProduct L (G ⧸ J) R}
    (h : balancedProj L (G ⧸ J) pR z = balancedProj L (G ⧸ J) pR z') : ∃ g : G, g • z = z' := by
  induction z using Quotient.inductionOn with
  | h z =>
  induction z' using Quotient.inductionOn with
  | h z' =>
  obtain ⟨a, r⟩ := z
  obtain ⟨a', r'⟩ := z'
  change balancedProj L (G ⧸ J) pR (BalancedProduct.mk L a r) =
    balancedProj L (G ⧸ J) pR (BalancedProduct.mk L a' r') at h
  rw [hR.proj_balancedProj_mk, hR.proj_balancedProj_mk] at h
  obtain ⟨l, rfl⟩ := hR.exists_smul_eq h
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a (l⁻¹ • a')
  refine ⟨g, ?_⟩
  change BalancedProduct.mk L (g • a) r = BalancedProduct.mk L a' (l • r)
  rw [hg, balancedProduct_mk_smul_right]

omit [TopologicalSpace G] in
/-- The isotropy group of `[eJ, r]` is `J`: `L` acts freely on `R`. -/
theorem stabilizer_balancedProduct_mk_one (r : R) :
    stabilizer G (BalancedProduct.mk L ((1 : G) : G ⧸ J) r) = J := by
  ext g
  have hJ : g ∈ J ↔ g • ((1 : G) : G ⧸ J) = ((1 : G) : G ⧸ J) := by
    rw [← mem_stabilizer_iff, MulAction.stabilizer_quotient J]
  rw [mem_stabilizer_iff, hJ]
  constructor
  · intro h
    exact hR.eq_of_mk_eq h
  · intro h
    change BalancedProduct.mk L (g • ((1 : G) : G ⧸ J)) r = _
    rw [h]

omit [TopologicalSpace G] in
/-- All orbits of `G/J ×_L R` have type `G/J`. -/
theorem orbitTypeOf_balancedProduct_eq_mk (z : BalancedProduct L (G ⧸ J) R) :
    orbitTypeOf G z = OrbitType.mk J := by
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨a, r⟩ := z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  have : (Quotient.mk _ ((g : G ⧸ J), r) : BalancedProduct L (G ⧸ J) R) =
      g • BalancedProduct.mk L ((1 : G) : G ⧸ J) r := by
    change _ = BalancedProduct.mk L (g • ((1 : G) : G ⧸ J)) r
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  rw [this, orbitTypeOf_smul, orbitTypeOf, stabilizer_balancedProduct_mk_one hR]

variable [IsTopologicalGroup L] [ContinuousConstSMul L (G ⧸ J)]

omit [SMulCommClass G L (G ⧸ J)] in
theorem isQuotientMap_balancedProj : IsQuotientMap (balancedProj L (G ⧸ J) pR) := by
  have := hR.continuousSMul
  have hc : Continuous (balancedProj L (G ⧸ J) pR) :=
    TopComb.continuous_balancedProj hR.proj_smul hR.continuous_proj
  refine IsQuotientMap.of_comp continuous_quotient_mk' hc ?_
  change IsQuotientMap (balancedProj L (G ⧸ J) pR ∘ Quotient.mk (orbitRel L ((G ⧸ J) × R)))
  rw [balancedProj_comp_mk hR.proj_smul]
  have hq := hR.isOpenQuotientMap
  have hs : IsOpenQuotientMap (Prod.snd : (G ⧸ J) × R → R) :=
    ⟨Prod.snd_surjective, continuous_snd, isOpenMap_snd⟩
  exact (hq.comp hs).isQuotientMap

/-- The homeomorphism `(G/J ×_L R)/G ≅ Z` induced by `[a, r] ↦ p_R(r)`. -/
def balancedOrbitHomeomorph : orbitRel.Quotient G (BalancedProduct L (G ⧸ J) R) ≃ₜ Z :=
  orbitHomeomorphOfIsQuotientMap (isQuotientMap_balancedProj hR) (balancedProj_smul hR)
    fun _ _ h => exists_smul_eq_of_balancedProj_eq hR h

/-- **The `G`-space `G/J ×_L R` over `Z`** (Bredon, *Introduction to Compact Transformation
Groups*, Section II.5 and p. 254). For a principal `L`-bundle `p_R : R → Z` and an action of `L`
on `G/J` commuting with `G`, `G/J ×_L R` is a `G`-space over `Z` with all orbits of type `G/J`,
the class `[a, r]` lying over `p_R(r)`. -/
def balancedSpaceOver (ω : Z → OrbitType G) (hω : ∀ z, ω z = OrbitType.mk J) :
    SpaceOver ω (BalancedProduct L (G ⧸ J) R) where
  homeo := balancedOrbitHomeomorph hR
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h z => rw [hω, orbitStructure_mk, orbitTypeOf_balancedProduct_eq_mk hR]

theorem balancedSpaceOver_proj (ω : Z → OrbitType G) (hω : ∀ z, ω z = OrbitType.mk J)
    (a : G ⧸ J) (r : R) :
    (balancedSpaceOver hR ω hω).proj (BalancedProduct.mk L a r) = pR r :=
  hR.proj_balancedProj_mk a r

omit hR in
omit [IsTopologicalGroup L] [TopologicalSpace L] [ContinuousConstSMul L (G ⧸ J)] in
theorem continuousConstSMul_balancedProduct [IsTopologicalGroup G] :
    ContinuousConstSMul G (BalancedProduct L (G ⧸ J) R) :=
  ⟨fun g => ((continuous_const_smul g).prodMap continuous_id).quotient_map' _⟩

end BalancedSpaceOver

namespace SecondClassification

attribute [scoped instance] continuousConstSMul_balancedProduct

end SecondClassification

/-! ### The top `B₁` of the collar -/

theorem BoundaryCollar.isEmbedding_top {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (c : BoundaryCollar B X) : IsEmbedding c.top :=
  IsEmbedding.of_comp c.top.continuous continuous_subtype_val
    (c.isEmbedding_onI.comp (isEmbedding_prodMkLeft (1 : I)))

theorem BoundaryCollar.coe_top_apply {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (c : BoundaryCollar B X) (b : B) : (c.top b : X) = c.onI (b, 1) :=
  rfl

/-! ### The space `Y(ρ, (Q, f))` -/

section Second

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)

/-- **The restriction `P|B₁`** of a principal `N`-bundle `P → X₁` to the top
`B₁ = c(B × {1})` of the collar. -/
abbrev regularTop : SubMulAction (NormalizerQuotient H) P :=
  bundleRestrict hP c.top

/-- The projection `P|B₁ → B` (through `B ≅ B₁`, `b ↦ c(b, 1)`). -/
def regularTopProj : regularTop c hP → B :=
  bundleRestrictProj hP c.isEmbedding_top

omit [IsTopologicalGroup G] in
theorem coe_pP_regularTop (p : regularTop c hP) :
    (pP p : X) = c.onI (regularTopProj c hP p, 1) := by
  rw [← c.coe_top_apply, regularTopProj, apply_bundleRestrictProj hP c.isEmbedding_top]

theorem hasEquivariantCharts_regularTop :
    HasEquivariantCharts (NormalizerQuotient H) (regularTopProj c hP) :=
  hasEquivariantCharts_bundleRestrict hP c.isEmbedding_top

/-- **The regular bundle `ρ = G/H ×_N P`** over `X₁ = X - c(B × [0, 1))` (Bredon, *Introduction to
Compact Transformation Groups*, p. 254). -/
def regularSpaceOver (hτH : ∀ x : c.regular, τ x = OrbitType.mk H) :
    SpaceOver (fun x : c.regular => τ x) (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
  balancedSpaceOver hP _ hτH

theorem regularSpaceOver_proj (hτH : ∀ x : c.regular, τ x = OrbitType.mk H) (a : G ⧸ H) (p : P) :
    (regularSpaceOver c hP hτH).proj (BalancedProduct.mk _ a p) = pP p :=
  balancedSpaceOver_proj hP _ hτH a p

theorem mem_topPart_regularSpaceOver_iff (hτH : ∀ x : c.regular, τ x = OrbitType.mk H)
    (a : G ⧸ H) (p : P) :
    BalancedProduct.mk _ a p ∈ topPart c (regularSpaceOver c hP hτH) ↔ p ∈ regularTop c hP := by
  change (∃ b, c.onI (b, 1) = _) ↔ pP p ∈ range c.top
  rw [regularSpaceOver_proj]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩

/-- The map `G/H ×_N P|B₁ → E(ρ|B₁)`, `[a, p] ↦ [a, p]`. -/
def regularTopMap (hτH : ∀ x : c.regular, τ x = OrbitType.mk H) :
    BalancedProduct (NormalizerQuotient H) (G ⧸ H) (regularTop c hP) →
      topPart c (regularSpaceOver c hP hτH) :=
  Quotient.lift (fun z => ⟨BalancedProduct.mk _ z.1 (z.2 : P),
      (mem_topPart_regularSpaceOver_iff c hP hτH _ _).2 z.2.2⟩) fun z z' h => by
    obtain ⟨n, rfl⟩ := h
    exact Subtype.ext (Quotient.sound ⟨n, rfl⟩)

theorem regularTopMap_mk (hτH : ∀ x : c.regular, τ x = OrbitType.mk H) (a : G ⧸ H)
    (p : regularTop c hP) :
    (regularTopMap c hP hτH (BalancedProduct.mk _ a p)).1 =
      BalancedProduct.mk _ a (p : P) :=
  rfl

/-- **`E(ρ|B₁) ≅ G/H ×_N P|B₁`**: the part of `G/H ×_N P` over `B₁` is the bundle associated with
`P|B₁`. -/
def regularTopHomeomorph (hτH : ∀ x : c.regular, τ x = OrbitType.mk H) :
    BalancedProduct (NormalizerQuotient H) (G ⧸ H) (regularTop c hP) ≃ₜ
      topPart c (regularSpaceOver c hP hτH) := by
  have := hP.continuousSMul
  let T := topPart c (regularSpaceOver c hP hτH)
  let q : (G ⧸ H) × regularTop c hP → T := fun z =>
    ⟨BalancedProduct.mk _ z.1 (z.2 : P), (mem_topPart_regularSpaceOver_iff c hP hτH _ _).2 z.2.2⟩
  have hqc : Continuous q := (continuous_quotient_mk'.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hind : IsInducing (Prod.map id Subtype.val : (G ⧸ H) × regularTop c hP → (G ⧸ H) × P) :=
    IsInducing.id.prodMap IsInducing.subtypeVal
  have hqo : IsOpenMap q := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := hind.isOpen_iff.1 hU
    have : q '' (Prod.map id Subtype.val ⁻¹' V) =
        Subtype.val ⁻¹' (Quotient.mk (orbitRel (NormalizerQuotient H) ((G ⧸ H) × P)) '' V) := by
      ext ⟨e, he⟩
      constructor
      · rintro ⟨⟨a, p⟩, hV', hq⟩
        exact ⟨(a, (p : P)), hV', congrArg Subtype.val hq⟩
      · rintro ⟨⟨a, p⟩, hV', rfl⟩
        exact ⟨(a, ⟨p, (mem_topPart_regularSpaceOver_iff c hP hτH a p).1 he⟩), hV', rfl⟩
    rw [this]
    exact (isOpenQuotientMap_balancedProduct_mk.isOpenMap _ hV).preimage continuous_subtype_val
  have hqs : Surjective q := by
    rintro ⟨e, he⟩
    induction e using Quotient.inductionOn with
    | h z =>
    obtain ⟨a, p⟩ := z
    exact ⟨(a, ⟨p, (mem_topPart_regularSpaceOver_iff c hP hτH a p).1 he⟩), rfl⟩
  refine homeomorphOfIsQuotientMap (hqo.isQuotientMap hqc hqs) (a := regularTopMap c hP hτH)
    (continuous_quot_lift _ hqc) (b := Quotient.mk _) continuous_quotient_mk' (fun y y' h => ?_)
    (fun y => rfl) fun x => ?_
  · obtain ⟨n, hn⟩ := Quotient.exact (congrArg Subtype.val h)
    have h1 : n • y'.1 = y.1 := congrArg Prod.fst hn
    have h2 : n • (y'.2 : P) = y.2 := congrArg Prod.snd hn
    exact Quotient.sound ⟨n, Prod.ext h1 (Subtype.ext h2)⟩
  · induction x using Quotient.inductionOn with
    | h z => exact ⟨z, rfl, rfl⟩

theorem regularTopHomeomorph_mk (hτH : ∀ x : c.regular, τ x = OrbitType.mk H) (a : G ⧸ H)
    (p : regularTop c hP) :
    (regularTopHomeomorph c hP hτH (BalancedProduct.mk _ a p)).1 =
      BalancedProduct.mk _ a (p : P) :=
  rfl

/-! #### Orbit types -/

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem orbitType_regular_of_forall_ne (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (x : c.regular) : τ x = OrbitType.mk H := by
  refine hτH x fun b hb => ?_
  have hx := x.2
  rw [hb, c.onI_mem_regular_iff] at hx
  exact zero_ne_one hx

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem orbitType_segment_of_forall_ne
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H) (b : B) (t : I) (ht : 0 < t) :
    τ (c.onI (b, t)) = τ (c.onI (b, 1)) := by
  have hne : ∀ t : I, t ≠ 0 → ∀ b', c.onI (b, t) ≠ c.onI (b', 0) := fun t ht b' h =>
    ht (congrArg Prod.snd (c.injective_onI h))
  rw [hτH _ (hne t ht.ne'), hτH _ (hne 1 one_ne_zero)]

/-! #### The singular bundle and the map `ψ` -/

variable {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)

/-- **The singular bundle `σ = G/K ×_S Q`** over `B` (Bredon, *Introduction to Compact
Transformation Groups*, p. 255). -/
def singularSpaceOver [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hQ : HasEquivariantCharts (normalizerInfQuotient hHK) pQ)
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K) :
    SpaceOver (fun b => τ (c.onI (b, 0))) (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) :=
  have := continuousSMul_normalizerInfQuotient_target hHK hH hK hG
  balancedSpaceOver hQ _ hτK

theorem singularSpaceOver_proj [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hQ : HasEquivariantCharts (normalizerInfQuotient hHK) pQ)
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K) (a : G ⧸ K) (q : Q) :
    (singularSpaceOver hHK c hG hH hK hQ hτK).proj (BalancedProduct.mk _ a q) = pQ q :=
  hQ.proj_balancedProj_mk a q

/-- **The homeomorphism `f' : G/H ×_S Q ≅ G/H ×_N P|B₁`**, `[a, q] ↦ [a, f(q)]`, induced by the
reduction `f`. -/
def secondClassReductionHomeomorph :
    BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q ≃ₜ
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) (regularTop c hP) :=
  reductionBalancedHomeomorph (hasEquivariantCharts_regularTop c hP) hf

theorem secondClassReductionHomeomorph_mk (a : G ⧸ H) (q : Q) :
    secondClassReductionHomeomorph hHK c hP hf (BalancedProduct.mk _ a q) =
      BalancedProduct.mk _ a (f q) :=
  rfl

/-- **The map `ψ = (π ×_S Q) ∘ f'⁻¹ : E(ρ|B₁) → G/K ×_S Q`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 255), with `E(ρ|B₁) ≅ G/H ×_N P|B₁`. -/
def secondClassPsi (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H) :
    EquivariantMap G (topPart c (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)))
      (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) where
  toFun z := balancedProductMapLeft Q (X₀ := G ⧸ H) (Y₀ := G ⧸ K)
      (f := (cosetProjection hHK).toContinuousMap) (cosetProjection_normalizerInfQuotient_smul hHK)
      ((secondClassReductionHomeomorph hHK c hP hf).symm
        ((regularTopHomeomorph c hP (orbitType_regular_of_forall_ne c hτH)).symm z))
  continuous_toFun := (balancedProductMapLeft _ _).continuous.comp
    ((secondClassReductionHomeomorph hHK c hP hf).symm.continuous.comp
      (regularTopHomeomorph c hP _).symm.continuous)
  map_smul' g z := by
    obtain ⟨w, rfl⟩ := ((secondClassReductionHomeomorph hHK c hP hf).trans
      (regularTopHomeomorph c hP (orbitType_regular_of_forall_ne c hτH))).surjective z
    induction w using Quotient.inductionOn with
    | h w =>
    obtain ⟨a, q⟩ := w
    have hg : g • (regularTopHomeomorph c hP (orbitType_regular_of_forall_ne c hτH))
        (secondClassReductionHomeomorph hHK c hP hf (BalancedProduct.mk _ a q)) =
        (regularTopHomeomorph c hP _)
          (secondClassReductionHomeomorph hHK c hP hf (BalancedProduct.mk _ (g • a) q)) :=
      Subtype.ext rfl
    rw [Homeomorph.trans_apply, hg]
    simp only [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
    change BalancedProduct.mk _ (cosetProjection hHK (g • a)) q =
      BalancedProduct.mk _ (g • cosetProjection hHK a) q
    rw [(cosetProjection hHK).map_smul]

theorem secondClassPsi_apply (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (a : G ⧸ H) (q : Q) :
    secondClassPsi hHK c hP hf hτH ((regularTopHomeomorph c hP _)
      (secondClassReductionHomeomorph hHK c hP hf (BalancedProduct.mk _ a q))) =
      BalancedProduct.mk _ (cosetProjection hHK a) q := by
  show balancedProductMapLeft Q (X₀ := G ⧸ H) (Y₀ := G ⧸ K)
      (f := (cosetProjection hHK).toContinuousMap) (cosetProjection_normalizerInfQuotient_smul hHK)
      ((secondClassReductionHomeomorph hHK c hP hf).symm ((regularTopHomeomorph c hP _).symm
        ((regularTopHomeomorph c hP _)
          (secondClassReductionHomeomorph hHK c hP hf (BalancedProduct.mk _ a q))))) = _
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rfl

/-- **`ψ[gH, n f(q)] = [π(n⁻¹ gH), q]`**: the formula of the map `ψ` on `E(ρ|B₁)`. -/
theorem secondClassPsi_mk (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (a : G ⧸ H) (n : NormalizerQuotient H) (q : Q) :
    secondClassPsi hHK c hP hf hτH ((regularTopHomeomorph c hP _)
      (BalancedProduct.mk _ a (n • f q))) =
      BalancedProduct.mk _ (cosetProjection hHK (n⁻¹ • a)) q := by
  rw [balancedProduct_mk_smul_right]
  exact secondClassPsi_apply hHK c hP hf hτH _ q

theorem secondClassPsi_proj [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
    (a : topPart c (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH))) :
    c.onI ((singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK).proj
      (secondClassPsi hHK c hP hf hτH a), 1) =
      (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)).proj a := by
  obtain ⟨w, rfl⟩ := ((secondClassReductionHomeomorph hHK c hP hf).trans
    (regularTopHomeomorph c hP (orbitType_regular_of_forall_ne c hτH))).surjective a
  induction w using Quotient.inductionOn with
  | h w =>
  obtain ⟨x, q⟩ := w
  rw [Homeomorph.trans_apply]
  erw [secondClassPsi_apply, singularSpaceOver_proj]
  change c.onI (pQ q, 1) = ((regularSpaceOver c hP _).proj (BalancedProduct.mk _ x (f q : P)) : X)
  rw [regularSpaceOver_proj, coe_pP_regularTop, hf.proj_apply]

/-! #### The space `Y(ρ, (Q, f))` -/

/-- **The space `Y(ρ, (Q, f)) = W(ρ, σ, ψ)`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 255): the mapping cylinder of `ψ : E(ρ|B₁) → G/K ×_S Q` attached to `G/H ×_N P` along
`E(ρ|B₁)`. -/
abbrev secondClassSpace (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H) : Type _ :=
  GlueSpace c (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH))
    (secondClassPsi hHK c hP hf hτH)

/-- **`Y(ρ, (Q, f))` is a `G`-space over `X`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 255), with orbit types `G/K` over the boundary `c(B × {0})` and `G/H` elsewhere. -/
def secondClassSpaceOver [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H) :
    SpaceOver τ (secondClassSpace hHK c hP hf hτH) :=
  glueSpaceOver (s₀ := singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK)
    (secondClassPsi_proj hHK c hP hf hG hH hK hτK hτH) (orbitType_segment_of_forall_ne c hτH)

end Second

end TopComb
