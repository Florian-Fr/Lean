module

public import TopComb.TransformationGroups.SecondClassificationTube
public import TopComb.TransformationGroups.NumerableCharts
public import TopComb.TransformationGroups.StructureReductionHomogeneous

/-!
# Sections of `η|B₁`, the group `Φ₀` and maps of pairs

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Sections V.6
and V.7 (pp. 254–263). For a principal `T`-bundle `Y → B` and a subgroup `S ⊆ T`, the reductions
of `Y` to `S` correspond to the sections of `η = (T ⧸ S) ×_T Y` (Theorem V.3.1; `S\T` is read as
`T ⧸ S` through inverses). This file encodes the objects of Theorems V.6.1, V.7.1 and Corollary
V.7.3:

* `TopComb.ReductionSections S pY`, `TopComb.SectionClasses S pY`: the sections of
  `(T ⧸ S) ×_T Y → B` and their classes modulo homotopy through sections (`π₀Γ(η)`).
* `TopComb.bundleAutGroup T pY`: the `T`-automorphisms of `Y` over `B`; they act on the sections by
  `[tS, y] ↦ [tS, φ(y)]` (`TopComb.sectionAction`) and on their classes
  (`TopComb.sectionClassAction`), the right translation of the book written as a left action. For
  a principal `N`-bundle `P → X₁`, `TopComb.regularTopAutHom` restricts the automorphisms of `P` to
  `P|B₁`: its range is the group `Φ₀` of Theorem V.6.1 (`TopComb.secondClassPhi0`), and
  `TopComb.SecondClassInvariants` is the set `π₀Γ(η|B₁)/Φ₀`.
* `TopComb.PairClasses X A Y S`: maps of pairs `(X, A) → (Y, S)` modulo homotopies of pairs
  (`[X, B; N, S]` of Corollary V.7.3).
* `TopComb.HasEquivariantCharts.exists_section_of_contractibleSpace`: a principal bundle over a
  contractible paracompact Hausdorff space has a section, hence is trivial
  (`TopComb.HasEquivariantCharts.exists_trivialization_of_contractibleSpace`).
* `TopComb.exists_unique_reductionHomotopy`: Theorem V.3.2 with a parameter: equivariant
  homotopies `G/H ×_S X × I → G/H ×_N Y` over `B` come from unique `S`-homotopies `X × I → Y`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti

namespace TopComb

/-! ### Principal bundles over contractible spaces -/

section Contractible

variable {K P C : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [TopologicalSpace P]
  [MulAction K P] [TopologicalSpace C] [T2Space C] [ParacompactSpace C] {p : P → C}

/-- **Principal bundles over contractible spaces have sections.** A principal `K`-bundle
`p : P → C` over a contractible paracompact Hausdorff space has a section: lift a contraction of
`C` to an equivariant homotopy of `P`; its end `K₁` maps `P` into one fibre `K z₀`, and
`z ↦ τ(z₀, K₁ z)⁻¹ z` is constant on the fibres. -/
theorem HasEquivariantCharts.exists_section_of_contractibleSpace [ContractibleSpace C]
    (h : HasEquivariantCharts K p) : ∃ sec : C(C, P), ∀ c, p (sec c) = c := by
  have := h.continuousSMul
  obtain ⟨c₀, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic C).1 ‹_›
  obtain ⟨L, -, hLs, hLp⟩ := Dold.exists_equivariantLift_of_paracompact h
    ⟨fun z => F z, F.continuous⟩ fun c => F.apply_zero c
  obtain ⟨z₀, hz₀⟩ := h.surjective c₀
  have hL1 : ∀ z, p z₀ = p (L (1, z)) := fun z => by
    rw [hLp, hz₀]
    exact (F.apply_one _).symm
  let θ : P → K := fun z =>
    translationFunction (⟨(z₀, L (1, z)), h.exists_smul_eq (hL1 z)⟩ : translationDomain K P)
  have hθc : Continuous θ := h.continuous_translationFunction.comp
    ((continuous_const.prodMk
      (L.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _)
  have hfree : ∀ (k : K) (z : P), k • z = z → k = 1 := fun _ _ => h.eq_one_of_smul_eq
  have hθs : ∀ z, θ z • z₀ = L (1, z) := fun z => translationFunction_smul _
  have hθn : ∀ (n : K) z, θ (n • z) = n * θ z := fun n z =>
    translationFunction_eq hfree (show (n * θ z) • z₀ = L (1, n • z) by
      rw [mul_smul, hθs, hLs])
  let s : C(P, P) := ⟨fun z => (θ z)⁻¹ • z, (hθc.inv).smul continuous_id⟩
  have hs : FactorsThrough s p := fun z z' hzz => by
    obtain ⟨n, rfl⟩ := h.exists_smul_eq hzz
    change (θ z)⁻¹ • z = (θ (n • z))⁻¹ • n • z
    rw [hθn, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨h.isQuotientMap_proj.lift s hs, fun c => ?_⟩
  obtain ⟨z, rfl⟩ := h.surjective c
  have := ContinuousMap.congr_fun (h.isQuotientMap_proj.lift_comp s hs) z
  rw [ContinuousMap.comp_apply] at this
  exact (congrArg p this).trans (h.proj_smul _ z)

/-- **Principal bundles over contractible spaces are trivial.** A principal `K`-bundle
`p : P → C` over a contractible paracompact Hausdorff space is equivalent to `K × C`: there is a
homeomorphism `K × C ≅ P`, `(k, c) ↦ k sec(c)`, equivariant and over `C`. -/
theorem HasEquivariantCharts.exists_trivialization_of_contractibleSpace [ContractibleSpace C]
    (h : HasEquivariantCharts K p) :
    ∃ e : K × C ≃ₜ P, (∀ (k k' : K) c, e (k * k', c) = k • e (k', c)) ∧
      ∀ k c, p (e (k, c)) = c := by
  have := h.continuousSMul
  obtain ⟨sec, hsec⟩ := h.exists_section_of_contractibleSpace
  have hfree : ∀ (k : K) (z : P), k • z = z → k = 1 := fun _ _ => h.eq_one_of_smul_eq
  let θ : P → K := fun z =>
    translationFunction (⟨(sec (p z), z), h.exists_smul_eq (hsec (p z))⟩ : translationDomain K P)
  have hθc : Continuous θ := h.continuous_translationFunction.comp
    (((sec.continuous.comp h.continuous_proj).prodMk continuous_id).subtype_mk _)
  have hθs : ∀ z, θ z • sec (p z) = z := fun z => translationFunction_smul _
  refine ⟨{ toFun := fun q => q.1 • sec q.2
            invFun := fun z => (θ z, p z)
            left_inv := fun q => ?_
            right_inv := fun z => hθs z
            continuous_toFun := continuous_fst.smul (sec.continuous.comp continuous_snd)
            continuous_invFun := hθc.prodMk h.continuous_proj },
    fun k k' c => mul_smul k k' (sec c), fun k c => by
      change p (k • sec c) = c
      rw [h.proj_smul, hsec]⟩
  obtain ⟨k, c⟩ := q
  change (θ (k • sec c), p (k • sec c)) = (k, c)
  rw [h.proj_smul, hsec]
  refine Prod.ext (translationFunction_eq hfree ?_) rfl
  change k • sec (p (k • sec c)) = k • sec c
  rw [h.proj_smul, hsec]

end Contractible

/-! ### Maps of pairs -/

section Pairs

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (S : Set Y)

/-- **Maps of pairs** `f : (X, A) → (Y, S)`. -/
abbrev PairMap : Type _ :=
  {f : C(X, Y) // MapsTo f A S}

/-- **Homotopy of pairs**: a homotopy `f_t` with `f_t(A) ⊆ S` for all `t`. -/
def pairSetoid : Setoid (PairMap X Y A S) where
  r f g := ContinuousMap.HomotopicWith f.1 g.1 fun h => MapsTo h A S
  iseqv := ⟨fun f => ContinuousMap.HomotopicWith.refl f.1 f.2, fun h => h.symm,
    fun h h' => h.trans h'⟩

/-- **The set `[X, A; Y, S]`** of maps of pairs `(X, A) → (Y, S)` modulo homotopies of pairs
(Bredon, *Introduction to Compact Transformation Groups*, Corollary V.7.3 (p. 263): `[X, B; N, S]`).
-/
abbrev PairClasses : Type _ :=
  Quotient (pairSetoid X Y A S)

end Pairs

/-! ### Sections of `η = (T ⧸ S) ×_T Y` and the automorphisms of `Y` -/

section Sections

variable {T : Type*} [Group T] [TopologicalSpace T] (S : Subgroup T) {Y B : Type*}
  [TopologicalSpace Y] [TopologicalSpace B] [MulAction T Y] (pY : Y → B)

/-- **The sections of `η = (T ⧸ S) ×_T Y → B`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.3.1 (p. 234)). -/
abbrev ReductionSections : Type _ :=
  {s : C(B, BalancedProduct T (T ⧸ S) Y) // ∀ b, balancedProj T (T ⧸ S) pY (s b) = b}

/-- Homotopy through sections. -/
def sectionSetoid : Setoid (ReductionSections S pY) where
  r s s' := ContinuousMap.HomotopicWith s.1 s'.1 fun g => ∀ b, balancedProj T (T ⧸ S) pY (g b) = b
  iseqv := ⟨fun s => ContinuousMap.HomotopicWith.refl s.1 s.2, fun h => h.symm,
    fun h h' => h.trans h'⟩

/-- **`π₀Γ(η)`**: the sections of `η = (T ⧸ S) ×_T Y → B` modulo homotopy through sections
(Bredon, *Introduction to Compact Transformation Groups*, Theorem V.6.1 (p. 257)). -/
abbrev SectionClasses : Type _ :=
  Quotient (sectionSetoid S pY)

variable (T)

/-- **The automorphisms of a principal bundle**: the `T`-equivariant homeomorphisms of `Y` over
`B`. -/
def bundleAutGroup : Subgroup (Y ≃ₜ Y) where
  carrier := {φ | (∀ (t : T) y, φ (t • y) = t • φ y) ∧ ∀ y, pY (φ y) = pY y}
  mul_mem' {φ ψ} hφ hψ := ⟨fun t y => by
      change φ (ψ (t • y)) = t • φ (ψ y)
      rw [hψ.1, hφ.1], fun y => by
      change pY (φ (ψ y)) = pY y
      rw [hφ.2, hψ.2]⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  inv_mem' {φ} hφ := ⟨fun t y => by
      change φ.symm (t • y) = t • φ.symm y
      rw [φ.symm_apply_eq, hφ.1, φ.apply_symm_apply], fun y => by
      change pY (φ.symm y) = pY y
      conv_rhs => rw [← φ.apply_symm_apply y]
      rw [hφ.2]⟩

variable {T pY}

omit [TopologicalSpace T] [TopologicalSpace B] in
theorem bundleAutGroup_smul {φ : bundleAutGroup T pY} (t : T) (y : Y) :
    (φ : Y ≃ₜ Y) (t • y) = t • (φ : Y ≃ₜ Y) y :=
  φ.2.1 t y

omit [TopologicalSpace T] [TopologicalSpace B] in
theorem bundleAutGroup_proj {φ : bundleAutGroup T pY} (y : Y) : pY ((φ : Y ≃ₜ Y) y) = pY y :=
  φ.2.2 y

/-- The map `[tS, y] ↦ [tS, φ(y)]` of `η` induced by an automorphism `φ` of `Y`. -/
def etaMap (φ : bundleAutGroup T pY) :
    C(BalancedProduct T (T ⧸ S) Y, BalancedProduct T (T ⧸ S) Y) where
  toFun := Quotient.map' (Prod.map id (φ : Y ≃ₜ Y)) fun z z' h => by
    obtain ⟨t, rfl⟩ := h
    exact ⟨t, Prod.ext rfl (bundleAutGroup_smul t z'.2).symm⟩
  continuous_toFun := (continuous_id.prodMap (φ : Y ≃ₜ Y).continuous).quotient_map' _

omit [TopologicalSpace B] in
theorem etaMap_mk (φ : bundleAutGroup T pY) (a : T ⧸ S) (y : Y) :
    etaMap S φ (BalancedProduct.mk T a y) = BalancedProduct.mk T a ((φ : Y ≃ₜ Y) y) :=
  rfl

omit [TopologicalSpace B] in
theorem etaMap_one (z : BalancedProduct T (T ⧸ S) Y) :
    etaMap S (1 : bundleAutGroup T pY) z = z := by
  induction z using Quotient.inductionOn with
  | h z => rfl

omit [TopologicalSpace B] in
theorem etaMap_mul (φ ψ : bundleAutGroup T pY) (z : BalancedProduct T (T ⧸ S) Y) :
    etaMap S (φ * ψ) z = etaMap S φ (etaMap S ψ z) := by
  induction z using Quotient.inductionOn with
  | h z => rfl

omit [TopologicalSpace B] in
theorem balancedProj_etaMap (hY : ∀ (t : T) y, pY (t • y) = pY y) (φ : bundleAutGroup T pY)
    (z : BalancedProduct T (T ⧸ S) Y) :
    balancedProj T (T ⧸ S) pY (etaMap S φ z) = balancedProj T (T ⧸ S) pY z := by
  induction z using Quotient.inductionOn with
  | h z =>
  change balancedProj T (T ⧸ S) pY (BalancedProduct.mk T z.1 ((φ : Y ≃ₜ Y) z.2)) =
    balancedProj T (T ⧸ S) pY (BalancedProduct.mk T z.1 z.2)
  rw [balancedProj_mk hY, balancedProj_mk hY, bundleAutGroup_proj (φ := φ)]

variable (hY : ∀ (t : T) y, pY (t • y) = pY y)

/-- **The action of the automorphisms of `Y` on the sections of `η`**: `(φ s)(b) = φ_*(s(b))`,
`φ_*[tS, y] = [tS, φ(y)]` (Bredon, *Introduction to Compact Transformation Groups*, p. 257, the
right translation written as a left action). -/
abbrev sectionAction : MulAction (bundleAutGroup T pY) (ReductionSections S pY) where
  smul φ s := ⟨(etaMap S φ).comp s.1, fun b => by
    rw [ContinuousMap.comp_apply, balancedProj_etaMap S hY, s.2]⟩
  one_smul s := Subtype.ext (ContinuousMap.ext fun b => etaMap_one S (s.1 b))
  mul_smul φ ψ s := Subtype.ext (ContinuousMap.ext fun b => etaMap_mul S φ ψ (s.1 b))

theorem coe_sectionAction_smul (φ : bundleAutGroup T pY) (s : ReductionSections S pY) (b : B) :
    ((sectionAction S hY).smul φ s).1 b = etaMap S φ (s.1 b) :=
  rfl

/-- The action of the automorphisms of `Y` on `π₀Γ(η)`. -/
abbrev sectionClassAction : MulAction (bundleAutGroup T pY) (SectionClasses S pY) :=
  letI := sectionAction S hY
  { smul := fun φ => Quotient.map' (φ • ·) fun s s' hss' => by
      obtain ⟨F⟩ := hss'
      exact ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl (etaMap S φ)).comp F.toHomotopy
               prop' := fun t b => by
                 change balancedProj T (T ⧸ S) pY (etaMap S φ (F (t, b))) = b
                 rw [balancedProj_etaMap S hY]
                 exact F.prop t b }⟩
    one_smul := fun q => Quotient.inductionOn' q fun s => congrArg Quotient.mk'' (one_smul _ s)
    mul_smul := fun φ ψ q => Quotient.inductionOn' q fun s =>
      congrArg Quotient.mk'' (mul_smul φ ψ s) }

end Sections

/-! ### `Φ₀`: automorphisms of `P` restricted to `P|B₁` -/

section Phi

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)

/-- The restriction `φ|P|B₁` of an automorphism `φ` of `P` over `X₁`. -/
def regularTopAut (φ : bundleAutGroup (NormalizerQuotient H) pP) :
    bundleAutGroup (NormalizerQuotient H) (regularTopProj c hP) where
  val := (φ : P ≃ₜ P).subtype fun p => by
    change pP p ∈ range c.top ↔ pP ((φ : P ≃ₜ P) p) ∈ range c.top
    rw [bundleAutGroup_proj (φ := φ)]
  property := ⟨fun t p => Subtype.ext (bundleAutGroup_smul (φ := φ) t (p : P)), fun p => by
    change regularTopProj c hP ⟨(φ : P ≃ₜ P) p, _⟩ = regularTopProj c hP p
    rw [regularTopProj, bundleRestrictProj_eq_iff, apply_bundleRestrictProj hP c.isEmbedding_top]
    exact bundleAutGroup_proj (φ := φ) (p : P)⟩

omit [IsTopologicalGroup G] in
theorem coe_regularTopAut_apply (φ : bundleAutGroup (NormalizerQuotient H) pP)
    (p : regularTop c hP) :
    (((regularTopAut c hP φ : bundleAutGroup _ _) : regularTop c hP ≃ₜ regularTop c hP) p : P) =
      (φ : P ≃ₜ P) p :=
  rfl

/-- **Restriction of automorphisms to `P|B₁`.** Its range is the group `Φ₀` of Theorem V.6.1. -/
def regularTopAutHom :
    bundleAutGroup (NormalizerQuotient H) pP →*
      bundleAutGroup (NormalizerQuotient H) (regularTopProj c hP) where
  toFun := regularTopAut c hP
  map_one' := Subtype.ext (Homeomorph.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Homeomorph.ext fun _ => rfl)

/-- **The group `Φ₀`** (Bredon, *Introduction to Compact Transformation Groups*, p. 257): the
restrictions to `P|B₁` of the automorphisms of `P` over `X₁`. -/
abbrev secondClassPhi0 : Subgroup (bundleAutGroup (NormalizerQuotient H) (regularTopProj c hP)) :=
  (regularTopAutHom c hP).range

/-- The action of the automorphisms of `P` on `π₀Γ(η|B₁)`, `η|B₁ = (N ⧸ S) ×_N P|B₁`, through their
restrictions to `P|B₁`. -/
abbrev regularAutSectionAction :
    MulAction (bundleAutGroup (NormalizerQuotient H) pP)
      (SectionClasses (normalizerInfQuotient hHK) (regularTopProj c hP)) :=
  letI := sectionClassAction (normalizerInfQuotient hHK)
    (hasEquivariantCharts_regularTop c hP).proj_smul
  MulAction.compHom _ (regularTopAutHom c hP)

/-- **`π₀Γ(η|B₁)/Φ₀`** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.6.1
(p. 257)): the classes of sections of `η|B₁ = (N ⧸ S) ×_N P|B₁` modulo homotopy through sections,
modulo the action of the automorphisms of `P` over `X₁`. -/
abbrev SecondClassInvariants : Type _ :=
  Quotient (@MulAction.orbitRel _ _ _ (regularAutSectionAction hHK c hP))

end Phi

/-! ### Theorem V.3.2 with a parameter -/

section Parameter

variable {L A X Z : Type*} [Group L] [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction L A] [MulAction L X] [MulAction L Z] (hZ : ∀ (l : L) (z : Z), l • z = z)

/-- `A ×_L (X × Z) ≅ (A ×_L X) × Z` for `L` acting trivially on `Z`. -/
def balancedProductProdHomeomorph [ContinuousConstSMul L A] [ContinuousConstSMul L X] :
    BalancedProduct L A (X × Z) ≃ₜ BalancedProduct L A X × Z where
  toFun := Quotient.lift (fun w : A × (X × Z) => (BalancedProduct.mk L w.1 w.2.1, w.2.2))
    fun w w' h => by
      obtain ⟨l, rfl⟩ := h
      exact Prod.ext (Quotient.sound ⟨l, rfl⟩) (hZ l w'.2.2)
  invFun q := Quotient.lift (fun w : A × X => BalancedProduct.mk L w.1 (w.2, q.2))
    (fun w w' h => by
      obtain ⟨l, rfl⟩ := h
      exact Quotient.sound ⟨l, Prod.ext rfl (Prod.ext rfl (hZ l q.2))⟩) q.1
  left_inv z := by
    induction z using Quotient.inductionOn with
    | h z => rfl
  right_inv q := by
    obtain ⟨q, z⟩ := q
    induction q using Quotient.inductionOn with
    | h q => rfl
  continuous_toFun := continuous_quot_lift _ ((continuous_quotient_mk'.comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  continuous_invFun := by
    have hq : IsQuotientMap (Prod.map (Quotient.mk (orbitRel L (A × X))) (id : Z → Z)) :=
      (isOpenQuotientMap_balancedProduct_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
    rw [hq.continuous_iff]
    exact continuous_quotient_mk'.comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.prodMk continuous_snd))

theorem balancedProductProdHomeomorph_mk [ContinuousConstSMul L A] [ContinuousConstSMul L X]
    (a : A) (x : X) (z : Z) :
    balancedProductProdHomeomorph hZ (BalancedProduct.mk L a (x, z)) =
      (BalancedProduct.mk L a x, z) :=
  rfl

theorem balancedProductProdHomeomorph_symm_mk [ContinuousConstSMul L A]
    [ContinuousConstSMul L X] (a : A) (x : X) (z : Z) :
    (balancedProductProdHomeomorph hZ).symm (BalancedProduct.mk L a x, z) =
      BalancedProduct.mk L a (x, z) :=
  rfl

include hZ in
/-- **Products of principal bundles with a trivial factor.** For a principal `L`-bundle
`p : X → B` and `L` acting trivially on `Z`, `p × id : X × Z → B × Z` is a principal `L`-bundle. -/
theorem HasEquivariantCharts.prodMap_id [TopologicalSpace L] [IsTopologicalGroup L]
    {B : Type*} [TopologicalSpace B] {p : X → B} (h : HasEquivariantCharts L p) :
    HasEquivariantCharts L (Prod.map p (id : Z → Z)) := by
  have := h.continuousSMul
  have : ContinuousSMul L Z := ⟨continuous_snd.congr fun q => (hZ q.1 q.2).symm⟩
  have hfree : ∀ (l : L) (w : X × Z), l • w = w → l = 1 := fun l w hw =>
    h.eq_one_of_smul_eq (congrArg Prod.fst hw)
  refine hasEquivariantCharts_of_localSection (h.continuous_proj.prodMap continuous_id)
    (fun l w => Prod.ext (h.proj_smul l w.1) (hZ l w.2)) (fun w w' hww => ?_) hfree ?_
    (fun b => ?_)
  · obtain ⟨l, hl⟩ := h.exists_smul_eq (Prod.ext_iff.1 hww).1
    have h2 : w.2 = w'.2 := (Prod.ext_iff.1 hww).2
    exact ⟨l, Prod.ext hl ((hZ l w.2).trans h2)⟩
  · let ι : translationDomain L (X × Z) → translationDomain L X := fun w =>
      ⟨((w.1.1.1 : X), (w.1.2.1 : X)), by
        obtain ⟨l, hl⟩ := w.2
        exact ⟨l, congrArg Prod.fst hl⟩⟩
    have hι : Continuous ι :=
      ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    have heq : translationFunction (G := L) (E := X × Z) = translationFunction ∘ ι :=
      funext fun w => (translationFunction_eq (fun l x hlx => h.eq_one_of_smul_eq hlx)
        (congrArg Prod.fst (translationFunction_smul w))).symm
    rw [heq]
    exact h.continuous_translationFunction.comp hι
  · obtain ⟨φ, -, hb⟩ := h.exists_chart b.1
    refine ⟨Prod.fst ⁻¹' φ.base, φ.isOpen_base.preimage continuous_fst, hb,
      fun u => (φ (1, ⟨u.1.1, u.2⟩), u.1.2), ?_, fun u => Prod.ext (φ.proj_apply _) rfl⟩
    exact (φ.continuous_apply.comp (continuous_const.prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).prodMk
      (continuous_snd.comp continuous_subtype_val)

end Parameter

section ReductionHomotopy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {S : Subgroup (NormalizerQuotient H)}
  {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [MulAction S X] [MulAction (NormalizerQuotient H) Y] {pX : X → B} {pY : Y → B}

attribute [local instance] balancedProductSMulLeft

/-- **Theorem V.3.2 with a parameter** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.3.2 (p. 236), applied over `B × I` as in the proof of Theorem V.6.1 (p. 258)). Let `G`
be a compact group, `H` a closed subgroup, `N = N(H)/H`, `S ⊆ N` a subgroup, and `X → B`, `Y → B`
principal `S`- and `N`-bundles. A family `F_t : (G/H) ×_S X → (G/H) ×_N Y` of `G`-maps over `B`,
continuous in `(z, t)`, is `F_t[gH, x] = [gH, f_t(x)]` for a unique homotopy `f_t : X → Y` of
`S`-reductions. -/
theorem exists_unique_reductionHomotopy [CompactSpace G] (hH : IsClosed (H : Set G))
    (hX : HasEquivariantCharts S pX) (hY : HasEquivariantCharts (NormalizerQuotient H) pY)
    (F : C(BalancedProduct S (G ⧸ H) X × I, BalancedProduct (NormalizerQuotient H) (G ⧸ H) Y))
    (hFp : ∀ z t, balancedProj _ (G ⧸ H) pY (F (z, t)) = balancedProj S (G ⧸ H) pX z)
    (hFG : ∀ (g : G) z t, F (g • z, t) = g • F (z, t)) :
    ∃! f : C(X × I, Y), (∀ (s : S) x t, f (s • x, t) = (s : NormalizerQuotient H) • f (x, t)) ∧
      (∀ x t, pY (f (x, t)) = pX x) ∧
        ∀ q x t, F (BalancedProduct.mk S q x, t) = BalancedProduct.mk _ q (f (x, t)) := by
  let := trivialMulAction S I
  let := trivialMulAction (NormalizerQuotient H) I
  have := hX.continuousSMul
  have := hY.continuousSMul
  refine existsUnique_of_exists_of_unique ?_ fun f₁ f₂ h₁ h₂ => ContinuousMap.ext fun w => ?_
  swap
  · refine associatedFixedMap_injective (G := G) (H := H) (E := Y) ?_
    simp only [associatedFixedMap]
    rw [← h₁.2.2, ← h₂.2.2]
  have hS : ∀ (s : S) (t : I), s • t = t := fun _ _ => rfl
  have hN : ∀ (n : NormalizerQuotient H) (t : I), n • t = t := fun _ _ => rfl
  let eX := balancedProductProdHomeomorph (L := S) (A := G ⧸ H) (X := X) hS
  let eY := balancedProductProdHomeomorph (L := NormalizerQuotient H) (A := G ⧸ H) (X := Y) hN
  have hXI := hX.prodMap_id (Z := I) hS
  have hYI := hY.prodMap_id (Z := I) hN
  let F' : C(BalancedProduct S (G ⧸ H) (X × I),
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) (Y × I)) :=
    ⟨fun z => eY.symm (F (eX z), (eX z).2),
      eY.symm.continuous.comp ((F.continuous.comp eX.continuous).prodMk
        (continuous_snd.comp eX.continuous))⟩
  have hF'p : ∀ z, balancedProj _ (G ⧸ H) (Prod.map pY id) (F' z) =
      balancedProj S (G ⧸ H) (Prod.map pX id) z := fun z => by
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨q, x, t⟩ := z
    change balancedProj _ (G ⧸ H) (Prod.map pY id)
      (eY.symm (F (BalancedProduct.mk S q x, t), t)) =
        balancedProj S (G ⧸ H) (Prod.map pX id) (BalancedProduct.mk S q (x, t))
    obtain ⟨⟨q', y⟩, hq'⟩ := Quotient.exists_rep (F (BalancedProduct.mk S q x, t))
    have hp := hFp (BalancedProduct.mk S q x) t
    rw [← hq'] at hp ⊢
    change balancedProj _ (G ⧸ H) pY (BalancedProduct.mk _ q' y) = _ at hp
    change balancedProj _ (G ⧸ H) (Prod.map pY id) (BalancedProduct.mk _ q' (y, t)) = _
    rw [balancedProj_mk hY.proj_smul] at hp
    rw [balancedProj_mk hYI.proj_smul, balancedProj_mk hXI.proj_smul, Prod.map_apply,
      Prod.map_apply, hp, balancedProj_mk hX.proj_smul]
  have hF'G : ∀ (g : G) z, F' (g • z) = g • F' z := fun g z => by
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨q, x, t⟩ := z
    change eY.symm (F (g • BalancedProduct.mk S q x, t), t) = g • eY.symm
      (F (BalancedProduct.mk S q x, t), t)
    rw [hFG]
    obtain ⟨⟨q', y⟩, hq'⟩ := Quotient.exists_rep (F (BalancedProduct.mk S q x, t))
    rw [← hq']
    rfl
  obtain ⟨⟨f', hf'⟩, hf'F⟩ := (bijective_reductionExtension hH hYI hXI).2 ⟨F', hF'p, hF'G⟩
  have hf'2 : ∀ x t, (f' (x, t)).2 = t := fun x t =>
    congrArg Prod.snd (hf'.proj_apply (x, t))
  refine ⟨⟨fun w => (f' w).1, continuous_fst.comp f'.continuous⟩, fun s x t => ?_,
    fun x t => congrArg Prod.fst (hf'.proj_apply (x, t)), fun q x t => ?_⟩
  · exact congrArg Prod.fst (hf'.map_smul s (x, t))
  · have := DFunLike.congr_fun (congrArg Subtype.val hf'F) (BalancedProduct.mk S q (x, t))
    change BalancedProduct.mk _ q (f' (x, t)) = eY.symm (F (BalancedProduct.mk S q x, t), t)
      at this
    have h2 := congrArg eY this
    rw [Homeomorph.apply_symm_apply] at h2
    exact (congrArg Prod.fst h2).symm

end ReductionHomotopy

/-! ### Continuity of the left action on balanced products -/

section BalancedLeft

attribute [local instance] balancedProductSMulLeft

/-- **`G` acts continuously on `X₀ ×_L R`** through the left factor, when `L` acts by
homeomorphisms. -/
theorem continuousSMul_balancedProductLeft {G L X₀ R : Type*} [Group G] [TopologicalSpace G]
    [Group L] [TopologicalSpace X₀] [TopologicalSpace R] [MulAction G X₀] [MulAction L X₀]
    [MulAction L R] [SMulCommClass G L X₀] [ContinuousSMul G X₀] [ContinuousConstSMul L X₀]
    [ContinuousConstSMul L R] : ContinuousSMul G (BalancedProduct L X₀ R) := by
  refine ⟨?_⟩
  have hq : IsOpenQuotientMap (Prod.map (id : G → G) (Quotient.mk (orbitRel L (X₀ × R)))) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_balancedProduct_mk
  rw [hq.isQuotientMap.continuous_iff]
  exact continuous_quotient_mk'.comp
    ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

end BalancedLeft

end TopComb
