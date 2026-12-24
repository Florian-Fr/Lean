module

public import TopComb.TransformationGroups.SecondClassificationTheoremUnique

/-!
# Corollary V.6.2: proper `G`-spaces over a contractible space

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Corollary
V.6.2 (p. 257). For `X` contractible the proper `G`-spaces over `X` with orbit types `G/K` over the
boundary `B` and `G/H` elsewhere correspond to `[B, N ⧸ S]/π₀(N)`.

* `TopComb.BoundaryCollar.contractibleSpace_regular`: `X₁ = X - c(B × [0, 1))` is a retract of
  `X` (push the collar out to `c(B × 1)`), hence contractible with `X`.
* `TopComb.sectionMapEquiv`: a trivialization `N × X₁ ≅ P` identifies the sections of
  `η|B₁ = (N ⧸ S) ×_N P|B₁` with the maps `B → N ⧸ S`, and homotopies through sections with
  homotopies.
* An automorphism of `P` over `X₁` is `e(k, x) ↦ e(k h(x), x)` for a map `h : X₁ → N`; on maps
  `B → N ⧸ S` it acts by `g ↦ h(c(·, 1))⁻¹ g`, homotopic to the translation by `h(x₀)⁻¹` since
  `X₁` is contractible.
* `TopComb.sectionMapEquiv_regularSection`: the map `B → N ⧸ S` of an `S`-reduction `f : Q → P|B₁`
  has the value `n⁻¹ S` at `p_Q(q)` when `f(q) = e(n, c(p_Q(q), 1))`; every map `B → N ⧸ S` arises
  in this way (`TopComb.exists_isReduction_of_map`).
* `TopComb.secondClassification_contractible`: the bijection between `[B, N ⧸ S]/π₀(N)` and the
  classes of proper `G`-spaces sends the class of the map of `f` to the class of `Y(ρ, (Q, f))`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

/-! ### Retracts of contractible spaces -/

/-- **A retract of a contractible space is contractible.** -/
theorem contractibleSpace_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] (i : C(Y, X)) (r : C(X, Y)) (h : ∀ y, r (i y) = y) :
    ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  have h' := ((id_nullhomotopic X).comp_right r).comp_left i
  have he : (r.comp (ContinuousMap.id X)).comp i = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => h y
  rwa [he] at h'

namespace BoundaryCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

/-- The push `s ↦ max s 1` of `[0, 2]` onto `[1, 2]`. -/
def pushIcc : C(Icc (0 : ℝ) 2, Icc (0 : ℝ) 2) :=
  ⟨fun s => ⟨max (s : ℝ) 1, le_max_of_le_right zero_le_one, max_le s.2.2 one_le_two⟩,
    (continuous_subtype_val.max continuous_const).subtype_mk _⟩

open Classical in
/-- The retraction `X → X` onto `X₁`: `c(b, s) ↦ c(b, max s 1)`, the identity off the collar. -/
def pushFun (x : X) : X :=
  if h : x ∈ range c.toFun then
    c.toFun (Prod.map id pushIcc (c.isClosedEmbedding.isEmbedding.toHomeomorph.symm ⟨x, h⟩))
  else x

theorem pushFun_apply (p : B × Icc (0 : ℝ) 2) :
    c.pushFun (c.toFun p) = c.toFun (Prod.map id pushIcc p) := by
  rw [pushFun, dite_eq_left_of_eq_true (eq_true (mem_range_self p))]
  congr 2
  exact c.isClosedEmbedding.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl

theorem pushFun_of_notMem {x : X} (hx : x ∉ c.toFun '' {p | (p.2 : ℝ) < 2}) :
    c.pushFun x = x := by
  by_cases h : x ∈ range c.toFun
  · obtain ⟨p, rfl⟩ := h
    rw [pushFun_apply]
    have hp : (p.2 : ℝ) = 2 := le_antisymm p.2.2.2 (not_lt.1 fun h' => hx ⟨p, h', rfl⟩)
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    change max (p.2 : ℝ) 1 = p.2
    rw [hp]
    norm_num
  · rw [pushFun, dite_eq_right_of_eq_false (eq_false h)]

theorem continuous_pushFun : Continuous c.pushFun := by
  have hA : IsClosed (range c.toFun) := c.isClosedEmbedding.isClosed_range
  have hC : IsClosed (c.toFun '' {p | (p.2 : ℝ) < 2})ᶜ := c.isOpen_image_lt.isClosed_compl
  have hAC : range c.toFun ∪ (c.toFun '' {p | (p.2 : ℝ) < 2})ᶜ = univ :=
    eq_univ_of_forall fun x => by
      by_cases h : x ∈ range c.toFun
      · exact Or.inl h
      · exact Or.inr fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
  rw [← continuousOn_univ, ← hAC]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hC
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (range c.toFun).domRestrict c.pushFun = fun x => c.toFun (Prod.map id pushIcc
        (c.isClosedEmbedding.isEmbedding.toHomeomorph.symm x)) := by
      funext x
      obtain ⟨_, p, rfl⟩ := x
      change c.pushFun (c.toFun p) = _
      rw [pushFun_apply]
      congr 2
      exact (c.isClosedEmbedding.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl).symm
    rw [he]
    exact c.toFun.continuous.comp ((continuous_id.prodMap pushIcc.continuous).comp
      c.isClosedEmbedding.isEmbedding.toHomeomorph.symm.continuous)
  · exact continuousOn_id.congr fun x hx => c.pushFun_of_notMem hx

theorem pushFun_mem_regular (x : X) : c.pushFun x ∈ c.regular := by
  by_cases h : x ∈ range c.toFun
  · obtain ⟨p, rfl⟩ := h
    rw [pushFun_apply]
    rintro ⟨⟨b, t⟩, ht, hbt⟩
    have h1 := c.isClosedEmbedding.injective ((onI_apply c b t).symm.trans hbt)
    have h2 := congrArg (fun q : B × Icc (0 : ℝ) 2 => (q.2 : ℝ)) h1
    simp only [Prod.map_snd] at h2
    change (t : ℝ) = max (p.2 : ℝ) 1 at h2
    have ht' : (t : ℝ) < 1 := ht
    rw [h2] at ht'
    exact absurd (le_max_right (p.2 : ℝ) 1) (not_le.2 ht')
  · rw [pushFun, dite_eq_right_of_eq_false (eq_false h)]
    rintro ⟨q, -, hq⟩
    exact h ⟨_, hq⟩

theorem pushFun_of_mem_regular {x : X} (hx : x ∈ c.regular) : c.pushFun x = x := by
  by_cases h : x ∈ range c.toFun
  · obtain ⟨p, rfl⟩ := h
    rw [pushFun_apply]
    have hp : 1 ≤ (p.2 : ℝ) := by
      by_contra hlt
      exact hx ⟨(p.1, ⟨p.2, p.2.2.1, (not_le.1 hlt).le⟩), not_le.1 hlt, by
        rw [onI_apply]⟩
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    exact max_eq_left hp
  · rw [pushFun, dite_eq_right_of_eq_false (eq_false h)]

/-- **The retraction `X → X₁`** pushing the collar out to `c(B × 1)`. -/
def pushRetraction : C(X, c.regular) :=
  ⟨fun x => ⟨c.pushFun x, c.pushFun_mem_regular x⟩, c.continuous_pushFun.subtype_mk _⟩

/-- **`X₁` is contractible when `X` is.** -/
theorem contractibleSpace_regular [ContractibleSpace X] : ContractibleSpace c.regular :=
  contractibleSpace_of_retract ⟨Subtype.val, continuous_subtype_val⟩ c.pushRetraction
    fun x => Subtype.ext (c.pushFun_of_mem_regular x.2)

end BoundaryCollar

/-! ### Sections of `η|B₁` for a trivial regular bundle -/

section Trivial

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  {hP : HasEquivariantCharts (NormalizerQuotient H) pP}
  (e : NormalizerQuotient H × c.regular ≃ₜ P)
  (he : ∀ (k k' : NormalizerQuotient H) x, e (k * k', x) = k • e (k', x))

omit [MulAction (NormalizerQuotient H) P] in
theorem trivialization_symm_snd (hep : ∀ k x, pP (e (k, x)) = x) (z : P) : (e.symm z).2 = pP z := by
  conv_rhs => rw [← e.apply_symm_apply z]
  rw [hep]

include he in
theorem trivialization_symm_smul (k : NormalizerQuotient H) (z : P) :
    e.symm (k • z) = (k * (e.symm z).1, (e.symm z).2) := by
  rw [Homeomorph.symm_apply_eq, he]
  exact congrArg (k • ·) (e.apply_symm_apply z).symm

include he in
theorem trivialization_eq_smul (hep : ∀ k x, pP (e (k, x)) = x) (z : P) :
    z = (e.symm z).1 • e (1, pP z) := by
  rw [← he, mul_one, ← trivialization_symm_snd e hep z]
  exact (e.apply_symm_apply z).symm

/-- The `N`-coordinate `P|B₁ → N` of the trivialization. -/
def topCoord : C(regularTop c hP, NormalizerQuotient H) :=
  ⟨fun y => (e.symm (y : P)).1, continuous_fst.comp (e.symm.continuous.comp continuous_subtype_val)⟩

include he in
theorem topCoord_smul (k : NormalizerQuotient H) (y : regularTop c hP) :
    topCoord e (k • y) = k * topCoord e y := by
  change (e.symm (k • (y : P))).1 = _
  rw [trivialization_symm_smul e he]
  rfl

theorem mem_regularTop_trivialization (hep : ∀ k x, pP (e (k, x)) = x) (b : B) :
    e (1, c.top b) ∈ regularTop c hP := by
  change pP (e (1, c.top b)) ∈ range c.top
  rw [hep]
  exact mem_range_self b

/-- The section `b ↦ e(1, c(b, 1))` of `P|B₁`. -/
def topSection (hep : ∀ k x, pP (e (k, x)) = x) : C(B, regularTop c hP) :=
  ⟨fun b => ⟨e (1, c.top b), mem_regularTop_trivialization e hep b⟩,
    (e.continuous.comp (continuous_const.prodMk c.top.continuous)).subtype_mk _⟩

theorem regularTopProj_topSection (hep : ∀ k x, pP (e (k, x)) = x) (b : B) :
    regularTopProj c hP (topSection e hep b) = b := by
  rw [regularTopProj, bundleRestrictProj_eq_iff]
  exact hep 1 (c.top b)

theorem topCoord_topSection (hep : ∀ k x, pP (e (k, x)) = x) (b : B) :
    topCoord e (topSection e hep b : regularTop c hP) = 1 := by
  change (e.symm (e (1, c.top b))).1 = 1
  rw [Homeomorph.symm_apply_apply]

include he in
theorem eq_smul_topSection (hep : ∀ k x, pP (e (k, x)) = x) (y : regularTop c hP) :
    y = topCoord e y • topSection e hep (regularTopProj c hP y) := by
  apply Subtype.ext
  change (y : P) = (e.symm (y : P)).1 • e (1, c.top (regularTopProj c hP y))
  have h : c.top (regularTopProj c hP y) = pP y := by
    have := (bundleRestrictProj_eq_iff (h := hP) (hj := c.isEmbedding_top)
      (x := y) (b := regularTopProj c hP y)).1 rfl
    exact this.symm
  rw [h]
  exact trivialization_eq_smul e he hep y

variable [IsTopologicalGroup G]

/-- **The coordinate `(N ⧸ S) ×_N P|B₁ → N ⧸ S`**, `[a, y] ↦ coord(y)⁻¹ a`. -/
def etaCoord : C(BalancedProduct (NormalizerQuotient H)
    (NormalizerQuotient H ⧸ normalizerInfQuotient hHK) (regularTop c hP),
    NormalizerQuotient H ⧸ normalizerInfQuotient hHK) :=
  ⟨Quotient.lift (fun p => (topCoord e p.2)⁻¹ • p.1) fun p p' h => by
      obtain ⟨k, rfl⟩ := h
      change (topCoord e (k • p'.2))⁻¹ • (k • p'.1) = _
      rw [topCoord_smul e he, mul_inv_rev, mul_smul, inv_smul_smul],
    Continuous.quotient_lift ((continuous_inv.comp ((topCoord e).continuous.comp
      continuous_snd)).smul continuous_fst) _⟩

theorem etaCoord_mk (a : NormalizerQuotient H ⧸ normalizerInfQuotient hHK)
    (y : regularTop c hP) :
    etaCoord hHK e he (BalancedProduct.mk _ a y) = (topCoord e y)⁻¹ • a :=
  rfl

/-- **Sections of `η|B₁` as maps `B → N ⧸ S`.** -/
def sectionMapEquiv (hep : ∀ k x, pP (e (k, x)) = x) :
    ReductionSections (normalizerInfQuotient hHK) (regularTopProj c hP) ≃
    C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK) where
  toFun s := (etaCoord hHK e he).comp s.1
  invFun g := ⟨⟨fun b => BalancedProduct.mk _ (g b) (topSection e hep b),
      (continuous_quotient_mk'.comp (g.continuous.prodMk (topSection e hep).continuous))⟩,
    fun b => by
      change balancedProj _ _ (regularTopProj c hP) (BalancedProduct.mk _ (g b) _) = b
      rw [(hasEquivariantCharts_regularTop c hP).proj_balancedProj_mk,
        regularTopProj_topSection e hep]⟩
  left_inv s := by
    apply Subtype.ext
    ext b
    obtain ⟨⟨a, y⟩, hy⟩ := Quotient.exists_rep (s.1 b)
    have hb : regularTopProj c hP y = b := by
      have := s.2 b
      rw [← hy] at this
      change balancedProj _ _ (regularTopProj c hP) (BalancedProduct.mk _ a y) = b at this
      rwa [(hasEquivariantCharts_regularTop c hP).proj_balancedProj_mk] at this
    change BalancedProduct.mk _ (etaCoord hHK e he (s.1 b)) (topSection e hep b) = s.1 b
    rw [← hy]
    change BalancedProduct.mk _ (etaCoord hHK e he (BalancedProduct.mk _ a y))
      (topSection e hep b) = BalancedProduct.mk _ a y
    rw [etaCoord_mk]
    conv_rhs => rw [eq_smul_topSection e he hep y, hb, balancedProduct_mk_smul_right]
  right_inv g := by
    ext b
    change etaCoord hHK e he (BalancedProduct.mk _ (g b) (topSection e hep b)) = g b
    rw [etaCoord_mk, topCoord_topSection e hep, inv_one, one_smul]

theorem sectionMapEquiv_apply (hep : ∀ k x, pP (e (k, x)) = x)
    (s : ReductionSections (normalizerInfQuotient hHK)
    (regularTopProj c hP)) (b : B) :
    sectionMapEquiv hHK e he hep s b = etaCoord hHK e he (s.1 b) :=
  rfl

theorem sectionSetoid_iff (hep : ∀ k x, pP (e (k, x)) = x)
    (s s' : ReductionSections (normalizerInfQuotient hHK)
    (regularTopProj c hP)) :
    sectionSetoid (normalizerInfQuotient hHK) (regularTopProj c hP) s s' ↔
      mapHomotopySetoid B (NormalizerQuotient H ⧸ normalizerInfQuotient hHK)
        (sectionMapEquiv hHK e he hep s) (sectionMapEquiv hHK e he hep s') := by
  constructor
  · rintro ⟨F⟩
    exact ⟨(ContinuousMap.Homotopy.refl (etaCoord hHK e he)).comp F.toHomotopy⟩
  · rintro ⟨F⟩
    rw [← (sectionMapEquiv hHK e he hep).symm_apply_apply s,
      ← (sectionMapEquiv hHK e he hep).symm_apply_apply s']
    refine ⟨⟨⟨⟨fun p => BalancedProduct.mk _ (F p) (topSection e hep p.2),
      continuous_quotient_mk'.comp (F.continuous.prodMk
        ((topSection e hep).continuous.comp continuous_snd))⟩, fun b => ?_, fun b => ?_⟩,
      fun t b => ?_⟩⟩
    · change BalancedProduct.mk _ (F (0, b)) _ = _
      rw [F.apply_zero]
      rfl
    · change BalancedProduct.mk _ (F (1, b)) _ = _
      rw [F.apply_one]
      rfl
    · change balancedProj _ _ (regularTopProj c hP) (BalancedProduct.mk _ (F (t, b)) _) = b
      rw [(hasEquivariantCharts_regularTop c hP).proj_balancedProj_mk,
        regularTopProj_topSection e hep]

/-- **`π₀Γ(η|B₁) ≅ [B, N ⧸ S]`** for a trivialization of `P`. -/
def sectionClassEquiv (hep : ∀ k x, pP (e (k, x)) = x) :
    SectionClasses (normalizerInfQuotient hHK) (regularTopProj c hP) ≃
    MapClasses B (NormalizerQuotient H ⧸ normalizerInfQuotient hHK) :=
  Quotient.congr (sectionMapEquiv hHK e he hep) (sectionSetoid_iff hHK e he hep)

/-! ### The action of `Φ₀` on maps `B → N ⧸ S` -/

omit [IsTopologicalGroup G] in
theorem pP_regularTop (y : regularTop c hP) : pP y = c.top (regularTopProj c hP y) :=
  ((bundleRestrictProj_eq_iff (h := hP) (hj := c.isEmbedding_top) (x := y)
    (b := regularTopProj c hP y)).1 rfl)

/-- The map `h_φ : X₁ → N` of an automorphism `φ` of `P`: `φ(e(1, x)) = e(h_φ(x), x)`. -/
def autCoord (φ : bundleAutGroup (NormalizerQuotient H) pP) : C(c.regular, NormalizerQuotient H) :=
  ⟨fun x => (e.symm ((φ : P ≃ₜ P) (e (1, x)))).1, continuous_fst.comp (e.symm.continuous.comp
    ((φ : P ≃ₜ P).continuous.comp (e.continuous.comp (continuous_const.prodMk continuous_id))))⟩

omit [IsTopologicalGroup G] in
include he in
theorem topCoord_regularTopAut (hep : ∀ k x, pP (e (k, x)) = x)
    (φ : bundleAutGroup (NormalizerQuotient H) pP) (y : regularTop c hP) :
    topCoord e (((regularTopAut c hP φ : bundleAutGroup _ _) :
        regularTop c hP ≃ₜ regularTop c hP) y) =
      topCoord e y * autCoord e φ (c.top (regularTopProj c hP y)) := by
  change (e.symm ((φ : P ≃ₜ P) (y : P))).1 = _
  conv_lhs => rw [trivialization_eq_smul e he hep (y : P), bundleAutGroup_smul,
    trivialization_symm_smul e he]
  rw [pP_regularTop y]
  rfl

include he in
theorem sectionMapEquiv_smul (hep : ∀ k x, pP (e (k, x)) = x)
    (φ : bundleAutGroup (NormalizerQuotient H) pP)
    (s : ReductionSections (normalizerInfQuotient hHK) (regularTopProj c hP)) (b : B) :
    sectionMapEquiv hHK e he hep ((sectionAction (normalizerInfQuotient hHK)
        (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP φ) s) b =
      (autCoord e φ (c.top b))⁻¹ • sectionMapEquiv hHK e he hep s b := by
  rw [sectionMapEquiv_apply, sectionMapEquiv_apply, coe_sectionAction_smul]
  obtain ⟨⟨a, y⟩, hy⟩ := Quotient.exists_rep (s.1 b)
  have hb : regularTopProj c hP y = b := by
    have := s.2 b
    rw [← hy] at this
    change balancedProj _ _ (regularTopProj c hP) (BalancedProduct.mk _ a y) = b at this
    rwa [(hasEquivariantCharts_regularTop c hP).proj_balancedProj_mk] at this
  rw [← hy]
  change etaCoord hHK e he (etaMap _ _ (BalancedProduct.mk _ a y)) =
    _ • etaCoord hHK e he (BalancedProduct.mk _ a y)
  rw [etaMap_mk, etaCoord_mk, etaCoord_mk, topCoord_regularTopAut e he hep, hb, mul_inv_rev,
    mul_smul]

include he in
/-- **`Φ₀` acts on `[B, N ⧸ S]` by translations** when `X₁` is contractible: `h_φ : X₁ → N` is
homotopic to a constant. -/
theorem exists_translateMap_homotopic [ContractibleSpace c.regular]
    (hep : ∀ k x, pP (e (k, x)) = x) (φ : bundleAutGroup (NormalizerQuotient H) pP)
    (s : ReductionSections (normalizerInfQuotient hHK) (regularTopProj c hP)) :
    ∃ n : NormalizerQuotient H, ContinuousMap.Homotopic
      (sectionMapEquiv hHK e he hep ((sectionAction (normalizerInfQuotient hHK)
        (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP φ) s))
      (translateMap n (sectionMapEquiv hHK e he hep s)) := by
  obtain ⟨n₀, ⟨Hh⟩⟩ := (id_nullhomotopic c.regular).comp_right (autCoord e φ)
  refine ⟨n₀⁻¹, ⟨⟨⟨fun p => (Hh (p.1, c.top p.2))⁻¹ • sectionMapEquiv hHK e he hep s p.2,
    (continuous_inv.comp (Hh.continuous.comp
      (continuous_fst.prodMk (c.top.continuous.comp continuous_snd)))).smul
      ((sectionMapEquiv hHK e he hep s).continuous.comp continuous_snd)⟩,
    fun b => ?_, fun b => ?_⟩⟩⟩
  · change (Hh (0, c.top b))⁻¹ • _ = _
    rw [Hh.apply_zero, sectionMapEquiv_smul hHK e he hep]
    rfl
  · change (Hh (1, c.top b))⁻¹ • _ = _
    rw [Hh.apply_one]
    rfl

omit [IsTopologicalGroup G] in
include he in
theorem rightAut_mem (hep : ∀ k x, pP (e (k, x)) = x) (n : NormalizerQuotient H)
    (h : P ≃ₜ P) (hh : ∀ z, h z = e ((e.symm z).1 * n, (e.symm z).2)) :
    h ∈ bundleAutGroup (NormalizerQuotient H) pP := by
  refine ⟨fun k z => ?_, fun z => ?_⟩
  · rw [hh, hh, trivialization_symm_smul e he, ← he, mul_assoc]
  · rw [hh, hep, trivialization_symm_snd e hep]

/-- The automorphism `e(k, x) ↦ e(k n, x)` of `P`. -/
def rightAutHomeomorph (n : NormalizerQuotient H) : P ≃ₜ P where
  toFun z := e ((e.symm z).1 * n, (e.symm z).2)
  invFun z := e ((e.symm z).1 * n⁻¹, (e.symm z).2)
  left_inv z := by
    simp only [Homeomorph.symm_apply_apply, mul_inv_cancel_right]
    exact e.apply_symm_apply z
  right_inv z := by
    simp only [Homeomorph.symm_apply_apply, inv_mul_cancel_right]
    exact e.apply_symm_apply z
  continuous_toFun := e.continuous.comp
    (((continuous_fst.comp e.symm.continuous).mul continuous_const).prodMk
      (continuous_snd.comp e.symm.continuous))
  continuous_invFun := e.continuous.comp
    (((continuous_fst.comp e.symm.continuous).mul continuous_const).prodMk
      (continuous_snd.comp e.symm.continuous))

omit [MulAction (NormalizerQuotient H) P] in
theorem rightAutHomeomorph_apply (n : NormalizerQuotient H) (z : P) :
    rightAutHomeomorph e n z = e ((e.symm z).1 * n, (e.symm z).2) :=
  rfl

theorem autCoord_rightAut (hep : ∀ k x, pP (e (k, x)) = x) (n : NormalizerQuotient H)
    (x : c.regular) :
    autCoord e ⟨rightAutHomeomorph e n,
      rightAut_mem e he hep n _ (rightAutHomeomorph_apply e n)⟩ x = n := by
  change (e.symm (e ((e.symm (e (1, x))).1 * n, (e.symm (e (1, x))).2))).1 = n
  simp only [Homeomorph.symm_apply_apply, one_mul]

/-- **`π₀Γ(η|B₁)/Φ₀ ≅ [B, N ⧸ S]/π₀(N)`** for a trivialization of `P` over a contractible `X₁`
(Bredon, *Introduction to Compact Transformation Groups*, Corollary V.6.2 (p. 257)). -/
def secondClassInvariantsEquiv [ContractibleSpace c.regular] (hep : ∀ k x, pP (e (k, x)) = x) :
    SecondClassInvariants hHK c hP ≃ RegularMapInvariants hHK B :=
  Quotient.congr (sectionClassEquiv hHK e he hep) fun x y => by
    induction x using Quotient.inductionOn with
    | h s =>
    induction y using Quotient.inductionOn with
    | h s' =>
    constructor
    · rintro ⟨φ, hφ⟩
      obtain ⟨n, hn⟩ := exists_translateMap_homotopic hHK e he hep φ s'
      refine ⟨n, ?_⟩
      have hφ' : Quotient.mk _ ((sectionAction (normalizerInfQuotient hHK)
          (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP φ) s') =
          (Quotient.mk _ s : SectionClasses _ _) := hφ
      have h2 := (sectionSetoid_iff hHK e he hep _ _).1 (Quotient.exact hφ')
      change n • (Quotient.mk _ (sectionMapEquiv hHK e he hep s') : MapClasses _ _) =
        Quotient.mk _ (sectionMapEquiv hHK e he hep s)
      rw [MapClasses.smul_mk]
      exact Quotient.sound (hn.symm.trans h2)
    · rintro ⟨n, hn⟩
      refine ⟨⟨rightAutHomeomorph e n⁻¹,
        rightAut_mem e he hep n⁻¹ _ (rightAutHomeomorph_apply e n⁻¹)⟩, ?_⟩
      apply (sectionClassEquiv hHK e he hep).injective
      refine Eq.trans ?_ hn
      change Quotient.mk _ (sectionMapEquiv hHK e he hep _) =
        Quotient.mk _ (translateMap n (sectionMapEquiv hHK e he hep s'))
      congr 1
      ext b
      change sectionMapEquiv hHK e he hep ((sectionAction (normalizerInfQuotient hHK)
        (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP
          ⟨rightAutHomeomorph e n⁻¹, rightAut_mem e he hep n⁻¹ _
            (rightAutHomeomorph_apply e n⁻¹)⟩) s') b = _
      rw [sectionMapEquiv_smul hHK e he hep, translateMap_apply]
      rw [autCoord_rightAut e he hep, inv_inv]

/-! ### The map `B → N ⧸ S` of a reduction -/

section ReductionMap

variable {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)

/-- **The value at `p_Q(q)` of the map `B → N ⧸ S` of an `S`-reduction** `f : Q → P|B₁`, for a
trivialization `e : N × X₁ ≅ P`: it is `n⁻¹ S` for `f(q) = e(n, c(p_Q(q), 1))`. -/
theorem sectionMapEquiv_regularSection (hep : ∀ k x, pP (e (k, x)) = x) (q : Q) :
    sectionMapEquiv hHK e he hep (regularSection hf) (pQ q) =
      (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
        NormalizerQuotient H ⧸ normalizerInfQuotient hHK) := by
  rw [sectionMapEquiv_apply]
  change etaCoord hHK e he (hf.reductionSection (pQ q)) = _
  rw [IsReduction.reductionSection_apply, etaCoord_mk]
  exact congrArg (QuotientGroup.mk (s := normalizerInfQuotient hHK)) (mul_one (topCoord e (f q))⁻¹)

/-- A map `g : B → N ⧸ S` with the values `g(p_Q(q)) = n⁻¹ S`, `f(q) = e(n, c(p_Q(q), 1))`, is the
map of the section of `f`. -/
theorem eq_sectionMapEquiv_regularSection (hep : ∀ k x, pP (e (k, x)) = x)
    {g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hg : ∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
      NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) :
    g = sectionMapEquiv hHK e he hep (regularSection hf) := by
  ext b
  obtain ⟨q, rfl⟩ := hf.hasEquivariantCharts.surjective b
  rw [hg, sectionMapEquiv_regularSection hHK e he hf hep]

end ReductionMap

include he in
/-- **Every map `B → N ⧸ S` is the map of the section of an `S`-reduction** `f : Q → P|B₁`, for a
compact Lie group `G` and closed subgroups `H ⊆ K` (Theorem V.3.1 of Bredon, *Introduction to
Compact Transformation Groups*). -/
theorem exists_isReduction_of_map [CompactSpace G] [T2Space P]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hep : ∀ k x, pP (e (k, x)) = x)
    (g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q)
      (_ : MulAction (normalizerInfQuotient hHK) Q) (pQ : Q → B) (f : Q → regularTop c hP),
      IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f ∧
        ∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
          NormalizerQuotient H ⧸ normalizerInfQuotient hHK) := by
  set s := (sectionMapEquiv hHK e he hep (hP := hP)).symm g
  have hf := isReduction_sectionSubMulAction_regularTop hHK c hP hG hH hK s
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, _, hf, fun q => ?_⟩
  rw [← sectionMapEquiv_regularSection hHK e he hf hep q]
  have hs : regularSection hf = s := Subtype.ext (reductionSection_sectionSubMulAction _
    (exists_localSection_normalizerInfQuotient hHK hH hK hG) s.1 s.2)
  rw [hs, Equiv.apply_symm_apply]

/-- **The bijection `π₀Γ(η|B₁)/Φ₀ ≅ [B, N ⧸ S]/π₀(N)` does not depend on the trivialization** of
`P` over the contractible `X₁`: two trivializations differ by an automorphism of `P`. -/
theorem secondClassInvariantsEquiv_eq [ContractibleSpace c.regular]
    (hep : ∀ k x, pP (e (k, x)) = x) (e' : NormalizerQuotient H × c.regular ≃ₜ P)
    (he' : ∀ (k k' : NormalizerQuotient H) x, e' (k * k', x) = k • e' (k', x))
    (hep' : ∀ k x, pP (e' (k, x)) = x) (x : SecondClassInvariants hHK c hP) :
    secondClassInvariantsEquiv hHK e he hep x = secondClassInvariantsEquiv hHK e' he' hep' x := by
  induction x using Quotient.inductionOn with
  | h x =>
  induction x using Quotient.inductionOn with
  | h s =>
  have hφ : e.symm.trans e' ∈ bundleAutGroup (NormalizerQuotient H) pP := by
    refine ⟨fun k z => ?_, fun z => ?_⟩
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, trivialization_symm_smul e he, he']
    · rw [Homeomorph.trans_apply, ← Prod.mk.eta (p := e.symm z), hep',
        trivialization_symm_snd e hep]
  obtain ⟨n, hn⟩ := exists_translateMap_homotopic hHK e' he' hep' ⟨_, hφ⟩ s
  have hs : sectionMapEquiv hHK e he hep s = sectionMapEquiv hHK e' he' hep'
      ((sectionAction (normalizerInfQuotient hHK)
        (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP ⟨_, hφ⟩) s) := by
    ext b
    rw [sectionMapEquiv_apply, sectionMapEquiv_apply, coe_sectionAction_smul]
    obtain ⟨⟨a, y⟩, hy⟩ := Quotient.exists_rep (s.1 b)
    rw [← hy]
    change etaCoord hHK e he (BalancedProduct.mk _ a y) =
      etaCoord hHK e' he' (etaMap _ _ (BalancedProduct.mk _ a y))
    rw [etaMap_mk, etaCoord_mk, etaCoord_mk]
    congr 2
    change (e.symm (y : P)).1 = (e'.symm (e' (e.symm (y : P)))).1
    rw [Homeomorph.symm_apply_apply]
  refine Quotient.sound ⟨n, ?_⟩
  change n • (Quotient.mk _ (sectionMapEquiv hHK e' he' hep' s) : MapClasses _ _) =
    Quotient.mk _ (sectionMapEquiv hHK e he hep s)
  rw [MapClasses.smul_mk, hs]
  exact Quotient.sound hn.symm

end Trivial

/-! ### Corollary V.6.2 -/

section Corollary

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

include hP in
/-- **The principal bundle `P → X₁` is trivial** when `X` is contractible and hereditarily
paracompact (Bredon, *Introduction to Compact Transformation Groups*, p. 257). -/
theorem exists_regular_trivialization [T2Space X] [ContractibleSpace X]
    (hX : HereditarilyParacompact X) :
    ∃ e : NormalizerQuotient H × c.regular ≃ₜ P,
      (∀ n n' x, e (n * n', x) = n • e (n', x)) ∧ ∀ n x, pP (e (n, x)) = x := by
  have : ContractibleSpace c.regular := c.contractibleSpace_regular
  have : ParacompactSpace (univ : Set X) := hX univ isOpen_univ
  have : ParacompactSpace X := (Homeomorph.Set.univ X).symm.isClosedEmbedding.paracompactSpace
  have : ParacompactSpace c.regular :=
    c.isClosed_regular.isClosedEmbedding_subtypeVal.paracompactSpace
  exact hP.exists_trivialization_of_contractibleSpace

/-- **Corollary V.6.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 257). In the
situation of Theorem V.6.1 (`TopComb.secondClassification`), let `X` be contractible. Then the
proper `G`-spaces over `X` with orbit types `G/K` over `B` and `G/H` elsewhere and regular bundle
`ρ`, up to equivalence over `X`, correspond to `[B, N ⧸ S]/π₀(N)`: homotopy classes of maps
`B → N ⧸ S` modulo translations by `N`. The bijection `Ψ` is the one of the book: for any
trivialization `e : N × X₁ ≅ P` and any `S`-reduction `f : Q → P|B₁`, the class of the map
`g : B → N ⧸ S` with `g(p_Q(q)) = n⁻¹ S` for `f(q) = e(n, c(p_Q(q), 1))` goes to the class of
`Y(ρ, (Q, f))`. Trivializations exist by `TopComb.exists_regular_trivialization`, and every map
`B → N ⧸ S` is such a `g` by `TopComb.exists_isReduction_of_map`. The base `B` need not be
connected. -/
theorem secondClassification_contractible [CompactSpace G] [T2Space P] [T2Space X]
    [ContractibleSpace X] (hX : HereditarilyParacompact X) :
    ∃ Ψ : RegularMapInvariants hHK B ≃ ProperSpaceClasses hHK c hP hτH,
      ∀ (e : NormalizerQuotient H × c.regular ≃ₜ P),
        (∀ n n' x, e (n * n', x) = n • e (n', x)) → (∀ n x, pP (e (n, x)) = x) →
        ∀ {Q : Type u} [TopologicalSpace Q] [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q]
          {pQ : Q → B} {f : Q → regularTop c hP}
          (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
          (g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)),
          (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
            NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) →
          Ψ (Quotient.mk _ (Quotient.mk _ g)) =
            Quotient.mk _ (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf) := by
  have : ContractibleSpace c.regular := c.contractibleSpace_regular
  obtain ⟨e₀, he₀, hep₀⟩ := exists_regular_trivialization c hP hX
  obtain ⟨Ψ, hΨ⟩ := secondClassification hHK c hP hG hH hK hτK hτH hX
  refine ⟨(secondClassInvariantsEquiv hHK e₀ he₀ hep₀).symm.trans Ψ, ?_⟩
  intro e he hep Q _ _ _ pQ f hf g hg
  rw [eq_sectionMapEquiv_regularSection hHK e he hf hep hg, ← hΨ hf, Equiv.trans_apply]
  congr 1
  rw [Equiv.symm_apply_eq, ← secondClassInvariantsEquiv_eq hHK e he hep e₀ he₀ hep₀]
  rfl

end Corollary

end TopComb
