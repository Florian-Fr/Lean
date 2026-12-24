module

public import TopComb.TransformationGroups.BundleExercises.ChangeOfGroups
public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups

/-!
# Extension of the structure group of a bundle

Let `ρ : G → G'` be a continuous homomorphism. For a `G`-space `E` the space
`StructureExtension ρ E = G' ×_G E` is the quotient of `G' × E` by the relation
`(g' ρ(g), x) ∼ (g', g x)`. If `E → B` is a numerable `(Γ, G)`-bundle, then `G' ×_G E → B` is a
numerable `(Γ, G')`-bundle (`isNumerable_structureExtension`); this is the first statement of
(8.22), Exercise 11, in Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987). The
structure groups act from the left; the book writes `E ×_G G'`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function TauCeti

namespace TopComb

open TwistedBundle

variable {Γ G G' : Type*} [Group Γ] [Group G] [Group G'] [TopologicalSpace Γ]
  [TopologicalSpace G] [TopologicalSpace G']

/-- The action `g · g' = g' ρ(g)⁻¹` of `G` on `G'` given by a homomorphism `ρ : G → G'`. It is the
right action `g' g = g' ρ(g)` read through inverses. -/
abbrev homRightAction (ρ : G →* G') : MulAction G G' where
  smul g x := x * (ρ g)⁻¹
  one_smul x := by
    change x * (ρ 1)⁻¹ = x
    simp
  mul_smul g h x := by
    change x * (ρ (g * h))⁻¹ = x * (ρ h)⁻¹ * (ρ g)⁻¹
    simp [mul_assoc]

/-- **The extension `G' ×_G E` of the structure group** along `ρ : G → G'`: the quotient of `G' × E`
by the relation `(g' ρ(g), x) ∼ (g', g x)`. The book writes `E ×_G G'`, with right actions. -/
def StructureExtension (ρ : G →* G') (E : Type*) [MulAction G E] : Type _ :=
  @BalancedProduct G G' E _ (homRightAction ρ) _

namespace StructureExtension

variable {ρ : G →* G'} {E : Type*} [MulAction G E]

/-- The class `[g', x]`. -/
def mk (ρ : G →* G') {E : Type*} [MulAction G E] (a : G') (x : E) : StructureExtension ρ E :=
  letI := homRightAction ρ
  BalancedProduct.mk G a x

omit [TopologicalSpace G] [TopologicalSpace G'] in
/-- Two pairs represent the same element of `G' ×_G E` if and only if they lie in one orbit of
`G`. -/
theorem mk_eq_mk_iff {a b : G'} {x y : E} :
    mk ρ a x = mk ρ b y ↔ ∃ g : G, b = a * ρ g ∧ x = g • y := by
  let := homRightAction ρ
  refine BalancedProduct.mk_eq_mk_iff.trans (exists_congr fun g => and_congr ?_ eq_comm)
  exact mul_inv_eq_iff_eq_mul

omit [TopologicalSpace G] [TopologicalSpace G'] in
/-- The defining relation `[a ρ(g), x] = [a, g x]`. -/
theorem mk_mul (a : G') (g : G) (x : E) : mk ρ (a * ρ g) x = mk ρ a (g • x) :=
  (mk_eq_mk_iff.2 ⟨g, rfl, rfl⟩).symm

omit [TopologicalSpace G] [TopologicalSpace G'] in
/-- Each element of `G' ×_G E` is represented by a pair. -/
theorem mk_surjective (z : StructureExtension ρ E) : ∃ a x, mk ρ a x = z :=
  Quotient.inductionOn z fun w => ⟨w.1, w.2, rfl⟩

/-- Maps out of `G' ×_G E`, given on classes. -/
def lift {Z : Sort*} (F : G' → E → Z) (hF : ∀ a (g : G) x, F (a * ρ g) x = F a (g • x)) :
    StructureExtension ρ E → Z :=
  letI := homRightAction ρ
  Quotient.lift (fun z : G' × E => F z.1 z.2) (by
    rintro _ ⟨a, x⟩ ⟨g, rfl⟩
    change F (a * (ρ g)⁻¹) (g • x) = F a x
    rw [← hF, inv_mul_cancel_right])

omit [TopologicalSpace G] [TopologicalSpace G'] in
/-- The value of an induced map on the class of a pair. -/
@[simp]
theorem lift_mk {Z : Sort*} (F : G' → E → Z) (hF : ∀ a (g : G) x, F (a * ρ g) x = F a (g • x))
    (a : G') (x : E) : lift F hF (mk ρ a x) = F a x := rfl

/-- The left action of `G'` on `G' ×_G E`. -/
instance : MulAction G' (StructureExtension ρ E) where
  smul b := lift (fun a x => mk ρ (b * a) x) fun a g x => by rw [← mul_assoc, mk_mul]
  one_smul z := by
    obtain ⟨a, x, rfl⟩ := mk_surjective z
    exact congrArg (mk ρ · x) (one_mul a)
  mul_smul b c z := by
    obtain ⟨a, x, rfl⟩ := mk_surjective z
    exact congrArg (mk ρ · x) (mul_assoc b c a)

omit [TopologicalSpace G] [TopologicalSpace G'] in
/-- The formula `b [a, x] = [b a, x]`. -/
@[simp]
theorem smul_mk (b a : G') (x : E) : b • mk ρ a x = mk ρ (b * a) x := rfl

/-- The action of a group `Γ` on `G' ×_G E` given by an action on `E` which commutes with `G`. -/
abbrev actingAction [MulAction Γ E] (hc : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) :
    MulAction Γ (StructureExtension ρ E) where
  smul γ := lift (fun a x => mk ρ a (γ • x)) fun a g x => by rw [mk_mul, hc]
  one_smul z := by
    obtain ⟨a, x, rfl⟩ := mk_surjective z
    exact congrArg (mk ρ a) (one_smul Γ x)
  mul_smul b c z := by
    obtain ⟨a, x, rfl⟩ := mk_surjective z
    exact congrArg (mk ρ a) (mul_smul b c x)

/-- The projection `G' ×_G E → B`, `[a, x] ↦ p x`. -/
def proj {B : Type*} {p : E → B} (hp : ∀ (g : G) x, p (g • x) = p x) :
    StructureExtension ρ E → B :=
  lift (fun _ x => p x) fun _ g x => (hp g x).symm

variable [TopologicalSpace E]

instance : TopologicalSpace (StructureExtension ρ E) :=
  inferInstanceAs (TopologicalSpace (@BalancedProduct G G' E _ (homRightAction ρ) _))

omit [TopologicalSpace G] in
/-- The projection `G' × E → G' ×_G E` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap fun z : G' × E => mk ρ z.1 z.2 :=
  isQuotientMap_quotient_mk'

variable [IsTopologicalGroup G'] [ContinuousConstSMul G E]

omit [TopologicalSpace G] in
/-- The projection `G' × E → G' ×_G E` is open. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap fun z : G' × E => mk ρ z.1 z.2 := by
  let := homRightAction ρ
  have : ContinuousConstSMul G G' := ⟨fun g => continuous_id.mul continuous_const⟩
  exact isOpenQuotientMap_quotientMk

omit [TopologicalSpace G] [IsTopologicalGroup G'] [ContinuousConstSMul G E] in
/-- The class of `(f(x), g(x))` depends continuously on `x`. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → G'} {g : X → E}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => mk ρ (f x) (g x) :=
  isQuotientMap_mk.continuous.comp (hf.prodMk hg)

instance : ContinuousSMul G' (StructureExtension ρ E) := by
  refine ⟨((IsOpenQuotientMap.id (X := G')).prodMap
    isOpenQuotientMap_mk).isQuotientMap.continuous_iff.2 ?_⟩
  exact continuous_mk (continuous_fst.mul (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)

omit [TopologicalSpace G] in
/-- The action of `Γ` on `G' ×_G E` is continuous. -/
theorem continuousSMul_actingAction [MulAction Γ E] [ContinuousSMul Γ E]
    (hc : ∀ (γ : Γ) (g : G) (x : E), γ • (g • x) = g • (γ • x)) :
    letI := actingAction (ρ := ρ) hc
    ContinuousSMul Γ (StructureExtension ρ E) := by
  let := actingAction (ρ := ρ) hc
  refine ⟨((IsOpenQuotientMap.id (X := Γ)).prodMap
    isOpenQuotientMap_mk).isQuotientMap.continuous_iff.2 ?_⟩
  exact continuous_mk (continuous_fst.comp continuous_snd)
    (continuous_fst.smul (continuous_snd.comp continuous_snd))

omit [TopologicalSpace G] [IsTopologicalGroup G'] [ContinuousConstSMul G E] in
/-- If `E → B` is an open quotient map, then so is `G' ×_G E → B`. -/
theorem isOpenQuotientMap_proj {B : Type*} [TopologicalSpace B] {p : E → B}
    (hq : IsOpenQuotientMap p) (hp : ∀ (g : G) x, p (g • x) = p x) :
    IsOpenQuotientMap (proj (ρ := ρ) hp) := by
  have h : IsOpenQuotientMap (proj (ρ := ρ) hp ∘ fun z : G' × E => mk ρ z.1 z.2) :=
    hq.comp isOpenQuotientMap_snd
  refine ⟨h.surjective.of_comp, isQuotientMap_mk.continuous_iff.2 h.continuous, fun U hU => ?_⟩
  have := h.isOpenMap _ (hU.preimage isQuotientMap_mk.continuous)
  rwa [image_comp, image_preimage_eq _ isQuotientMap_mk.surjective] at this

end StructureExtension

section Extension

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [IsTopologicalGroup G'] [CompactSpace Γ]
  [T2Space G'] {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
  [MulAction Γ E] [MulAction Γ B] {p : E → B}

/-- **Extension of the structure group of a numerable bundle** (tom Dieck, *Transformation Groups*,
(8.22), Exercise 11). Let `ρ : G → G'` be a continuous homomorphism. If `E → B` is a numerable
`(Γ, G)`-bundle, then `G' ×_G E → B` is a numerable `(Γ, G')`-bundle. -/
theorem isNumerable_structureExtension (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {ρ : G →* G'} (hρ : Continuous ρ) (h : IsTwistedBundle (1 : Γ →* MulAut G) p)
    (hn : h.IsNumerable) :
    letI := StructureExtension.actingAction (ρ := ρ) h.twist
    ∃ h' : IsTwistedBundle (1 : Γ →* MulAut G')
      (StructureExtension.proj (ρ := ρ) h.principal.proj_smul), h'.IsNumerable := by
  let := StructureExtension.actingAction (ρ := ρ) h.twist
  have := h.continuous_fiber
  have := h.continuous_total
  have := StructureExtension.continuousSMul_actingAction (ρ := ρ) h.twist
  let := h.action
  obtain ⟨F, hF⟩ := (h.isNumerable_iff_isFamilyNumerable.1 hn).exists_semilinearMap
    (continuous_extendStructure hρ) (fun _ => map_extendStructure_mem_graphFamily hΓ hρ)
  have := isTopologicalGroup (continuous_trivialTwist Γ G')
  have hFG (g : G) x : F (g • x) = (inl (ρ g) : G' ⋊[1] Γ) • F x := by
    rw [← h.action_inl, hF]
    exact congrArg (· • F x) (SemidirectProduct.map_inl _ _ _ g)
  have hFΓ (γ : Γ) x : F (γ • x) = (inr γ : G' ⋊[1] Γ) • F x := by
    rw [← h.action_inr, hF]
    exact congrArg (· • F x) (SemidirectProduct.map_inr _ _ _ γ)
  have ht (γ : Γ) (g : G') (z : StructureExtension ρ E) :
      γ • (g • z) = (1 : Γ →* MulAut G') γ g • (γ • z) := by
    obtain ⟨a, x, rfl⟩ := z.mk_surjective
    rfl
  let Φ : StructureExtension ρ E → FamilyClassifyingSpace (graphFamily (1 : Γ →* MulAut G')) :=
    StructureExtension.lift (fun a x => (inl a : G' ⋊[1] Γ) • F x) fun a g x => by
      rw [hFG, map_mul, mul_smul]
  have hi : Continuous fun z : G' × E => (inl z.1 : G' ⋊[(1 : Γ →* MulAut G')] Γ) :=
    TwistedBundle.continuous_mk (g := fun _ => 1) continuous_fst continuous_const
  have hF₂ : Continuous fun z : G' × E => F z.2 := F.continuous.comp continuous_snd
  have hΦ : Continuous Φ :=
    (StructureExtension.isQuotientMap_mk (ρ := ρ) (E := E)).continuous_iff.2 (hi.smul hF₂)
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G')) (StructureExtension ρ E) := by
    let := semidirectAction ht
    refine (isFamilyNumerable_familyClassifyingSpace _).comap ⟨⟨Φ, hΦ⟩, fun a z => ?_⟩
    obtain ⟨b, x, rfl⟩ := z.mk_surjective
    change (inl (a.left * b) : G' ⋊[1] Γ) • F (a.right • x) = a • ((inl b : G' ⋊[1] Γ) • F x)
    rw [hFΓ, ← mul_smul, ← mul_smul]
    congr 1
    ext
    · simp
    · simp
  have h' : IsTwistedBundle (1 : Γ →* MulAut G')
      (StructureExtension.proj (ρ := ρ) h.principal.proj_smul) := by
    refine isTwistedBundle_of_isFamilyNumerable ht (continuous_trivialTwist _ _)
      (StructureExtension.isOpenQuotientMap_proj h.principal.isOpenQuotientMap _) ?_ ?_ ?_ hnum
    · intro g z
      obtain ⟨a, x, rfl⟩ := z.mk_surjective
      rfl
    · intro z z' hz
      obtain ⟨a, x, rfl⟩ := z.mk_surjective
      obtain ⟨b, y, rfl⟩ := z'.mk_surjective
      obtain ⟨g, rfl⟩ := h.principal.exists_smul_eq (show p x = p y from hz)
      refine ⟨b * ρ g * a⁻¹, ?_⟩
      rw [StructureExtension.smul_mk, inv_mul_cancel_right, StructureExtension.mk_mul]
    · intro γ z
      obtain ⟨a, x, rfl⟩ := z.mk_surjective
      exact h.proj_smul γ x
  exact ⟨h', h'.isNumerable_iff_isFamilyNumerable.2 hnum⟩

end Extension

end TopComb
