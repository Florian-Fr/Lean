module

public import TopComb.TransformationGroups.BundleExercises.StructureExtension
public import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels
public import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable

/-!
# Bundles under a change of the acting group

Let `Γ` be a compact Lie group, `Λ` a closed subgroup and `G` a Hausdorff topological group. As in
(8.22), Exercises 5 and 6, of Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter,
1987):

* `isNumerable_twistedProduct`: if `E → B` is a numerable `(Λ, G)`-bundle, then
  `Γ ×_Λ E → Γ ×_Λ B` is a numerable `(Γ, G)`-bundle;
* `IsTwistedBundle.restrictActing`: the restriction of a `(Γ, α, G)`-bundle to `Λ`;
* `IsTwistedBundle.IsNumerable.restrictActing`, `IsTwistedBundle.IsUniversal.restrictActing`: the
  restriction to `Λ` of a numerable `(Γ, G)`-bundle is a numerable `(Λ, G)`-bundle, and the
  restriction of a universal bundle is universal.

For the second statement the local objects are restricted. The local object of a crossed map
`t : Λ' → G` arises from the numerable `(Λ, Λ')`-bundle `Γ → Γ/Λ'` by extension of the structure
group along `t⁻¹`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function

namespace TopComb

open TwistedBundle

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {Λ : Subgroup Γ}

/-! ### Induced bundles -/

/-- An action of `G` on `E` which commutes with `Λ` gives the action `g [γ, x] = [γ, g x]` on
`Γ ×_Λ E`. -/
abbrev twistedProductStructureAction (Λ : Subgroup Γ) {E : Type*} [MulAction G E] [MulAction Λ E]
    (hc : ∀ (a : Λ) (g : G) (x : E), a • (g • x) = g • (a • x)) :
    MulAction G (TwistedProduct Λ E) where
  smul g := TwistedProduct.map (g • ·) fun a x => (hc a g x).symm
  one_smul z := by
    obtain ⟨γ, x, rfl⟩ := z.mk_surjective
    exact (TwistedProduct.map_mk _ _ γ x).trans (congrArg _ (one_smul G x))
  mul_smul g h z := by
    obtain ⟨γ, x, rfl⟩ := z.mk_surjective
    refine (TwistedProduct.map_mk _ _ γ x).trans (Eq.trans ?_ (congrArg
      (TwistedProduct.map (g • ·) fun a x => (hc a g x).symm)
        (TwistedProduct.map_mk (h • ·) (fun a x => (hc a h x).symm) γ x)).symm)
    exact (congrArg (TwistedProduct.mk (H := Λ) γ) (mul_smul g h x)).trans
      (TwistedProduct.map_mk _ _ γ _).symm

omit [TopologicalSpace Γ] [TopologicalSpace G] in
/-- The formula `g [γ, x] = [γ, g x]`. -/
theorem twistedProduct_structure_smul_mk {E : Type*} [MulAction G E] [MulAction Λ E]
    (hc : ∀ (a : Λ) (g : G) (x : E), a • (g • x) = g • (a • x)) (g : G) (γ : Γ) (x : E) :
    letI := twistedProductStructureAction Λ hc
    g • (TwistedProduct.mk γ x : TwistedProduct Λ E) = TwistedProduct.mk γ (g • x) :=
  TwistedProduct.map_mk _ _ γ x

section Induced

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [T2Space G]
  {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction Λ E]
  [MulAction Λ B] {p : E → B}

/-- **Induction of bundles** (tom Dieck, *Transformation Groups*, (8.22), Exercise 5). Let `Λ` be a
closed subgroup of the compact Lie group `Γ`. If `E → B` is a numerable `(Λ, G)`-bundle, then
`Γ ×_Λ E → Γ ×_Λ B` is a numerable `(Γ, G)`-bundle. -/
theorem isNumerable_twistedProduct (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hΛ : IsClosed (Λ : Set Γ)) (h : IsTwistedBundle (1 : Λ →* MulAut G) p)
    (hn : h.IsNumerable) :
    letI := twistedProductStructureAction Λ h.twist
    ∃ h' : IsTwistedBundle (1 : Γ →* MulAut G)
      (TwistedProduct.map p h.proj_smul : TwistedProduct Λ E → TwistedProduct Λ B),
        h'.IsNumerable := by
  let := twistedProductStructureAction Λ h.twist
  have hgs (g : G) (γ : Γ) (x : E) :
      g • (TwistedProduct.mk γ x : TwistedProduct Λ E) = TwistedProduct.mk γ (g • x) :=
    twistedProduct_structure_smul_mk h.twist g γ x
  have := h.continuous_fiber
  have := h.continuous_total
  have := h.continuous_base
  have : ContinuousSMul G (TwistedProduct Λ E) := by
    refine ⟨TwistedProduct.continuous_prod_iff.2 ?_⟩
    have h1 : Continuous fun z : G × Γ × E => (z.2.1, z.1 • z.2.2) :=
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.smul (continuous_snd.comp continuous_snd))
    exact ((TwistedProduct.continuous_mk' (H := Λ) (A := E)).comp h1).congr fun z =>
      (hgs z.1 z.2.1 z.2.2).symm
  let := h.action
  obtain ⟨F, hF⟩ := (h.isNumerable_iff_isFamilyNumerable.1 hn).exists_semilinearMap
    (continuous_extendActing Λ) (fun _ => map_extendActing_mem_graphFamily hΓ hΛ)
  have := isTopologicalGroup (continuous_trivialTwist Γ G)
  have hFG (g : G) x : F (g • x) = (inl g : G ⋊[(1 : Γ →* MulAut G)] Γ) • F x := by
    rw [← h.action_inl, hF]
    exact congrArg (· • F x) (SemidirectProduct.map_inl _ _ _ g)
  have hFΛ (a : Λ) x : F (a • x) = (inr (a : Γ) : G ⋊[(1 : Γ →* MulAut G)] Γ) • F x := by
    rw [← h.action_inr, hF]
    exact congrArg (· • F x) (SemidirectProduct.map_inr _ _ _ a)
  have ht (γ : Γ) (g : G) (z : TwistedProduct Λ E) :
      γ • (g • z) = (1 : Γ →* MulAut G) γ g • (γ • z) := by
    obtain ⟨δ, x, rfl⟩ := z.mk_surjective
    change γ • (g • _) = g • (γ • _)
    rw [hgs, TwistedProduct.smul_mk, TwistedProduct.smul_mk, hgs]
  let Φ : TwistedProduct Λ E → FamilyClassifyingSpace (graphFamily (1 : Γ →* MulAut G)) :=
    TwistedProduct.lift (fun γ x => (inr γ : G ⋊[1] Γ) • F x) fun γ a x => by
      rw [hFΛ, map_mul, mul_smul]
  have hΦm (γ : Γ) x : Φ (TwistedProduct.mk γ x) = (inr γ : G ⋊[1] Γ) • F x :=
    TwistedProduct.lift_mk _ _ γ x
  have hi : Continuous fun z : Γ × E => (inr z.1 : G ⋊[(1 : Γ →* MulAut G)] Γ) :=
    TwistedBundle.continuous_mk (f := fun _ => 1) continuous_const continuous_fst
  have hF₂ : Continuous fun z : Γ × E => F z.2 := F.continuous.comp continuous_snd
  have hΦ : Continuous Φ := TwistedProduct.continuous_lift (hi.smul hF₂)
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G)) (TwistedProduct Λ E) := by
    let := semidirectAction ht
    refine (isFamilyNumerable_familyClassifyingSpace _).comap ⟨⟨Φ, hΦ⟩, fun a z => ?_⟩
    obtain ⟨γ, x, rfl⟩ := z.mk_surjective
    change Φ (a.left • (a.right • _)) = a • Φ _
    rw [TwistedProduct.smul_mk, hgs, hΦm, hΦm, hFG, ← mul_smul, ← mul_smul]
    congr 1
    ext
    · simp
    · simp
  have hq : IsOpenQuotientMap
      (TwistedProduct.map p h.proj_smul : TwistedProduct Λ E → TwistedProduct Λ B) := by
    have hp := h.principal.isOpenQuotientMap
    refine ⟨fun z => ?_, TwistedProduct.continuous_map hp.continuous,
      TwistedProduct.isOpenMap_map hp.isOpenMap⟩
    obtain ⟨γ, b, rfl⟩ := z.mk_surjective
    obtain ⟨x, rfl⟩ := hp.surjective b
    exact ⟨TwistedProduct.mk γ x, TwistedProduct.map_mk _ _ _ _⟩
  have h' : IsTwistedBundle (1 : Γ →* MulAut G)
      (TwistedProduct.map p h.proj_smul : TwistedProduct Λ E → TwistedProduct Λ B) := by
    refine isTwistedBundle_of_isFamilyNumerable ht (continuous_trivialTwist _ _) hq ?_ ?_ ?_ hnum
    · intro g z
      obtain ⟨γ, x, rfl⟩ := z.mk_surjective
      rw [hgs, TwistedProduct.map_mk, TwistedProduct.map_mk, h.principal.proj_smul]
    · intro z z' hz
      obtain ⟨γ, x, rfl⟩ := z.mk_surjective
      obtain ⟨δ, y, rfl⟩ := z'.mk_surjective
      rw [TwistedProduct.map_mk, TwistedProduct.map_mk] at hz
      obtain ⟨a, rfl, ha⟩ := (TwistedProduct.mk_eq_mk_iff (H := Λ) (a := p x) (a' := p y)).1 hz
      rw [← h.proj_smul] at ha
      obtain ⟨g, hg⟩ := h.principal.exists_smul_eq ha
      exact ⟨g, by rw [hgs, hg, TwistedProduct.mk_mul_smul]⟩
    · exact TwistedProduct.map_smul p h.proj_smul
  exact ⟨h', h'.isNumerable_iff_isFamilyNumerable.2 hnum⟩

end Induced

/-! ### Restricted bundles -/

section Restricted

variable {α : Γ →* MulAut G} {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  [MulAction G E] [MulAction Γ E] [MulAction Γ B] {p : E → B}

/-- The restriction of a `(Γ, α, G)`-bundle to a subgroup `Λ` of `Γ` is a
`(Λ, α|Λ, G)`-bundle. -/
theorem IsTwistedBundle.restrictActing (h : IsTwistedBundle α p) (Λ : Subgroup Γ) :
    IsTwistedBundle (α.comp Λ.subtype) p :=
  have := h.continuous_total
  have := h.continuous_base
  { continuous_aut := h.continuous_aut.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    principal := h.principal
    continuous_fiber := h.continuous_fiber
    continuous_total := inferInstance
    continuous_base := inferInstance
    proj_smul := fun a x => h.proj_smul a x
    twist := fun a g x => h.twist a g x }

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ] [T2Space G]

/-- The restriction to a closed subgroup `Λ` of the local object of a crossed map `t : Λ' → G`,
`Λ' ≤ Γ`, is numerable. -/
theorem TwistedCocycle.isFamilyNumerable_restrictActing
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ))
    {Λ' : Subgroup Γ} (hΛ' : IsClosed (Λ' : Set Γ))
    (t : TwistedCocycle (1 : Γ →* MulAut G) Λ') :
    letI := MulAction.compHom ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ t.graph) (extendActing G Λ)
    IsFamilyNumerable (graphFamily (1 : Λ →* MulAut G))
      ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ t.graph) := by
  let := MulAction.compHom ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ t.graph) (extendActing G Λ)
  have : T2Space Γ := hΓ.1
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 hΛ.isCompact
  have : CompactSpace Λ' := isCompact_iff_compactSpace.1 hΛ'.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ Λ hΛ
  have hL' := isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ Λ' hΛ'
  -- the numerable `(Λ, Λ')`-bundle `Γ → Γ/Λ'`
  let : MulAction Λ' Γ := cosetRightAction Λ'
  have : ContinuousSMul Λ' Γ :=
    ⟨continuous_snd.mul (continuous_subtype_val.comp continuous_fst).inv⟩
  have ht (a : Λ) (b : Λ') (γ : Γ) : a • (b • γ) = (1 : Λ →* MulAut Λ') a b • (a • γ) :=
    (mul_assoc (a : Γ) γ (b : Γ)⁻¹).symm
  have := isTopologicalGroup (continuous_trivialTwist Λ Λ')
  have : CompactSpace (Λ' ⋊[(1 : Λ →* MulAut Λ')] Λ) := compactSpace
  have hnum : letI := semidirectAction ht
      IsFamilyNumerable (graphFamily (1 : Λ →* MulAut Λ')) Γ := by
    let := semidirectAction ht
    have := continuousSMul_semidirectAction ht
    refine isFamilyNumerable_of_paracompactSpace
      (isFiniteDimRealLieGroup (continuous_trivialTwist Λ Λ') hL hL') fun γ => ?_
    refine (mem_graphFamily_iff hL (continuous_trivialTwist Λ Λ')).2 ⟨?_, fun b hb => ?_⟩
    · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    · have h1 : γ * (b : Γ)⁻¹ = γ := (semidirectAction_inl ht b γ).symm.trans hb
      exact Subtype.ext (inv_eq_one.1 (mul_eq_left.1 h1))
  have hb : IsTwistedBundle (1 : Λ →* MulAut Λ') (QuotientGroup.mk : Γ → Γ ⧸ Λ') := by
    refine isTwistedBundle_of_isFamilyNumerable ht (continuous_trivialTwist Λ Λ')
      QuotientGroup.isOpenQuotientMap_mk (fun b γ => ?_) (fun γ δ h => ?_) (fun _ _ => rfl) hnum
    · exact QuotientGroup.mk_mul_of_mem γ (Λ'.inv_mem b.2)
    · refine ⟨⟨_, QuotientGroup.eq.1 h⟩⁻¹, ?_⟩
      change γ * ((γ⁻¹ * δ)⁻¹)⁻¹ = δ
      group
  -- extension of the structure group along `t⁻¹`
  let ρ : Λ' →* G := MonoidHom.mk' (fun b => (t.toFun b)⁻¹) fun a b => by
    rw [t.cocycle, mul_inv_rev]
    rfl
  have hρ : Continuous ρ := t.continuous.inv
  obtain ⟨h', hn'⟩ := isNumerable_structureExtension hL hρ hb
    (hb.isNumerable_iff_isFamilyNumerable.2 hnum)
  let := StructureExtension.actingAction (ρ := ρ) hb.twist
  let := h'.action
  let q : (G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ t.graph → StructureExtension ρ Γ :=
    Quotient.lift (fun a => StructureExtension.mk ρ a.left a.right) (by
      intro a c hac
      obtain ⟨b, hb⟩ := QuotientGroup.leftRel_apply.1 hac
      have hc : c = a * t.graphHom b := by rw [hb, mul_inv_cancel_left]
      refine StructureExtension.mk_eq_mk_iff.2 ⟨b, congrArg left hc, ?_⟩
      rw [hc]
      exact (mul_inv_cancel_right a.right (b : Γ)).symm)
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    (StructureExtension.continuous_mk continuous_left continuous_right)
  refine (h'.isNumerable_iff_isFamilyNumerable.1 hn').comap ⟨⟨q, hq⟩, fun a x => ?_⟩
  induction x using QuotientGroup.induction_on with | H c => rfl

/-- **Restriction to a closed subgroup.** A numerable `(Γ, G)`-space is numerable for the closed
subgroup `Λ ≤ Γ`. -/
theorem isFamilyNumerable_restrictActing (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hΛ : IsClosed (Λ : Set Γ)) {X : Type*} [TopologicalSpace X]
    [MulAction (G ⋊[(1 : Γ →* MulAut G)] Γ) X]
    (hX : IsFamilyNumerable (graphFamily (1 : Γ →* MulAut G)) X) :
    letI := MulAction.compHom X (extendActing G Λ)
    IsFamilyNumerable (graphFamily (1 : Λ →* MulAut G)) X := by
  let := MulAction.compHom X (extendActing G Λ)
  obtain ⟨J, U, K, f, t, -, hK, hfc, hfe, htU, hti⟩ := hX
  refine IsFamilyNumerable.of_posSet (fun j => t j) (fun j x => t.nonneg j x)
    (fun x => hasSum_partitionOfUnity t x) (fun j a x => hti j (extendActing G Λ a) x) fun j => ?_
  let := MulAction.compHom ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ K j) (extendActing G Λ)
  have hq : IsFamilyNumerable (graphFamily (1 : Λ →* MulAut G))
      ((G ⋊[(1 : Γ →* MulAut G)] Γ) ⧸ K j) := by
    obtain ⟨i, hi⟩ := hK j
    have := i.t.isFamilyNumerable_restrictActing hΓ hΛ i.closed
    rwa [show i.t.graph = K j from hi] at this
  have hU (x : X) (hx : 0 < t j x) : x ∈ U j := htU j hx.ne'
  exact hq.comap
    ⟨⟨fun x => f j ⟨x.1, hU x.1 x.2⟩, (hfc j).comp (continuous_subtype_val.subtype_mk _)⟩,
      fun a x => hfe j (extendActing G Λ a) ⟨x.1, hU x.1 x.2⟩⟩

variable {h : IsTwistedBundle (1 : Γ →* MulAut G) p}

/-- The restriction of a numerable `(Γ, G)`-bundle to a closed subgroup `Λ` of `Γ` is a numerable
`(Λ, G)`-bundle. -/
theorem IsTwistedBundle.IsNumerable.restrictActing (hn : h.IsNumerable)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ)) :
    (show IsTwistedBundle (1 : Λ →* MulAut G) p from h.restrictActing Λ).IsNumerable := by
  let := h.action
  exact (IsTwistedBundle.isNumerable_iff_isFamilyNumerable _).2
    (isFamilyNumerable_restrictActing hΓ hΛ (h.isNumerable_iff_isFamilyNumerable.1 hn))

/-- **Restriction of universal bundles** (tom Dieck, *Transformation Groups*, (8.22), Exercise 6).
The restriction of a universal `(Γ, G)`-bundle to a closed subgroup `Λ` of the compact Lie group `Γ`
is a universal `(Λ, G)`-bundle. -/
theorem IsTwistedBundle.IsUniversal.restrictActing (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ)) :
    (show IsTwistedBundle (1 : Λ →* MulAut G) p from h.restrictActing Λ).IsUniversal := by
  refine (IsTwistedBundle.isUniversal_iff _).2 ⟨hu.1.restrictActing hΓ hΛ, fun H hH => ?_⟩
  let := h.action
  obtain ⟨y₀, k, hk, hk0, hk1⟩ :=
    hu.subgroupContractible (map_extendActing_mem_graphFamily hΓ hΛ hH)
  exact ⟨y₀, k, fun t a ha y => hk t _ (Subgroup.mem_map_of_mem _ ha) y, hk0, hk1⟩

end Restricted

end TopComb
