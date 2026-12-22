module

public import TopComb.TransformationGroups.TwistedBundles
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Local objects and equivariant local triviality

T. tom Dieck, *Transformation Groups* (1987), Chapter I, (8.9)–(8.10), pp. 57–58.
A local object is a twisted bundle over a single orbit with Hausdorff total space. We use
the graph models of `IsTwistedBundle.exists_graphHomeomorph`. Local triviality means having
bundle maps to these models over invariant open neighborhoods in the base.

For compact Lie factors, the semidirect product is a compact Lie group: we use the
no-small-subgroups criterion, so no differentiability of the twisting action is assumed.
The slice theorem for this product then gives a map to the orbit of any point. Its
composite with the projection of the local object descends to the base.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Manifold
open scoped ContDiff

namespace TopComb

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G}

namespace TwistedBundle

/-- A subgroup sufficiently near the identity projects trivially to `Γ`; its preimage
in `G` must then be trivial as well. -/
theorem hasNoSmallSubgroups (hΓ : TopologicalGroup.HasNoSmallSubgroups Γ)
    (hG : TopologicalGroup.HasNoSmallSubgroups G) :
    TopologicalGroup.HasNoSmallSubgroups (G ⋊[α] Γ) := by
  obtain ⟨U, hU, h₁⟩ := hΓ
  obtain ⟨V, hV, h₂⟩ := hG
  refine ⟨(right ⁻¹' U) ∩ (left ⁻¹' V),
    Filter.inter_mem (continuous_right.continuousAt.preimage_mem_nhds hU)
      (continuous_left.continuousAt.preimage_mem_nhds hV), fun H hH => ?_⟩
  have hR : H.map rightHom = ⊥ :=
    h₁ _ (by rintro _ ⟨a, ha, rfl⟩; exact (hH ha).1)
  have hL : H.comap inl = ⊥ :=
    h₂ _ fun g hg => (hH (show (inl g : G ⋊[α] Γ) ∈ H from hg)).2
  refine eq_bot_iff.mpr fun a ha => ?_
  have hr : a.right = 1 := by
    have hm : a.right ∈ H.map rightHom := ⟨a, ha, rfl⟩
    rwa [hR, Subgroup.mem_bot] at hm
  have he : inl a.left = a := by
    simpa only [hr, map_one, mul_one] using inl_left_mul_inr_right a
  have hl : a.left ∈ H.comap inl := show (inl a.left : G ⋊[α] Γ) ∈ H from he.symm ▸ ha
  rw [hL, Subgroup.mem_bot] at hl
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext hl hr)

/-- The semidirect product of compact Lie groups for a continuous action is a Lie group. -/
theorem isFiniteDimRealLieGroup [CompactSpace Γ] [CompactSpace G]
    [IsTopologicalGroup Γ] [IsTopologicalGroup G]
    (hα : Continuous fun z : Γ × G => α z.1 z.2)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    TopologicalGroup.IsFiniteDimRealLieGroup (G ⋊[α] Γ) := by
  have : T2Space Γ := hΓ.1
  have : T2Space G := hG.1
  have : T2Space (G ⋊[α] Γ) := (prodHomeomorph α).symm.t2Space
  have := compactSpace (α := α)
  have := isTopologicalGroup hα
  exact isFiniteDimRealLieGroup_iff_exists_orthogonal.mpr
    (hasNoSmallSubgroups_iff_exists_orthogonal.mp
      (hasNoSmallSubgroups hΓ.hasNoSmallSubgroups hG.hasNoSmallSubgroups))

end TwistedBundle

open TwistedBundle

namespace TwistedCocycle

variable {Λ : Subgroup Γ} (t : TwistedCocycle α Λ)

/-- A graph model is a local object if its total space is Hausdorff and its projection
is a twisted bundle over the orbit. -/
def IsLocalObject : Prop :=
  letI := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
  letI := rightAction α ((G ⋊[α] Γ) ⧸ t.graph)
  T2Space ((G ⋊[α] Γ) ⧸ t.graph) ∧ IsTwistedBundle α t.proj

/-- The homogeneous space of a closed graph over a closed subgroup of a compact Lie
group is a local object, by local sections of the base quotient. -/
theorem isLocalObject_of_isClosed_graph [CompactSpace Γ] [IsTopologicalGroup G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hα : Continuous fun z : Γ × G => α z.1 z.2) (hΛ : IsClosed (Λ : Set Γ))
    (ht : IsClosed (t.graph : Set (G ⋊[α] Γ))) : t.IsLocalObject := by
  obtain ⟨-, d, cs, hL⟩ := hΓ
  let _ := cs
  have : LieGroup (𝓡 d) ∞ Γ := hL
  have : IsTopologicalGroup Γ := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have := TwistedBundle.isTopologicalGroup hα
  exact ⟨inferInstance, t.isTwistedBundle hα (exists_localSection_of_lieGroup (𝓡 d) Λ hΛ)⟩

/-- A Hausdorff structure group suffices for closedness of the graph. -/
theorem isLocalObject [CompactSpace Γ] [IsTopologicalGroup G] [T2Space G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hα : Continuous fun z : Γ × G => α z.1 z.2) (hΛ : IsClosed (Λ : Set Γ)) :
    t.IsLocalObject :=
  t.isLocalObject_of_isClosed_graph hΓ hα hΛ (t.isClosed_graph hΛ)

end TwistedCocycle

namespace IsTwistedBundle

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B}
  (h : IsTwistedBundle α p)

/-- Local triviality of a twisted bundle, in the sense of tom Dieck, p. 58:
over a `Γ`-invariant open neighborhood of each base point there is a bundle map
to a local object. We spell out both the map of total spaces and the covered map. -/
def IsLocallyTrivial (h : IsTwistedBundle α p) : Prop :=
  letI := h.action
  ∀ b : B, ∃ U : SubMulAction Γ B, IsOpen (U : Set B) ∧ b ∈ U ∧
    ∃ (Λ : Subgroup Γ) (t : TwistedCocycle α Λ), IsClosed (Λ : Set Γ) ∧ t.IsLocalObject ∧
      ∃ (F : C(↥(p ⁻¹' (U : Set B)), (G ⋊[α] Γ) ⧸ t.graph)) (f : C(U, Γ ⧸ Λ)),
        (∀ (a : G ⋊[α] Γ) z (hz : p (a • z.val) ∈ U), F ⟨a • z.val, hz⟩ = a • F z) ∧
        (∀ (γ : Γ) u, f (γ • u) = γ • f u) ∧
        (∀ z, t.proj (F z) = f ⟨p z, z.2⟩)

include h in
/-- A map of total spaces equivariant for the semidirect product descends to a
`Γ`-map on the bases. -/
theorem exists_baseMap {Λ : Subgroup Γ} (t : TwistedCocycle α Λ) (U : SubMulAction Γ B)
    (F : C(↥(p ⁻¹' (U : Set B)), (G ⋊[α] Γ) ⧸ t.graph))
    (hF : letI := h.action
          ∀ (a : G ⋊[α] Γ) z (hz : p (a • z.val) ∈ U), F ⟨a • z.val, hz⟩ = a • F z) :
    ∃ f : C(U, Γ ⧸ Λ), (∀ (γ : Γ) u, f (γ • u) = γ • f u) ∧
      (∀ z, t.proj (F z) = f ⟨p z, z.2⟩) := by
  let := h.action
  let q : C(↥(p ⁻¹' (U : Set B)), U) :=
    ⟨(U : Set B).restrictPreimage p,
      (h.principal.isOpenQuotientMap.restrictPreimage _).continuous⟩
  have hq : IsQuotientMap q := (h.principal.isOpenQuotientMap.restrictPreimage _).isQuotientMap
  let g : C(↥(p ⁻¹' (U : Set B)), Γ ⧸ Λ) := ⟨t.proj ∘ F, t.continuous_proj.comp F.continuous⟩
  have hg : Function.FactorsThrough g q := by
    intro x y hxy
    obtain ⟨k, hk⟩ := h.principal.exists_smul_eq (show p x.val = p y.val from
      congrArg Subtype.val hxy)
    have he : (inl k : G ⋊[α] Γ) • x.val = y.val := by
      change k • ((1 : Γ) • x.val) = y.val
      rw [one_smul, hk]
    have hmem : p ((inl k : G ⋊[α] Γ) • x.val) ∈ U := by rw [he]; exact y.2
    have hfy := hF (inl k) x hmem
    rw [show (⟨_, hmem⟩ : ↥(p ⁻¹' (U : Set B))) = y from Subtype.ext he] at hfy
    change t.proj (F x) = t.proj (F y)
    rw [hfy, t.proj_smul, right_inl, one_smul]
  let f := hq.lift g hg
  have hf (x) : t.proj (F x) = f (q x) :=
    (ContinuousMap.congr_fun (hq.lift_comp g hg) x).symm
  refine ⟨f, fun γ u => ?_, hf⟩
  obtain ⟨x, rfl⟩ := hq.surjective u
  let a : G ⋊[α] Γ := inr γ
  have hs : p (a • x.val) = γ • p x.val := h.proj_action a x.val
  have hx : p (a • x.val) ∈ U := hs.symm ▸ U.smul_mem γ x.2
  have hqγ : γ • q x = q ⟨a • x.val, hx⟩ := Subtype.ext hs.symm
  rw [hqγ, ← hf, ← hf, hF a x hx, t.proj_smul]
  rfl

private theorem exists_localOrbitMap {L Y : Type*} [Group L] [TopologicalSpace L]
    [CompactSpace L] [TopologicalSpace Y] [T2Space Y] [CompletelyRegularSpace Y]
    [MulAction L Y] [ContinuousSMul L Y] (hL : TopologicalGroup.IsFiniteDimRealLieGroup L)
    (y : Y) :
    ∃ V : SubMulAction L Y, IsOpen (V : Set Y) ∧ y ∈ V ∧
      ∃ f : C(V, L ⧸ stabilizer L y), ∀ (a : L) z, f (a • z) = a • f z := by
  obtain ⟨-, d, cs, h⟩ := hL
  let _ := cs
  have : LieGroup (𝓡 d) ∞ L := h
  have : IsTopologicalGroup L := topologicalGroup_of_lieGroup (𝓡 d) ∞
  obtain ⟨S, hS⟩ := exists_isSlice_of_lieGroup (G := L) (𝓡 d) y
  obtain ⟨r, hr, -⟩ := hS.exists_retraction
  let e := quotientStabilizerHomeomorphOrbit (G := L) y
  refine ⟨saturation L S, isOpen_univ_smul_of_isSlice hS, subset_saturation S hS.mem,
    ⟨e.symm ∘ r, e.symm.continuous.comp r.continuous⟩, fun a z => ?_⟩
  have he (q : L ⧸ stabilizer L y) : e (a • q) = a • e q := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    change (quotientStabilizerHomeomorphOrbit y (a • (b : L ⧸ stabilizer L y)) : Y) =
      a • (quotientStabilizerHomeomorphOrbit y (b : L ⧸ stabilizer L y) : Y)
    rw [MulAction.Quotient.smul_coe, quotientStabilizerHomeomorphOrbit_mk,
      quotientStabilizerHomeomorphOrbit_mk, smul_eq_mul, mul_smul]
  change e.symm (r (a • z)) = a • e.symm (r z)
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply, hr]

include h in
/-- **Equivariant local triviality** (tom Dieck I(8.10)). When both factors are compact
Lie groups and the total space is completely regular Hausdorff, a twisted bundle is
locally trivial as a twisted bundle. -/
theorem isLocallyTrivial [IsTopologicalGroup G] [IsTopologicalGroup Γ]
    [CompactSpace G] [CompactSpace Γ] [CompletelyRegularSpace X] [T2Space X]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : h.IsLocallyTrivial := by
  let := h.action
  have := h.continuousSMul_action
  have := h.continuous_fiber
  have := h.continuous_base
  have : T2Space G := hG.1
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : T2Space B := h.principal.orbitHomeomorph.t2Space
  have := TwistedBundle.compactSpace (α := α)
  have := TwistedBundle.isTopologicalGroup h.continuous_aut
  have hL := TwistedBundle.isFiniteDimRealLieGroup h.continuous_aut hΓ hG
  intro b
  obtain ⟨x, rfl⟩ := h.principal.surjective b
  let Λ := stabilizer Γ (p x)
  have hc : IsClosed (Λ : Set Γ) :=
    TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const)
  let t := h.isotropyCocycle (x := x) (Λ := Λ) rfl
  obtain ⟨V, hV, hx, hF⟩ := exists_localOrbitMap hL x
  have ht : stabilizer (G ⋊[α] Γ) x = t.graph := h.stabilizer_eq_graph rfl
  rw [ht] at hF
  obtain ⟨F, hF⟩ := hF
  let U : SubMulAction Γ B := {
    carrier := p '' (V : Set X)
    smul_mem' := by
      rintro γ _ ⟨z, hz, rfl⟩
      exact ⟨(inr γ : G ⋊[α] Γ) • z, V.smul_mem _ hz, h.proj_action _ _⟩ }
  have hVU : ∀ z : ↥(p ⁻¹' (U : Set B)), z.val ∈ V := by
    rintro ⟨z, y, hy, he⟩
    obtain ⟨g, rfl⟩ := h.principal.exists_smul_eq he
    have hgy := V.smul_mem (inl g : G ⋊[α] Γ) hy
    change g • ((1 : Γ) • y) ∈ V at hgy
    rw [one_smul] at hgy
    exact hgy
  let F' : C(↥(p ⁻¹' (U : Set B)), (G ⋊[α] Γ) ⧸ t.graph) :=
    ⟨fun z => F ⟨z.val, hVU z⟩, F.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have he (a : G ⋊[α] Γ) (z : ↥(p ⁻¹' (U : Set B))) (hz : p (a • z.val) ∈ U) :
      F' ⟨a • z.val, hz⟩ = a • F' z := hF a ⟨z.val, hVU z⟩
  obtain ⟨f, hf, hcovers⟩ := h.exists_baseMap t U F' he
  exact ⟨U, h.principal.isOpenMap _ hV, ⟨x, hx, rfl⟩, Λ, t, hc,
    t.isLocalObject hΓ h.continuous_aut hc, F', f, he, hf, hcovers⟩

end IsTwistedBundle

end TopComb
