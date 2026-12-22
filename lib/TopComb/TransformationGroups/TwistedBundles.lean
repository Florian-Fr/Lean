module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocalAtTarget
public import TopComb.TransformationGroups.PrincipalBundleMaps

/-!
# Twisted equivariant principal bundles

T. tom Dieck, *Transformation Groups* (1987), Chapter I, (8.7) and (8.9), pp. 56–58.
For a continuous action of `Γ` by automorphisms `α` of `G`, the usual product topology makes
Mathlib's `G ⋊[α] Γ` a topological group (the order of the factors is reversed in the book).
The structure group acts on the left, so the action of `(g, γ)` is `x ↦ g • (γ • x)`, in the
book's notation `x ↦ (γ x) g⁻¹`.

* `IsTwistedBundle`: an equivariant principal bundle with this compatibility law.
* `TwistedCocycle`: graph data over a subgroup `Λ ≤ Γ`. With the left action convention, the
  stabilizer at a point over the identity coset is the graph `{(t(λ)⁻¹, λ)}`, where
  `λ • x = t(λ) • x` and `t(λλ') = α_λ(t(λ')) t(λ)`.
* `TwistedCocycle.isTwistedBundle`: the resulting homogeneous space projects to `Γ/Λ` as a
  twisted bundle whenever `Γ → Γ/Λ` has local sections.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct

namespace TopComb

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G}

namespace TwistedBundle

/-- The product topology on the semidirect product. -/
scoped instance : TopologicalSpace (G ⋊[α] Γ) :=
  TopologicalSpace.induced equivProd inferInstance

/-- Forget the group law and identify the semidirect product with the product space. -/
def prodHomeomorph (α : Γ →* MulAut G) : (G ⋊[α] Γ) ≃ₜ G × Γ where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

theorem continuous_left : Continuous (left : G ⋊[α] Γ → G) :=
  continuous_fst.comp (prodHomeomorph α).continuous

theorem continuous_right : Continuous (right : G ⋊[α] Γ → Γ) :=
  continuous_snd.comp (prodHomeomorph α).continuous

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → G} {g : X → Γ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (⟨f x, g x⟩ : G ⋊[α] Γ) :=
  (prodHomeomorph α).symm.continuous.comp (hf.prodMk hg)

/-- Joint continuity of the automorphisms is enough to topologize the semidirect product. -/
theorem isTopologicalGroup [IsTopologicalGroup Γ] [IsTopologicalGroup G]
    (hα : Continuous fun z : Γ × G => α z.1 z.2) : IsTopologicalGroup (G ⋊[α] Γ) where
  continuous_mul := continuous_mk
    ((continuous_left.comp continuous_fst).mul (hα.comp
      ((continuous_right.comp continuous_fst).prodMk (continuous_left.comp continuous_snd))))
    ((continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd))
  continuous_inv := continuous_mk
    (hα.comp (continuous_right.inv.prodMk continuous_left.inv)) continuous_right.inv

/-- A compact structure group and a compact acting group give a compact semidirect product. -/
theorem compactSpace [CompactSpace Γ] [CompactSpace G] : CompactSpace (G ⋊[α] Γ) :=
  (prodHomeomorph α).symm.compactSpace

/-- Restrict an action to the normal factor of the semidirect product. -/
abbrev leftAction (α : Γ →* MulAut G) (X : Type*) [MulAction (G ⋊[α] Γ) X] : MulAction G X :=
  MulAction.compHom X (inl : G →* G ⋊[α] Γ)

/-- Restrict an action to the acting factor of the semidirect product. -/
abbrev rightAction (α : Γ →* MulAut G) (X : Type*) [MulAction (G ⋊[α] Γ) X] : MulAction Γ X :=
  MulAction.compHom X (inr : Γ →* G ⋊[α] Γ)

omit [TopologicalSpace Γ] [TopologicalSpace G] in
theorem smul_twist {X : Type*} [MulAction (G ⋊[α] Γ) X] (γ : Γ) (g : G) (x : X) :
    (inr γ : G ⋊[α] Γ) • ((inl g : G ⋊[α] Γ) • x) =
      (inl (α γ g) : G ⋊[α] Γ) • ((inr γ : G ⋊[α] Γ) • x) := by
  rw [← mul_smul, ← mul_smul, inl_aut, map_inv, inv_mul_cancel_right]

end TwistedBundle

open TwistedBundle

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B}

/-- A `(Γ, α, G)`-bundle, tom Dieck I(8.7). The group on the base is `Γ`, and the
structure group `G` acts on the total space by left translations in the charts. -/
structure IsTwistedBundle (α : Γ →* MulAut G) (p : X → B) : Prop where
  continuous_aut : Continuous fun z : Γ × G => α z.1 z.2
  principal : HasEquivariantCharts G p
  continuous_fiber : ContinuousSMul G X
  continuous_total : ContinuousSMul Γ X
  continuous_base : ContinuousSMul Γ B
  proj_smul : ∀ (γ : Γ) (x : X), p (γ • x) = γ • p x
  twist : ∀ (γ : Γ) (g : G) (x : X), γ • (g • x) = α γ g • (γ • x)

namespace IsTwistedBundle

variable (h : IsTwistedBundle α p)
include h

/-- The action of the full semidirect product on the total space. -/
abbrev action (h : IsTwistedBundle α p) : MulAction (G ⋊[α] Γ) X where
  smul a x := a.left • (a.right • x)
  one_smul x := by
    change (1 : G) • ((1 : Γ) • x) = x
    rw [one_smul, one_smul]
  mul_smul a b x := by
    change (a.left * α a.right b.left) • ((a.right * b.right) • x) =
      a.left • (a.right • (b.left • (b.right • x)))
    rw [mul_smul, mul_smul, h.twist]

theorem continuousSMul_action : letI := h.action; ContinuousSMul (G ⋊[α] Γ) X := by
  let := h.action
  let := h.continuous_total
  let := h.continuous_fiber
  exact ⟨(continuous_left.comp continuous_fst).smul
    ((continuous_right.comp continuous_fst).smul continuous_snd)⟩

theorem proj_action (a : G ⋊[α] Γ) (x : X) :
    letI := h.action
    p (a • x) = a.right • p x := by
  change p (a.left • (a.right • x)) = _
  rw [h.principal.proj_smul, h.proj_smul]

end IsTwistedBundle

/-- The crossed map on the isotropy group of a base point, with the conventions of
tom Dieck, p. 57. -/
structure TwistedCocycle (α : Γ →* MulAut G) (Λ : Subgroup Γ) where
  toFun : Λ → G
  continuous : Continuous toFun
  cocycle : ∀ a b : Λ, toFun (a * b) = α a (toFun b) * toFun a

namespace TwistedCocycle

variable {Λ : Subgroup Γ} (t : TwistedCocycle α Λ)

@[simp] theorem map_one : t.toFun 1 = 1 := by
  have h := t.cocycle 1 1
  simpa using h.symm

/-- The group embedding of `Λ` with image the graph subgroup. -/
def graphHom : Λ →* G ⋊[α] Γ where
  toFun a := ⟨(t.toFun a)⁻¹, a⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change (t.toFun (a * b))⁻¹ = (t.toFun a)⁻¹ * α a (t.toFun b)⁻¹
      rw [t.cocycle, mul_inv_rev, map_inv]
    · rfl

/-- The graph of the cocycle as a subgroup of the semidirect product. -/
def graph : Subgroup (G ⋊[α] Γ) := t.graphHom.range

theorem mem_graph_iff (a : G ⋊[α] Γ) :
    a ∈ t.graph ↔ ∃ ha : a.right ∈ Λ, a.left = (t.toFun ⟨a.right, ha⟩)⁻¹ := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.2, rfl⟩
  · rintro ⟨ha, h⟩
    exact ⟨⟨a.right, ha⟩, SemidirectProduct.ext h.symm rfl⟩

theorem isClosed_graph [IsTopologicalGroup G] [T2Space G] (hΛ : IsClosed (Λ : Set Γ)) :
    IsClosed (t.graph : Set (G ⋊[α] Γ)) := by
  let S := (right : G ⋊[α] Γ → Γ) ⁻¹' (Λ : Set Γ)
  let r : S → Λ := fun a => ⟨a.val.right, a.property⟩
  have hr : Continuous r := (continuous_right.comp continuous_subtype_val).subtype_mk _
  have hS : IsClosed S := hΛ.preimage continuous_right
  have h := hS.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_eq (continuous_left.comp continuous_subtype_val) (t.continuous.comp hr).inv)
  convert h using 1
  ext a
  change a ∈ t.graph ↔ _
  rw [t.mem_graph_iff]
  exact ⟨fun ⟨ha, e⟩ => ⟨⟨a, ha⟩, e, rfl⟩, by rintro ⟨x, e, rfl⟩; exact ⟨x.2, e⟩⟩

/-! ### The bundle of a graph -/

/-- The projection of the homogeneous space of the graph subgroup. -/
def proj : ((G ⋊[α] Γ) ⧸ t.graph) → Γ ⧸ Λ :=
  Quotient.lift (fun a : G ⋊[α] Γ => (a.right : Γ ⧸ Λ)) fun a b hab => by
    obtain ⟨h, -⟩ := (t.mem_graph_iff _).mp (QuotientGroup.leftRel_apply.mp hab)
    exact QuotientGroup.eq.mpr h

@[simp] theorem proj_mk (a : G ⋊[α] Γ) :
    t.proj (a : (G ⋊[α] Γ) ⧸ t.graph) = (a.right : Γ ⧸ Λ) :=
  rfl

theorem continuous_proj : Continuous t.proj :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    (QuotientGroup.continuous_mk.comp continuous_right)

theorem proj_smul (a : G ⋊[α] Γ) (z : (G ⋊[α] Γ) ⧸ t.graph) :
    t.proj (a • z) = a.right • t.proj z := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
  rw [MulAction.Quotient.smul_coe, proj_mk, proj_mk, MulAction.Quotient.smul_coe]
  rfl

/-- Over a fixed representative of the base coset, the first coordinate is unique. -/
theorem mk_injective (γ : Γ) :
    Function.Injective fun g : G => ((⟨g, γ⟩ : G ⋊[α] Γ) : (G ⋊[α] Γ) ⧸ t.graph) := by
  intro g k h
  obtain ⟨a, ha⟩ := QuotientGroup.eq.mp h
  have ha1 : a = 1 := Subtype.ext ((congrArg right ha).trans (inv_mul_cancel γ))
  rw [ha1, _root_.map_one] at ha
  exact congrArg left (inv_mul_eq_one.mp ha.symm)

/-- Changing the representative of the base coset by `λ` translates the fiber coordinate
by `α_γ(t(λ))`. -/
theorem mk_mul (γ : Γ) (a : G ⋊[α] Γ) (ha : γ⁻¹ * a.right ∈ Λ) :
    ((⟨a.left * α γ (t.toFun ⟨_, ha⟩), γ⟩ : G ⋊[α] Γ) : (G ⋊[α] Γ) ⧸ t.graph) =
      (a : (G ⋊[α] Γ) ⧸ t.graph) := by
  let b : Λ := ⟨_, ha⟩
  have hb : t.graphHom b ∈ t.graph := ⟨b, rfl⟩
  rw [← QuotientGroup.mk_mul_of_mem _ hb]
  apply congrArg QuotientGroup.mk
  apply SemidirectProduct.ext
  · change a.left * α γ (t.toFun b) * α γ (t.toFun b)⁻¹ = a.left
    rw [map_inv, mul_inv_cancel_right]
  · exact mul_inv_cancel_left γ a.right

section Charts

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G]
  (hα : Continuous fun z : Γ × G => α z.1 z.2)
  {U : Set (Γ ⧸ Λ)} {σ : U → Γ} (hσ : Continuous σ)
  (hs : ∀ u : U, (σ u : Γ ⧸ Λ) = u)

/-- For a section `σ : U → Γ`, send `(g,u)` to the coset of `(g,σ(u))`. -/
def chartMap (hs : ∀ u : U, (σ u : Γ ⧸ Λ) = u) (z : G × U) : ↥(t.proj ⁻¹' U) :=
  ⟨(⟨z.1, σ z.2⟩ : G ⋊[α] Γ), show (σ z.2 : Γ ⧸ Λ) ∈ U from hs z.2 ▸ z.2.property⟩

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem proj_chartMap (z : G × U) : t.proj (t.chartMap hs z) = z.2 :=
  hs z.2

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem chartMap_bijective : Function.Bijective (t.chartMap hs) := by
  constructor
  · rintro ⟨g, u⟩ ⟨k, v⟩ h
    have huv : u = v := Subtype.ext ((t.proj_chartMap hs (g, u)).symm.trans
      ((congrArg (fun z => t.proj (Subtype.val z)) h).trans (t.proj_chartMap hs (k, v))))
    subst v
    exact Prod.ext (t.mk_injective (σ u) (congrArg Subtype.val h)) rfl
  · rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    let u : U := ⟨(a.right : Γ ⧸ Λ), hz⟩
    have hu : (σ u)⁻¹ * a.right ∈ Λ := QuotientGroup.eq.mp (hs u)
    exact ⟨(a.left * α (σ u) (t.toFun ⟨_, hu⟩), u), Subtype.ext (t.mk_mul _ _ hu)⟩

include hα hσ in
/-- Continuity of the inverse chart by descent along the open quotient map. -/
theorem continuous_chartMap_symm :
    Continuous (Equiv.ofBijective _ (t.chartMap_bijective hs)).symm := by
  have := TwistedBundle.isTopologicalGroup hα
  let V := t.proj ⁻¹' U
  let q := (QuotientGroup.mk : G ⋊[α] Γ → (G ⋊[α] Γ) ⧸ t.graph)
  let b : ↥(q ⁻¹' V) → U := fun a => ⟨(a.val.right : Γ ⧸ Λ), a.2⟩
  have hb : Continuous b := (QuotientGroup.continuous_mk.comp
    (continuous_right.comp continuous_subtype_val)).subtype_mk _
  let l : ↥(q ⁻¹' V) → Λ := fun a =>
    ⟨(σ (b a))⁻¹ * a.val.right, QuotientGroup.eq.mp (hs (b a))⟩
  have hc := hσ.comp hb
  have hl : Continuous l := (hc.inv.mul (continuous_right.comp continuous_subtype_val)).subtype_mk _
  let e := Equiv.ofBijective _ (t.chartMap_bijective hs)
  have he : e.symm ∘ V.restrictPreimage q =
      fun a => (a.val.left * α (σ (b a)) (t.toFun (l a)), b a) := by
    funext a
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    exact Subtype.ext (t.mk_mul (σ (b a)) a.1 (l a).2).symm
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.restrictPreimage V).continuous_comp_iff.mp
  rw [he]
  exact ((continuous_left.comp continuous_subtype_val).mul
    (hα.comp (hc.prodMk (t.continuous.comp hl)))).prodMk hb

/-- A principal chart from a local section of the base quotient. -/
def chart (hα : Continuous fun z : Γ × G => α z.1 z.2) (hU : IsOpen U)
    (hσ : Continuous σ) (hs : ∀ u : U, (σ u : Γ ⧸ Λ) = u) : BundleChart G t.proj where
  base := U
  isOpen_base := hU
  toHomeomorph := {
    toEquiv := Equiv.ofBijective _ (t.chartMap_bijective hs)
    continuous_toFun := (QuotientGroup.continuous_mk.comp
      (TwistedBundle.continuous_mk continuous_fst (hσ.comp continuous_snd))).subtype_mk _
    continuous_invFun := t.continuous_chartMap_symm hα hσ hs }
  proj_toHomeomorph := t.proj_chartMap hs

theorem chart_equivariant (hU : IsOpen U) :
    letI := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
    (t.chart hα hU hσ hs).IsEquivariant := by
  intro g k u
  change ((⟨g * k, σ u⟩ : G ⋊[α] Γ) : (G ⋊[α] Γ) ⧸ t.graph) =
    (inl g : G ⋊[α] Γ) • ((⟨k, σ u⟩ : G ⋊[α] Γ) : (G ⋊[α] Γ) ⧸ t.graph)
  rw [MulAction.Quotient.smul_coe, smul_eq_mul]
  apply congrArg QuotientGroup.mk
  apply SemidirectProduct.ext <;> simp

include hα in
/-- The homogeneous space of the graph is a twisted bundle, provided that the quotient
`Γ → Γ/Λ` admits local sections (e.g. `Γ` compact Lie, `Λ` closed). -/
theorem isTwistedBundle (hsec : ∀ b : Γ ⧸ Λ, ∃ U : Set (Γ ⧸ Λ), IsOpen U ∧ b ∈ U ∧
    ∃ σ : U → Γ, Continuous σ ∧ ∀ u, (σ u : Γ ⧸ Λ) = u) :
    letI := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
    letI := rightAction α ((G ⋊[α] Γ) ⧸ t.graph)
    IsTwistedBundle α t.proj := by
  have := TwistedBundle.isTopologicalGroup hα
  let := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
  let := rightAction α ((G ⋊[α] Γ) ⧸ t.graph)
  refine ⟨hα, ⟨t.continuous_proj, fun b => ?_⟩, ?_, ?_, inferInstance,
    fun γ z => t.proj_smul (inr γ) z, fun γ g x => smul_twist (α := α) γ g x⟩
  · obtain ⟨U, hU, hb, σ, hσ, hs⟩ := hsec b
    exact ⟨_, t.chart_equivariant hα hσ hs hU, hb⟩
  · exact ⟨((TwistedBundle.continuous_mk (α := α) continuous_fst continuous_const).smul
      continuous_snd)⟩
  · exact ⟨((TwistedBundle.continuous_mk (α := α) continuous_const continuous_fst).smul
      continuous_snd)⟩

end Charts

end TwistedCocycle

/-! ### Recovery of a local object from its isotropy group -/

namespace IsTwistedBundle

variable [IsTopologicalGroup G] {Λ : Subgroup Γ} {x : X}
  (h : IsTwistedBundle α p) (hΛ : stabilizer Γ (p x) = Λ)
include h hΛ

omit [IsTopologicalGroup G] in
theorem mem_translationDomain (a : Λ) : (x, (a : Γ) • x) ∈ translationDomain G X :=
  h.principal.exists_smul_eq (by
    rw [h.proj_smul]
    exact (mem_stabilizer_iff.mp (hΛ.symm ▸ a.2 : (a : Γ) ∈ stabilizer Γ (p x))).symm)

/-- The cocycle of a point in an equivariant bundle, obtained from the translation
function of the underlying principal bundle. -/
def isotropyCocycle (h : IsTwistedBundle α p) (hΛ : stabilizer Γ (p x) = Λ) :
    TwistedCocycle α Λ where
  toFun a := translationFunction ⟨_, h.mem_translationDomain hΛ a⟩
  continuous := by
    have := h.continuous_total
    exact h.principal.continuous_translationFunction.comp
      ((continuous_const.prodMk (continuous_subtype_val.smul continuous_const)).subtype_mk _)
  cocycle a b := by
    apply translationFunction_eq (fun _ _ e => h.principal.eq_one_of_smul_eq e)
    change (α a (translationFunction ⟨_, h.mem_translationDomain hΛ b⟩) *
      translationFunction ⟨_, h.mem_translationDomain hΛ a⟩) • x = ((a : Γ) * b) • x
    have e (c : Λ) : translationFunction ⟨_, h.mem_translationDomain hΛ c⟩ • x = (c : Γ) • x :=
      translationFunction_smul _
    rw [mul_smul, e a, ← h.twist, e b, mul_smul]

theorem isotropyCocycle_smul (a : Λ) :
    (h.isotropyCocycle hΛ).toFun a • x = (a : Γ) • x :=
  translationFunction_smul ⟨_, h.mem_translationDomain hΛ a⟩

/-- The graph is exactly the stabilizer in the semidirect product. -/
theorem stabilizer_eq_graph :
    letI := h.action
    stabilizer (G ⋊[α] Γ) x = (h.isotropyCocycle hΛ).graph := by
  let := h.action
  ext a
  rw [mem_stabilizer_iff, TwistedCocycle.mem_graph_iff]
  constructor
  · intro ha
    have hmem : a.right ∈ Λ := by
      rw [← hΛ, mem_stabilizer_iff, ← h.proj_action, ha]
    refine ⟨hmem, ?_⟩
    change a.left • (a.right • x) = x at ha
    rw [← h.isotropyCocycle_smul hΛ ⟨a.right, hmem⟩, ← mul_smul] at ha
    exact eq_inv_of_mul_eq_one_left (h.principal.eq_one_of_smul_eq ha)
  · rintro ⟨ha, he⟩
    change a.left • (a.right • x) = x
    rw [he, inv_smul_eq_iff, h.isotropyCocycle_smul]

end IsTwistedBundle

namespace TwistedCocycle

variable {Λ : Subgroup Γ} (t : TwistedCocycle α Λ)

/-- The quotient of the graph space by the structure group is the base orbit, even if
`Γ → Γ/Λ` has no local sections. -/
def orbitHomeomorph :
    letI := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
    orbitRel.Quotient G ((G ⋊[α] Γ) ⧸ t.graph) ≃ₜ (Γ ⧸ Λ) := by
  let := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
  have hp : IsQuotientMap t.proj :=
    IsQuotientMap.of_comp (f := fun γ : Γ =>
      ((inr γ : G ⋊[α] Γ) : (G ⋊[α] Γ) ⧸ t.graph))
      (QuotientGroup.continuous_mk.comp (TwistedBundle.continuous_mk
        continuous_const continuous_id)) t.continuous_proj (QuotientGroup.isQuotientMap_mk Λ)
  apply orbitHomeomorphOfIsQuotientMap hp
  · intro g x
    exact (t.proj_smul (inl g) x).trans (one_smul Γ _)
  · intro x y h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have hb : a.right⁻¹ * b.right ∈ Λ := QuotientGroup.eq.mp h
    let k := b.left * α a.right (t.toFun ⟨_, hb⟩)
    refine ⟨k * a.left⁻¹, ?_⟩
    change (inl (k * a.left⁻¹) : G ⋊[α] Γ) • (a : (G ⋊[α] Γ) ⧸ t.graph) = _
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, ← t.mk_mul a.right b hb]
    apply congrArg QuotientGroup.mk
    apply SemidirectProduct.ext
    · simp [k]
    · simp

end TwistedCocycle

namespace IsTwistedBundle

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G]
  {Λ : Subgroup Γ} {q : X → Γ ⧸ Λ} (h : IsTwistedBundle α q)
  {x : X} (hx : q x = ((1 : Γ) : Γ ⧸ Λ))

include h hx in
/-- Over a single orbit, send the identity coset to the chosen point. This identifies
the bundle equivariantly with the homogeneous space of its graph subgroup. -/
theorem exists_graphHomeomorph :
    letI := h.action
    ∃ t : TwistedCocycle α Λ, stabilizer (G ⋊[α] Γ) x = t.graph ∧
      ∃ e : ((G ⋊[α] Γ) ⧸ t.graph) ≃ₜ X,
        (∀ a : G ⋊[α] Γ, e (a : (G ⋊[α] Γ) ⧸ t.graph) = a • x) ∧
        (∀ z, q (e z) = t.proj z) ∧ (∀ (a : G ⋊[α] Γ) z, e (a • z) = a • e z) := by
  have hΛ : stabilizer Γ (q x) = Λ := by rw [hx, stabilizer_quotient]
  let t := h.isotropyCocycle hΛ
  let := h.action
  have := h.continuousSMul_action
  have := TwistedBundle.isTopologicalGroup h.continuous_aut
  let := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
  have := show ContinuousSMul G ((G ⋊[α] Γ) ⧸ t.graph) from
    ⟨(TwistedBundle.continuous_mk (α := α) continuous_fst continuous_const).smul continuous_snd⟩
  have ht : stabilizer (G ⋊[α] Γ) x = t.graph := h.stabilizer_eq_graph hΛ
  let f : ((G ⋊[α] Γ) ⧸ t.graph) → X :=
    Quotient.lift (fun a => a • x) fun a b hab => by
      have hm : a⁻¹ * b ∈ t.graph := QuotientGroup.leftRel_apply.mp hab
      rw [← ht, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hm
      exact hm.symm
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    (continuous_id.smul continuous_const)
  have hequiv (a : G ⋊[α] Γ) (z : (G ⋊[α] Γ) ⧸ t.graph) : f (a • z) = a • f z := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
    rw [MulAction.Quotient.smul_coe]
    exact mul_smul a b x
  have hproj (z : (G ⋊[α] Γ) ⧸ t.graph) : q (f z) = t.proj z := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
    change q (b • x) = _
    rw [h.proj_action, hx, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, t.proj_mk]
  let F : EquivariantMap G ((G ⋊[α] Γ) ⧸ t.graph) X :=
    ⟨⟨f, hf⟩, fun g z => (hequiv (inl g) z).trans (by
      change g • ((1 : Γ) • f z) = g • f z
      rw [one_smul])⟩
  have he : IsHomeomorph f := isHomeomorph_of_continuous_translationFunction
    ⟨t.orbitHomeomorph, fun _ => rfl⟩
    ⟨h.principal.orbitHomeomorph, h.principal.orbitHomeomorph_mk⟩
    (fun _ _ e => h.principal.eq_one_of_smul_eq e) F hproj
    h.principal.continuous_translationFunction
  exact ⟨t, ht, he.homeomorph f, fun _ => rfl, hproj, hequiv⟩

end IsTwistedBundle

end TopComb
