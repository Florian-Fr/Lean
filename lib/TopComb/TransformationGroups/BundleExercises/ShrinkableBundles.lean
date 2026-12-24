module

public import TopComb.TransformationGroups.BundleExercises.UniversalTwistedBundles

/-!
# Bundles with shrinkable associated bundles

Let `p : E → B` be a `(Γ, α, G)`-bundle. For a local object `q : X → Γ/Λ`, `X = (G ⋊[α] Γ) / H` with
`H` a graph subgroup, one has the associated `Γ`-map `q' : (X × E)/G → Γ/Λ`. Following (8.22),
Exercise 2, of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), we show:

* `IsTwistedBundle.isLocallyShrinkable_iff`: the maps `q'` are `Γ`-shrinkable for all local objects
  if and only if `E` is contractible with respect to every graph subgroup;
* `IsTwistedBundle.IsLocallyShrinkable.nonempty_bundleMap_and_homotopic`: in this case each
  numerable `(Γ, α, G)`-bundle has a bundle map to `p`, and any two are homotopic;
* `IsTwistedBundle.isUniversal_iff_isLocallyShrinkable`: a bundle is universal if and only if it is
  numerable and the maps `q'` are `Γ`-shrinkable; in particular this holds for the bundle (8.11).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function
open scoped unitInterval

namespace TopComb

universe uΓ uG u v

open TwistedBundle

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G} {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  [MulAction G E] [MulAction Γ E] [MulAction Γ B] {p : E → B}

namespace IsTwistedBundle

/-- The diagonal action of `G` on `X × E`, for the total space `X` of a local object. -/
abbrev localProductLeft (i : LocalIndex α) : MulAction G (((G ⋊[α] Γ) ⧸ i.t.graph) × E) :=
  letI := leftAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
  Prod.mulAction

/-- The diagonal action of `Γ` on `X × E`, for the total space `X` of a local object. -/
abbrev localProductRight (i : LocalIndex α) : MulAction Γ (((G ⋊[α] Γ) ⧸ i.t.graph) × E) :=
  letI := rightAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
  Prod.mulAction

theorem localProduct_twist (h : IsTwistedBundle α p) (i : LocalIndex α) :
    letI := localProductLeft (E := E) i
    letI := localProductRight (E := E) i
    ∀ (γ : Γ) (g : G) (x : ((G ⋊[α] Γ) ⧸ i.t.graph) × E), γ • (g • x) = α γ g • (γ • x) :=
  fun γ g x => Prod.ext (smul_twist (α := α) γ g x.1) (h.twist γ g x.2)

variable (E) in
/-- The orbit space `(X × E)/G` for the total space `X` of a local object. -/
abbrev LocalAssociated (i : LocalIndex α) : Type _ :=
  letI := localProductLeft (E := E) i
  orbitRel.Quotient G (((G ⋊[α] Γ) ⧸ i.t.graph) × E)

variable (E) in
/-- The class `[x, e]` in `(X × E)/G`. -/
def localClass (i : LocalIndex α) (z : ((G ⋊[α] Γ) ⧸ i.t.graph) × E) : LocalAssociated E i :=
  letI := localProductLeft (E := E) i
  Quotient.mk _ z

variable (E) in
/-- The associated map `q' : (X × E)/G → Γ/Λ`, `[x, e] ↦ q x`. -/
def localAssociatedProj (i : LocalIndex α) : LocalAssociated E i → Γ ⧸ i.Λ :=
  letI := localProductLeft (E := E) i
  Quotient.lift (fun z => i.t.proj z.1) (by
    rintro _ z ⟨g, rfl⟩
    refine (i.t.proj_smul (inl g) z.1).trans ?_
    exact one_smul Γ _)

/-- The action of `Γ` on `(X × E)/G`. -/
abbrev localAssociatedAction (h : IsTwistedBundle α p) (i : LocalIndex α) :
    MulAction Γ (LocalAssociated E i) :=
  letI := localProductLeft (E := E) i
  letI := localProductRight (E := E) i
  orbitBaseAction (h.localProduct_twist i)

/-- **The associated bundles of local objects are `Γ`-shrinkable** (tom Dieck, *Transformation
Groups*, (8.22), Exercise 2): for each local object `q : X → Γ/Λ`, the map `q' : (X × E)/G → Γ/Λ`
has a `Γ`-section `s` such that `s q'` is `Γ`-homotopic over `Γ/Λ` to the identity. -/
def IsLocallyShrinkable (h : IsTwistedBundle α p) : Prop :=
  ∀ i : LocalIndex α,
    letI := h.localAssociatedAction i
    ∃ s : C(Γ ⧸ i.Λ, LocalAssociated E i), (∀ (γ : Γ) z, s (γ • z) = γ • s z) ∧
      (∀ z, localAssociatedProj E i (s z) = z) ∧
        ∃ H : C(I × LocalAssociated E i, LocalAssociated E i),
          (∀ t (γ : Γ) w, H (t, γ • w) = γ • H (t, w)) ∧
          (∀ t w, localAssociatedProj E i (H (t, w)) = localAssociatedProj E i w) ∧
          (∀ w, H (0, w) = w) ∧ ∀ w, H (1, w) = s (localAssociatedProj E i w)

omit [TopologicalSpace E] [MulAction Γ E] in
theorem localClass_smul_left (i : LocalIndex α) (g : G) (x : (G ⋊[α] Γ) ⧸ i.t.graph) (e : E) :
    localClass E i ((inl g : G ⋊[α] Γ) • x, g • e) = localClass E i (x, e) := by
  let := localProductLeft (E := E) i
  exact Quotient.sound (mem_orbit (x, e) g)

theorem localClass_smul_right (h : IsTwistedBundle α p) (i : LocalIndex α) (γ : Γ)
    (x : (G ⋊[α] Γ) ⧸ i.t.graph) (e : E) :
    letI := h.localAssociatedAction i
    localClass E i ((inr γ : G ⋊[α] Γ) • x, γ • e) = γ • localClass E i (x, e) := rfl

/-- The class of `a (x, e)` for an element `a = (g, γ)` of the semidirect product. -/
theorem localClass_smul (h : IsTwistedBundle α p) (i : LocalIndex α) (a : G ⋊[α] Γ)
    (x : (G ⋊[α] Γ) ⧸ i.t.graph) (e : E) :
    letI := h.action
    letI := h.localAssociatedAction i
    localClass E i (a • x, a • e) = a.right • localClass E i (x, e) := by
  let := h.action
  let := h.localAssociatedAction i
  have hx : a • x = (inl a.left : G ⋊[α] Γ) • ((inr a.right : G ⋊[α] Γ) • x) := by
    rw [← mul_smul, inl_left_mul_inr_right]
  rw [← h.localClass_smul_right i, hx]
  exact localClass_smul_left i a.left _ _

omit [MulAction Γ E] in
theorem continuous_localClass (i : LocalIndex α) : Continuous (localClass E i) :=
  continuous_quotient_mk'

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G]

theorem isOpenQuotientMap_localClass (h : IsTwistedBundle α p) (i : LocalIndex α) :
    IsOpenQuotientMap (localClass E i) := by
  let := localProductLeft (E := E) i
  let := leftAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
  have := isTopologicalGroup h.continuous_aut
  have := continuousSMul_leftAction (α := α) (T := (G ⋊[α] Γ) ⧸ i.t.graph)
  have := h.continuous_fiber
  exact isOpenQuotientMap_quotientMk

/-- If the associated map of a local object is shrinkable, then the total space is contractible with
respect to its graph subgroup. -/
theorem subgroupContractible_of_shrinkable (h : IsTwistedBundle α p) (i : LocalIndex α)
    (hs : letI := h.localAssociatedAction i
      ∃ s : C(Γ ⧸ i.Λ, LocalAssociated E i),
        ∃ H : C(I × LocalAssociated E i, LocalAssociated E i),
          (∀ t (γ : Γ) w, H (t, γ • w) = γ • H (t, w)) ∧
          (∀ t w, localAssociatedProj E i (H (t, w)) = localAssociatedProj E i w) ∧
          (∀ w, H (0, w) = w) ∧ ∀ w, H (1, w) = s (localAssociatedProj E i w)) :
    letI := h.action
    SubgroupContractible i.t.graph E := by
  let := h.action
  let := h.localAssociatedAction i
  let := leftAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
  let := rightAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
  have := h.continuous_fiber
  obtain ⟨s, H, hΓ, hover, h0, h1⟩ := hs
  let X := (G ⋊[α] Γ) ⧸ i.t.graph
  let x₀ : X := ((1 : G ⋊[α] Γ) : X)
  let b₀ : Γ ⧸ i.Λ := ((1 : Γ) : Γ ⧸ i.Λ)
  have hq : HasEquivariantCharts G i.t.proj := i.localObject.2.principal
  let φ : E → LocalAssociated E i := fun e => localClass E i (x₀, e)
  have hφ : Continuous φ := (continuous_localClass i).comp (continuous_const.prodMk continuous_id)
  -- the inverse of `φ` on the fibre over `eΛ`
  let F : Set (LocalAssociated E i) := localAssociatedProj E i ⁻¹' {b₀}
  let T : Set (X × E) := localClass E i ⁻¹' F
  have hT (z : T) : (x₀, z.1.1) ∈ translationDomain G X :=
    hq.exists_smul_eq (show i.t.proj x₀ = i.t.proj z.1.1 from
      (show i.t.proj z.1.1 = b₀ from z.2).symm)
  let ψ' : T → E := fun z => (translationFunction ⟨_, hT z⟩)⁻¹ • z.1.2
  have hψ' : Continuous ψ' :=
    (hq.continuous_translationFunction.comp ((continuous_const.prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _)).inv.smul
      (continuous_snd.comp continuous_subtype_val)
  have hφψ (z : T) : φ (ψ' z) = localClass E i z.1 := by
    have h2 : (inl (translationFunction ⟨_, hT z⟩) : G ⋊[α] Γ) • x₀ = z.1.1 :=
      translationFunction_smul ⟨_, hT z⟩
    have h3 := localClass_smul_left i (translationFunction ⟨_, hT z⟩) x₀ (ψ' z)
    rw [h2, smul_inv_smul] at h3
    exact h3.symm
  have hinj : Injective φ := by
    intro e e' hee
    let := localProductLeft (E := E) i
    obtain ⟨g, hg⟩ := Quotient.exact hee
    have h2 : g • x₀ = x₀ := congrArg Prod.fst hg
    have h3 : g • e' = e := congrArg Prod.snd hg
    rw [← h3, hq.eq_one_of_smul_eq h2, one_smul]
  have hqT : IsQuotientMap (F.restrictPreimage (localClass E i)) :=
    ((h.isOpenQuotientMap_localClass i).restrictPreimage F).isQuotientMap
  let ψ : F → E := fun w => ψ' (surjInv hqT.surjective w)
  have hψφ (w : F) : φ (ψ w) = w := by
    refine (hφψ _).trans ?_
    exact congrArg Subtype.val (surjInv_eq hqT.surjective w)
  have hψ : Continuous ψ := by
    refine hqT.continuous_iff.2 (hψ'.congr fun z => hinj ?_)
    rw [hφψ, comp_apply, hψφ]
    rfl
  have hφF (e : E) : φ e ∈ F := rfl
  have hHF (z : I × E) : H (z.1, φ z.2) ∈ F := (hover z.1 (φ z.2)).trans (hφF z.2)
  have hsF : s b₀ ∈ F := by
    obtain ⟨⟨-, e⟩, -⟩ := (h.isOpenQuotientMap_localClass i).surjective (s b₀)
    have := hHF (1, e)
    rwa [h1] at this
  refine ⟨ψ ⟨s b₀, hsF⟩, ⟨fun z => ψ ⟨H (z.1, φ z.2), hHF z⟩, hψ.comp
    ((H.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))).subtype_mk _)⟩,
    fun t a ha e => hinj ?_, fun e => hinj ?_, fun e => hinj ?_⟩
  · have hax : a • x₀ = x₀ := by
      change ((a * 1 : G ⋊[α] Γ) : X) = ((1 : G ⋊[α] Γ) : X)
      rw [mul_one]
      exact (QuotientGroup.eq.2 (by simpa using ha)).symm
    have key (e : E) : φ (a • e) = a.right • φ e := by
      have := h.localClass_smul i a x₀ e
      rwa [hax] at this
    refine (hψφ _).trans (Eq.trans ?_ (key _).symm)
    change H (t, φ (a • e)) = a.right • φ (ψ ⟨H (t, φ e), _⟩)
    rw [hψφ, key, hΓ]
  · exact (hψφ _).trans (h0 _)
  · refine (hψφ _).trans (((h1 _).trans ?_).trans (hψφ ⟨s b₀, hsF⟩).symm)
    exact congrArg s (hφF e)

/-- If the total space is contractible with respect to the graph subgroup of a local object, then
the associated map of the local object is `Γ`-shrinkable. -/
theorem shrinkable_of_subgroupContractible (h : IsTwistedBundle α p) (i : LocalIndex α)
    (hc : letI := h.action; SubgroupContractible i.t.graph E) :
    letI := h.localAssociatedAction i
    ∃ s : C(Γ ⧸ i.Λ, LocalAssociated E i), (∀ (γ : Γ) z, s (γ • z) = γ • s z) ∧
      (∀ z, localAssociatedProj E i (s z) = z) ∧
        ∃ H : C(I × LocalAssociated E i, LocalAssociated E i),
          (∀ t (γ : Γ) w, H (t, γ • w) = γ • H (t, w)) ∧
          (∀ t w, localAssociatedProj E i (H (t, w)) = localAssociatedProj E i w) ∧
          (∀ w, H (0, w) = w) ∧ ∀ w, H (1, w) = s (localAssociatedProj E i w) := by
  let := h.action
  let := h.localAssociatedAction i
  have := isTopologicalGroup h.continuous_aut
  have := h.continuousSMul_action
  let := leftAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
  let := rightAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
  have hq : HasEquivariantCharts G i.t.proj := i.localObject.2.principal
  have hC := h.isOpenQuotientMap_localClass i
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := hc
  obtain ⟨c, hc⟩ := exists_orbit_contraction i.t.graph k hk
  have hcm (t : I) (a : G ⋊[α] Γ) (x : (G ⋊[α] Γ) ⧸ i.t.graph) (e : E) :
      c (t, a • x, a • e) = a • c (t, x, e) := by
    induction x using QuotientGroup.induction_on with | H b =>
    change c (t, ((a * b : G ⋊[α] Γ) : (G ⋊[α] Γ) ⧸ i.t.graph), a • e) = _
    rw [hc, hc, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  have hc0 (x : (G ⋊[α] Γ) ⧸ i.t.graph) (e : E) : c (0, x, e) = e := by
    induction x using QuotientGroup.induction_on with | H b =>
    rw [hc, hk0, smul_inv_smul]
  have hc1 (x : (G ⋊[α] Γ) ⧸ i.t.graph) (e e' : E) : c (1, x, e) = c (1, x, e') := by
    induction x using QuotientGroup.induction_on with | H b =>
    rw [hc, hc, hk1, hk1]
  have hcG (t : I) (g : G) (x : (G ⋊[α] Γ) ⧸ i.t.graph) (e : E) :
      c (t, (inl g : G ⋊[α] Γ) • x, g • e) = g • c (t, x, e) := by
    rw [← h.action_inl, hcm, h.action_inl]
  -- the homotopy on `(X × E)/G`
  have hQ : IsQuotientMap (Prod.map id (localClass E i) : I × _ → I × LocalAssociated E i) :=
    (IsOpenQuotientMap.id.prodMap hC).isQuotientMap
  let H' : I × (((G ⋊[α] Γ) ⧸ i.t.graph) × E) → LocalAssociated E i :=
    fun z => localClass E i (z.2.1, c (z.1, z.2.1, z.2.2))
  have hH' : Continuous H' := (continuous_localClass i).comp
    ((continuous_fst.comp continuous_snd).prodMk c.continuous)
  let H : I × LocalAssociated E i → LocalAssociated E i := fun z =>
    letI := localProductLeft (E := E) i
    Quotient.lift (fun w => H' (z.1, w)) (by
      rintro _ ⟨x, e⟩ ⟨g, rfl⟩
      change localClass E i ((inl g : G ⋊[α] Γ) • x, c (z.1, (inl g : G ⋊[α] Γ) • x, g • e)) = _
      rw [hcG, localClass_smul_left]) z.2
  have hH : Continuous H := hQ.continuous_iff.2 hH'
  -- the section
  let s' : (G ⋊[α] Γ) ⧸ i.t.graph → LocalAssociated E i := fun x => localClass E i (x, c (1, x, y₀))
  have hs' : Continuous s' := (continuous_localClass i).comp
    (continuous_id.prodMk (c.continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))))
  have hsg (g : G) x : s' ((inl g : G ⋊[α] Γ) • x) = s' x := by
    change localClass E i (_, c (1, _, y₀)) = _
    rw [hc1 _ y₀ (g • y₀), hcG, localClass_smul_left]
  have hfac {x x' : (G ⋊[α] Γ) ⧸ i.t.graph} (hx : i.t.proj x = i.t.proj x') : s' x = s' x' := by
    obtain ⟨g, rfl⟩ := hq.exists_smul_eq hx
    exact (hsg g x).symm
  have hqq := hq.isOpenQuotientMap
  let s : Γ ⧸ i.Λ → LocalAssociated E i := fun z => s' (surjInv hqq.surjective z)
  have hs (x : (G ⋊[α] Γ) ⧸ i.t.graph) : s (i.t.proj x) = s' x :=
    hfac (surjInv_eq hqq.surjective _)
  refine ⟨⟨s, hqq.isQuotientMap.continuous_iff.2 (hs'.congr fun x => (hs x).symm)⟩, ?_, ?_,
    ⟨H, hH⟩, ?_, ?_, ?_, ?_⟩
  · intro γ z
    obtain ⟨x, rfl⟩ := hqq.surjective z
    have h1 : γ • i.t.proj x = i.t.proj ((inr γ : G ⋊[α] Γ) • x) := (i.t.proj_smul (inr γ) x).symm
    change s (γ • i.t.proj x) = γ • s (i.t.proj x)
    rw [h1, hs, hs, ← h.localClass_smul_right i]
    change localClass E i (_, c (1, _, y₀)) = _
    rw [hc1 _ y₀ ((inr γ : G ⋊[α] Γ) • y₀), hcm, h.action_inr]
  · intro z
    obtain ⟨x, rfl⟩ := hqq.surjective z
    exact congrArg (localAssociatedProj E i) (hs x)
  · intro t γ w
    obtain ⟨⟨x, e⟩, rfl⟩ := hC.surjective w
    rw [← h.localClass_smul_right i]
    change localClass E i ((inr γ : G ⋊[α] Γ) • x, c (t, (inr γ : G ⋊[α] Γ) • x, γ • e)) =
      γ • localClass E i (x, c (t, x, e))
    rw [← h.localClass_smul_right i, ← h.action_inr γ e, hcm, h.action_inr]
  · intro t w
    obtain ⟨⟨x, e⟩, rfl⟩ := hC.surjective w
    rfl
  · intro w
    obtain ⟨⟨x, e⟩, rfl⟩ := hC.surjective w
    exact congrArg (fun e' => localClass E i (x, e')) (hc0 x e)
  · intro w
    obtain ⟨⟨x, e⟩, rfl⟩ := hC.surjective w
    exact (congrArg (fun e' => localClass E i (x, e')) (hc1 x e y₀)).trans (hs x).symm

/-- The associated maps of all local objects are `Γ`-shrinkable if and only if the total space is
contractible with respect to every graph subgroup. -/
theorem isLocallyShrinkable_iff (h : IsTwistedBundle α p) : h.IsLocallyShrinkable ↔
    letI := h.action; ∀ H ∈ graphFamily α, SubgroupContractible H E := by
  constructor
  · rintro hs _ ⟨i, rfl⟩
    obtain ⟨s, -, -, H⟩ := hs i
    exact h.subgroupContractible_of_shrinkable i ⟨s, H⟩
  · exact fun hc i => h.shrinkable_of_subgroupContractible i (hc _ ⟨i, rfl⟩)

/-- **Bundle maps to bundles with shrinkable associated maps** (tom Dieck, *Transformation Groups*,
(8.22), Exercise 2). Each numerable bundle has a bundle map to such a bundle, and any two bundle
maps are homotopic. -/
theorem IsLocallyShrinkable.nonempty_bundleMap_and_homotopic {h : IsTwistedBundle α p}
    (hs : h.IsLocallyShrinkable) {Y C : Type*} [TopologicalSpace Y] [TopologicalSpace C]
    [MulAction G Y] [MulAction Γ Y] [MulAction Γ C] {q : Y → C} (hq : IsTwistedBundle α q)
    (hn : hq.IsNumerable) : Nonempty (TwistedBundleMap Γ G q p) ∧
      ∀ φ ψ : TwistedBundleMap Γ G q p, φ.Homotopic ψ :=
  h.nonempty_bundleMap_and_homotopic (h.isLocallyShrinkable_iff.1 hs) hq hn

/-- A bundle is universal if and only if it is numerable and the associated maps of the local
objects are `Γ`-shrinkable. -/
theorem isUniversal_iff_isLocallyShrinkable (h : IsTwistedBundle α p) :
    h.IsUniversal ↔ h.IsNumerable ∧ h.IsLocallyShrinkable := by
  rw [h.isUniversal_iff, h.isLocallyShrinkable_iff]

end IsTwistedBundle

end TopComb
