module

public import TopComb.TransformationGroups.BundleExercises.UniversalTwistedBundles

/-!
# Graph subgroups of semidirect products of compact groups

Let `Γ` be a compact Lie group and `G` a compact Hausdorff group with a continuous action
`α : Γ → Aut(G)`. The graph subgroups which belong to the local objects of `(Γ, α, G)`-bundles
(T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), p. 57) are exactly the closed subgroups
`H` of `G ⋊[α] Γ` which meet `G` trivially (`TwistedBundle.mem_graphFamily_iff`), that is, for which
`G` acts freely on `(G ⋊[α] Γ) / H` (`TwistedBundle.mem_graphFamily_iff_free`). The family is
closed under intersections (`TwistedBundle.inf_mem_graphFamily`).

Consequently the classifying space `E(𝔉)` of this family is the total space of a universal
`(Γ, α, G)`-bundle (`TwistedBundle.isUniversal_familyClassifyingSpace`); compare (8.22),
Exercise 4 of the book.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function

namespace TopComb.TwistedBundle

universe uΓ uG

variable {Γ : Type uΓ} {G : Type uG} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G} [IsTopologicalGroup Γ] [IsTopologicalGroup G]

omit [IsTopologicalGroup Γ] in
/-- For a compact Lie group `Γ`, the graph of every crossed map on a closed subgroup belongs to the
family of graph subgroups. -/
theorem graph_mem [CompactSpace Γ] [T2Space G] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hα : Continuous fun z : Γ × G => α z.1 z.2) {Λ : Subgroup Γ} (hΛ : IsClosed (Λ : Set Γ))
    (t : TwistedCocycle α Λ) : t.graph ∈ graphFamily α :=
  ⟨⟨Λ, t, hΛ, t.isLocalObject hΓ hα hΛ⟩, rfl⟩

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
/-- A graph subgroup meets the structure group trivially. -/
theorem eq_one_of_inl_mem {H : Subgroup (G ⋊[α] Γ)} (hH : H ∈ graphFamily α) {g : G}
    (hg : (inl g : G ⋊[α] Γ) ∈ H) : g = 1 := by
  obtain ⟨i, rfl⟩ := hH
  obtain ⟨h1, h2⟩ := (i.t.mem_graph_iff _).1 hg
  have : (⟨(inl g : G ⋊[α] Γ).right, h1⟩ : i.Λ) = 1 := Subtype.ext rfl
  rw [this, i.t.map_one, inv_one] at h2
  exact h2

omit [IsTopologicalGroup Γ] in
theorem isClosed_of_mem_graphFamily [T2Space G] {H : Subgroup (G ⋊[α] Γ)}
    (hH : H ∈ graphFamily α) : IsClosed (H : Set (G ⋊[α] Γ)) := by
  obtain ⟨i, rfl⟩ := hH
  exact i.t.isClosed_graph i.closed

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
/-- A closed subgroup of the semidirect product of compact Hausdorff groups which meets the
structure group trivially is the graph of a crossed map on a closed subgroup of `Γ`. -/
theorem exists_eq_graph [CompactSpace Γ] [T2Space Γ] [CompactSpace G] [ContinuousInv G]
    {H : Subgroup (G ⋊[α] Γ)}
    (hc : IsClosed (H : Set (G ⋊[α] Γ))) (hf : ∀ g : G, (inl g : G ⋊[α] Γ) ∈ H → g = 1) :
    ∃ (Λ : Subgroup Γ) (t : TwistedCocycle α Λ), IsClosed (Λ : Set Γ) ∧ t.graph = H := by
  have : CompactSpace (G ⋊[α] Γ) := compactSpace
  have : CompactSpace H := isCompact_iff_compactSpace.1 hc.isCompact
  let Λ : Subgroup Γ := H.map rightHom
  let r : H → Λ := fun h => ⟨h.1.right, h.1, h.2, rfl⟩
  have hr : Continuous r := (continuous_right.comp continuous_subtype_val).subtype_mk _
  have hinj : Injective r := by
    intro a b hab
    have h1 : a.1.right = b.1.right := congrArg Subtype.val hab
    have h2 : a.1 * b.1⁻¹ = inl (a.1 * b.1⁻¹).left := by
      ext
      · rfl
      · simp [h1]
    have h3 := hf _ (h2 ▸ H.mul_mem a.2 (H.inv_mem b.2))
    rw [h3, map_one, mul_inv_eq_one] at h2
    exact Subtype.ext h2
  have hsurj : Surjective r := by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  let e : H ≃ₜ Λ := hr.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r ⟨hinj, hsurj⟩)
  have hright (a : Λ) : (e.symm a).1.right = a := congrArg Subtype.val (e.apply_symm_apply a)
  have hmul (a b : Λ) : e.symm (a * b) = e.symm a * e.symm b := by
    refine hinj (Subtype.ext ?_)
    change (e.symm (a * b)).1.right = (e.symm a).1.right * (e.symm b).1.right
    rw [hright, hright, hright]
    rfl
  let t : TwistedCocycle α Λ := {
    toFun a := ((e.symm a).1.left)⁻¹
    continuous := (continuous_left.comp (continuous_subtype_val.comp e.symm.continuous)).inv
    cocycle a b := by
      rw [hmul]
      change ((e.symm a).1.left * α (e.symm a).1.right (e.symm b).1.left)⁻¹ = _
      rw [hright, mul_inv_rev, map_inv] }
  refine ⟨Λ, t, ?_, ?_⟩
  · have : (Λ : Set Γ) = right '' (H : Set (G ⋊[α] Γ)) := rfl
    rw [this]
    exact (hc.isCompact.image continuous_right).isClosed
  · have key (a : Λ) : t.graphHom a = (e.symm a).1 := by
      ext
      · exact inv_inv _
      · exact (hright a).symm
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [key]
      exact (e.symm a).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by rw [key, e.symm_apply_apply]⟩

omit [IsTopologicalGroup Γ] in
/-- **The family of graph subgroups** of `G ⋊[α] Γ`, for a compact Lie group `Γ` and a compact
Hausdorff group `G`: the closed subgroups which meet `G` trivially. -/
theorem mem_graphFamily_iff [CompactSpace Γ] [CompactSpace G] [T2Space G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hα : Continuous fun z : Γ × G => α z.1 z.2) {H : Subgroup (G ⋊[α] Γ)} :
    H ∈ graphFamily α ↔ IsClosed (H : Set (G ⋊[α] Γ)) ∧
      ∀ g : G, (inl g : G ⋊[α] Γ) ∈ H → g = 1 := by
  refine ⟨fun hH => ⟨isClosed_of_mem_graphFamily hH, fun g => eq_one_of_inl_mem hH⟩, ?_⟩
  rintro ⟨hc, hf⟩
  have : T2Space Γ := hΓ.1
  obtain ⟨Λ, t, hΛ, rfl⟩ := exists_eq_graph hc hf
  exact graph_mem hΓ hα hΛ t

omit [TopologicalSpace Γ] [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
/-- A subgroup `H` meets the normal subgroup `G` trivially if and only if `G` acts freely on
`(G ⋊[α] Γ) / H`. -/
theorem free_iff {H : Subgroup (G ⋊[α] Γ)} : (∀ g : G, (inl g : G ⋊[α] Γ) ∈ H → g = 1) ↔
    ∀ (g : G) (x : (G ⋊[α] Γ) ⧸ H), (inl g : G ⋊[α] Γ) • x = x → g = 1 := by
  constructor
  · intro h g x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : y⁻¹ * ((inl g : G ⋊[α] Γ) * y) ∈ H := QuotientGroup.eq.1 hx.symm
    have h2 : y⁻¹ * ((inl g : G ⋊[α] Γ) * y) = inl (α y⁻¹.right (y.left⁻¹ * g * y.left)) := by
      ext
      · simp [mul_assoc]
      · simp
    have h3 := h _ (h2 ▸ h1)
    rw [map_eq_one_iff _ (MulEquiv.injective _)] at h3
    have h4 : g * y.left = y.left := by
      rw [mul_assoc] at h3
      exact (inv_mul_eq_one.1 h3).symm
    exact mul_eq_right.1 h4
  · intro h g hg
    exact h g ((1 : G ⋊[α] Γ) : (G ⋊[α] Γ) ⧸ H) (QuotientGroup.eq.2 (by simpa using hg)).symm

omit [IsTopologicalGroup Γ] in
/-- For a compact Lie group `Γ` and a compact Hausdorff group `G`, the graph subgroups are the
closed subgroups `H` for which `G` acts freely on `(G ⋊[α] Γ) / H`. -/
theorem mem_graphFamily_iff_free [CompactSpace Γ] [CompactSpace G] [T2Space G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hα : Continuous fun z : Γ × G => α z.1 z.2) {H : Subgroup (G ⋊[α] Γ)} :
    H ∈ graphFamily α ↔ IsClosed (H : Set (G ⋊[α] Γ)) ∧
      ∀ (g : G) (x : (G ⋊[α] Γ) ⧸ H), (inl g : G ⋊[α] Γ) • x = x → g = 1 := by
  rw [mem_graphFamily_iff hΓ hα, free_iff]

omit [IsTopologicalGroup Γ] in
/-- The intersection of two graph subgroups is a graph subgroup. -/
theorem inf_mem_graphFamily [CompactSpace Γ] [CompactSpace G] [T2Space G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hα : Continuous fun z : Γ × G => α z.1 z.2) {H K : Subgroup (G ⋊[α] Γ)}
    (hH : H ∈ graphFamily α) (hK : K ∈ graphFamily α) : H ⊓ K ∈ graphFamily α := by
  rw [mem_graphFamily_iff hΓ hα] at hH hK ⊢
  exact ⟨hH.1.inter hK.1, fun g hg => hH.2 g hg.1⟩

/-! ### Universal bundles from classifying spaces of families -/

/-- **Universal bundles from `L`-spaces**, `L = G ⋊[α] Γ`: if an `L`-space `T` is numerable for the
family of graph subgroups and contractible with respect to each of them, then `T → T / G` is a
universal `(Γ, α, G)`-bundle. -/
theorem exists_isUniversal_orbitProj {T : Type*} [TopologicalSpace T]
    [MulAction (G ⋊[α] Γ) T] [ContinuousSMul (G ⋊[α] Γ) T]
    (hα : Continuous fun z : Γ × G => α z.1 z.2) (hT : IsFamilyNumerable (graphFamily α) T)
    (hc : ∀ H ∈ graphFamily α, SubgroupContractible H T) :
    letI := leftAction α T
    letI := rightAction α T
    letI := orbitBaseAction (smul_twist (α := α) (X := T))
    ∃ h : IsTwistedBundle α (Quotient.mk (orbitRel G T)), h.IsUniversal := by
  let := leftAction α T
  let := rightAction α T
  have := continuousSMul_leftAction (α := α) (T := T)
  have := continuousSMul_rightAction (α := α) (T := T)
  let ht := smul_twist (α := α) (X := T)
  have he : semidirectAction (α := α) ht = ‹MulAction (G ⋊[α] Γ) T› := semidirectAction_left_right
  have hT' : letI := semidirectAction ht; IsFamilyNumerable (graphFamily α) T := by
    rw [he]
    exact hT
  let := orbitBaseAction ht
  have hq := isTwistedBundle_orbitProj ht hα hT'
  refine ⟨hq, hq.isUniversal_iff.2 ⟨hq.isNumerable_iff_isFamilyNumerable.2 hT', ?_⟩⟩
  intro H hH
  have key : @SubgroupContractible _ _ H T _ (semidirectAction ht) := by
    rw [he]
    exact hc H hH
  exact key

/-- **`E(𝔉)` is a model for `E(Γ, α, G)`** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 4): the classifying space of the family of graph subgroups is the total space of a
universal `(Γ, α, G)`-bundle. -/
theorem isUniversal_familyClassifyingSpace (hα : Continuous fun z : Γ × G => α z.1 z.2) :
    letI := leftAction α (FamilyClassifyingSpace (graphFamily α))
    letI := rightAction α (FamilyClassifyingSpace (graphFamily α))
    letI := orbitBaseAction (smul_twist (α := α) (X := FamilyClassifyingSpace (graphFamily α)))
    ∃ h : IsTwistedBundle α (Quotient.mk (orbitRel G (FamilyClassifyingSpace (graphFamily α)))),
      h.IsUniversal := by
  have := isTopologicalGroup hα
  exact exists_isUniversal_orbitProj hα (isFamilyNumerable_familyClassifyingSpace _) fun H hH =>
    (isFamilyClassifying_familyClassifyingSpace _).subgroupContractible hH

end TopComb.TwistedBundle
