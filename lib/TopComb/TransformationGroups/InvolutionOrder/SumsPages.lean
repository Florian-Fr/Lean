module

public import TopComb.CechBorel.FixedPointExercises.CollapsedProducts
public import TopComb.TransformationGroups.InvolutionOrder.SumsCohomology
public import TopComb.TransformationGroups.InvolutionOrder.SumsCollapse
public import TopComb.TransformationGroups.InvolutionOrder.SumsCone

@[expose] public section

/-!
# The pages of a connected sum

Let `S` be a connected sum of `S₁` and `S₂` along adapted charts, with the collapse maps
`p : S → S₁` and `q : S → S₂`, and `m ≥ 2`.

* `TopComb.IsSumCollapse.bijective_sector`: for an arc `I` that is shorter than the circle,
  `(p^*, q^*) : Ȟᵐ(S₁_I; ℚ) × Ȟᵐ(S₂_I; ℚ) → Ȟᵐ(S_I; ℚ)` is an isomorphism;
* `TopComb.IsSumCollapse.exists_pageData`: page data of `S₁` with index set `ι₁` and of `S₂` with
  index set `ι₂` give page data of `S` with index set `ι₁ ⊕ ι₂`.
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

section General

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Bijective maps of compact Hausdorff spaces induce isomorphisms. -/
theorem bijective_pullClass_of_bijective [CompactSpace X] [T2Space Y] {k : Type} [Field k] {i : ℕ}
    {f : C(X, Y)} (hf : Function.Bijective f) : Function.Bijective (pullClass k i f) := by
  let e := f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  refine Function.bijective_iff_has_inverse.2 ⟨pullClass k i g, fun x => ?_, fun x => ?_⟩
  · exact (pullClass_pullClass (h := .id Y) (fun y => e.apply_symm_apply y) x).trans
      (pullClass_eq_self (fun _ => rfl) x)
  · exact (pullClass_pullClass (h := .id X) (fun y => e.symm_apply_apply y) x).trans
      (pullClass_eq_self (fun _ => rfl) x)

theorem contractibleSpace_of_bijective [CompactSpace X] [ContractibleSpace X] [T2Space Y]
    {f : X → Y} (hc : Continuous f) (hf : Function.Bijective f) : ContractibleSpace Y :=
  (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)).symm.contractibleSpace

end General

/-! ### Sectors in an adapted chart -/

section Chart

variable {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (Euc n) S] {γ : S → ℂ}
  {ℓ : Euc n →L[ℝ] ℂ} {φ : Euc n → S} {P : PhasedSpace S} {b b' : ℝ}

theorem IsAdaptedChart.mem_sector_iff (h : IsAdaptedChart γ ℓ φ) (hP : P.IsGivenBy γ)
    (hb : b ≤ b') (hb' : b' < b + 2 * Real.pi) (v : Euc n) :
    φ v ∈ P.sector (circleArc b b') ↔ ℓ v ∈ arcCone b b' := by
  obtain ⟨r, -, hr, hφ⟩ := h.exists_factor
  rw [hP.mem_sector_iff hb hb', hφ, ← Complex.real_smul]
  exact smul_mem_arcCone_iff (hr v)

variable [T2Space S] [CompactSpace S]

/-- **Removing a ball from a sector**: the sector of `S` and the sector of `S` without the open unit
ball of an adapted chart have the same cohomology in the degrees `m + 2`. -/
theorem IsAdaptedChart.bijective_restrict_ballCompl (h : IsAdaptedChart γ ℓ φ) (hP : P.IsGivenBy γ)
    (hℓ : Function.Surjective ℓ) (hb : b ≤ b') (hb' : b' < b + 2 * Real.pi) (m : ℕ) :
    Function.Bijective (pullClass ℚ (m + 1 + 1)
      (inclMap (Subtype.val ⁻¹' ballCompl φ : Set (P.sector (circleArc b b'))))) := by
  have hI : IsClosed (P.sector (circleArc b b')) :=
    PhasedSpace.isClosed_sector (isClosed_circleArc _ _)
  have : CompactSpace (P.sector (circleArc b b')) := isCompact_iff_compactSpace.1 hI.isCompact
  have hφ := h.isOpenEmbedding
  have hmem := h.mem_sector_iff hP hb hb'
  let D : Set S := φ '' closedBall 0 1
  have hD : IsClosed D := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have hcl : IsClosed {v : Euc n | ℓ v ∈ arcCone b b'} :=
    (isClosed_arcCone b b').preimage ℓ.continuous
  have hc₁ : ContractibleSpace ↥((Subtype.val ⁻¹' ballCompl φ : Set (P.sector (circleArc b b'))) ∩
      Subtype.val ⁻¹' D) := by
    let Z : Set (Euc n) := {v | ‖v‖ = 1 ∧ ℓ v ∈ arcCone b b'}
    have : ContractibleSpace Z := contractibleSpace_sphere_arcCone ℓ hℓ hb hb'
    have : CompactSpace Z := isCompact_iff_compactSpace.1 (by
      refine (isCompact_sphere (0 : Euc n) 1).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter hcl) fun v hv => ?_
      exact mem_sphere_zero_iff_norm.2 hv.1)
    refine contractibleSpace_of_bijective (X := Z)
      (f := fun v => ⟨⟨φ v, (hmem v).2 v.2.2⟩, mem_ballCompl_of_le h.injective v.2.1.ge,
        ⟨v, mem_closedBall_zero_iff.2 v.2.1.le, rfl⟩⟩) ?_ ⟨fun v w hvw => ?_, fun x => ?_⟩
    · exact ((hφ.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    · exact Subtype.ext (h.injective (congrArg (fun x => ((x.1 : P.sector (circleArc b b')) : S))
        hvw))
    · obtain ⟨⟨s, hx⟩, hx', v, hv, hs⟩ := x
      have hs' : φ v = s := hs
      subst hs'
      refine ⟨⟨v, le_antisymm (mem_closedBall_zero_iff.1 hv) ?_, (hmem v).1 hx⟩, rfl⟩
      by_contra h1
      exact hx' ⟨v, mem_ball_zero_iff.2 (not_le.1 h1), rfl⟩
  have hc₂ : ContractibleSpace ↥(Subtype.val ⁻¹' D : Set (P.sector (circleArc b b'))) := by
    let Z : Set (Euc n) := {v | v ∈ closedBall (0 : Euc n) 1 ∧ ℓ v ∈ arcCone b b'}
    have : ContractibleSpace Z := contractibleSpace_inter_arcCone ℓ b b'
      ((convex_closedBall _ _).starConvex (mem_closedBall_self zero_le_one))
      (mem_closedBall_self zero_le_one)
    have : CompactSpace Z := isCompact_iff_compactSpace.1
      ((isCompact_closedBall (0 : Euc n) 1).inter_right hcl)
    refine contractibleSpace_of_bijective (X := Z)
      (f := fun v => ⟨⟨φ v, (hmem v).2 v.2.2⟩, ⟨v, v.2.1, rfl⟩⟩) ?_
      ⟨fun v w hvw => ?_, fun x => ?_⟩
    · exact ((hφ.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    · exact Subtype.ext (h.injective (congrArg (fun x => ((x.1 : P.sector (circleArc b b')) : S))
        hvw))
    · obtain ⟨⟨s, hx⟩, v, hv, hs⟩ := x
      have hs' : φ v = s := hs
      subst hs'
      exact ⟨⟨v, hv, (hmem v).1 hx⟩, rfl⟩
  have hA : IsClosed (Subtype.val ⁻¹' ballCompl φ : Set (P.sector (circleArc b b'))) :=
    (isClosed_ballCompl h.isLocalDiffeomorph).preimage continuous_subtype_val
  have hB : IsClosed (Subtype.val ⁻¹' D : Set (P.sector (circleArc b b'))) :=
    hD.preimage continuous_subtype_val
  have := (hA.inter hB).isClosedEmbedding_subtypeVal.compactSpace
  have := hB.isClosedEmbedding_subtypeVal.compactSpace
  refine bijective_restrict_of_subsingleton hA hB (eq_univ_of_forall fun x => ?_)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ _)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ _)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ _)
  by_cases hx : (x : S) ∈ ballCompl φ
  · exact Or.inl hx
  · obtain ⟨v, hv, hvx⟩ := not_not.1 hx
    exact Or.inr ⟨v, ball_subset_closedBall hv, hvx⟩

end Chart

/-! ### The cohomology of the sectors of a sum -/

section Sum

variable {n : ℕ} {S₁ S₂ S : Type} [TopologicalSpace S₁] [ChartedSpace (Euc n) S₁]
  [TopologicalSpace S₂] [ChartedSpace (Euc n) S₂] [TopologicalSpace S] [ChartedSpace (Euc n) S]
  {φ₁ : Euc n → S₁} {φ₂ : Euc n → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}
  [CompactSpace S₁] [CompactSpace S₂] [CompactSpace S] [T2Space S₁] [T2Space S₂] [T2Space S]
  {γ₁ : S₁ → ℂ} {ℓ : Euc n →L[ℝ] ℂ} {P : PhasedSpace S} {P₁ : PhasedSpace S₁} {P₂ : PhasedSpace S₂}
  {w₂ : C(S₂, Euc n)} {p : C(S, S₁)} {w₁ : C(S₁, Euc n)} {q : C(S, S₂)}
  (h : IsSumGluing φ₁ φ₂ j₁ j₂) (h₁ : IsAdaptedChart γ₁ ℓ φ₁) (hP₁ : P₁.IsGivenBy γ₁)
  (H₁ : IsSumCollapse φ₁ φ₂ j₁ j₂ w₂ p) (H₂ : IsSumCollapse φ₂ φ₁ j₂ j₁ w₁ q)
  (hp : IsPhasedMap P P₁ p) {b b' : ℝ} (hb : b ≤ b') (hb' : b' < b + 2 * Real.pi)

include h h₁ hP₁ H₁ hb hb'

omit [CompactSpace S₂] [T2Space S₂] in
/-- On the part of `S₁` the collapse map induces an isomorphism. -/
theorem IsSumCollapse.bijective_sector_left (hℓ : Function.Surjective ℓ) (m : ℕ) :
    Function.Bijective (pullClass ℚ (m + 1 + 1) ((hp.sectorMap (circleArc b b')).comp
      (inclMap (Subtype.val ⁻¹' (j₁ '' ballCompl φ₁) : Set (P.sector (circleArc b b')))))) := by
  have hI : IsClosed (P.sector (circleArc b b')) :=
    PhasedSpace.isClosed_sector (isClosed_circleArc _ _)
  have : CompactSpace (P.sector (circleArc b b')) := isCompact_iff_compactSpace.1 hI.isCompact
  let A : Set (P.sector (circleArc b b')) := Subtype.val ⁻¹' (j₁ '' ballCompl φ₁)
  let A₁ : Set (P₁.sector (circleArc b b')) := Subtype.val ⁻¹' ballCompl φ₁
  have hA : IsClosed A := h.isClosed_image₁.preimage continuous_subtype_val
  have : CompactSpace A := hA.isClosedEmbedding_subtypeVal.compactSpace
  let g : C(A, A₁) := ⟨fun x => ⟨hp.sectorMap _ x.1, by
    obtain ⟨⟨s, hs⟩, x, hx, hxs⟩ := x
    have hxs' : j₁ x = s := hxs
    subst hxs'
    change p (j₁ x) ∈ ballCompl φ₁
    rwa [H₁.apply₁ x hx]⟩, by fun_prop⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · obtain ⟨⟨s, hs⟩, x, hx, hxs⟩ := x
      obtain ⟨⟨t, ht⟩, y, hy, hyt⟩ := y
      have hxs' : j₁ x = s := hxs
      have hyt' : j₁ y = t := hyt
      subst hxs' hyt'
      have h1 : p (j₁ x) = p (j₁ y) :=
        congrArg (fun z => ((z.1 : P₁.sector (circleArc b b')) : S₁)) hxy
      rw [H₁.apply₁ x hx, H₁.apply₁ y hy] at h1
      subst h1
      rfl
    · obtain ⟨⟨y, hy⟩, hy'⟩ := y
      have h1 : p (j₁ y) = y := H₁.apply₁ y hy'
      refine ⟨⟨⟨j₁ y, (hp.mem_sector_iff _).1 (h1.symm ▸ hy)⟩, y, hy', rfl⟩, ?_⟩
      exact Subtype.ext (Subtype.ext h1)
  have h2 := (bijective_pullClass_of_bijective (k := ℚ) (i := m + 1 + 1) hg).comp
    (h₁.bijective_restrict_ballCompl hP₁ hℓ hb hb' m)
  convert h2 using 1
  exact funext fun x => (pullClass_pullClass (fun _ => rfl) x).symm

omit [CompactSpace S₁] [CompactSpace S₂] [CompactSpace S] [T2Space S₁] [T2Space S₂] [T2Space S]
  [ChartedSpace (Euc n) S₂] [ChartedSpace (Euc n) S] h in
include H₂ in
/-- On the part of `S₂` the collapse map factors through a contractible sector of `ℝⁿ`. -/
theorem IsSumCollapse.pullClass_sector_right (m : ℕ) (x : FieldCohomology ℚ (m + 1)
      (P₁.sector (circleArc b b'))) :
    pullClass ℚ (m + 1) ((hp.sectorMap (circleArc b b')).comp
      (inclMap (Subtype.val ⁻¹' (j₂ '' ballCompl φ₂) : Set (P.sector (circleArc b b'))))) x =
        0 := by
  have hmem := h₁.mem_sector_iff hP₁ hb hb'
  let Z : Set (Euc n) := {v | v ∈ univ ∧ ℓ v ∈ arcCone b b'}
  have : ContractibleSpace Z := contractibleSpace_inter_arcCone ℓ b b'
    (convex_univ.starConvex (mem_univ _)) (mem_univ _)
  let B : Set (P.sector (circleArc b b')) := Subtype.val ⁻¹' (j₂ '' ballCompl φ₂)
  have hB : ∀ x : B, p x.1 = φ₁ (w₂ (q x.1)) := by
    rintro ⟨⟨s, hs⟩, y, hy, hys⟩
    have hys' : j₂ y = s := hys
    subst hys'
    change p (j₂ y) = φ₁ (w₂ (q (j₂ y)))
    rw [H₁.apply₂ y hy, H₂.apply₁ y hy]
  let g : C(B, Z) := ⟨fun x => ⟨w₂ (q x.1), trivial, (hmem _).1 (by
    rw [← hB]
    exact (hp.mem_sector_iff _).2 x.1.2)⟩, by fun_prop⟩
  let f : C(Z, P₁.sector (circleArc b b')) := ⟨fun v => ⟨φ₁ v, (hmem v).2 v.2.2⟩,
    (h₁.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hZ : Subsingleton (FieldCohomology ℚ (m + 1) Z) :=
    Cech.subsingleton_cohomology_of_contractibleSpace _ _
  refine (pullClass_pullClass (f := g) (g := f) (fun x => Subtype.ext (hB x).symm) x).symm.trans ?_
  rw [Subsingleton.elim (pullClass ℚ (m + 1) f x) 0, map_zero]

variable {γ₂ : S₂ → ℂ} (h₂ : IsAdaptedChart γ₂ ℓ φ₂) (hP₂ : P₂.IsGivenBy γ₂)
  (hq : IsPhasedMap P P₂ q) (hℓ : Function.Surjective ℓ)

include h₂ hP₂ H₂ hℓ

/-- **The cohomology of the sectors of a connected sum**: `(p^*, q^*)` is an isomorphism. -/
theorem IsSumCollapse.bijective_sector (m : ℕ) {I : Set Circle} (hI : I = circleArc b b') :
    Function.Bijective fun x : FieldCohomology ℚ (m + 1 + 1) (P₁.sector I) ×
        FieldCohomology ℚ (m + 1 + 1) (P₂.sector I) =>
      pullClass ℚ (m + 1 + 1) (hp.sectorMap I) x.1 +
        pullClass ℚ (m + 1 + 1) (hq.sectorMap I) x.2 := by
  subst hI
  have hI : IsClosed (P.sector (circleArc b b')) :=
    PhasedSpace.isClosed_sector (isClosed_circleArc _ _)
  have : CompactSpace (P.sector (circleArc b b')) := isCompact_iff_compactSpace.1 hI.isCompact
  have hmem := h₁.mem_sector_iff hP₁ hb hb'
  let A : Set (P.sector (circleArc b b')) := Subtype.val ⁻¹' (j₁ '' ballCompl φ₁)
  let B : Set (P.sector (circleArc b b')) := Subtype.val ⁻¹' (j₂ '' ballCompl φ₂)
  have hA : IsClosed A := h.isClosed_image₁.preimage continuous_subtype_val
  have hB : IsClosed B := h.symm.isClosed_image₁.preimage continuous_subtype_val
  have : CompactSpace ↥(A ∩ B) := (hA.inter hB).isClosedEmbedding_subtypeVal.compactSpace
  have hpφ : ∀ v, ‖v‖ = 1 → p (j₁ (φ₁ v)) = φ₁ v := fun v hv =>
    H₁.apply₁ _ (mem_ballCompl_of_le h.injective₁ hv.ge)
  have hc : ContractibleSpace ↥(A ∩ B) := by
    let Z : Set (Euc n) := {v | ‖v‖ = 1 ∧ ℓ v ∈ arcCone b b'}
    have : ContractibleSpace Z := contractibleSpace_sphere_arcCone ℓ hℓ hb hb'
    have : CompactSpace Z := isCompact_iff_compactSpace.1 (by
      refine (isCompact_sphere (0 : Euc n) 1).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter
          ((isClosed_arcCone b b').preimage ℓ.continuous)) fun v hv => ?_
      exact mem_sphere_zero_iff_norm.2 hv.1)
    refine contractibleSpace_of_bijective (X := Z)
      (f := fun v => ⟨⟨j₁ (φ₁ v), (hp.mem_sector_iff _).1 (by
          rw [hpφ v v.2.1]
          exact (hmem v).2 v.2.2)⟩, ⟨_, mem_ballCompl_of_le h.injective₁ v.2.1.ge, rfl⟩,
        ⟨_, mem_ballCompl_of_le h.injective₂ (by rw [norm_inversion, v.2.1, inv_one]),
          (h.glue v (norm_pos_iff.1 (v.2.1 ▸ one_pos))).symm⟩⟩) ?_
      ⟨fun v w hvw => ?_, fun x => ?_⟩
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact h.continuousOn₁.comp_continuous
        (h.isOpenEmbedding₁.continuous.comp continuous_subtype_val)
        fun v => mem_ballCompl_of_le h.injective₁ v.2.1.ge
    · have h1 : j₁ (φ₁ v) = j₁ (φ₁ w) :=
        congrArg (fun x => ((x.1 : P.sector (circleArc b b')) : S)) hvw
      have h2 := congrArg p h1
      rw [hpφ v v.2.1, hpφ w w.2.1] at h2
      exact Subtype.ext (h.injective₁ h2)
    · obtain ⟨⟨s, hs⟩, ⟨x, hx, hxs⟩, ⟨y, hy, hxy⟩⟩ := x
      have hxs' : j₁ x = s := hxs
      subst hxs'
      obtain ⟨v, hv, rfl, -⟩ := h.exists_of_eq_of_mem hx hy hxy.symm
      have h1 := (hp.mem_sector_iff _).2 hs
      rw [hpφ v hv] at h1
      exact ⟨⟨v, hv, (hmem v).1 h1⟩, rfl⟩
  refine bijective_pull_add_pull hA hB (eq_univ_of_forall fun x => ?_)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ _)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ _) _ _
    (H₁.bijective_sector_left h h₁ hP₁ hp hb hb' hℓ m)
    (H₁.pullClass_sector_right h₁ hP₁ H₂ hp hb hb' (m + 1))
    (H₂.pullClass_sector_right h₂ hP₂ H₁ hq hb hb' (m + 1))
    (H₂.bijective_sector_left h.symm h₂ hP₂ hq hb hb' hℓ m)
  exact h.image_union_image.ge (mem_univ (x : S))

variable {a : ℝ} {V : Type*} [AddCommGroup V] [Module ℚ V] {θ : V →ₗ[ℚ] V}
  {β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

include hp hq in
omit hb hb' in
/-- **Page data of a connected sum**: page data of the summands with the index sets `ι₁` and `ι₂`
give page data of the sum with the index set `ι₁ ⊕ ι₂`, for every linear form on the top cohomology
that restricts to the given ones under `p^*` and `q^*`. -/
theorem IsSumCollapse.exists_pageData {m : ℕ} (D₁ : PageData P₁ (m + 1 + 1) a θ β ι₁)
    (D₂ : PageData P₂ (m + 1 + 1) a θ β ι₂)
    {ev : FieldCohomology ℚ (m + 1 + 1 + (m + 1 + 1) + 1) S →ₗ[ℚ] ℚ}
    (hev₁ : ∀ x, ev (pullClass ℚ _ p x) = D₁.ev x) (hev₂ : ∀ y, ev (pullClass ℚ _ q y) = D₂.ev y) :
    ∃ D : PageData P (m + 1 + 1) a θ β (ι₁ ⊕ ι₂), D.ev = ev := by
  have hπ := Real.pi_pos
  let Φ : ∀ I : Set Circle, FieldCohomology ℚ (m + 1 + 1) (P₁.sector I) ×
      FieldCohomology ℚ (m + 1 + 1) (P₂.sector I) →ₗ[ℚ]
        FieldCohomology ℚ (m + 1 + 1) (P.sector I) :=
    fun I => (pullClass ℚ (m + 1 + 1) (hp.sectorMap I)).coprod
      (pullClass ℚ (m + 1 + 1) (hq.sectorMap I))
  have hΦ : ∀ {b b' : ℝ}, b ≤ b' → b' < b + 2 * Real.pi → ∀ {I : Set Circle}, I = circleArc b b' →
      Function.Bijective (Φ I) := fun hb hb' _ hI =>
    H₁.bijective_sector h h₁ hP₁ H₂ hp hb hb' h₂ hP₂ hq hℓ m hI
  have hpt : ∀ u : ℝ, ({Circle.exp u} : Set Circle) = circleArc u u := fun u => by
    rw [circleArc, Icc_self, image_singleton]
  have hΦu : ∀ u : ℝ, Function.Bijective (Φ {Circle.exp u}) := fun u =>
    hΦ le_rfl (by linarith) (hpt u)
  have hres : ∀ {I J : Set Circle} (hIJ : I ⊆ J) (z), P.restrictSector ℚ (m + 1 + 1) hIJ (Φ J z) =
      Φ I (P₁.restrictSector ℚ (m + 1 + 1) hIJ z.1, P₂.restrictSector ℚ (m + 1 + 1) hIJ z.2) :=
    fun hIJ z => (map_add _ _ _).trans
      (congrArg₂ (· + ·) (hp.fieldRestrict_sectorMap hIJ z.1) (hq.fieldRestrict_sectorMap hIJ z.2))
  let e := LinearEquiv.ofBijective _ (hΦu a)
  let coord : FieldCohomology ℚ (m + 1 + 1) (P.sector {Circle.exp a}) ≃ₗ[ℚ] (ι₁ ⊕ ι₂ → V) :=
    e.symm.trans ((D₁.coord.prodCongr D₂.coord).trans
      (LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ ℚ V).symm)
  have hcoord : ∀ {J : Set Circle} (hJ : {Circle.exp a} ⊆ J) (z),
      coord (P.restrictSector ℚ (m + 1 + 1) hJ (Φ J z)) =
        Sum.elim (D₁.coord (P₁.restrictSector ℚ (m + 1 + 1) hJ z.1))
          (D₂.coord (P₂.restrictSector ℚ (m + 1 + 1) hJ z.2)) := fun hJ z => by
    rw [hres]
    change (LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ ℚ V).symm
      ((D₁.coord.prodCongr D₂.coord) (e.symm (e _))) = _
    rw [e.symm_apply_apply]
    rfl
  have hI := hΦ (b := a) (b' := a + Real.pi) (by linarith) (by linarith) rfl
  have hJ := hΦ (b := a + Real.pi) (b' := a + 2 * Real.pi) (by linarith) (by linarith) rfl
  refine ⟨⟨coord, ev, fun b b' u hu hbb' => ?_, fun x y hxy => ?_, fun x y => ?_⟩, rfl⟩
  · have h3 := hΦ (hu.1.trans hu.2) hbb' rfl
    have h4 : P.restrictSector ℚ (m + 1 + 1) (singleton_subset_circleArc hu) ∘ Φ (circleArc b b') =
        Φ {Circle.exp u} ∘ Prod.map
          (P₁.restrictSector ℚ (m + 1 + 1) (singleton_subset_circleArc hu))
          (P₂.restrictSector ℚ (m + 1 + 1) (singleton_subset_circleArc hu)) :=
      funext fun z => hres _ z
    refine (Function.Bijective.of_comp_iff _ h3).1 ?_
    rw [h4]
    exact (hΦu u).comp ((D₁.bijective_restrictSector b b' u hu hbb').prodMap
      (D₂.bijective_restrictSector b b' u hu hbb'))
  · obtain ⟨x, rfl⟩ := hI.2 x
    obtain ⟨y, rfl⟩ := hJ.2 y
    rw [hres, hres] at hxy
    have h3 := Prod.ext_iff.1 ((hΦu _).1 hxy)
    rw [hcoord, hcoord]
    rintro (i | i)
    · exact D₁.monodromy _ _ h3.1 i
    · exact D₂.monodromy _ _ h3.2 i
  · obtain ⟨x, rfl⟩ := hI.2 x
    obtain ⟨y, rfl⟩ := hJ.2 y
    rw [hcoord, hcoord, Fintype.sum_sum_type]
    have hA := h.isClosed_image₁
    have hB := h.symm.isClosed_image₁
    have hU := h.image_union_image
    have k₁ : ∀ {b b' : ℝ}, b ≤ b' → b' < b + 2 * Real.pi → ∀ z, pullClass ℚ (m + 1 + 1)
        (inclMap (Subtype.val ⁻¹' (j₂ '' ballCompl φ₂) : Set (P.sector (circleArc b b'))))
          (pullClass ℚ (m + 1 + 1) (hp.sectorMap _) z) = 0 := fun hb hb' z =>
      (pullClass_pullClass (fun _ => rfl) z).trans
        (H₁.pullClass_sector_right h₁ hP₁ H₂ hp hb hb' (m + 1) z)
    have k₂ : ∀ {b b' : ℝ}, b ≤ b' → b' < b + 2 * Real.pi → ∀ z, pullClass ℚ (m + 1 + 1)
        (inclMap (Subtype.val ⁻¹' (j₁ '' ballCompl φ₁) : Set (P.sector (circleArc b b'))))
          (pullClass ℚ (m + 1 + 1) (hq.sectorMap _) z) = 0 := fun hb hb' z =>
      (pullClass_pullClass (fun _ => rfl) z).trans
        (H₂.pullClass_sector_right h₂ hP₂ H₁ hq hb hb' (m + 1) z)
    have c₁ := P.pairing_eq_zero (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      (circleArc_union a (a + Real.pi)) hB hA ((union_comm _ _).trans hU) _ _
      (k₁ (by linarith) (by linarith) x.1) (k₂ (by linarith) (by linarith) y.2)
    have c₂ := P.pairing_eq_zero (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      (circleArc_union a (a + Real.pi)) hA hB hU _ _
      (k₂ (by linarith) (by linarith) x.2) (k₁ (by linarith) (by linarith) y.1)
    have d₁ := hp.pairing_naturality (k := ℚ) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      (circleArc_union a (a + Real.pi)) x.1 y.1
    have d₂ := hq.pairing_naturality (k := ℚ) (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      (circleArc_union a (a + Real.pi)) x.2 y.2
    change ev (P.pairing ℚ (m + 1 + 1) _ _ _ (pullClass ℚ (m + 1 + 1) (hp.sectorMap _) x.1 +
      pullClass ℚ (m + 1 + 1) (hq.sectorMap _) x.2) (pullClass ℚ (m + 1 + 1) (hp.sectorMap _) y.1 +
      pullClass ℚ (m + 1 + 1) (hq.sectorMap _) y.2)) = _
    rw [map_add, LinearMap.map_add₂, LinearMap.map_add₂, c₁, c₂, ← d₁, ← d₂, add_zero, zero_add,
      map_add, hev₁, hev₂]
    exact congrArg₂ (· + ·) (D₁.ev_pairing x.1 y.1) (D₂.ev_pairing x.2 y.2)

end Sum

end TopComb
