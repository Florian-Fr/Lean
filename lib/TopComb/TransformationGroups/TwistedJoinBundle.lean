module

public import TopComb.TransformationGroups.TwistedJoinHomotopy
public import TopComb.TransformationGroups.TwistedBundleNumerable

/-!
# The universal twisted bundle

The Milnor join of the disjoint union of the homogeneous local models of a twisted bundle
(tom Dieck, *Transformation Groups*, I(8.11), (8.12)). The structure group acts on the left.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct

namespace TopComb.TwistedBundle

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  (α : Γ →* MulAut G)

/-- The countable join `L * L * ⋯` of all local objects. -/
abbrev JoinTotal := MilnorJoin (LocalFamily α)

/-- The classifying space, the orbit space by the structure group. -/
abbrev JoinBase :=
  letI := leftAction α (JoinTotal α)
  orbitRel.Quotient G (JoinTotal α)

/-- The universal projection. -/
def joinProj : JoinTotal α → JoinBase α :=
  letI := leftAction α (JoinTotal α)
  Quotient.mk (orbitRel G _)

/-- The action of the acting group on the classifying space. -/
abbrev joinBaseAction : MulAction Γ (JoinBase α) :=
  letI := leftAction α (JoinTotal α)
  letI := rightAction α (JoinTotal α)
  { smul γ := Quotient.map (fun x => γ • x) (by
      rintro x y ⟨g, rfl⟩
      exact ⟨α γ g, (smul_twist (α := α) γ g y).symm⟩)
    one_smul := by
      rintro ⟨x⟩
      exact congrArg (joinProj α) (one_smul Γ x)
    mul_smul := by
      rintro γ δ ⟨x⟩
      exact congrArg (joinProj α) (mul_smul γ δ x) }

theorem continuous_joinProj : Continuous (joinProj α) := continuous_quotient_mk'

theorem joinProj_smul (γ : Γ) (x : JoinTotal α) :
    letI := joinBaseAction α
    joinProj α ((inr γ : G ⋊[α] Γ) • x) = γ • joinProj α x := rfl

variable {α} [IsTopologicalGroup Γ] [IsTopologicalGroup G]
  (hα : Continuous fun z : Γ × G => α z.1 z.2)
include hα

theorem continuous_join_left : letI := leftAction α (JoinTotal α)
    ContinuousSMul G (JoinTotal α) := by
  have := isTopologicalGroup hα
  let := leftAction α (JoinTotal α)
  have hc : Continuous (inl : G → G ⋊[α] Γ) := continuous_mk continuous_id continuous_const
  exact ⟨(hc.comp continuous_fst).smul continuous_snd⟩

theorem continuous_join_right : letI := rightAction α (JoinTotal α)
    ContinuousSMul Γ (JoinTotal α) := by
  have := isTopologicalGroup hα
  let := rightAction α (JoinTotal α)
  have hc : Continuous (inr : Γ → G ⋊[α] Γ) := continuous_mk continuous_const continuous_id
  exact ⟨(hc.comp continuous_fst).smul continuous_snd⟩

theorem continuous_join_base : letI := joinBaseAction α
    ContinuousSMul Γ (JoinBase α) := by
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  have := continuous_join_left hα
  have := continuous_join_right hα
  have hq : IsOpenQuotientMap (joinProj α) := isOpenQuotientMap_quotientMk
  refine ⟨(IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.mpr ?_⟩
  exact (continuous_joinProj α).comp (f := fun q : Γ × JoinTotal α => q.1 • q.2)
    (continuous_fst.smul continuous_snd)

omit hα [IsTopologicalGroup G] [IsTopologicalGroup Γ] in
private theorem localFamily_coord (l : LocalFamily α) :
    ∃ V : Set (LocalFamily α), IsOpen V ∧ l ∈ V ∧
    (∀ (g : G) y, y ∈ V → (inl g : G ⋊[α] Γ) • y ∈ V) ∧
    ∃ f : LocalFamily α → G, ContinuousOn f V ∧
      ∀ (g : G) y, y ∈ V → f ((inl g : G ⋊[α] Γ) • y) = g * f y := by
  obtain ⟨i, z⟩ := l
  let Y := (G ⋊[α] Γ) ⧸ i.t.graph
  let := leftAction α Y
  let := rightAction α Y
  have h : HasEquivariantCharts G i.t.proj := i.localObject.2.principal
  obtain ⟨c, hc, hz⟩ := h.exists_chart (i.t.proj z)
  let e : Y → LocalFamily α := fun y => ⟨i, y⟩
  have he : IsOpenEmbedding e := IsOpenEmbedding.sigmaMk
    (σ := fun i : LocalIndex α => (G ⋊[α] Γ) ⧸ i.t.graph) (i := i)
  let f := Function.extend e c.groupCoord (fun _ => 1)
  have hf : f ∘ e = c.groupCoord := Function.extend_comp he.injective _ _
  refine ⟨e '' (i.t.proj ⁻¹' c.base),
    he.isOpenMap _ (c.isOpen_base.preimage h.continuous_proj), ⟨z, hz, rfl⟩, ?_, f,
    he.isEmbedding.isInducing.continuousOn_image_iff.mpr (by rw [hf]; exact c.continuousOn_groupCoord), ?_⟩
  · rintro g _ ⟨y, hy, rfl⟩
    exact ⟨g • y, by rw [mem_preimage, h.proj_smul]; exact hy, rfl⟩
  · rintro g _ ⟨y, hy, rfl⟩
    change (f ∘ e) (g • y) = g * (f ∘ e) y
    rw [hf]
    obtain ⟨⟨k, u⟩, rfl⟩ := c.exists_apply_eq y hy
    rw [← hc]
    simp [BundleChart.groupCoord, c.inv_apply, c.proj_apply]

/-- Local coordinates on the positive sets give actual principal charts for the join. -/
theorem joinPrincipal : letI := leftAction α (JoinTotal α)
    HasEquivariantCharts G (joinProj α) := by
  let := leftAction α (JoinTotal α)
  have := continuous_join_left hα
  apply hasEquivariantCharts_of_local_maps
  intro x
  obtain ⟨n, hn⟩ := x.exists_pos
  obtain ⟨V, hV, hx, hv, f, hf, he⟩ := localFamily_coord (x.label n hn)
  let U := {y : JoinTotal α | ∃ hy : 0 < y.weight n, y.label n hy ∈ V}
  let u : U → {y : JoinTotal α // 0 < y.weight n} := fun y => ⟨y.val, y.2.choose⟩
  let l : U → LocalFamily α := fun y => y.val.label n y.2.choose
  have hl : Continuous l := (MilnorJoin.continuous_label n).comp (f := u)
    (continuous_subtype_val.subtype_mk _)
  refine ⟨U, TopologicalSpace.isOpen_generateFrom_of_mem ⟨n, .inr ⟨V, hV, rfl⟩⟩,
    ⟨hn, hx⟩, ?_, ⟨f ∘ l, hf.comp_continuous hl (fun y => y.2.choose_spec)⟩, ?_⟩
  · rintro g y ⟨hy, hyV⟩
    exact ⟨hy, hv g _ hyV⟩
  · exact fun g y _ => he g (l y) y.2.choose_spec

/-- The projection in (8.11) is a twisted bundle. -/
theorem joinTwisted :
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    IsTwistedBundle α (joinProj α) := by
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  exact ⟨hα, joinPrincipal hα, continuous_join_left hα, continuous_join_right hα,
    continuous_join_base hα, joinProj_smul α, smul_twist (α := α)⟩

/-- The join weights descend to an invariant partition on the classifying space.
Dold's construction makes it locally finite while preserving the charts given by labels. -/
theorem joinNumerable :
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    (joinTwisted hα).IsNumerable := by
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  have hq : IsQuotientMap (joinProj α) := isQuotientMap_quotient_mk'
  let w (n : ℕ) : C(JoinBase α, ℝ) :=
    ⟨Quotient.lift (fun x : JoinTotal α => x.weight n)
      (by rintro x y ⟨g, rfl⟩; rfl), hq.continuous_iff.mpr (MilnorJoin.continuous_weight n)⟩
  have h0 : ∀ n b, 0 ≤ w n b := by
    rintro n ⟨x⟩
    exact x.nonneg n
  have h1 : ∀ b : JoinBase α, HasSum (fun n => w n b) 1 := by
    rintro ⟨x⟩
    exact x.sum
  have hi : ∀ n (γ : Γ) b, w n (γ • b) = w n b := by rintro n γ ⟨x⟩; rfl
  refine ⟨doldPartition h0 h1, doldPartition_smul h0 h1 hi, fun n => ?_⟩
  let S := {x : JoinTotal α // 0 < doldPartition h0 h1 n (joinProj α x)}
  have hp (x : S) : 0 < x.val.weight n :=
    lt_of_le_of_ne (h0 n (joinProj α x.val)) (doldPartition_ne_zero h0 h1 x.2.ne').symm
  let u : S → {y : JoinTotal α // 0 < y.weight n} := fun x => ⟨x.val, hp x⟩
  refine ⟨⟨fun x => x.val.label n (hp x),
    (MilnorJoin.continuous_label n).comp (f := u) (continuous_subtype_val.subtype_mk _)⟩, ?_⟩
  intro a x hx
  change (inl a.left : G ⋊[α] Γ) • ((inr a.right : G ⋊[α] Γ) • (x.val.label n (hp x))) =
    a • (x.val.label n (hp x))
  rw [← mul_smul, inl_left_mul_inr_right]

omit hα [IsTopologicalGroup Γ] [IsTopologicalGroup G]

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B}
  (h : IsTwistedBundle α p)

/-- The local maps on the positive sets of a partition of unity assemble into a continuous
equivariant map of total spaces to the Milnor join. -/
theorem exists_join_map (hn : h.IsNumerable) :
    letI := h.action
    ∃ f : C(X, JoinTotal α), ∀ (a : G ⋊[α] Γ) x, f (a • x) = a • f x := by
  let := h.action
  obtain ⟨π, hi, hF⟩ := hn
  choose F he using hF
  let f : X → JoinTotal α := fun x => {
    weight := fun n => π n (p x)
    nonneg := fun n => π.nonneg n _
    finite := π.locallyFinite.point_finite _
    sum := by
      rw [← π.sum_finsupport (mem_univ (p x))]
      exact hasSum_sum_of_ne_finset_zero (fun n hn => not_not.mp
        (fun h => hn ((π.mem_finsupport _).mpr h)))
    label := fun n hx => F n ⟨x, hx⟩ }
  have hc : Continuous f := MilnorJoin.continuous
    (fun n => (π n).continuous.comp h.principal.continuous_proj) (fun n => (F n).continuous)
  refine ⟨⟨f, hc⟩, fun a x => MilnorJoin.ext (fun n => ?_) (fun n hx _ => ?_)⟩
  · change π n (p (a • x)) = π n (p x)
    rw [h.proj_action, hi]
  · exact he n a ⟨x, by
      change 0 < π n (p (a • x)) at hx
      rwa [h.proj_action, hi] at hx⟩ hx

/-- A map to the join bundle, with its covered map between the bases. -/
def IsJoinMap (h : IsTwistedBundle α p) (F : C(X, JoinTotal α)) (f : C(B, JoinBase α)) : Prop :=
  letI := h.action
  letI := joinBaseAction α
  (∀ (a : G ⋊[α] Γ) x, F (a • x) = a • F x) ∧
    (∀ (γ : Γ) b, f (γ • b) = γ • f b) ∧ ∀ x, joinProj α (F x) = f (p x)

include h in
private theorem descend_join_map {T : Type*} [TopologicalSpace T] (F : C(T × X, JoinTotal α))
    (he : letI := h.action
          ∀ t (a : G ⋊[α] Γ) x, F (t, a • x) = a • F (t, x)) :
    letI := joinBaseAction α
    ∃ f : C(T × B, JoinBase α), (∀ t (γ : Γ) b, f (t, γ • b) = γ • f (t, b)) ∧
      ∀ t x, joinProj α (F (t, x)) = f (t, p x) := by
  let := h.action
  let := leftAction α (JoinTotal α)
  let := joinBaseAction α
  let q : C(T × X, T × B) := ⟨Prod.map id p, continuous_id.prodMap h.principal.continuous_proj⟩
  have hq : IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap h.principal.isOpenQuotientMap).isQuotientMap
  let u : C(T × X, JoinBase α) := ⟨joinProj α ∘ F, (continuous_joinProj α).comp F.continuous⟩
  have hu : Function.FactorsThrough u q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ hxy
    obtain ⟨rfl, hp⟩ := (Prod.mk.inj (show (t, p x) = (t', p y) from hxy))
    obtain ⟨g, rfl⟩ := h.principal.exists_smul_eq hp
    have heq : (inl g : G ⋊[α] Γ) • x = g • x := by
      change g • ((1 : Γ) • x) = _
      rw [one_smul]
    change joinProj α (F (t, x)) = joinProj α (F (t, g • x))
    rw [← heq, he]
    exact (Quotient.sound (mem_orbit (F (t, x)) g)).symm
  let f := hq.lift u hu
  have hf (t x) : joinProj α (F (t, x)) = f (t, p x) :=
    (ContinuousMap.congr_fun (hq.lift_comp u hu) (t, x)).symm
  refine ⟨f, fun t γ b => ?_, hf⟩
  obtain ⟨x, rfl⟩ := h.principal.surjective b
  have heq : (inr γ : G ⋊[α] Γ) • x = γ • x := one_smul G _
  rw [← h.proj_smul, ← hf, ← hf, ← heq, he]
  exact joinProj_smul α _ _

/-- Existence in (8.12)(ii), including the map covered on the base. -/
theorem exists_join_bundle_map (hn : h.IsNumerable) :
    ∃ F f, IsJoinMap h F f := by
  obtain ⟨F, he⟩ := exists_join_map h hn
  obtain ⟨f, hf, hq⟩ := descend_join_map h
    (⟨fun z : Unit × X => F z.2, F.continuous.comp continuous_snd⟩) (fun _ => he)
  exact ⟨F, ⟨fun b => f ((), b), f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    he, hf (), hq ()⟩

/-- Uniqueness in (8.12)(ii). Any two bundle maps to the join are homotopic through
bundle maps. Both homotopies are jointly continuous in the parameter and point. -/
theorem join_homotopy {F₀ F₁ : C(X, JoinTotal α)} {f₀ f₁ : C(B, JoinBase α)}
    (h₀ : IsJoinMap h F₀ f₀) (h₁ : IsJoinMap h F₁ f₁) :
    ∃ (H : F₀.Homotopy F₁) (k : f₀.Homotopy f₁), ∀ t, IsJoinMap h (H.curry t) (k.curry t) := by
  let := h.action
  obtain ⟨H⟩ := MilnorJoin.equivariant_homotopy h₀.1 h₁.1
  obtain ⟨k, hk, he⟩ := descend_join_map h H.toHomotopy.toContinuousMap H.prop'
  have hk₀ (b : B) : k (0, b) = f₀ b := by
    obtain ⟨x, rfl⟩ := h.principal.surjective b
    rw [← he]
    exact (congrArg (joinProj α) (H.toHomotopy.map_zero_left x)).trans (h₀.2.2 x)
  have hk₁ (b : B) : k (1, b) = f₁ b := by
    obtain ⟨x, rfl⟩ := h.principal.surjective b
    rw [← he]
    exact (congrArg (joinProj α) (H.toHomotopy.map_one_left x)).trans (h₁.2.2 x)
  exact ⟨H.toHomotopy, ⟨k, hk₀, hk₁⟩, fun t => ⟨H.prop' t, hk t, he t⟩⟩

end TopComb.TwistedBundle
