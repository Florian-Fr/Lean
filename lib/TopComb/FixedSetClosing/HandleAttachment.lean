module

public import TopComb.FixedSetClosing.GraphGluing
public import TopComb.FixedSetClosing.HandleMap
public import TopComb.TransformationGroups.InvolutionOrder.SumsGluing
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

@[expose] public section

/-!
# Attaching a one-handle to a manifold with cylinders

Let `N` be a manifold with two disjoint embedded cylinders `B_b : ℝ × ℝᵈ → N`, `b = 0, 1`. The
union of `N ∖ ⋃ B_b({G ≤ 0})` and of the handle `ℝ × ℝᵈ`, in which the two half spaces are
identified with subsets of the cylinders by the coordinates `(h, v)` of the handle, is a Hausdorff
manifold.

* `TopComb.FixedSetClosing.handleCoord`: the coordinates `(h, v)` with respect to the two sides;
* `TopComb.FixedSetClosing.IsCylinderPair`: the hypotheses for the two cylinders;
* `TopComb.FixedSetClosing.IsHandleSum`: the union;
* `TopComb.FixedSetClosing.IsCylinderPair.exists_isHandleSum`: the union exists.
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti

open TopComb.SphereInvolution (inversion)

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

variable {d : ℕ}

/-! ### The two sides of the handle -/

section Sides

/-- The reflection of the handle in the wall, combined with a reflection of `ℝᵈ`. -/
def flip (d : ℕ) : (ℝ × Euc d) ≃L[ℝ] ℝ × Euc d :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr
    ((linInvolution d 1).toContinuousLinearEquiv.trans (ContinuousLinearEquiv.neg ℝ))

theorem flip_apply (p : ℝ × Euc d) : flip d p = (-p.1, reflectFirst d p.2) := rfl

/-- The side `b` of the handle is the half space of the points `p` such that the first coordinate of
`side b p` is negative. -/
def side : Bool → (ℝ × Euc d) ≃L[ℝ] ℝ × Euc d
  | true => .refl ℝ _
  | false => flip d

theorem side_true (p : ℝ × Euc d) : side true p = p := rfl

theorem side_false (p : ℝ × Euc d) : side false p = (-p.1, reflectFirst d p.2) := rfl

theorem side_side (b : Bool) (p : ℝ × Euc d) : side b (side b p) = p := by
  cases b
  · rw [side_false, side_false, neg_neg, reflectFirst_reflectFirst]
  · rfl

theorem side_not (b : Bool) (p : ℝ × Euc d) :
    side (!b) p = (-(side b p).1, reflectFirst d (side b p).2) := by
  cases b
  · rw [side_false, neg_neg, reflectFirst_reflectFirst]
    rfl
  · rfl

/-- The coordinates `(h, v)` with respect to the side `b`. -/
def handleCoord (b : Bool) (p : ℝ × Euc d) : ℝ × Euc d := handleMap (side b p)

theorem norm_snd_side (b : Bool) (p : ℝ × Euc d) : ‖(side b p).2‖ = ‖p.2‖ := by
  cases b
  · exact norm_reflectFirst _
  · rfl

theorem abs_fst_side (b : Bool) (p : ℝ × Euc d) : |(side b p).1| = |p.1| := by
  cases b
  · exact abs_neg _
  · rfl

/-- The height does not depend on the side. -/
theorem fst_handleCoord (b : Bool) (p : ℝ × Euc d) :
    (handleCoord b p).1 = ‖p.2‖ ^ 2 - p.1 ^ 2 := by
  change ‖(side b p).2‖ ^ 2 - (side b p).1 ^ 2 = _
  rw [norm_snd_side, ← sq_abs (side b p).1, abs_fst_side, sq_abs]

theorem snd_handleCoord_ne_zero (b : Bool) {p : ℝ × Euc d} (hp : p.2 ≠ 0) :
    (handleCoord b p).2 ≠ 0 :=
  snd_handleMap_ne_zero (norm_pos_iff.1 ((norm_snd_side b p).symm ▸ norm_pos_iff.2 hp))

/-- **The coordinates of the two sides differ by the inversion.** -/
theorem snd_handleCoord_not (b : Bool) {p : ℝ × Euc d} (hp : p.2 ≠ 0) :
    (handleCoord (!b) p).2 = inversion d (handleCoord b p).2 := by
  have h1 : (side b p).2 ≠ 0 := norm_pos_iff.1 ((norm_snd_side b p).symm ▸ norm_pos_iff.2 hp)
  have h2 : reflectFirst d (side b p).2 ≠ 0 := norm_pos_iff.1 (by
    rw [norm_reflectFirst]
    exact norm_pos_iff.2 h1)
  have h3 : ∀ x : ℝ, (handleMap (x, reflectFirst d (side b p).2)).2 =
      reflectFirst d (handleMap (x, (side b p).2)).2 := fun x ↦ by
    change handleFactor _ • _ = reflectFirst d (handleFactor _ • _)
    rw [map_smul]
    simp only [handleFactor, handleRadius, norm_reflectFirst]
  rw [handleCoord, side_not, snd_handleMap_neg h2, h3, norm_reflectFirst, inversion_eq]
  rfl

theorem handleCoord_not (b : Bool) {p : ℝ × Euc d} (hp : p.2 ≠ 0) : handleCoord (!b) p =
    ((handleCoord b p).1, inversion d (handleCoord b p).2) :=
  Prod.ext ((fst_handleCoord _ _).trans (fst_handleCoord _ _).symm) (snd_handleCoord_not b hp)

/-- The points where the coordinates of the side `b` are defined and regular. -/
def sidePart (b : Bool) : Set (ℝ × Euc d) := {p | side b p ∈ handlePart (Euc d)}

theorem isOpen_sidePart (b : Bool) : IsOpen (sidePart (d := d) b) :=
  isOpen_handlePart.preimage (side b).continuous

theorem injOn_handleCoord (b : Bool) : InjOn (handleCoord (d := d) b) (sidePart b) :=
  fun _ hp _ hq h ↦ (side b).injective (injOn_handleMap hp hq h)

theorem mem_sidePart_of_neg {b : Bool} {p : ℝ × Euc d} (h : (side b p).1 < 0) : p ∈ sidePart b :=
  .inl h

theorem mem_sidePart_of_pos (b : Bool) {p : ℝ × Euc d} (h : p.1 ^ 2 < ‖p.2‖ ^ 2) :
    p ∈ sidePart b := by
  refine .inr ?_
  rw [norm_snd_side, ← sq_abs (side b p).1, abs_fst_side, sq_abs]
  exact h

theorem isLocalDiffeomorphAt_handleCoord {b : Bool} {p : ℝ × Euc d} (hp : p ∈ sidePart b) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × Euc d) 𝓘(ℝ, ℝ × Euc d) ∞ (handleCoord b) p := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × Euc d) 𝓘(ℝ, ℝ × Euc d) ∞ handleMap (side b p) := by
    refine isLocalDiffeomorphAt_of_injective_mfderiv (s := handlePart (Euc d))
      ((contDiffOn_handleMap.mono handlePart_subset).contMDiffOn) isOpen_handlePart hp
      (BoundarylessManifold.isInteriorPoint) (by simp) ?_ rfl
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_handleMap hp
  exact ((side b).toDiffeomorph.isLocalDiffeomorph p).comp (hg := h1)

/-- A point `p` with `p_1 ≠ 0` belongs to one side. -/
theorem exists_side_neg {p : ℝ × Euc d} (hp : p.1 ≠ 0) : ∃ b, (side b p).1 < 0 := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, neg_lt_zero.2 h⟩

theorem side_eq_of_neg {b c : Bool} {p : ℝ × Euc d} (hb : (side b p).1 < 0)
    (hc : (side c p).1 < 0) : b = c := by
  by_contra h
  rw [Bool.eq_not_of_ne h, side_not] at hb
  simp only at hb
  linarith

end Sides

/-! ### Two cylinders -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃L[ℝ] ℝ × Euc d)
  {N : Type} [TopologicalSpace N] [ChartedSpace E N]

variable (E) in
/-- **Two disjoint embedded cylinders** `ℝ × ℝᵈ` in `N` such that the sets `{G ≤ 0}` are closed in
`N`. -/
structure IsCylinderPair (B : Bool → ℝ × Euc d → N) : Prop where
  isLocalDiffeomorph : ∀ b, IsLocalDiffeomorph 𝓘(ℝ, ℝ × Euc d) 𝓘(ℝ, E) ∞ (B b)
  injective : ∀ b, Injective (B b)
  eq_of_eq : ∀ b c p q, B b p = B c q → b = c
  isClosed : ∀ b, IsClosed (B b '' {q | gauge q ≤ 0})

/-- The complement of the subsets `{G ≤ 0}` of the two cylinders. -/
def footCompl (B : Bool → ℝ × Euc d → N) : Set N := {x | ∀ b q, B b q = x → 0 < gauge q}

/-- The part of the handle that is glued to `N`. -/
def overlap : Set E := {p | ∃ b, (side b (e p)).1 < 0 ∧ 0 < gauge (handleCoord b (e p))}

open Classical in
/-- The gluing map of the handle. -/
def attach (B : Bool → ℝ × Euc d → N) (p : E) : N :=
  if (e p).1 < 0 then B true (handleCoord true (e p)) else B false (handleCoord false (e p))

variable {e} {B : Bool → ℝ × Euc d → N}

omit [TopologicalSpace N] [ChartedSpace E N] in
theorem attach_eq {b : Bool} {p : E} (hp : (side b (e p)).1 < 0) :
    attach e B p = B b (handleCoord b (e p)) := by
  cases b
  · exact ite_eq_right (not_lt.2 (neg_neg_iff_pos.1 hp).le)
  · exact ite_eq_left hp

theorem isOpen_sideNeg (b : Bool) : IsOpen {p : E | (side b (e p)).1 < 0} :=
  isOpen_lt (by fun_prop) continuous_const

theorem continuousAt_handleCoord {b : Bool} {p : ℝ × Euc d} (hp : (side b p).1 < 0) :
    ContinuousAt (handleCoord b) p :=
  (isLocalDiffeomorphAt_handleCoord (mem_sidePart_of_neg hp)).contMDiffAt.continuousAt

theorem isOpen_overlap : IsOpen (overlap e) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨b, hb, hp⟩ ↦ ?_
  have h1 : ContinuousAt (fun q ↦ gauge (handleCoord b (e q))) p :=
    continuous_gauge.continuousAt.comp ((continuousAt_handleCoord hb).comp
      e.continuous.continuousAt)
  filter_upwards [(isOpen_sideNeg b).mem_nhds hb, h1.eventually (lt_mem_nhds hp)] with q h2 h3
    using ⟨b, h2, h3⟩

variable (e B) in
/-- **The manifold `Y` is obtained from `N` by attaching a one-handle** to the two cylinders. -/
abbrev IsHandleSum {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] (s₁ : N → Y) (s₂ : E → Y) :
    Prop := IsOpenGluing E (footCompl B) (overlap e) (attach e B) s₁ s₂

namespace IsCylinderPair

variable (hB : IsCylinderPair E B)

include hB

theorem isOpenEmbedding (b : Bool) : IsOpenEmbedding (B b) :=
  (hB.isLocalDiffeomorph b).isLocalHomeomorph.isOpenEmbedding_of_injective (hB.injective b)

theorem mem_footCompl {b : Bool} {q : ℝ × Euc d} : B b q ∈ footCompl B ↔ 0 < gauge q := by
  refine ⟨fun h ↦ h b q rfl, fun h c q' hq ↦ ?_⟩
  obtain rfl := hB.eq_of_eq _ _ _ _ hq
  rwa [hB.injective c hq]

theorem isOpen_footCompl : IsOpen (footCompl B) := by
  have h1 : footCompl B = ⋂ b, (B b '' {q | gauge q ≤ 0})ᶜ := by
    ext x
    simp only [footCompl, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, not_exists, not_and]
    exact ⟨fun h b q hq hx ↦ hq.not_gt (h b q hx), fun h b q hx ↦ not_le.1 fun hq ↦ h b q hq hx⟩
  rw [h1]
  exact isOpen_iInter_of_finite fun b ↦ (hB.isClosed b).isOpen_compl

theorem mapsTo_attach : MapsTo (attach e B) (overlap e) (footCompl B) := by
  rintro p ⟨b, hb, hp⟩
  rw [attach_eq hb]
  exact hB.mem_footCompl.2 hp

theorem injOn_attach : InjOn (attach e B) (overlap e) := by
  rintro p ⟨b, hb, hp⟩ q ⟨c, hc, hq⟩ hpq
  rw [attach_eq hb, attach_eq hc] at hpq
  obtain rfl := hB.eq_of_eq _ _ _ _ hpq
  exact e.injective (injOn_handleCoord b (mem_sidePart_of_neg hb) (mem_sidePart_of_neg hc)
    (hB.injective b hpq))

theorem isLocalDiffeomorphAt_attach_of_neg {b : Bool} {p : E} (hb : (side b (e p)).1 < 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (attach e B) p := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Euc d) ∞ (fun q ↦ handleCoord b (e q)) p :=
    (e.toDiffeomorph.isLocalDiffeomorph p).comp
      (hg := isLocalDiffeomorphAt_handleCoord (mem_sidePart_of_neg hb))
  refine isLocalDiffeomorphAt_congr (h1.comp (hg := hB.isLocalDiffeomorph b _)) ?_
  filter_upwards [(isOpen_sideNeg b).mem_nhds hb] with q hq using attach_eq hq

/-- The graph of the gluing map is closed. -/
theorem mem_overlap_of_mem_closure [T2Space N] {x : N} (hx : x ∈ footCompl B) {p : E}
    (hp : (x, p) ∈ closure ((fun q ↦ (attach e B q, q)) '' overlap e)) : p ∈ overlap e := by
  -- a filter on one side
  obtain ⟨b, hb⟩ : ∃ b, (x, p) ∈ closure ((fun q ↦ (B b (handleCoord b (e q)), q)) ''
      {q | (side b (e q)).1 < 0 ∧ 0 < gauge (handleCoord b (e q))}) := by
    have h1 : (fun q ↦ (attach e B q, q)) '' overlap e ⊆
        ⋃ b, (fun q ↦ (B b (handleCoord b (e q)), q)) ''
          {q | (side b (e q)).1 < 0 ∧ 0 < gauge (handleCoord b (e q))} := by
      rintro _ ⟨q, ⟨b, hb, hq⟩, rfl⟩
      exact mem_iUnion.2 ⟨b, q, ⟨hb, hq⟩, Prod.ext (attach_eq hb).symm rfl⟩
    have h2 := closure_mono h1 hp
    rwa [closure_iUnion_of_finite, mem_iUnion] at h2
  let T : Set E := {q | (side b (e q)).1 < 0 ∧ 0 < gauge (handleCoord b (e q))}
  let l : Filter T := comap (fun q : T ↦ (B b (handleCoord b (e q)), (q : E))) (𝓝 (x, p))
  have hl : l.NeBot := by
    refine comap_neBot fun t ht ↦ ?_
    obtain ⟨_, h1, q, hq, rfl⟩ := mem_closure_iff_nhds.1 hb t ht
    exact ⟨⟨q, hq⟩, h1⟩
  have hl0 : Tendsto (fun q : T ↦ (B b (handleCoord b (e q)), (q : E))) l (𝓝 (x, p)) :=
    tendsto_comap
  have h1 : Tendsto (fun q : T ↦ B b (handleCoord b (e q))) l (𝓝 x) :=
    (continuous_fst.tendsto _).comp hl0
  have h2 : Tendsto (fun q : T ↦ (q : E)) l (𝓝 p) := (continuous_snd.tendsto _).comp hl0
  have h3 : Tendsto (fun q : T ↦ side b (e q)) l (𝓝 (side b (e p))) :=
    (((side b).continuous.comp e.continuous).tendsto p).comp h2
  have h4 : (side b (e p)).1 ≤ 0 :=
    le_of_tendsto ((continuous_fst.tendsto _).comp h3) (.of_forall fun q ↦ q.2.1.le)
  rcases h4.lt_or_eq with h5 | h5
  · -- the interior of the side
    have h6 : Tendsto (fun q : T ↦ B b (handleCoord b (e q))) l (𝓝 (B b (handleCoord b (e p)))) :=
      ((hB.isOpenEmbedding b).continuous.continuousAt.comp ((continuousAt_handleCoord h5).comp
        e.continuous.continuousAt)).tendsto.comp h2
    obtain rfl := tendsto_nhds_unique h1 h6
    exact ⟨b, h5, hB.mem_footCompl.1 hx⟩
  · -- the wall
    exfalso
    let M : ℝ := (‖(side b (e p)).2‖ ^ 2 + 1) + Real.exp 3
    have hM : ∀ᶠ q : T in l, handleCoord b (e q) ∈ Metric.closedBall (0 : ℝ × Euc d) M := by
      have h6 : Tendsto (fun q : T ↦ ‖(side b (e q)).2‖ ^ 2 - (side b (e q)).1 ^ 2) l
          (𝓝 (‖(side b (e p)).2‖ ^ 2 - (side b (e p)).1 ^ 2)) :=
        (((continuous_snd.norm.pow 2).sub (continuous_fst.pow 2)).tendsto _).comp h3
      rw [h5, zero_pow two_ne_zero, sub_zero] at h6
      have h7 : Tendsto (fun q : T ↦ (side b (e q)).1) l (𝓝 0) := h5 ▸
        (continuous_fst.tendsto _).comp h3
      filter_upwards [h6.eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _)),
        h7.eventually (Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos)] with q h8 h9
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      have h10 := Real.exp_pos 3
      have h11 := sq_nonneg ‖(side b (e p)).2‖
      refine max_le ?_ ?_
      · change |‖(side b (e q)).2‖ ^ 2 - (side b (e q)).1 ^ 2| ≤ M
        rw [abs_le]
        constructor <;> simp only [M] <;> linarith [h8.1, h8.2]
      · refine (norm_snd_handleMap_le q.2.1).trans ?_
        have : Real.exp (2 - (side b (e q)).1) ≤ Real.exp 3 :=
          Real.exp_le_exp.2 (by linarith [h9.1])
        simp only [M]
        linarith
    have hxM : x ∈ B b '' Metric.closedBall 0 M :=
      ((isCompact_closedBall _ _).image (hB.isOpenEmbedding b).continuous).isClosed.mem_of_tendsto
        h1 (hM.mono fun q hq ↦ mem_image_of_mem _ hq)
    obtain ⟨q₀, -, rfl⟩ := hxM
    have h6 : Tendsto (fun q : T ↦ handleCoord b (e q)) l (𝓝 q₀) :=
      (hB.isOpenEmbedding b).isEmbedding.tendsto_nhds_iff.2 h1
    exact (gauge_le_of_tendsto (fun q : T ↦ q.2.1) h5 h3 h6).not_gt (hB.mem_footCompl.1 hx)

/-- **One-handles can be attached.** -/
theorem exists_isHandleSum [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ N] (e : E ≃L[ℝ] ℝ × Euc d) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y) (s₁ : N → Y) (s₂ : E → Y),
      T2Space Y ∧ IsManifold 𝓘(ℝ, E) ∞ Y ∧ IsHandleSum e B s₁ s₂ := by
  have : T2Space E := inferInstance
  have : Nonempty N := ⟨B true 0⟩
  exact exists_isOpenGluing hB.isOpen_footCompl isOpen_overlap hB.mapsTo_attach hB.injOn_attach
    (fun p ⟨_, hb, _⟩ ↦ hB.isLocalDiffeomorphAt_attach_of_neg hb)
    fun x hx p hp ↦ hB.mem_overlap_of_mem_closure hx hp

end IsCylinderPair

end TopComb.FixedSetClosing
