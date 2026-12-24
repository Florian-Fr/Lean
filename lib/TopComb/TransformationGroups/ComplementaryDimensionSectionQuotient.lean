module

public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.ComplementaryDimensionSectionCollar
public import TopComb.TransformationGroups.ComplementaryDimensionSectionNonfixed

/-!
# The orbit space in the complementary dimension theorem

In the situation of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 230, the orbit space `M* = M/G` is a manifold with boundary `(M^G)*` of
dimension `n - d`: near a fixed point a split chart identifies it with `[0, ∞) × ℝᵐ` through
`θ(u, v) ↦ (‖u‖, v)`. By a collar of the boundary the interior `(M - M^G)/G` is homotopy equivalent
to `M*`, so `M*` is acyclic over the integers.

## Main results

* `TopComb.SplitChart.isOpenEmbedding_halfChart`: the chart of `M/G` at a fixed point.
* `TopComb.NonfixedSphere.isManifoldWithBoundaryOfDim_and_boundary`: `M/G`
  is a manifold with boundary the image of `M^G`.
* `TopComb.NonfixedSphere.isAcyclic_orbitSpace`: `M/G` is acyclic.
* `TopComb.complementaryDimension_orbitSpace`: Theorem V.2.1(c).
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction Module TauCeti
open scoped NNReal

namespace TopComb

/-- The homeomorphism `[0, ∞) × ℝᵐ ≅ H^{m+1}`. -/
def halfLineProdHomeomorph (m : ℕ) :
    ℝ≥0 × EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanHalfSpace (0 + m + 1) :=
  (nnrealHomeomorphEuclideanHalfSpace.prodCongr (Homeomorph.refl _)).trans
    (euclideanHalfSpaceAppend 0 m)

theorem halfLineProdHomeomorph_apply_zero {m : ℕ} (p : ℝ≥0 × EuclideanSpace ℝ (Fin m)) :
    (halfLineProdHomeomorph m p).1 0 = p.1 :=
  euclideanAppend_apply_zero (j := 0) (b := m)
    ((nnrealHomeomorphEuclideanHalfSpace p.1).1, p.2)

/-- Points of `[0, ∞) × ℝᵐ` with positive first coordinate have Euclidean neighbourhoods. -/
theorem isLocallyEuclideanAt_halfLineProd {m : ℕ} {p : ℝ≥0 × EuclideanSpace ℝ (Fin m)}
    (hp : 0 < p.1) : IsLocallyEuclideanAt p (m + 1) := by
  have hU : IsOpen {y : EuclideanHalfSpace (0 + m + 1) | 0 < y.1 0} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  have hf := (halfLineProdHomeomorph m).symm.isOpenEmbedding.comp
    (hU.isOpenEmbedding_subtypeVal.comp (homeomorphOpenHalfSpace (k := 0 + m)).isOpenEmbedding)
  have hmem : 0 < (halfLineProdHomeomorph m p).1 0 := by
    rw [halfLineProdHomeomorph_apply_zero]
    exact_mod_cast hp
  have h : IsLocallyEuclideanAt p (0 + m + 1) := by
    refine ⟨_, hf, homeomorphOpenHalfSpace.symm ⟨halfLineProdHomeomorph m p, hmem⟩, ?_⟩
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  rwa [zero_add] at h

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [TopologicalSpace M]
  [MulAction G M]

variable (G M) in
/-- **The image of the fixed points in the orbit space**, `(M^G)* ⊆ M*`. -/
def fixedOrbits : Set (orbitRel.Quotient G M) := Quotient.mk (orbitRel G M) '' fixedPoints G M

omit [TopologicalSpace G] [TopologicalSpace M] in
theorem mk_mem_fixedOrbits_iff {x : M} :
    Quotient.mk (orbitRel G M) x ∈ fixedOrbits G M ↔ x ∈ fixedPoints G M := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact h)
  have : x = y := by
    have h₁ := congrArg (fun z => g⁻¹ • z) hg
    simp only [inv_smul_smul] at h₁
    rw [h₁]
    exact hy g⁻¹
  exact this ▸ hy

namespace SplitChart

variable {d m : ℕ} {x : M} (c : SplitChart G M d m x)

/-- **The chart of the orbit space at a fixed point**: `(r, v) ↦ G(θ(r e₀, v))`. -/
def halfChart (p : ℝ≥0 × EuclideanSpace ℝ (Fin m)) : orbitRel.Quotient G M :=
  Quotient.mk (orbitRel G M) (c.θ ((p.1 : ℝ) • EuclideanSpace.single 0 1, p.2))

theorem mk_eq_halfChart (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin m)) :
    Quotient.mk (orbitRel G M) (c.θ (u, v)) = c.halfChart (‖u‖₊, v) := by
  refine Quotient.sound (orbitRel_apply.2 ((c.mem_orbit_iff _ _ _ _).2 ⟨?_, rfl⟩))
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, NNReal.norm_eq, coe_nnNorm]

theorem halfChart_mem_iff (p : ℝ≥0 × EuclideanSpace ℝ (Fin m)) :
    c.halfChart p ∈ fixedOrbits G M ↔ p.1 = 0 := by
  rw [halfChart, mk_mem_fixedOrbits_iff, c.mem_fixedPoints_iff, smul_eq_zero, NNReal.coe_eq_zero,
    or_iff_left]
  intro h
  have := congrArg norm h
  rw [PiLp.norm_single, norm_one, norm_zero] at this
  exact one_ne_zero this

theorem injective_halfChart : Function.Injective c.halfChart := by
  rintro ⟨r, v⟩ ⟨r', v'⟩ h
  obtain ⟨h₁, h₂⟩ := (c.mem_orbit_iff _ _ _ _).1 (orbitRel_apply.1 (Quotient.exact h))
  simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, NNReal.norm_eq] at h₁
  exact Prod.ext (NNReal.coe_injective h₁) h₂

theorem halfChart_zero : c.halfChart (0, 0) = Quotient.mk (orbitRel G M) x := by
  rw [halfChart, NNReal.coe_zero, zero_smul, c.map_zero]

variable [ContinuousConstSMul G M]

/-- **The chart of the orbit space at a fixed point is an open embedding**. -/
theorem isOpenEmbedding_halfChart : IsOpenEmbedding c.halfChart := by
  refine .of_continuous_injective_isOpenMap ?_ c.injective_halfChart fun O hO => ?_
  · exact continuous_quotient_mk'.comp (c.isOpenEmbedding.continuous.comp (by fun_prop))
  · let q : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin m) →
        ℝ≥0 × EuclideanSpace ℝ (Fin m) := fun p => (‖p.1‖₊, p.2)
    have hq : Continuous q := by fun_prop
    have himg : c.halfChart '' O = Quotient.mk (orbitRel G M) '' (c.θ '' (q ⁻¹' O)) := by
      ext y
      constructor
      · rintro ⟨⟨r, v⟩, hp, rfl⟩
        refine ⟨_, ⟨((r : ℝ) • EuclideanSpace.single 0 1, v), ?_, rfl⟩, rfl⟩
        have : q ((r : ℝ) • EuclideanSpace.single 0 1, v) = (r, v) := by
          refine Prod.ext (NNReal.coe_injective ?_) rfl
          rw [coe_nnNorm, norm_smul, PiLp.norm_single, norm_one, mul_one, NNReal.norm_eq]
        rw [mem_preimage, this]
        exact hp
      · rintro ⟨-, ⟨⟨u, v⟩, hp, rfl⟩, rfl⟩
        exact ⟨_, hp, (c.mk_eq_halfChart u v).symm⟩
    rw [himg]
    exact isOpenQuotientMap_quotientMk.isOpenMap _
      (c.isOpenEmbedding.isOpenMap _ (hO.preimage hq))

end SplitChart

section Compact

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MulAction G M]
  [ContinuousSMul G M]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [ContinuousSMul G M] in
theorem mk_mem_compl_fixedOrbits_iff {y : M} :
    Quotient.mk (orbitRel G M) y ∈ (fixedOrbits G M)ᶜ ↔ y ∈ nonFixed G M := by
  rw [mem_compl_iff, mk_mem_fixedOrbits_iff, ← SetLike.mem_coe, coe_nonFixed, mem_compl_iff]

omit [SecondCountableTopology M] in
theorem isClosed_fixedOrbits : IsClosed (fixedOrbits G M) := by
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  exact ((isClosed_fixedPoints_of_continuousSMul G M).isCompact.image
    continuous_quotient_mk').isClosed

/-- **The orbit space of the nonfixed points is the complement of the image of the fixed points**
in `M/G`. -/
def nonFixedQuotientHomeomorph :
    orbitRel.Quotient G (nonFixed G M) ≃ₜ ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) :=
  (isEmbedding_subMulActionQuotientMap (nonFixed G M)).toHomeomorph.trans (.setCongr (by
    ext q
    induction q using Quotient.inductionOn with | h y =>
    rw [mk_mem_compl_fixedOrbits_iff]
    constructor
    · rintro ⟨p, hp⟩
      induction p using Quotient.inductionOn with | h z =>
      have h₁ : Quotient.mk (orbitRel G M) (z : M) = Quotient.mk _ y := hp
      rw [← mk_mem_compl_fixedOrbits_iff, ← h₁, mk_mem_compl_fixedOrbits_iff]
      exact z.2
    · exact fun hy => ⟨Quotient.mk _ ⟨y, hy⟩, rfl⟩))

namespace NonfixedSphere

variable {H : Subgroup G} {d m : ℕ} (h : NonfixedSphere G M H d m)
include h

omit [SecondCountableTopology M] in
/-- **The orbit space is locally Euclidean of dimension `m + 1` away from the fixed points.** -/
theorem isLocallyEuclideanAt_mk {y : M} (hy : y ∈ nonFixed G M) :
    IsLocallyEuclideanAt (Quotient.mk (orbitRel G M) y) (m + 1) := by
  have := h.connectedSpace
  have ho : IsOpen ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) :=
    isClosed_fixedOrbits.isOpen_compl
  have : ConnectedSpace ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) :=
    (nonFixedQuotientHomeomorph (G := G) (M := M)).surjective.connectedSpace
      (nonFixedQuotientHomeomorph (G := G) (M := M)).continuous
  have hdim : ∀ q : ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)),
      ∃ b, IsLocallyEuclideanAt q b := by
    rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | h z =>
    obtain ⟨b, hb⟩ := h.isLocallyEuclideanAt z (mk_mem_compl_fixedOrbits_iff.1 hq)
    exact ⟨b, .of_map ho.isOpenEmbedding_subtypeVal hb⟩
  have hopen : ∀ s : Set ℕ, IsOpen {q : ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) |
      ∃ b ∈ s, IsLocallyEuclideanAt q b} := by
    refine fun s => isOpen_iff_mem_nhds.2 ?_
    rintro q ⟨b, hb, φ, hφ, hq⟩
    exact Filter.mem_of_superset (hφ.isOpen_range.mem_nhds hq) fun q' hq' => ⟨b, hb, φ, hφ, hq'⟩
  have hclopen : IsClopen {q : ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) |
      ∃ b ∈ ({m + 1} : Set ℕ), IsLocallyEuclideanAt q b} := by
    refine ⟨isOpen_compl_iff.1 ?_, hopen _⟩
    convert hopen {m + 1}ᶜ using 1
    ext q
    constructor
    · intro hq
      obtain ⟨b, hb⟩ := hdim q
      exact ⟨b, fun hbm => hq ⟨b, hbm, hb⟩, hb⟩
    · rintro ⟨b, hbm, hb⟩ ⟨b', rfl, hb'⟩
      exact hbm (hb.eq hb')
  have hne : {q : ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) |
      ∃ b ∈ ({m + 1} : Set ℕ), IsLocallyEuclideanAt q b}.Nonempty := by
    obtain ⟨x, hx⟩ := h.nonempty_fixedPoints
    obtain ⟨c⟩ := h.splitChart x hx
    refine ⟨⟨c.halfChart (1, 0), fun hq => one_ne_zero ((c.halfChart_mem_iff _).1 hq)⟩, m + 1, rfl,
      .of_map ho.isOpenEmbedding_subtypeVal ?_⟩
    exact (isLocallyEuclideanAt_halfLineProd one_pos).map c.isOpenEmbedding_halfChart
  obtain ⟨b, hb, hq⟩ := eq_univ_iff_forall.1 (hclopen.eq_univ hne)
    ⟨Quotient.mk _ y, mk_mem_compl_fixedOrbits_iff.2 hy⟩
  obtain rfl : b = m + 1 := hb
  exact hq.map ho.isOpenEmbedding_subtypeVal

omit [SecondCountableTopology M] in
/-- **The orbit space is a manifold with boundary the image of the fixed points.** -/
theorem isManifoldWithBoundaryOfDim_and_boundary :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) m ∧
      manifoldBoundary (orbitRel.Quotient G M) m = fixedOrbits G M := by
  have key : ∀ k, k = 0 + m → ∀ y ∈ fixedPoints G M,
      ∃ f : OpenPartialHomeomorph (orbitRel.Quotient G M) (EuclideanHalfSpace (k + 1)),
        Quotient.mk (orbitRel G M) y ∈ f.source ∧ (f (Quotient.mk _ y)).1 0 = 0 := by
    rintro _ rfl y hy
    obtain ⟨c⟩ := h.splitChart y hy
    have hj := c.isOpenEmbedding_halfChart.comp (halfLineProdHomeomorph m).symm.isOpenEmbedding
    have : Nonempty (EuclideanHalfSpace (0 + m + 1)) := ⟨halfLineProdHomeomorph m 0⟩
    have h₁ : (c.halfChart ∘ (halfLineProdHomeomorph m).symm) (halfLineProdHomeomorph m (0, 0)) =
        Quotient.mk (orbitRel G M) y := by
      rw [Function.comp_apply, Homeomorph.symm_apply_apply, c.halfChart_zero]
    refine ⟨(hj.toOpenPartialHomeomorph _).symm, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨_, h₁⟩
    · rw [← h₁, hj.toOpenPartialHomeomorph_left_inv, halfLineProdHomeomorph_apply_zero]
      rfl
  have h₁ : IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) m := by
    rw [isManifoldWithBoundaryOfDim_iff_forall_exists_chart]
    intro q
    induction q using Quotient.inductionOn with | h y =>
    by_cases hy : y ∈ fixedPoints G M
    · obtain ⟨f, hf, -⟩ := key m (zero_add m).symm y hy
      exact ⟨f, hf⟩
    · obtain ⟨φ, hφ, hv⟩ := h.isLocallyEuclideanAt_mk (y := y) (by
        rwa [← SetLike.mem_coe, coe_nonFixed])
      have hU : IsOpen {y : EuclideanHalfSpace (m + 1) | 0 < y.1 0} :=
        isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
      have hf := hU.isOpenEmbedding_subtypeVal.comp
        (homeomorphOpenHalfSpace (k := m)).isOpenEmbedding
      refine ⟨(hφ.toOpenPartialHomeomorph φ).symm.trans (hf.toOpenPartialHomeomorph _), ?_⟩
      simpa using hv
  refine ⟨h₁, Set.ext fun q => ?_⟩
  induction q using Quotient.inductionOn with | h y =>
  rw [mk_mem_fixedOrbits_iff]
  constructor
  · intro hq
    by_contra hy
    exact (h.isLocallyEuclideanAt_mk (y := y) (by
      rwa [← SetLike.mem_coe, coe_nonFixed])).notMem_manifoldBoundary hq
  · intro hy
    exact mem_manifoldBoundary_iff_exists_chart.2 (key m (zero_add m).symm y hy)

/-- **The image of the fixed points is collared in the orbit space.** -/
theorem exists_isCollar : ∃ c : fixedOrbits G M × Ico (0 : ℝ) 1 → orbitRel.Quotient G M,
    IsCollar (Subtype.val : fixedOrbits G M → orbitRel.Quotient G M) c := by
  have := h.isFiniteDimRealLieGroup.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  have : MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have : ParacompactSpace (orbitRel.Quotient G M) :=
    HereditarilyParacompact.of_metrizableSpace.paracompactSpace
  obtain ⟨c, hc, -⟩ := Collaring.exists_isCollarOn_univ (B := fixedOrbits G M)
    isClosed_fixedOrbits (fun _ => ()) fun b => by
      obtain ⟨_, y, hy, rfl⟩ := b
      obtain ⟨c⟩ := h.splitChart y hy
      let i : EuclideanSpace ℝ (Fin m) × Ico (0 : ℝ) 1 → ℝ≥0 × EuclideanSpace ℝ (Fin m) :=
        fun p => (⟨p.2, p.2.2.1⟩, p.1)
      have hi : IsOpenEmbedding i := by
        have hi₁ : IsOpenEmbedding fun s : Ico (0 : ℝ) 1 => (⟨s, s.2.1⟩ : ℝ≥0) := by
          have hemb : IsEmbedding fun s : Ico (0 : ℝ) 1 => (⟨s, s.2.1⟩ : ℝ≥0) :=
            .of_comp (by fun_prop) NNReal.continuous_coe IsEmbedding.subtypeVal
          refine ⟨hemb, ?_⟩
          have hr : range (fun s : Ico (0 : ℝ) 1 => (⟨s, s.2.1⟩ : ℝ≥0)) = Iio 1 := ?_
          · rw [hr]
            exact isOpen_Iio
          ext r
          constructor
          · rintro ⟨s, rfl⟩
            exact s.2.2
          · exact fun hr => ⟨⟨r, r.2, hr⟩, rfl⟩
        exact (hi₁.prodMap .id).comp (Homeomorph.prodComm _ _).isOpenEmbedding
      obtain ⟨U, hU, K, hK, -⟩ := Collaring.exists_isCollarOn_of_isOpenEmbedding
        (B := fixedOrbits G M) (c.isOpenEmbedding_halfChart.comp hi)
        (fun v => (c.halfChart_mem_iff _).2 rfl)
        (fun p hp => Subtype.ext (congrArg NNReal.toReal ((c.halfChart_mem_iff _).1 hp)))
      refine ⟨U, ?_, K, hK, fun _ _ => rfl⟩
      have h₀ : (⟨_, y, hy, rfl⟩ : fixedOrbits G M) = ⟨(c.halfChart ∘ i) (0, Collaring.zeroJ),
          (c.halfChart_mem_iff _).2 rfl⟩ := Subtype.ext c.halfChart_zero.symm
      rw [h₀]
      exact hU 0
  exact ⟨c, hc.isCollar_univ⟩

/-- **The orbit space of the nonfixed points is an `(m + 1)`-manifold** without boundary, Hausdorff
and second countable. -/
theorem nonempty_chartedSpace_nonFixed_quotient :
    T2Space (orbitRel.Quotient G (nonFixed G M)) ∧
      SecondCountableTopology (orbitRel.Quotient G (nonFixed G M)) ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (m + 1)))
        (orbitRel.Quotient G (nonFixed G M))) := by
  have := h.isFiniteDimRealLieGroup.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : SecondCountableTopology (orbitRel.Quotient G M) :=
    (isOpenQuotientMap_quotientMk (Γ := G) (T := M)).secondCountableTopology
  have e := nonFixedQuotientHomeomorph (G := G) (M := M)
  have : T2Space (orbitRel.Quotient G (nonFixed G M)) := e.symm.t2Space
  have : SecondCountableTopology (orbitRel.Quotient G (nonFixed G M)) :=
    e.secondCountableTopology
  have ho : IsOpen ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) :=
    isClosed_fixedOrbits.isOpen_compl
  refine ⟨inferInstance, inferInstance, nonempty_chartedSpace_of_isLocallyEuclideanAt fun q => ?_⟩
  induction q using Quotient.inductionOn with | h y =>
  refine .of_map (ho.isOpenEmbedding_subtypeVal.comp
    (nonFixedQuotientHomeomorph (G := G) (M := M)).isOpenEmbedding) ?_
  exact h.isLocallyEuclideanAt_mk y.2

/-- **The orbit space of the nonfixed points is acyclic** over the integers. -/
theorem isAcyclic_nonFixed_quotient {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Cech.IsAcyclic (orbitRel.Quotient G (nonFixed G M)) := by
  obtain ⟨_, _, ⟨_⟩⟩ := h.nonempty_chartedSpace_nonFixed_quotient
  exact (Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace
    (EuclideanSpace ℝ (Fin (m + 1)))).2 (h.isSingularAcyclic_quotient (n := n)).1

/-- **The orbit space is acyclic** over the integers. -/
theorem isAcyclic_orbitSpace {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Cech.IsAcyclic (orbitRel.Quotient G M) := by
  have := h.isFiniteDimRealLieGroup.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  have : MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have : CompactSpace (fixedOrbits G M) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedOrbits (G := G) (M := M)).isCompact
  obtain ⟨c, hc⟩ := h.exists_isCollar
  exact Cech.isAcyclic_of_isCollar hc
    ((h.isAcyclic_nonFixed_quotient (n := n)).of_homeomorph nonFixedQuotientHomeomorph)

end NonfixedSphere

/-- **Theorem V.2.1(c)** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.2.1,
p. 230). Let a compact Lie group `G` act locally smoothly on a compact `n`-manifold `M` that is an
integral Čech cohomology `n`-sphere, with principal isotropy group `H` and principal orbits of
dimension `d = dim G/H`. Let `n - d - 1 ≥ 1` and let some point of `M^G` have a neighbourhood in
`M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`. Then `M* = M/G` is an `(n - d)`-manifold with boundary
`(M^G)*`, and `M*` is acyclic over the integers. -/
theorem complementaryDimension_orbitSpace {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdn : 1 ≤ n - d - 1) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1)) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) (n - d - 1) ∧
      manifoldBoundary (orbitRel.Quotient G M) (n - d - 1) =
        Quotient.mk (orbitRel G M) '' fixedPoints G M ∧
      Cech.IsAcyclic (orbitRel.Quotient G M) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - d - 1 := ⟨_, rfl⟩
  obtain rfl : n = m + d + 1 := by omega
  rw [← hm] at hloc hdn ⊢
  have h := nonfixedSphere_of_complementaryDimension hG hM hS hH hd (by omega) hx₀ hloc
  exact ⟨h.isManifoldWithBoundaryOfDim_and_boundary.1, h.isManifoldWithBoundaryOfDim_and_boundary.2,
    h.isAcyclic_orbitSpace (n := m + d + 1)⟩

end Compact

end TopComb
