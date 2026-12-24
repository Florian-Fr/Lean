module

public import TopComb.Manifold.TopologicalSurface.HalfPlane
public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.ConeModels
public import TopComb.TransformationGroups.SurfaceOrbitSpaceSides

@[expose] public section

/-!
# Labelled planes and half-planes without separation

Preparations for Theorem IV.8.5 (p. 208) of G. E. Bredon, *Introduction to Compact Transformation
Groups*. The orbit space of an action with orbits of codimension two is a surface `X`, labelled by
the orbit types `τ : X → α`, with the label `τ₀` for the principal orbits. This file is on
labelled planes and half-planes without separation (`TopComb.HasNoSeparation`).

* `TopComb.IsSurfaceLabelling`: the local properties of the labels.
* `TopComb.hasSidePath_of_path`, `TopComb.contractsWithLabels_of_isEmbedding`: paths up to the first
  change of the label, and contractions of convex sets.
* `TopComb.HasNoSeparation.exists_isConical_of_homeomorph_complex`: a labelled plane without
  separation has at most one point with a label other than `τ₀`, since a line separates two such
  points; it is the open cone on a circle.
* `TopComb.exists_isConical_of_homeomorph_halfPlane`: the labels of the boundary of a labelled
  half-plane without separation are constant on both sides of some boundary point, and the
  half-plane is the open cone on an arc.
* `TopComb.IsManifoldWithBoundaryOfDim.exists_isConnected_inter_compl`,
  `TopComb.Cech.TrivialDoubleCoversOn.compl_of_subset_manifoldBoundary`: removal of closed parts of
  the boundary of a manifold.
-/

noncomputable section

open Set Filter Topology Function
open scoped unitInterval NNReal Manifold

namespace TopComb

variable {X α : Type*} [TopologicalSpace X] {τ : X → α} {τ₀ : α}

/-- **Labelled surfaces.** The orbit types of an action with orbits of codimension two label the
surface of the orbits as follows: interior points have the label `τ₀` up to a discrete set, boundary
points have other labels, and near a boundary point `q` either all boundary points have the label of
`q`, or no other boundary point has this label. -/
structure IsSurfaceLabelling (τ : X → α) (τ₀ : α) : Prop where
  ne_of_mem : ∀ q ∈ manifoldBoundary X 1, τ q ≠ τ₀
  eventually_eq : ∀ q, ∀ᶠ q' in 𝓝[≠] q, q' ∉ manifoldBoundary X 1 → τ q' = τ₀
  boundary : ∀ q ∈ manifoldBoundary X 1,
    (∀ᶠ q' in 𝓝 q, q' ∈ manifoldBoundary X 1 → τ q' = τ q) ∨
      ∀ᶠ q' in 𝓝[≠] q, q' ∈ manifoldBoundary X 1 → τ q' ≠ τ q ∧
        ∀ᶠ q'' in 𝓝 q', q'' ∈ manifoldBoundary X 1 → τ q'' = τ q'

theorem IsSurfaceLabelling.isOpen (h : IsSurfaceLabelling τ τ₀)
    (hX : IsManifoldWithBoundaryOfDim X 1) : IsOpen {q | τ q = τ₀} := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  have hqb : q ∉ manifoldBoundary X 1 := fun hb => h.ne_of_mem q hb hq
  filter_upwards [eventually_nhdsWithin_iff.1 (h.eventually_eq q),
    (isClosed_manifoldBoundary hX).isOpen_compl.mem_nhds hqb] with q' h1 h2
  by_cases h3 : q' = q
  · rwa [h3]
  · exact h1 h3 h2

/-- **The first change of the label along a path.** -/
theorem hasSidePath_of_path {F : Set X} (g : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ t ∈ Icc a b, (∀ s ∈ Ico a t, τ (g s) = τ (g a)) → τ (g t) = τ (g a) →
      ∀ᶠ s in 𝓝 t, s ∈ Icc a b → τ (g s) = τ (g a))
    (hb : τ (g b) ≠ τ (g a)) (hF : ∀ t ∈ Icc a b, g t ∈ F)
    (hF' : ∀ t ∈ Icc a b, τ (g t) ≠ τ (g a) → F ∈ 𝓝 (g t)) : HasSidePath τ F (g a) := by
  set A := {t ∈ Icc a b | τ (g t) ≠ τ (g a)}
  have hbA : b ∈ A := ⟨⟨hab, le_rfl⟩, hb⟩
  have hA : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set t₀ := sInf A
  have h0 : a ≤ t₀ := le_csInf ⟨b, hbA⟩ fun t ht => ht.1.1
  have h1 : t₀ ≤ b := csInf_le hA hbA
  have h2 : ∀ s ∈ Ico a t₀, τ (g s) = τ (g a) := fun s hs => by
    by_contra h
    exact (csInf_le hA (show s ∈ A from ⟨⟨hs.1, hs.2.le.trans h1⟩, h⟩)).not_gt hs.2
  have h3 : τ (g t₀) ≠ τ (g a) := fun h => by
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (hloc t₀ ⟨h0, h1⟩ h2 h)
    obtain ⟨t, ht, hlt⟩ := (csInf_lt_iff hA ⟨b, hbA⟩).1 (lt_add_of_pos_right t₀ hε)
    refine ht.2 (hεs ?_ ht.1)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [csInf_le hA ht]
  have h4 : ∀ t : I, a + t * (t₀ - a) ∈ Icc a t₀ := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  refine ⟨g.comp ⟨fun t : I => a + t * (t₀ - a), by fun_prop⟩, by simp, fun t ht => ?_, by simpa,
    fun t => hF _ ⟨(h4 t).1, (h4 t).2.trans h1⟩, by simpa using hF' t₀ ⟨h0, h1⟩ h3⟩
  refine h2 _ ⟨(h4 t).1, ?_⟩
  have h5 : a < t₀ := lt_of_le_of_ne h0 fun h => h3 (by rw [← h])
  have h6 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
  change a + t * (t₀ - a) < t₀
  nlinarith

/-- The first change of the label along a path that starts in the open set of the label `τ₀`. -/
theorem hasSidePath_of_isOpen (hτ : IsOpen {q | τ q = τ₀}) {F : Set X} (g : C(ℝ, X)) {a b : ℝ}
    (hab : a ≤ b) (ha : τ (g a) = τ₀) (hb : τ (g b) ≠ τ₀) (hF : ∀ t ∈ Icc a b, g t ∈ F)
    (hF' : ∀ q ∈ F, τ q ≠ τ₀ → F ∈ 𝓝 q) : HasSidePath τ F (g a) := by
  refine hasSidePath_of_path g hab (fun t _ _ h => ?_) (by rwa [ha]) hF
    fun t ht h => hF' _ (hF t ht) (by rwa [← ha])
  filter_upwards [g.continuous.continuousAt.eventually (hτ.mem_nhds (h.trans ha))] with s hs _
  exact Eq.trans hs ha.symm

/-- **Convex sets contract with constant labels.** -/
theorem contractsWithLabels_of_isEmbedding {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {S : Set E}
    (hS : Convex ℝ S) {k : S → X} (hk : IsEmbedding k) (hτ : ∀ x, τ (k x) = τ₀) (x₀ : S) :
    ContractsWithLabels τ (range k) (k x₀) := by
  refine ⟨mem_range_self x₀, fun W hW => ?_⟩
  let e := hk.toHomeomorph.symm
  let c : range k × I → E := fun p => (1 - (p.2 : ℝ)) • (e p.1 : E) + (p.2 : ℝ) • (x₀ : E)
  have hc : ∀ p, c p ∈ S := fun p => hS (e p.1).2 x₀.2 (sub_nonneg.2 p.2.2.2) p.2.2.1 (by ring)
  have hcc : Continuous c := by fun_prop
  have hke : ∀ q, k (e q) = q := fun q => congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply q)
  refine ⟨⟨fun p => k ⟨c p, hc p⟩, hk.continuous.comp (hcc.subtype_mk _)⟩, fun q => ?_,
    fun q t => ?_, fun q => ?_, fun t => ?_⟩
  · refine Eq.trans (congrArg k (Subtype.ext ?_)) (hke q)
    simp [c]
  · exact (hτ _).trans (by rw [← hke q, hτ])
  · have h1 : (⟨c (q, 1), hc _⟩ : S) = x₀ := Subtype.ext (by simp [c])
    change k ⟨c (q, 1), hc _⟩ ∈ W
    rw [h1]
    exact mem_of_mem_nhds hW
  · refine congrArg k (Subtype.ext ?_)
    have h1 : e ⟨k x₀, mem_range_self x₀⟩ = x₀ := hk.toHomeomorph.symm_apply_eq.2 rfl
    simp only [c, h1, ← add_smul, sub_add_cancel, one_smul]

/-! ### The plane -/

/-- **Labelled planes.** On a labelled plane without separation at most one point has a label other
than `τ₀`. -/
theorem HasNoSeparation.subsingleton_of_homeomorph_complex [SecondCountableTopology X]
    (hs : HasNoSeparation τ) (hτ : ∀ q, ∀ᶠ q' in 𝓝[≠] q, τ q' = τ₀) (e₀ : X ≃ₜ ℂ) :
    {q | τ q ≠ τ₀}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  have hab : e₀ z₂ - e₀ z₁ ≠ 0 := sub_ne_zero.2 fun h => hne (e₀.injective h.symm)
  -- coordinates with `z₁` at `0` and `z₂` at `1`
  let e : X ≃ₜ ℂ := (e₀.trans (Homeomorph.subRight (e₀ z₁))).trans (Homeomorph.mulRight₀ _
    (inv_ne_zero hab))
  have he₁ : e z₁ = 0 := by simp [e]
  have he₂ : e z₂ = 1 := by simp [e, mul_inv_cancel₀ hab]
  have hcount : {q | τ q ≠ τ₀}.Countable := by
    have : DiscreteTopology {q | τ q ≠ τ₀} := by
      refine discreteTopology_iff_singleton_mem_nhds.2 fun q => (mem_nhds_subtype _ _ _).2
        ⟨_, eventually_nhdsWithin_iff.1 (hτ q), fun q' hq' => ?_⟩
      by_contra h
      exact q'.2 (hq' fun h' => h (Subtype.ext h'))
    exact countable_coe_iff.1 (countable_of_Lindelof_of_discrete)
  have hopen : IsOpen {q | τ q = τ₀} := isOpen_iff_mem_nhds.2 fun q hq => by
    filter_upwards [eventually_nhdsWithin_iff.1 (hτ q)] with q' h1
    by_cases h3 : q' = q
    · rwa [h3]
    · exact h1 h3
  -- a line without other labels
  obtain ⟨s, hs01, hsZ⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ q, (e q).re = s → τ q = τ₀ := by
    obtain ⟨s, h1, h2⟩ := (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 zero_lt_one) |>
      fun h => not_subset.1 fun h' => h ((hcount.image fun q => (e q).re).mono h') :
        ∃ s ∈ Ioo (0 : ℝ) 1, s ∉ (fun q => (e q).re) '' {q | τ q ≠ τ₀})
    exact ⟨s, h1, fun q hq => by_contra fun h => h2 ⟨q, h, hq⟩⟩
  have hre : Continuous fun q => (e q).re := Complex.continuous_re.comp e.continuous
  let q₀ := e.symm s
  have hq₀ : e q₀ = s := e.apply_symm_apply _
  have hpath : ∀ (F : Set X) (z : ℂ), τ (e.symm z) ≠ τ₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, e.symm (s + t * (z - s)) ∈ F) → (∀ q ∈ F, τ q ≠ τ₀ → F ∈ 𝓝 q) →
        HasSidePath τ F q₀ := fun F z hz h1 h2 => by
    have := hasSidePath_of_isOpen (F := F) hopen
      ⟨fun t : ℝ => e.symm (s + t * (z - s)), e.symm.continuous.comp (by fun_prop)⟩ zero_le_one
      (by simpa using hsZ q₀ (by simp [hq₀])) (by simpa using hz) h1 h2
    simpa using this
  refine hs {q | (e q).re ≤ s} {q | s ≤ (e q).re} (isClosed_le hre continuous_const)
    (isClosed_le continuous_const hre) (eq_univ_of_forall fun q => le_total (e q).re s) q₀
    (hpath _ 0 (by rwa [← he₁, e.symm_apply_apply]) (fun t ht => ?_) fun q hq hqτ => ?_)
    (hpath _ 1 (by rwa [← he₂, e.symm_apply_apply]) (fun t ht => ?_) fun q hq hqτ => ?_) ?_
  · have : s + t * (0 - s) ≤ s := by nlinarith [ht.1, hs01.1]
    simpa using this
  · filter_upwards [(isOpen_lt hre continuous_const).mem_nhds
      (lt_of_le_of_ne hq fun h => hqτ (hsZ q h))] with q' hq' using le_of_lt hq'
  · have : s ≤ s + t * (1 - s) := by nlinarith [ht.1, hs01.2]
    simpa using this
  · filter_upwards [(isOpen_lt continuous_const hre).mem_nhds
      (lt_of_le_of_ne hq fun h => hqτ (hsZ q h.symm))] with q' hq' using le_of_lt hq'
  · have hk : IsEmbedding fun y : (univ : Set ℝ) => e.symm (s + (y : ℝ) * Complex.I) := by
      refine e.symm.isEmbedding.comp (.of_leftInverse (f := fun w : ℂ => ⟨w.im, mem_univ _⟩)
        (fun y => by simp) (by fun_prop) (by fun_prop))
    have h1 := contractsWithLabels_of_isEmbedding (τ := τ) convex_univ hk
      (fun y => hsZ _ (by simp)) ⟨0, mem_univ _⟩
    have h2 : range (fun y : (univ : Set ℝ) => e.symm (s + (y : ℝ) * Complex.I)) =
        {q | (e q).re ≤ s} ∩ {q | s ≤ (e q).re} := by
      ext q
      constructor
      · rintro ⟨y, rfl⟩
        simp
      · intro h
        refine ⟨⟨(e q).im, mem_univ _⟩, e.symm_apply_eq.2 (Complex.ext ?_ ?_)⟩
        · simpa using le_antisymm h.2 h.1
        · simp
    rw [h2] at h1
    simpa using h1

/-! ### Removing parts of the boundary -/

/-- **Small half-balls** stay connected with only trivial double covers after the removal of a
closed part `K` of the boundary of a manifold. -/
theorem IsManifoldWithBoundaryOfDim.exists_isConnected_inter_compl {k : ℕ}
    (h : IsManifoldWithBoundaryOfDim X k) {K : Set X} (hK : IsClosed K)
    (hKb : K ⊆ manifoldBoundary X k) (x : X) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ Kᶜ) ∧
      Cech.TrivialDoubleCoversOn (V ∩ Kᶜ) := by
  obtain ⟨c, hx⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x
  have hT : c.target ∩ c.symm ⁻¹' interior N ∈ 𝓝 (c x) :=
    (c.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
      ⟨c.map_source hx, by simpa [c.left_inv hx] using mem_interior_iff_mem_nhds.2 hN⟩
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace (k + 1) → _) := ⟨rfl⟩
  rw [hind.nhds_eq_comap] at hT
  obtain ⟨T, hT, hTsub⟩ := mem_comap.1 hT
  obtain ⟨r, hr, hrT'⟩ := Metric.mem_nhds_iff.1 hT
  have hrT : ∀ q : EuclideanHalfSpace (k + 1), q.1 ∈ Metric.ball (c x).1 r →
      q ∈ c.target ∩ c.symm ⁻¹' interior N := fun q hq => hTsub (hrT' hq)
  -- a half-ball without the points of `K`, which is star-shaped
  let S : Set (EuclideanHalfSpace (k + 1)) :=
    {q | q.1 ∈ Metric.ball (c x).1 r} ∩ (c.target ∩ c.symm ⁻¹' Kᶜ)
  have hSo : IsOpen S := (Metric.isOpen_ball.preimage continuous_subtype_val).inter
    (c.isOpen_inter_preimage_symm hK.isOpen_compl)
  let q₀ : EuclideanSpace ℝ (Fin (k + 1)) := (c x).1 + (r / 2) • EuclideanSpace.single 0 1
  have hq₀ : q₀ ∈ Metric.ball (c x).1 r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [abs_of_pos hr, hr]
  have hq₀0 : 0 < q₀ 0 := by
    have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) 0 = 1 := by simp
    change 0 < (c x).1 0 + r / 2 * (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) 0
    rw [h1, mul_one]
    exact add_pos_of_nonneg_of_pos (c x).2 (half_pos hr)
  have hpos : ∀ q : EuclideanHalfSpace (k + 1), q.1 ∈ Metric.ball (c x).1 r → 0 < q.1 0 →
      q ∈ S := fun q hq h0 => ⟨hq, (hrT q hq).1, fun hqK => by
    have h1 := (mem_manifoldBoundary_iff_of_chart h c (c.map_target (hrT q hq).1)).1 (hKb hqK)
    rw [c.right_inv (hrT q hq).1] at h1
    exact h0.ne' h1⟩
  have hq₀S : (⟨q₀, hq₀0.le⟩ : EuclideanHalfSpace (k + 1)) ∈ S := hpos _ hq₀ hq₀0
  have hstar : StarConvex ℝ q₀ (Subtype.val '' S) := by
    refine starConvex_iff_segment_subset.2 ?_
    rintro _ ⟨q, hq, rfl⟩ _ ⟨a, b, ha, hb, hab, rfl⟩
    rcases eq_or_lt_of_le ha with rfl | ha
    · refine ⟨q, hq, ?_⟩
      rw [zero_add] at hab
      rw [hab, zero_smul, one_smul, zero_add]
    · have h1 : 0 < (a • q₀ + b • q.1) 0 := add_pos_of_pos_of_nonneg (mul_pos ha hq₀0)
        (mul_nonneg hb q.2)
      exact ⟨⟨_, h1.le⟩, hpos _ (convex_ball _ _ hq₀ hq.1 ha.le hb hab) h1, rfl⟩
  have hcontr : ContractibleSpace S := by
    have h1 := hstar.contractibleSpace ⟨_, _, hq₀S, rfl⟩
    exact (IsEmbedding.subtypeVal.homeomorphImage S).contractibleSpace
  have : LocallyPathConnectedSpace S := by
    exact hSo.locallyPathConnectedSpace
  let j : S → X := fun q => c.symm q
  have hj : IsOpenEmbedding j := c.symm.isOpenEmbedding_restrict.comp
    (f := fun p : S => (⟨p, p.2.2.1⟩ : c.target))
    (.of_comp _ c.open_target.isOpenEmbedding_subtypeVal hSo.isOpenEmbedding_subtypeVal)
  have hjV : range j = (c.source ∩ c ⁻¹' (Subtype.val ⁻¹' Metric.ball (c x).1 r)) ∩ Kᶜ := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨c.map_target p.2.2.1, ?_⟩, p.2.2.2⟩
      rw [mem_preimage, c.right_inv p.2.2.1]
      exact p.2.1
    · rintro ⟨⟨hy, hyr⟩, hyK⟩
      exact ⟨⟨c y, hyr, c.map_source hy, by rwa [mem_preimage, c.left_inv hy]⟩, c.left_inv hy⟩
  refine ⟨_, c.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨hx, Metric.mem_ball_self hr⟩, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyr⟩
    have := (hrT _ hyr).2
    rw [mem_preimage, c.left_inv hy] at this
    exact interior_subset this
  · rw [← hjV]
    exact isConnected_range hj.continuous
  · rw [← hjV, ← image_univ]
    exact (Cech.trivialDoubleCoversOn_univ_of_simplyConnected S).image hj

/-- **Double covers and the boundary**: if a manifold with boundary has only trivial double covers,
then so has the complement of a closed part `K` of its boundary. -/
theorem Cech.TrivialDoubleCoversOn.compl_of_subset_manifoldBoundary {k : ℕ}
    (hT : Cech.TrivialDoubleCoversOn (univ : Set X)) (h : IsManifoldWithBoundaryOfDim X k)
    {K : Set X} (hK : IsClosed K) (hKb : K ⊆ manifoldBoundary X k) :
    Cech.TrivialDoubleCoversOn Kᶜ :=
  .of_extension hK.isOpen_compl isOpen_univ (subset_univ _)
    (fun x _ _ hN => h.exists_isConnected_inter_compl hK hKb x hN) hT

/-! ### The half-plane -/

/-- The half-plane `{(y, x) : 0 ≤ y}` with the coordinates `(x, y)`. -/
def halfPlaneCoordinates : ℝ × ℝ≥0 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨!₂[(p.2 : ℝ), p.1], p.2.2⟩
  invFun q := (q.1 1, ⟨q.1 0, q.2⟩)
  left_inv _ := rfl
  right_inv q := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact NNReal.continuous_coe.comp continuous_snd
    · exact continuous_fst
  continuous_invFun := by
    have h : ∀ i, Continuous fun q : EuclideanHalfSpace 2 => q.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (h 1).prodMk ((h 0).subtype_mk _)

section HalfPlane

variable (hs : HasNoSeparation τ) (hl : IsSurfaceLabelling τ τ₀) (P : ℝ × ℝ≥0 ≃ₜ X)
  (hPb : ∀ p, P p ∈ manifoldBoundary X 1 ↔ p.2 = 0) (hP : ∀ p, p.2 ≠ 0 → τ (P p) = τ₀)
include hl hPb

private theorem boundary_label (x : ℝ) :
    (∀ᶠ x' in 𝓝 x, τ (P (x', 0)) = τ (P (x, 0))) ∨
      ∀ᶠ x' in 𝓝[≠] x, τ (P (x', 0)) ≠ τ (P (x, 0)) ∧
        ∀ᶠ x'' in 𝓝 x', τ (P (x'', 0)) = τ (P (x', 0)) := by
  have hc : Continuous fun x : ℝ => P (x, 0) := P.continuous.comp (by fun_prop)
  have hinj : Injective fun x : ℝ => P (x, 0) := fun a b h => congrArg Prod.fst (P.injective h)
  have hb : ∀ x : ℝ, P (x, 0) ∈ manifoldBoundary X 1 := fun x => (hPb _).2 rfl
  refine (hl.boundary _ (hb x)).imp (fun h => ?_) fun h => ?_
  · filter_upwards [hc.continuousAt.eventually h] with x' hx' using hx' (hb x')
  · have h1 : Tendsto (fun x : ℝ => P (x, 0)) (𝓝[≠] x) (𝓝[≠] P (x, 0)) :=
      hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun x' hx' h => hx' (hinj h)
    filter_upwards [h1.eventually h] with x' hx'
    refine ⟨(hx' (hb x')).1, ?_⟩
    filter_upwards [hc.continuousAt.eventually (hx' (hb x')).2] with x'' hx'' using hx'' (hb x'')

omit hPb hl in
private theorem hasSidePath_boundary {x : ℝ}
    (hb : ∀ x, (∀ᶠ x' in 𝓝 x, τ (P (x', 0)) = τ (P (x, 0))) ∨
      ∀ᶠ x' in 𝓝[≠] x, τ (P (x', 0)) ≠ τ (P (x, 0)) ∧
        ∀ᶠ x'' in 𝓝 x', τ (P (x'', 0)) = τ (P (x', 0)))
    (hx : ∀ᶠ x' in 𝓝 x, τ (P (x', 0)) = τ (P (x, 0))) {ε b : ℝ} (hε : ε ≠ 0) (hb0 : 0 ≤ b)
    (hne : τ (P (x + ε * b, 0)) ≠ τ (P (x, 0))) {F : Set X}
    (hF : ∀ t, 0 ≤ t → P (x + ε * t, 0) ∈ F) (hF' : ∀ t, 0 < t → F ∈ 𝓝 (P (x + ε * t, 0))) :
    HasSidePath τ F (P (x, 0)) := by
  have hc : Continuous fun t : ℝ => x + ε * t := by fun_prop
  have h := hasSidePath_of_path (τ := τ) (F := F) ⟨fun t : ℝ => P (x + ε * t, 0),
    P.continuous.comp (by fun_prop)⟩ hb0 (fun t ht hbef htx => ?_) (by simpa using hne)
    (fun t ht => hF t ht.1) fun t ht hne => hF' t (lt_of_le_of_ne ht.1 ?_)
  · simpa using h
  · simp only [ContinuousMap.coe_mk, mul_zero, add_zero] at hbef htx ⊢
    rcases hb (x + ε * t) with h | h
    · filter_upwards [hc.continuousAt.eventually h] with s hs _ using hs.trans htx
    · rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rw [mul_zero, add_zero]  at h
        obtain ⟨y, h1, h2⟩ := (h.and (hx.filter_mono nhdsWithin_le_nhds)).exists
        exact absurd h2 h1.1
      · have h1 : Tendsto (fun t : ℝ => x + ε * t) (𝓝[<] t) (𝓝[≠] (x + ε * t)) :=
          hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun s hs h => (ne_of_lt hs)
            (mul_left_cancel₀ hε (add_left_cancel h))
        obtain ⟨s, h2, h3⟩ := ((h1.eventually h).and (Ioo_mem_nhdsLT h0)).exists
        exact absurd ((hbef s ⟨h3.1.le, h3.2⟩).trans htx.symm) h2.1
  · rintro rfl
    exact hne rfl

include hs hP in
/-- **Labelled half-planes, one point of the boundary.** -/
private theorem forall_label_eq {x : ℝ} (hx : ∀ᶠ x' in 𝓝 x, τ (P (x', 0)) = τ (P (x, 0))) :
    (∀ x' ≥ x, τ (P (x', 0)) = τ (P (x, 0))) ∨ ∀ x' ≤ x, τ (P (x', 0)) = τ (P (x, 0)) := by
  by_contra! hcon
  obtain ⟨⟨b, hb, hbτ⟩, b', hb', hb'τ⟩ := hcon
  have hlab := boundary_label hl P hPb
  have hfst : Continuous fun q => (P.symm q).1 := continuous_fst.comp P.symm.continuous
  refine hs {q | (P.symm q).1 ≤ x} {q | x ≤ (P.symm q).1} (isClosed_le hfst continuous_const)
    (isClosed_le continuous_const hfst) (eq_univ_of_forall fun q => le_total (P.symm q).1 x)
    (P (x, 0)) (hasSidePath_boundary P hlab hx (ε := -1) (b := x - b') (by norm_num)
      (sub_nonneg.2 hb') (by simpa using hb'τ) (fun t ht => by simpa using ht) fun t ht => ?_)
    (hasSidePath_boundary P hlab hx (ε := 1) (b := b - x) one_ne_zero (sub_nonneg.2 hb)
      (by simpa using hbτ) (fun t ht => by simpa using ht) fun t ht => ?_) ?_
  · filter_upwards [(isOpen_lt hfst continuous_const).mem_nhds (show P (x + -1 * t, 0) ∈
      {q | (P.symm q).1 < x} by simpa using ht)] with q hq using le_of_lt hq
  · filter_upwards [(isOpen_lt continuous_const hfst).mem_nhds (show P (x + 1 * t, 0) ∈
      {q | x < (P.symm q).1} by simpa using ht)] with q hq using le_of_lt hq
  · refine ⟨by simp, fun N hN => ?_⟩
    have h1 : Tendsto (fun y : ℝ≥0 => P (x, y)) (𝓝 0) (𝓝 (P (x, 0))) :=
      (P.continuous.comp (by fun_prop : Continuous fun y : ℝ≥0 => (x, y))).tendsto 0
    obtain ⟨δ, hδ, hδN⟩ := NNReal.nhds_zero_basis.mem_iff.1 (h1 hN)
    let c : ℝ≥0 → I → ℝ≥0 := fun y t => y / (1 + Real.toNNReal t * (y / δ))
    have hcc : Continuous fun p : ℝ≥0 × I => c p.1 p.2 := by
      refine Continuous.div₀ (by fun_prop) ?_ fun p => (add_pos_of_pos_of_nonneg one_pos
        zero_le).ne'
      have : Continuous fun p : ℝ≥0 × I => Real.toNNReal p.2 :=
        continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd)
      fun_prop
    have hc0 : ∀ y t, c y t = 0 ↔ y = 0 := fun y t => by
      simp only [c, div_eq_zero_iff, or_iff_left_iff_imp]
      intro h
      exact absurd h (add_pos_of_pos_of_nonneg one_pos zero_le).ne'
    have hxT : ∀ q ∈ {q | (P.symm q).1 ≤ x} ∩ {q | x ≤ (P.symm q).1}, P (x, (P.symm q).2) = q :=
      fun q hq => by
        have h2 : (P.symm q).1 = x := le_antisymm hq.1 hq.2
        rw [← h2]
        exact P.apply_symm_apply q
    refine ⟨⟨fun p => P (x, c (P.symm p.1).2 p.2), P.continuous.comp (continuous_const.prodMk
      (hcc.comp (f := fun p : ({q | (P.symm q).1 ≤ x} ∩ {q | x ≤ (P.symm q).1} : Set X) × I =>
        ((P.symm p.1).2, p.2)) ?_))⟩, fun q => ?_, fun q t => ?_, fun q => hδN ?_, fun t => ?_⟩
    · exact ((continuous_snd.comp P.symm.continuous).comp (continuous_subtype_val.comp
        continuous_fst)).prodMk continuous_snd
    · refine Eq.trans ?_ (hxT q q.2)
      have h2 : c (P.symm q).2 0 = (P.symm q).2 := by
        simp [c]
      exact congrArg (fun y => P (x, y)) h2
    · refine Eq.trans ?_ (congrArg τ (hxT q q.2))
      change τ (P (x, c (P.symm q).2 t)) = _
      by_cases h0 : (P.symm q).2 = 0
      · rw [show c (P.symm q).2 t = 0 from (hc0 _ t).2 h0, h0]
      · rw [hP (x, _) h0, hP (x, _) (mt (hc0 _ t).1 h0)]
    · change c (P.symm q).2 1 < δ
      simp only [c]
      rw [Icc.coe_one, Real.toNNReal_one, one_mul,
        div_lt_iff₀ (add_pos_of_pos_of_nonneg one_pos zero_le), mul_add, mul_one,
        mul_div_cancel₀ _ (pos_iff_ne_zero.1 hδ)]
      exact lt_add_of_pos_left _ hδ
    · change P (x, c (P.symm (P (x, 0))).2 t) = _
      rw [P.symm_apply_apply, (hc0 _ t).2 rfl]

include hs hP in
/-- **Labelled half-planes are conical**: in a labelled half-plane without separation the label is
constant on each of the two sides of some boundary point. -/
theorem exists_isConical_of_homeomorph_halfPlane :
    ∃ (tB : Icc (0 : ℝ) 1 → α) (y₀ : X), IsConical τ tB y₀ := by
  classical
  have hlab := boundary_label hl P hPb
  obtain ⟨a, τ₁, τ₂, h₁, h₂⟩ : ∃ a τ₁ τ₂, (∀ x, a < x → τ (P (x, 0)) = τ₁) ∧
      ∀ x, x < a → τ (P (x, 0)) = τ₂ := by
    by_cases hc : ∀ x, ∀ᶠ x' in 𝓝 x, τ (P (x', 0)) = τ (P (x, 0))
    · have h := (IsLocallyConstant.iff_eventually_eq fun x : ℝ => τ (P (x, 0))).2 hc
      exact ⟨0, _, _, fun x _ => h.apply_eq_of_preconnectedSpace x 0,
        fun x _ => h.apply_eq_of_preconnectedSpace x 0⟩
    obtain ⟨a, ha⟩ := not_forall.1 hc
    have h := eventually_nhdsWithin_iff.1 ((hlab a).resolve_left ha)
    obtain ⟨ε, hε, hεa⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨a, τ (P (a + 1, 0)), τ (P (a - 1, 0)), fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, hy'⟩ := exists_between (lt_min (lt_min hx (lt_add_one a))
        (lt_add_of_pos_right a hε))
      have h1 := hεa (show dist y a < ε by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy)]
        linarith [min_le_right (min x (a + 1)) (a + ε)]) hy.ne'
      have h2 := (forall_label_eq hs hl P hPb hP h1.2).resolve_right fun h => h1.1 (h a hy.le).symm
      have h3 := hy'.le.trans (min_le_left _ _)
      rw [h2 x (h3.trans (min_le_left _ _)), h2 _ (h3.trans (min_le_right _ _))]
    · obtain ⟨y, hy', hy⟩ := exists_between (max_lt (max_lt hx (sub_one_lt a))
        (sub_lt_self a hε))
      have h1 := hεa (show dist y a < ε by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy)]
        linarith [le_max_right (max x (a - 1)) (a - ε)]) hy.ne
      have h2 := (forall_label_eq hs hl P hPb hP h1.2).resolve_left fun h => h1.1 (h a hy.le).symm
      have h3 := (le_max_left _ _).trans hy'.le
      rw [h2 x ((le_max_left _ _).trans h3), h2 _ ((le_max_right _ _).trans h3)]
  let e : OpenCone (Icc (0 : ℝ) 1) ≃ₜ X :=
    (OpenCone.arcHomeomorph.trans halfPlaneCoordinates.symm).trans
      (((Homeomorph.addRight a).prodCongr (Homeomorph.refl _)).trans P)
  have he : ∀ b r, e (OpenCone.mk b r) = P (r * Real.cos (Real.pi * b) + a,
      ⟨r * Real.sin (Real.pi * b), (arcConePoint b r).2⟩) := fun b r => rfl
  refine ⟨fun b => if (b : ℝ) = 0 then τ₁ else if (b : ℝ) = 1 then τ₂ else τ₀, P (a, 0), e,
    fun b => ?_, fun b s hs0 => ?_⟩
  · rw [he]
    refine congrArg P (Prod.ext (by simp) (Subtype.ext (by simp)))
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 fun h => hs0 (Subtype.ext h.symm)
  rw [he]
  dsimp only
  split_ifs with hb0 hb1
  · rw [show (⟨s * Real.sin (Real.pi * b), (arcConePoint b s).2⟩ : ℝ≥0) = 0 from
      Subtype.ext (by simp [hb0])]
    exact h₁ _ (by simpa [hb0] using hs')
  · rw [show (⟨s * Real.sin (Real.pi * b), (arcConePoint b s).2⟩ : ℝ≥0) = 0 from
      Subtype.ext (by simp [hb1])]
    exact h₂ _ (by simpa [hb1] using hs')
  · refine hP _ fun h => ?_
    have h4 : (s : ℝ) * Real.sin (Real.pi * b) = 0 := congrArg Subtype.val h
    have h5 : 0 < Real.sin (Real.pi * b) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne b.2.1 (Ne.symm hb0)))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne b.2.2 hb1))
    exact (mul_pos hs' h5).ne' h4

end HalfPlane

/-- **Labelled planes are conical.** -/
theorem HasNoSeparation.exists_isConical_of_homeomorph_complex [SecondCountableTopology X]
    (hs : HasNoSeparation τ) (hτ : ∀ q, ∀ᶠ q' in 𝓝[≠] q, τ q' = τ₀) (e₀ : X ≃ₜ ℂ) :
    ∃ (tB : Circle → α) (y₀ : X), IsConical τ tB y₀ := by
  have hsub := hs.subsingleton_of_homeomorph_complex hτ e₀
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, ∀ q, q ≠ y₀ → τ q = τ₀ := by
    rcases {q | τ q ≠ τ₀}.eq_empty_or_nonempty with h | ⟨y₀, h⟩
    · exact ⟨e₀.symm 0, fun q _ => by_contra fun h' => (h ▸ (show q ∈ {q | τ q ≠ τ₀} from h') :)⟩
    · exact ⟨y₀, fun q hq => by_contra fun h' => hq (hsub h' h)⟩
  let e : OpenCone Circle ≃ₜ X := (OpenCone.isHomeomorph_circleToComplex.homeomorph.trans
    (Homeomorph.addRight (e₀ y₀))).trans e₀.symm
  have he : ∀ z r, e (OpenCone.mk z r) = e₀.symm (r * z + e₀ y₀) := fun z r => rfl
  have h0 : ∀ b, e (OpenCone.mk b 0) = y₀ := fun b => by simp [he]
  refine ⟨fun _ => τ₀, y₀, e, h0, fun b s hs0 => hy₀ _ fun h => ?_⟩
  have h1 := e.injective (h.trans (h0 b).symm)
  have h2 := congrArg OpenCone.radius h1
  rw [OpenCone.radius_mk, OpenCone.radius_mk] at h2
  exact hs0 h2

end TopComb
