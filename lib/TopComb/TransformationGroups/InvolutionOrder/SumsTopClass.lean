module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsSectors
public import TopComb.TransformationGroups.OneOrbitTypeSphere
public import TopComb.TransformationGroups.OverHigherDisksInvariant
public import TopComb.TransformationGroups.SphereInvolutions.Model
public import TopComb.Cech.ClcInfinity
public import TopComb.Cech.OrientationCovering
public import TopComb.Cech.StrongExcision

@[expose] public section

/-!
# The collapse of a manifold onto the sphere along a chart

For an open embedding `φ : ℝⁿ → S` into a compact space, `TopComb.chartCollapse` is the map
`S → Sⁿ` that is the stereographic parametrization on the chart and constant outside.

* `TopComb.homotopic_chartCollapse_ballParam`: the collapse maps along two unit balls of the same
  chart are homotopic;
* `TopComb.rotMap_homotopic_id`: the rotation of `Sⁿ` that corresponds to the inversion of `ℝⁿ` is
  homotopic to the identity;
* `TopComb.bijective_pullClass_chartCollapse`: the collapse map induces an isomorphism on the top
  cohomology of a homotopy sphere.
-/

noncomputable section

open Set Filter Topology Metric Module unitInterval CategoryTheory

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

/-- **Extension of a map by a constant** along an open embedding, for a map that is close to the
constant outside of large compact sets. -/
theorem continuous_extend_of_tendsto {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] {e : E → X} (he : IsOpenEmbedding e) {D : E → Y}
    (hD : Continuous D) {y₀ : Y} (h : Tendsto D (cocompact E) (𝓝 y₀)) :
    Continuous (Function.extend e D fun _ => y₀) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ u, e u = x
  · obtain ⟨u, rfl⟩ := hx
    rw [← he.continuousAt_iff, show (Function.extend e D fun _ => y₀) ∘ e = D from
      funext fun v => he.injective.extend_apply _ _ v]
    exact hD.continuousAt
  · rw [ContinuousAt, Function.extend_apply' _ _ _ hx]
    intro V hV
    obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 (h hV)
    refine mem_map.2 (mem_of_superset ((hK.image he.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨u, _, hu⟩ => hx ⟨u, hu⟩) fun z hz => ?_)
    rw [mem_preimage]
    by_cases hz' : ∃ u, e u = z
    · obtain ⟨u, rfl⟩ := hz'
      rw [he.injective.extend_apply]
      exact hKV fun hu => hz ⟨u, hu, rfl⟩
    · rw [Function.extend_apply' _ _ _ hz']
      exact mem_of_mem_nhds hV

variable {n : ℕ}

/-- The point of the sphere outside of the image of the stereographic parametrization. -/
def stereoPole (n : ℕ) : USph n := rot n (stereo n 0)

/-- The rotation of the sphere as a map. -/
def rotMap (n : ℕ) : C(USph n, USph n) := ⟨rot n, (contMDiff_isometrySph _).continuous⟩

theorem continuous_stereo : Continuous (stereo n) := contMDiff_stereo.continuous

theorem tendsto_inversion : Tendsto (inversion n) (cocompact (Euc n)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inversion]
  exact tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := Euc n))

theorem tendsto_stereo : Tendsto (stereo n) (cocompact (Euc n)) (𝓝 (stereoPole n)) := by
  have h : Tendsto (fun v => rot n (stereo n (inversion n v))) (cocompact (Euc n))
      (𝓝 (stereoPole n)) :=
    (((rotMap n).continuous.comp continuous_stereo).tendsto 0).comp tendsto_inversion
  refine h.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := Euc n)).eventually_gt_atTop 0] with v hv
  rw [rot_stereo (inversion_ne_zero (norm_pos_iff.1 hv)), inversion_inversion]

section Collapse

variable {S : Type*} [TopologicalSpace S] [T2Space S] {φ : Euc n → S}

/-- **The collapse along a chart** `φ : ℝⁿ → S`: `φ(v) ↦ stereo(v)`, and the complement of the image
is mapped to the pole. -/
def chartCollapse (hφ : IsOpenEmbedding φ) : C(S, USph n) :=
  ⟨Function.extend φ (stereo n) fun _ => stereoPole n,
    continuous_extend_of_tendsto hφ continuous_stereo tendsto_stereo⟩

theorem chartCollapse_apply (hφ : IsOpenEmbedding φ) (v : Euc n) :
    chartCollapse hφ (φ v) = stereo n v :=
  hφ.injective.extend_apply (stereo n) (fun _ => stereoPole n) v

theorem chartCollapse_of_notMem (hφ : IsOpenEmbedding φ) {x : S} (hx : x ∉ range φ) :
    chartCollapse hφ x = stereoPole n :=
  Function.extend_apply' (stereo n) (fun _ => stereoPole n) x hx

theorem isOpenEmbedding_ballParam (c : Euc n) : IsOpenEmbedding (ballParam c 1) :=
  .of_continuous_injective_isOpenMap
    (isLocalDiffeomorph_ballParam c one_pos).contMDiff.continuous (injective_ballParam c 1)
    (isLocalDiffeomorph_ballParam c one_pos).isOpenMap

theorem ballParam_eq_add (c v : Euc n) : ballParam c 1 v = c + ballParam 0 1 v := by
  rw [ballParam_apply c one_pos, ballParam_apply 0 one_pos, zero_add]

/-- **The collapse maps along two unit balls of a chart are homotopic**: the centre is moved along a
segment. -/
theorem homotopic_chartCollapse_ballParam (hφ : IsOpenEmbedding φ) (c c' : Euc n) :
    (chartCollapse (hφ.comp (isOpenEmbedding_ballParam c))).Homotopic
      (chartCollapse (hφ.comp (isOpenEmbedding_ballParam c'))) := by
  let D : C(Euc n, USph n) := chartCollapse (isOpenEmbedding_ballParam 0)
  let q : I → Euc n := fun t => (1 - (t : ℝ)) • c + (t : ℝ) • c'
  have hq : Continuous q := by fun_prop
  have hD : ∀ z, 1 ≤ ‖z‖ → D z = stereoPole n := fun z hz =>
    chartCollapse_of_notMem _ fun ⟨v, hv⟩ => by
      have h1 := ballParam_mem (0 : Euc n) one_pos v
      rw [hv, mem_ball_zero_iff] at h1
      exact absurd h1 (not_lt.2 hz)
  let F : I × Euc n → USph n := fun p => D (p.2 - q p.1)
  have hF : Continuous F := by fun_prop
  have he : IsOpenEmbedding (Prod.map (id : I → I) φ) := .prodMap .id hφ
  obtain ⟨R, hR⟩ := (isCompact_range hq).isBounded.exists_norm_le
  have hF' : Tendsto F (cocompact (I × Euc n)) (𝓝 (stereoPole n)) := by
    refine tendsto_const_nhds.congr' ?_
    refine mem_cocompact.2 ⟨univ ×ˢ closedBall 0 (R + 1),
      isCompact_univ.prod (isCompact_closedBall _ _), fun p hp => (hD _ ?_).symm⟩
    have h1 : R + 1 < ‖p.2‖ := by
      by_contra h2
      exact hp ⟨trivial, mem_closedBall_zero_iff.2 (not_lt.1 h2)⟩
    have h2 := norm_sub_norm_le p.2 (q p.1)
    have h3 := hR _ (mem_range_self p.1)
    linarith
  have hH := continuous_extend_of_tendsto he hF hF'
  have key : ∀ (t : I) (b : Euc n), q t = b → ∀ x,
      Function.extend (Prod.map (id : I → I) φ) F (fun _ => stereoPole n) (t, x) =
        chartCollapse (hφ.comp (isOpenEmbedding_ballParam b)) x := by
    rintro t b rfl x
    by_cases hx : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hx
      refine (he.injective.extend_apply F _ (t, z)).trans ?_
      change D (z - q t) = _
      by_cases hz : z - q t ∈ range (ballParam (0 : Euc n) 1)
      · obtain ⟨v, hv⟩ := hz
        have h1 : z = ballParam (q t) 1 v := by rw [ballParam_eq_add, hv, add_sub_cancel]
        rw [← hv, h1]
        exact (chartCollapse_apply (isOpenEmbedding_ballParam 0) v).trans
          (chartCollapse_apply (hφ.comp (isOpenEmbedding_ballParam (q t))) v).symm
      · rw [chartCollapse_of_notMem (isOpenEmbedding_ballParam 0) hz, chartCollapse_of_notMem]
        rintro ⟨v, hv⟩
        refine hz ⟨v, ?_⟩
        rw [← hφ.injective hv, ballParam_eq_add (q t), add_sub_cancel_left]
    · rw [chartCollapse_of_notMem _ fun ⟨v, hv⟩ => hx ⟨_, hv⟩]
      exact Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.2, congrArg Prod.snd hp⟩
  exact ⟨⟨⟨_, hH⟩, key 0 c (by simp [q]), key 1 c' (by simp [q])⟩⟩

end Collapse

/-- **The rotation that corresponds to the inversion** is homotopic to the identity, `n ≥ 1`. -/
theorem rotMap_homotopic_id (hn : 1 ≤ n) : (rotMap n).Homotopic (.id _) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let d : Fin (m + 2) → ℝ := fun i => if (i : ℕ) < 2 then -1 else 1
  let A : Matrix.orthogonalGroup (Fin (m + 2)) ℝ := ⟨Matrix.diagonal d, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp only [d]
    split_ifs <;> norm_num⟩
  have hA : A.1.det = (1 : Matrix.orthogonalGroup (Fin (m + 2)) ℝ).1.det := by
    change (Matrix.diagonal d).det = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ).det
    rw [Matrix.det_diagonal, Matrix.det_one, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [d]
  obtain ⟨γ⟩ := TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq.2 hA
  have h := rotateMap_homotopic (B := USph (m + 1)) (A₀ := .const _ A) (A₁ := .const _ 1)
    ⟨⟨⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩, fun _ => γ.source, fun _ => γ.target⟩⟩
    (.id _)
  have h1 : rotateMap (.const _ A) (.id (USph (m + 1))) = rotMap (m + 1) := by
    refine ContinuousMap.ext fun x => Subtype.ext (PiLp.ext fun i => ?_)
    change (Matrix.diagonal d).mulVec _ i = -(linInvolution (m + 2) 2 x i)
    rw [Matrix.mulVec_diagonal, linInvolution_apply]
    simp only [d]
    split_ifs <;> simp
  have h2 : rotateMap (.const _ 1) (.id (USph (m + 1))) = .id _ :=
    ContinuousMap.ext fun x => Subtype.ext (one_smul _ _)
  rwa [h1, h2] at h

/-! ### The top cohomology -/

section Top

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (Euc n) S]
  {φ : Euc n → S}

/-- Every class of degree `n` of a closed connected `n`-manifold is the restriction of a class
relative to a proper closed subset. -/
theorem surjective_restrict_of_ne_univ [PreconnectedSpace S] {K : Set S} (hK : IsClosed K)
    (hK' : K ≠ univ) (z : FieldCohomology ℚ n S) :
    ∃ w : Cech.cohomology PUnit.{1} S K (ModuleCat.of ℚ ℚ) n,
      (Cech.cohomologyMap .rel (ModuleCat.of ℚ ℚ) n continuous_id (fun _ _ => rfl)
        (empty_subset (id ⁻¹' K))).hom w = z := by
  have := subsingleton_cohomology_of_isClosed_of_ne_univ (n := n) (ModuleCat.of ℚ ℚ) hK hK' le_rfl
  obtain ⟨w, hw⟩ := (Cech.exact_closedPair₁ K (ModuleCat.of ℚ ℚ) n hK z).1 (Subsingleton.elim _ _)
  refine ⟨w, ?_⟩
  rw [← hw, ← Cech.restrictMap_eq_cohomologyMap_id (empty_subset K)]

omit [T2Space S] [ChartedSpace (Euc n) S] in
theorem range_ne_univ (hn : 1 ≤ n) (hφ : IsOpenEmbedding φ) : range φ ≠ univ := fun h => by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : CompactSpace (range φ) := isCompact_iff_compactSpace.1 (h ▸ isCompact_univ)
  have := (hφ.isEmbedding.toHomeomorph.symm).compactSpace
  exact noncompact_univ (Euc n) isCompact_univ

theorem mem_range_stereo_or_eq (x : USph n) : x ∈ range (stereo n) ∨ x = stereoPole n := by
  rcases mem_range_stereo x with h | ⟨v, rfl⟩
  · exact Or.inl h
  · by_cases hv : v = 0
    · exact Or.inr (hv ▸ rfl)
    · exact Or.inl ⟨_, (rot_stereo hv).symm⟩

theorem connectedSpace_usph [NeZero n] : ConnectedSpace (USph n) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_add_of_pos_left (NeZero.pos n)) _ zero_le_one)

/-- The rational cohomology of the sphere in the top degree is finite-dimensional. -/
theorem finite_cohomology_usph (hn : 1 ≤ n) : Module.Finite ℚ (FieldCohomology ℚ n (USph n)) := by
  have : NeZero n := ⟨by omega⟩
  have := connectedSpace_usph (n := n)
  let M := ModuleCat.of ℚ ℚ
  have he : IsOpenEmbedding (stereo n) :=
    .of_continuous_injective_isOpenMap continuous_stereo injective_stereo
      isLocalDiffeomorph_stereo.isOpenMap
  have hpre : Cech.openCollapse (stereo n) ⁻¹' {OnePoint.infty} = {stereoPole n} := by
    ext x
    rcases mem_range_stereo_or_eq x with ⟨v, rfl⟩ | rfl
    · rw [mem_preimage, Cech.openCollapse_apply he.injective]
      exact ⟨fun h => absurd h (OnePoint.coe_ne_infty v), fun h =>
        absurd ⟨v, h⟩ rot_stereo_zero⟩
    · exact ⟨fun _ => rfl, fun _ => Cech.openCollapse_of_notMem rot_stereo_zero⟩
  have hb := Cech.bijective_cohomologyMap_of_relHomeomorph M n
    (Cech.continuous_openCollapse he) (fun z => ?_) hpre ?_
  · have h1 : Module.Finite ℚ (Cech.cohomology PUnit.{1} (USph n) {stereoPole n} M n) :=
      Module.Finite.equiv
        ((Cech.euclideanSphereEquiv M n).symm.trans (LinearEquiv.ofBijective _ hb))
    refine Module.Finite.of_surjective (Cech.cohomologyMap .rel M n continuous_id (fun _ _ => rfl)
      (empty_subset (id ⁻¹' {stereoPole n}))).hom fun z =>
        surjective_restrict_of_ne_univ isClosed_singleton (fun h => ?_) z
    have h2 : stereo n 0 ∈ ({stereoPole n} : Set (USph n)) := h ▸ mem_univ _
    exact rot_stereo_zero ⟨0, h2⟩
  · induction z using OnePoint.rec with
    | infty => exact ⟨_, Cech.openCollapse_of_notMem rot_stereo_zero⟩
    | coe v => exact ⟨_, Cech.openCollapse_apply he.injective v⟩
  · intro x hx y hy hxy
    obtain ⟨v, rfl⟩ := (mem_range_stereo_or_eq x).resolve_right hx
    obtain ⟨w, rfl⟩ := (mem_range_stereo_or_eq y).resolve_right hy
    rw [Cech.openCollapse_apply he.injective, Cech.openCollapse_apply he.injective] at hxy
    rw [OnePoint.coe_injective hxy]

/-- **The collapse along a chart is onto in the top degree.** -/
theorem surjective_pullClass_chartCollapse [PreconnectedSpace S] (hn : 1 ≤ n)
    (hφ : IsOpenEmbedding φ) :
    Function.Surjective (pullClass ℚ n (chartCollapse hφ)) := fun z => by
  let M := ModuleCat.of ℚ ℚ
  have hK : IsClosed (range φ)ᶜ := hφ.isOpen_range.isClosed_compl
  obtain ⟨w, rfl⟩ := surjective_restrict_of_ne_univ hK
    (fun h => (h.ge (mem_univ (φ 0)) : φ 0 ∈ (range φ)ᶜ) ⟨0, rfl⟩) z
  have hpre : chartCollapse hφ ⁻¹' {stereoPole n} = (range φ)ᶜ := by
    ext x
    by_cases hx : x ∈ range φ
    · obtain ⟨v, rfl⟩ := hx
      rw [mem_preimage, chartCollapse_apply]
      exact ⟨fun h => absurd ⟨v, h⟩ rot_stereo_zero, fun h => absurd ⟨v, rfl⟩ h⟩
    · exact ⟨fun _ => hx, fun _ => chartCollapse_of_notMem hφ hx⟩
  obtain ⟨x₀, hx₀⟩ := (ne_univ_iff_exists_notMem _).1 (range_ne_univ hn hφ)
  have hb := Cech.bijective_cohomologyMap_of_relHomeomorph M n (chartCollapse hφ).continuous
    (fun y => ?_) hpre ?_
  · obtain ⟨u, rfl⟩ := hb.2 w
    refine ⟨(Cech.cohomologyMap .rel M n continuous_id (fun _ _ => rfl)
      (empty_subset (id ⁻¹' {stereoPole n}))).hom u, ?_⟩
    exact Cech.cohomologyMap_apply_eq_apply (chartCollapse hφ).continuous continuous_id
      continuous_id (chartCollapse hφ).continuous (fun _ => rfl) (empty_subset _) (empty_subset _)
      hpre.ge (empty_subset _) u
  · rcases mem_range_stereo_or_eq y with ⟨v, rfl⟩ | rfl
    · exact ⟨_, chartCollapse_apply hφ v⟩
    · exact ⟨_, chartCollapse_of_notMem hφ hx₀⟩
  · intro x hx y hy hxy
    obtain ⟨v, rfl⟩ := not_not.1 hx
    obtain ⟨w, rfl⟩ := not_not.1 hy
    rw [chartCollapse_apply, chartCollapse_apply] at hxy
    rw [injective_stereo hxy]

/-- **The collapse along a chart of a homotopy sphere** induces an isomorphism in the top
degree. -/
theorem bijective_pullClass_chartCollapse [PreconnectedSpace S] (hn : 1 ≤ n)
    (hS : Nonempty (ContinuousMap.HomotopyEquiv S (USph n))) (hφ : IsOpenEmbedding φ) :
    Function.Bijective (pullClass ℚ n (chartCollapse hφ)) := by
  have := finite_cohomology_usph hn
  have hs := surjective_pullClass_chartCollapse hn hφ
  let e : FieldCohomology ℚ n (USph n) ≃ₗ[ℚ] FieldCohomology ℚ n S :=
    (Cech.cohomologyIsoOfHomotopyEquiv .rel (ModuleCat.of ℚ ℚ) n hS.some).toLinearEquiv
  have := Module.Finite.equiv e
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).2 hs, hs⟩

end Top

end TopComb
