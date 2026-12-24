module

public import TopComb.TransformationGroups.SmoothApproximation.LinearTube
public import TopComb.TransformationGroups.SmoothApproximation.SphereConjugation
public import TopComb.TransformationGroups.StraighteningCylinder

/-!
# Right translations of the disk bundles `G ×_K Dⁿ`

Let the closed subgroup `K` of the compact Lie group `G` act orthogonally on `ℝⁿ` and transitively
on the unit sphere, let `v` be a unit vector and let `H` be its isotropy group in `K`. The disk
bundle `G ×_K Dⁿ` is the mapping cylinder of `π : G/H → G/K`. For `s ∈ N(H) ∩ N(K)` the right
translation `[t, g H] ↦ [t, g s H]` of the mapping cylinder is, in this description, the map with
`[g, c v] ↦ [g s, c v]` for the numbers `c`. It carries the fibre over `g K` to the fibre over
`g s K` by `w ↦ s⁻¹ k s w` for `w = c k v`, and it is smooth exactly when the map
`k v ↦ s⁻¹ k s v` of the sphere is orthogonal (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972, Chapter VI, Exercise 15, p. 368).

* `bundleTranslation s`, `diskTranslation s`: the maps of `G ×_K ℝⁿ` and of `G ×_K Dⁿ`;
* `diskTranslation_mk_smul`: the values on the points `[g, c k v]`;
* `exists_diskTranslation_homeomorph`: the correspondence with the mapping cylinder;
* `IsSmoothDiskBundleMap`: smooth maps of `G ×_K Dⁿ`, a domain in the manifold `G ×_K ℝⁿ`;
* `isSmoothDiskBundleMap_diskTranslation_iff`: the criterion.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology Manifold TauCeti TauCeti.MappingCylinder

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

section Translation

variable {G : Type*} [Group G] {H K : Subgroup G} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [DistribMulAction K V] [SMulCommClass K ℝ V] {v : V}
  (s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)))
  (hnorm : ∀ (k : K) (w : V), ‖k • w‖ = ‖w‖) (hv : ‖v‖ = 1)
  (hH : ∀ k : K, k • v = v ↔ (k : G) ∈ H) (htrans : ∀ u : V, ‖u‖ = 1 → ∃ k : K, k • v = u)

/-- **Right translation of `G ×_K V`**: the map `[g, w] ↦ [g s, w']`, where `w' = sphereConj s v w`
is `t s⁻¹ k s v` for `w = t k v`. -/
def bundleTranslation : TwistedProduct K V → TwistedProduct K V :=
  lift (fun g w ↦ mk (g * s) (sphereConj s v w)) fun g k w ↦ by
    rw [mul_conjElement, mk_mul_smul, ← sphereConj_smul s hnorm hv hH htrans]

theorem bundleTranslation_mk (g : G) (w : V) :
    bundleTranslation s hnorm hv hH htrans (mk g w) = mk (g * s) (sphereConj s v w) :=
  lift_mk _ _ g w

/-- **Right translation of the disk bundle `G ×_K D`** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter VI, Exercise 15, p. 368). -/
def diskTranslation : TwistedProduct K (closedBallSubMulAction hnorm 1) →
    TwistedProduct K (closedBallSubMulAction hnorm 1) :=
  lift (fun g w ↦ mk (g * s) ⟨sphereConj s v w, by
    rw [mem_closedBallSubMulAction, norm_sphereConj s hnorm hv hH htrans]
    exact mem_closedBallSubMulAction.1 w.2⟩) fun g k w ↦ by
    rw [mul_conjElement, mk_mul_smul]
    congr 1
    exact Subtype.ext (sphereConj_smul s hnorm hv hH htrans k w).symm

theorem diskTranslation_mk (g : G) (w : closedBallSubMulAction hnorm 1) :
    diskTranslation s hnorm hv hH htrans (mk g w) = mk (g * s) ⟨sphereConj s v w, by
      rw [mem_closedBallSubMulAction, norm_sphereConj s hnorm hv hH htrans]
      exact mem_closedBallSubMulAction.1 w.2⟩ :=
  lift_mk _ _ g w

omit [SMulCommClass K ℝ V] in
/-- The inclusion of `G ×_K D` in `G ×_K V`. -/
def diskBundleInclusion : TwistedProduct K (closedBallSubMulAction hnorm 1) → TwistedProduct K V :=
  map (fun w ↦ (w : V)) fun _ _ ↦ rfl

omit [NormedSpace ℝ V] [SMulCommClass K ℝ V] in
theorem diskBundleInclusion_mk (g : G) (w : closedBallSubMulAction hnorm 1) :
    diskBundleInclusion hnorm (mk g w) = mk g (w : V) :=
  map_mk _ _ g w

/-- The translation of `G ×_K D` is the restriction of the translation of `G ×_K V`. -/
theorem diskBundleInclusion_diskTranslation
    (z : TwistedProduct K (closedBallSubMulAction hnorm 1)) :
    diskBundleInclusion hnorm (diskTranslation s hnorm hv hH htrans z) =
      bundleTranslation s hnorm hv hH htrans (diskBundleInclusion hnorm z) := by
  obtain ⟨g, w, rfl⟩ := mk_surjective z
  rw [diskTranslation_mk, diskBundleInclusion_mk, diskBundleInclusion_mk, bundleTranslation_mk]

/-- The point `c k v` of the unit disk, `|c| ≤ 1`. -/
def diskPoint (k : K) {c : ℝ} (hc : |c| ≤ 1) : closedBallSubMulAction hnorm 1 :=
  ⟨c • k • v, by
    rwa [mem_closedBallSubMulAction, norm_smul, hnorm, hv, mul_one, Real.norm_eq_abs]⟩

omit [SMulCommClass K ℝ V] in
@[simp]
theorem coe_diskPoint (k : K) {c : ℝ} (hc : |c| ≤ 1) :
    (diskPoint hnorm hv k hc : V) = c • k • v := rfl

include htrans in
/-- Every point of `G ×_K D` has the form `[g, c v]` with a number `c`. -/
theorem exists_eq_mk_diskPoint_one (z : TwistedProduct K (closedBallSubMulAction hnorm 1)) :
    ∃ (g : G) (c : ℝ) (hc : |c| ≤ 1), z = mk g (diskPoint hnorm hv 1 hc) := by
  obtain ⟨g, w, rfl⟩ := mk_surjective z
  obtain ⟨k, hk⟩ := exists_eq_smul_smul htrans (w : V)
  have hc : |‖(w : V)‖| ≤ 1 := by
    rw [abs_norm]
    exact mem_closedBallSubMulAction.1 w.2
  refine ⟨g * k, ‖(w : V)‖, hc, ?_⟩
  rw [mk_mul_smul]
  congr 1
  refine Subtype.ext ?_
  change (w : V) = k • ‖(w : V)‖ • (1 : K) • v
  rw [one_smul, smul_comm, hk]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hHK : H ≤ K) (hHc : IsClosed (H : Set G))

include hHK hHc in
/-- The translation maps the fibre over `g K` to the fibre over `g s K` by
`c k v ↦ s⁻¹ k s (c v)`. -/
theorem diskTranslation_mk_smul (g : G) (k : K) {c : ℝ} (hc : |c| ≤ 1) :
    diskTranslation s hnorm hv hH htrans (mk g (diskPoint hnorm hv k hc)) =
      mk (g * s) (diskPoint hnorm hv (conjElement s k) hc) := by
  rw [diskTranslation_mk]
  congr 1
  exact Subtype.ext (sphereConj_smul_smul s hnorm hv hH htrans hHK hHc c k)

variable [T2Space G] (hK : IsClosed (K : Set G)) [ContinuousSMul K V]

include hv hH htrans hHK hHc hK in
/-- **The right translations of the mapping cylinder on the disk bundle** (Bredon, *Introduction to
Compact Transformation Groups*, Chapter VI, Exercise 15, p. 368). There is an equivariant
homeomorphism `Θ` from the mapping cylinder of `G/H → G/K` to `G ×_K D` with
`Θ [t, g H] = [g, (1 - t) v]`, and for `s ∈ N(H) ∩ N(K)` the map `diskTranslation s` corresponds
to `[t, g H] ↦ [t, g s H]`; it is a homeomorphism of `G ×_K D`. -/
theorem exists_diskTranslation_homeomorph :
    ∃ Θ : EquivariantHomeomorph G (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap)
        (TwistedProduct K (closedBallSubMulAction hnorm 1)),
      (∀ (t : unitInterval) (g : G),
        Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) =
          mk g (diskRay hnorm hv t)) ∧
      (∀ g : G, Θ (mkBase (cosetProjection hHK).toContinuousMap (g : G ⧸ K)) =
        mk g (diskCenter hnorm)) ∧
      ∀ s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)),
        IsHomeomorph (diskTranslation s hnorm hv hH htrans) ∧
        ∀ (t : unitInterval) (g : G), diskTranslation s hnorm hv hH htrans
          (Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H)))) =
            Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, ((g * s : G) : G ⧸ H))) := by
  obtain ⟨Θ, h1, h2⟩ := exists_equivariantHomeomorph_mappingCylinder_twistedProduct hnorm
    (fun k c w ↦ smul_comm k c w) hHK hv hH hK htrans
  have h3 (s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)))
      (t : unitInterval) (g : G) : diskTranslation s hnorm hv hH htrans
        (Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H)))) =
          Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, ((g * s : G) : G ⧸ H))) := by
    rw [h1, h1, diskTranslation_mk]
    congr 1
    refine Subtype.ext ?_
    have h := sphereConj_smul_smul s hnorm hv hH htrans hHK hHc (1 - (t : ℝ)) 1
    rwa [conjElement_one, one_smul] at h
  refine ⟨Θ, h1, h2, fun s ↦ ⟨?_, h3 s⟩⟩
  let R := (straighteningHom hHK s⁻¹).1
  have h4 : diskTranslation s hnorm hv hH htrans = Θ ∘ R ∘ Θ.toHomeomorph.symm := by
    funext z
    obtain ⟨m, rfl⟩ := Θ.toHomeomorph.surjective z
    obtain ⟨t, g, rfl⟩ := exists_mkCyl_eq hHK m
    have h5 : R (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) =
        mkCyl (cosetProjection hHK).toContinuousMap (t, ((g * s : G) : G ⧸ H)) := by
      refine (straighteningHom_apply_mkCyl hHK s⁻¹ t g).trans ?_
      rw [Subgroup.coe_inv, inv_inv]
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply, h5]
    exact h3 s t g
  rw [h4]
  exact Θ.toHomeomorph.isHomeomorph.comp (R.isHomeomorph.comp Θ.toHomeomorph.symm.isHomeomorph)

end Translation

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G] {H K : Subgroup G} (hK : IsClosed (K : Set G)) {n : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)

/-- **Smooth maps of disk bundles.** The disk bundle `G ×_K Dⁿ` is a domain with smooth boundary in
the manifold `G ×_K ℝⁿ`. A map `f` of `G ×_K Dⁿ` to itself is smooth if near every point of
`G ×_K Dⁿ` it is the restriction of a map to `G ×_K ℝⁿ` that is smooth on a neighbourhood of the
point in `G ×_K ℝⁿ`. -/
def IsSmoothDiskBundleMap :
    letI := orthogonalDistribMulAction ρ
    (TwistedProduct K (closedBallSubMulAction (norm_orthogonalMulAction_smul ρ) 1) →
      TwistedProduct K (closedBallSubMulAction (norm_orthogonalMulAction_smul ρ) 1)) → Prop :=
  letI := orthogonalDistribMulAction ρ
  letI := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hK ρ hρ)
  fun f ↦ ∀ z, ∃ V ∈ 𝓝 (diskBundleInclusion (norm_orthogonalMulAction_smul ρ) z),
    ∃ F : TwistedProduct K (EuclideanSpace ℝ (Fin n)) →
        TwistedProduct K (EuclideanSpace ℝ (Fin n)),
      ContMDiffOn 𝓘(ℝ, SmoothModelSpace I K (EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, SmoothModelSpace I K (EuclideanSpace ℝ (Fin n))) ∞ F V ∧
      ∀ z', diskBundleInclusion (norm_orthogonalMulAction_smul ρ) z' ∈ V →
        F (diskBundleInclusion (norm_orthogonalMulAction_smul ρ) z') =
          diskBundleInclusion (norm_orthogonalMulAction_smul ρ) (f z')

/-- **The vector part of a point of `G ×_K ℝⁿ` in the fibre over `K`.** There is a smooth map
`q : G ×_K ℝⁿ → ℝⁿ` with `q [1, w] = w`: the map `[g, w] ↦ P(g e(w))` for a representation `V'` of
`G` with equivariant maps `e : ℝⁿ → V'`, `P : V' → ℝⁿ` and `P e = 1`. -/
theorem exists_contMDiff_retraction_fiber :
    letI := orthogonalDistribMulAction ρ
    letI := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hK ρ hρ)
    ∃ q : TwistedProduct K (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n),
      ContMDiff 𝓘(ℝ, SmoothModelSpace I K (EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ q ∧ ∀ w, q (mk 1 w) = w := by
  let _ := orthogonalDistribMulAction ρ
  have hS := isSmoothSubgroupAction_orthogonal I hK ρ hρ
  let _ := smoothChartedSpace I hS
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨V', _, _, _, π, e, P, hπ, he, -, hPe⟩ := exists_intertwining_summand hK ρ hρ
  have hwd (g : G) (k : K) (w : EuclideanSpace ℝ (Fin n)) :
      P (π (g * k) (e w)) = P (π g (e (k • w))) := by
    rw [show k • w = orthogonalOp ρ k w from rfl, he, ContRepresentation.apply_apply]
  refine ⟨lift (fun g w ↦ P (π g (e w))) hwd, (contMDiff_iff_comp_mk' I hS).2 ?_, fun w ↦ ?_⟩
  · have h1 : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, V') ∞
        fun p : G × EuclideanSpace ℝ (Fin n) ↦ π p.1 (e p.2) :=
      (contMDiff_contRepresentation_smul I π hπ).comp
        (contMDiff_fst.prodMk (e.contDiff.contMDiff.comp contMDiff_snd))
    exact (P.contDiff.contMDiff.comp h1).congr fun p ↦ lift_mk _ hwd p.1 p.2
  · rw [lift_mk, map_one]
    exact hPe w

variable {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
  (hH : ∀ k : K, orthogonalOp ρ k v = v ↔ (k : G) ∈ H)
  (htrans : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ∃ k : K, orthogonalOp ρ k v = u)
  (hHK : H ≤ K) (hHc : IsClosed (H : Set G))
  (s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)))

include hHK hHc in
/-- **Smooth right translations** (Bredon, *Introduction to Compact Transformation Groups*, Chapter
VI, Exercise 15, p. 368). The right translation of `G ×_K Dⁿ` by `s ∈ N(H) ∩ N(K)` is smooth
exactly when the map `k v ↦ s⁻¹ k s v` of the unit sphere is orthogonal. -/
theorem isSmoothDiskBundleMap_diskTranslation_iff :
    letI := orthogonalDistribMulAction ρ
    haveI := smulCommClass_orthogonalDistribMulAction ρ
    IsSmoothDiskBundleMap I hK ρ hρ
        (diskTranslation s (norm_orthogonalMulAction_smul ρ) hv hH htrans) ↔
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ k : K,
        T (orthogonalOp ρ k v) = orthogonalOp ρ (conjElement s k) v := by
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have hnorm := norm_orthogonalMulAction_smul ρ
  have hS := isSmoothSubgroupAction_orthogonal I hK ρ hρ
  let _ := smoothChartedSpace I hS
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := contMDiffSMul_smooth I hS
  have hconj (k : K) : sphereConj s v (orthogonalOp ρ k v) =
      orthogonalOp ρ (conjElement s k) v := by
    have h := sphereConj_smul_smul s hnorm hv hH htrans hHK hHc 1 k
    rwa [one_smul, one_smul] at h
  constructor
  · intro h
    let i : EuclideanSpace ℝ (Fin n) → TwistedProduct K (EuclideanSpace ℝ (Fin n)) := mk 1
    have hi : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, SmoothModelSpace I K (EuclideanSpace ℝ (Fin n))) ∞ i :=
      (contMDiff_mk' I hS).comp (contMDiff_const.prodMk contMDiff_id)
    obtain ⟨q, hq, hq1⟩ := exists_contMDiff_retraction_fiber I hK ρ hρ
    obtain ⟨V, hV, F, hF, hFR⟩ := h (mk 1 (diskCenter hnorm))
    have h0 : diskBundleInclusion hnorm (mk 1 (diskCenter hnorm)) = i 0 :=
      diskBundleInclusion_mk hnorm 1 (diskCenter hnorm)
    rw [h0] at hV
    have hs : ContMDiff 𝓘(ℝ, SmoothModelSpace I K (EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, SmoothModelSpace I K (EuclideanSpace ℝ (Fin n))) ∞
        fun z : TwistedProduct K (EuclideanSpace ℝ (Fin n)) ↦ (s : G)⁻¹ • z :=
      (contMDiff_smul (I := I) (n := ∞)).comp (contMDiff_const.prodMk contMDiff_id)
    -- Near the origin the conjugation is a composite of smooth maps.
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun w ↦ q ((s : G)⁻¹ • F (i w))) 0 :=
      hq.contMDiffAt.comp _ (hs.contMDiffAt.comp _
        ((hF.contMDiffAt hV).comp _ hi.contMDiffAt))
    have h2 : sphereConj s v =ᶠ[𝓝 0] fun w ↦ q ((s : G)⁻¹ • F (i w)) := by
      filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds hV,
        Metric.closedBall_mem_nhds 0 one_pos] with w hw hw1
      have h3 : diskBundleInclusion hnorm (mk 1 ⟨w, hw1⟩) = i w := diskBundleInclusion_mk hnorm 1 _
      have h4 := hFR (mk 1 ⟨w, hw1⟩) (by rw [h3]; exact hw)
      have h5 : F (i w) =
          (mk (1 * s) (sphereConj s v w) : TwistedProduct K (EuclideanSpace ℝ (Fin n))) :=
        (congrArg F h3).symm.trans (h4.trans
          ((diskBundleInclusion_diskTranslation s hnorm hv hH htrans _).trans
            ((congrArg (bundleTranslation s hnorm hv hH htrans) h3).trans
              (bundleTranslation_mk s hnorm hv hH htrans 1 w))))
      rw [h5, smul_mk, one_mul, inv_mul_cancel, hq1]
    have h5 : DifferentiableAt ℝ (sphereConj s v) 0 :=
      ((h1.contDiffAt).differentiableAt (by simp)).congr_of_eventuallyEq h2
    obtain ⟨T, hT⟩ := sphereConj_eq_linearIsometry s hnorm hv hH htrans hHK hHc h5
    exact ⟨T.toLinearIsometryEquiv rfl, fun k ↦ (hT _).symm.trans (hconj k)⟩
  · rintro ⟨T, hT⟩ z
    have h1 (w : EuclideanSpace ℝ (Fin n)) : sphereConj s v w = T w := by
      obtain ⟨k, hk⟩ := exists_eq_smul_smul htrans w
      have h2 := sphereConj_smul_smul s hnorm hv hH htrans hHK hHc ‖w‖ k
      rw [← hk, h2, _root_.map_smul]
      exact congrArg _ (hT k).symm
    refine ⟨univ, Filter.univ_mem, bundleTranslation s hnorm hv hH htrans, ?_, fun z' _ ↦
      (diskBundleInclusion_diskTranslation s hnorm hv hH htrans z').symm⟩
    refine ((contMDiff_iff_comp_mk' I hS).2 ?_).contMDiffOn
    have h2 : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, SmoothModelSpace I K (EuclideanSpace ℝ (Fin n))) ∞
        fun p : G × EuclideanSpace ℝ (Fin n) ↦
          (mk (p.1 * s) (T p.2) : TwistedProduct K (EuclideanSpace ℝ (Fin n))) :=
      (contMDiff_mk' I hS).comp ((contMDiff_fst.mul contMDiff_const).prodMk
        (T.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_snd))
    refine h2.congr fun p ↦ ?_
    rw [← h1]
    exact bundleTranslation_mk s hnorm hv hH htrans p.1 p.2

end Smooth

end TopComb
