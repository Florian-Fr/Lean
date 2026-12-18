module

public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.StrataEstimates
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Orbit spaces of codimension two

Proposition IV.8.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 207, and the discussion before it: for a compact Lie group `G` acting locally
smoothly on a Hausdorff space `X` with principal orbits of codimension `2` (the points of `X/G`
with a neighbourhood homeomorphic to `ℝ²` are dense), the boundary of the `2`-manifold `X/G` is
`B* ∪ cl(SE*)`, the image of the singular orbits together with the closure of the image of the
special exceptional orbits.

At a point `x` with linear slice `V ≅ ℝᵐ` and `K = G_x`, `X/G` is locally `V/K`, the open cone on
`S/K`, `S` the unit sphere of `V`; `S/K` is an arc or a circle, and `G(x)` is a boundary point iff
`S/K` is an arc, iff some point of `S` is not on a principal `K`-orbit (by the codimension-one
discussion applied to `K` on `S`). For a singular orbit `dim S ≥ 2`, and a simply connected
sphere does not map onto a circle by an orbit map (lift through `exp : ℝ → S¹`: the lift is an
open map from a compact space to `ℝ`). For an exceptional orbit `K` acts on `V = ℝ²` through a
finite group; a slice for `K` at a point `v ≠ 0` of `V` is a small ball, which gives a slice for
`G` (a slice inside a slice), and a nonprincipal point of `S` gives special exceptional orbits
`G(tv)` converging to `G(x)`.

## Main results

* `TopComb.not_isOpenMap_circle`: a compact, simply connected, locally path connected space has
  no continuous open map to the circle;
* `TopComb.orthogonal_codimTwo_cases`: the local model, `ℝᵐ/K` with the vertex on the boundary
  and a nonprincipal point on the sphere, or `S/K` a circle with all points principal and the
  vertex in the interior;
* `TopComb.IsSlice.exists_linearSlice_coe_symm`: a linear slice for `G_x` at a point of a linear
  slice `V` at `x` is a linear slice for `G`;
* `TopComb.exists_ball_isSlice_orthogonal`: a small ball is a slice at a point with finite orbit;
* `TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimTwo`: `X/G` is a `2`-manifold with
  boundary;
* `TopComb.mk_mem_manifoldBoundary_of_isSingularOrbit`,
  `TopComb.mk_mem_manifoldBoundary_of_isSpecialExceptionalOrbit`,
  `TopComb.mk_mem_closure_of_isExceptionalOrbit`: the three steps of Proposition IV.8.3;
* `TopComb.manifoldBoundary_eq_codimTwo`: Proposition IV.8.3, `∂(X/G) = B* ∪ cl(SE*)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module
open scoped NNReal

namespace TopComb

/-! ### Simply connected spaces and the circle -/

section Circle

/-- **No open map onto a circle.** A compact, nonempty, simply connected and locally path
connected space has no continuous open map to the circle: a lift through `exp : ℝ → S¹` would be
an open map with compact, nonempty, open image in `ℝ`. -/
theorem not_isOpenMap_circle {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {f : Y → Circle}
    (hf : Continuous f) : ¬IsOpenMap f := by
  intro ho
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f y₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ y₀ t₀ ht₀
  have hFf : ∀ y, Circle.exp (F y) = f y := fun y => congrFun hF y
  have hFo : IsOpenMap F := by
    intro U hU
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨e, he, hexp⟩ := isLocalHomeomorph_circleExp (F u)
    set U' := U ∩ F ⁻¹' e.source
    have hU' : IsOpen U' := hU.inter (e.open_source.preimage F.continuous)
    have hsub : f '' U' ⊆ e.symm.source := by
      rintro _ ⟨y, hy, rfl⟩
      rw [e.symm_source, ← hFf, hexp]
      exact e.map_source hy.2
    have himg : F '' U' = e.symm '' (f '' U') := by
      rw [image_image]
      refine image_congr fun y hy => ?_
      rw [← hFf, hexp, e.left_inv hy.2]
    refine ⟨F '' U', image_mono inter_subset_left, ?_, u, ⟨hu, he⟩, rfl⟩
    rw [himg]
    exact e.symm.isOpen_image_of_subset_source (ho _ hU') hsub
  have hc := isCompact_range F.continuous
  have huniv : range F = univ :=
    IsClopen.eq_univ ⟨hc.isClosed, hFo.isOpen_range⟩ (range_nonempty F)
  exact not_bddAbove_univ (huniv ▸ hc.bddAbove)

end Circle

/-! ### The local model -/

section Orthogonal

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

omit [CompactSpace K] in
/-- **A sphere of dimension at least two does not fiber over a circle** (Bredon, *Introduction to
Compact Transformation Groups*, p. 207). For an orthogonal action of a compact group `K` on `ℝᵐ`,
`m ≥ 3`, the orbit space `S/K` of the unit sphere is not homeomorphic to a circle. -/
theorem isEmpty_sphere_quotient_homeomorph_circle [IsTopologicalGroup K] (hρ : Continuous ρ)
    (hm : 3 ≤ m) :
    letI := orthogonalMulAction ρ
    IsEmpty (orbitRel.Quotient K (isLinearIsometricAction_orthogonalMulAction ρ).sphere ≃ₜ
      Circle) := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  refine ⟨fun φ => ?_⟩
  let Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1
  let j : Y ≃ₜ h.sphere :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun s => ⟨s.1, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have : Nonempty Y := ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (k + 2))) Y
  exact not_isOpenMap_circle (f := φ ∘ Quotient.mk _ ∘ j)
    (φ.continuous.comp (continuous_quotient_mk'.comp j.continuous))
    (φ.isOpenMap.comp (MulAction.isOpenQuotientMap_quotientMk.isOpenMap.comp j.isOpenMap))

omit [TopologicalSpace K] [CompactSpace K] in
/-- **The vertex of a trivial representation is an interior point.** If `K` acts trivially on
`ℝᵐ` and the points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ²` are dense, then `ℝᵐ/K`
is the plane and `K(0)` is not a boundary point. -/
theorem mk_zero_notMem_manifoldBoundary_of_trivial :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      (∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v = v) →
        Quotient.mk _ 0 ∉ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 := by
  let _ := orthogonalMulAction ρ
  intro hD htriv
  let E := homeomorphOrbitRelQuotientOfTrivial htriv
  have : Nonempty (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) := ⟨Quotient.mk _ 0⟩
  obtain ⟨q, hq⟩ := hD.nonempty
  have hqm : IsLocallyEuclideanAt q m := by
    simpa using (isLocallyEuclideanAt_euclideanSpace (E q)).map E.symm.isOpenEmbedding
  have hm : m = 1 + 1 := hqm.eq hq
  have h0 : IsLocallyEuclideanAt (Quotient.mk (orbitRel K _) (0 : EuclideanSpace ℝ (Fin m)))
      (1 + 1) :=
    hm ▸ (isLocallyEuclideanAt_euclideanSpace (0 : EuclideanSpace ℝ (Fin m))).map
      E.symm.isOpenEmbedding
  exact h0.notMem_manifoldBoundary

/-- **The sphere quotient in codimension two** (Bredon, *Introduction to Compact Transformation
Groups*, p. 207). Let a compact Lie group `K` act orthogonally on `ℝᵐ` with a vector that is not
fixed, and let the points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ²` be dense. Then the
points of `S/K`, `S` the unit sphere, with a neighbourhood homeomorphic to `ℝ` are dense. -/
theorem dense_isLocallyEuclideanAt_one_orthogonalSphere
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
        Dense {q : orbitRel.Quotient K (isLinearIsometricAction_orthogonalMulAction ρ).sphere |
          IsLocallyEuclideanAt q 1} := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro hD k₀ v₀ hk₀
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have hXS := isLocallySmooth_orthogonalSphere ρ hK hρ
  have hDS := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod hXS
    (dense_isPrincipalOrbit_orthogonalSphere ρ hK hρ k₀ v₀ hk₀) (A := ℝ) (j := 1)
    (fun a => by simpa using isLocallyEuclideanAt_finiteDimensional a)
    (isOpenEmbedding_orthogonal_ray ρ hρ) hD
  exact hDS.mono fun q hq => by
      obtain ⟨e, he, he1⟩ := hq
      obtain rfl : e = 1 := by omega
      exact he

/-- **The local model in codimension two** (Bredon, *Introduction to Compact Transformation
Groups*, p. 207). Let a compact Lie group `K` act orthogonally on `ℝᵐ` with a vector that is not
fixed, and let the points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ²` be dense. Then
either `K(0)` is a boundary point of the `2`-manifold `ℝᵐ/K` and some point of the unit sphere
`S` is not on a principal orbit (`S/K` is an arc), or `K(0)` is not a boundary point, all points
of `S` are on principal orbits, and `S/K` is a circle. -/
theorem orthogonal_codimTwo_cases (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
        (Quotient.mk _ 0 ∈ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 ∧
            ∃ s : (isLinearIsometricAction_orthogonalMulAction ρ).sphere,
              ¬IsPrincipalOrbit K s) ∨
          (Quotient.mk _ 0 ∉
              manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 ∧
            (∀ s : (isLinearIsometricAction_orthogonalMulAction ρ).sphere,
              IsPrincipalOrbit K s) ∧
            Nonempty (orbitRel.Quotient K (isLinearIsometricAction_orthogonalMulAction ρ).sphere ≃ₜ
              Circle)) := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro hD k₀ v₀ hk₀
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  have := preconnectedSpace_sphere_quotient ρ k₀ v₀ hk₀
  have : ConnectedSpace (orbitRel.Quotient K h.sphere) :=
    { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  have : SecondCountableTopology (orbitRel.Quotient K h.sphere) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  have hXS := isLocallySmooth_orthogonalSphere ρ hK hρ
  have hDS1 := dense_isLocallyEuclideanAt_one_orthogonalSphere ρ hK hρ hD k₀ v₀ hk₀
  have hB := mk_mem_manifoldBoundary_iff hK hXS hDS1
  rcases classification_oneManifold_of_compactSpace
      (isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one hK hXS hDS1) with
    ⟨e, he⟩ | ⟨⟨e⟩, h0⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← preimage_manifoldBoundary_of_homeomorph
        (h.coneHomeomorph.trans ((OpenCone.congr e).trans OpenCone.arcHomeomorph)), mem_preimage,
        mem_manifoldBoundary_euclideanHalfSpace]
      change (OpenCone.arcToHalfPlane
        (OpenCone.congr e (h.coneHomeomorph (Quotient.mk _ 0)))).1 0 = 0
      rw [h.coneHomeomorph_mk, OpenCone.congr_mk, nnNorm_zero]
      change (arcConePoint _ 0).1 0 = 0
      rw [arcConePoint_zero, NNReal.coe_zero, zero_mul]
    · obtain ⟨s, hs⟩ := Quotient.exists_rep (e.symm ⟨0, left_mem_Icc.2 zero_le_one⟩)
      refine ⟨s, (hB s).1 ((he _).2 (Or.inl ?_))⟩
      rw [hs, e.apply_symm_apply]
  · refine Or.inr ⟨?_, fun s => not_not.1 fun hs => ?_, ⟨e⟩⟩
    · let E := h.coneHomeomorph.trans ((OpenCone.congr e).trans OpenCone.circleHomeomorph)
      have hloc : IsLocallyEuclideanAt (Quotient.mk _ (0 : EuclideanSpace ℝ (Fin m)) :
          orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) (1 + 1) := by
        simpa using (isLocallyEuclideanAt_euclideanSpace (E (Quotient.mk _ 0))).map
          E.symm.isOpenEmbedding
      exact hloc.notMem_manifoldBoundary
    · have := (hB s).2 hs
      rw [h0] at this
      exact this

/-- **Slices of singular orbits have dimension at least three** (Bredon, *Introduction to Compact
Transformation Groups*, p. 207). Let a compact Lie group `K` act orthogonally on `ℝᵐ` with the
points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ²` dense, and let a principal isotropy
group `H` have infinite index. Then `m ≥ 3`: `dim ℝᵐ/K + dim K/H = m` with `dim ℝᵐ/K ≥ 2` and
`dim K/H ≥ 1`. -/
theorem three_le_of_not_finiteIndex (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      ∀ H : Subgroup K, IsPrincipalIsotropy K (EuclideanSpace ℝ (Fin m)) H → ¬H.FiniteIndex →
        3 ≤ m := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro hD H hH hfin
  have hsum := coveringDim_orbitSpace_add_eq hK
    (isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hK ρ hρ) (n := m)
    isLocallyEuclideanAt_euclideanSpace hH
  have : TopologicalSpace.MetrizableSpace (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have : Nonempty (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) := ⟨Quotient.mk _ 0⟩
  obtain ⟨q, hq⟩ := hD.nonempty
  obtain ⟨b, hb, hbq⟩ := exists_coveringDim_quotient_eq hK hH.isClosed
  have hb1 : 1 ≤ b := by
    by_contra h0
    obtain rfl : b = 0 := by omega
    have := finite_of_forall_isLocallyEuclideanAt_zero hbq
    exact hfin Subgroup.finiteIndex_of_finite_quotient
  rw [hb] at hsum
  have : ((2 + 1 : ℕ) : WithBot ℕ∞) ≤ m := by
    rw [← hsum, Nat.cast_add]
    exact add_le_add hq.le_coveringDim (by exact_mod_cast hb1)
  exact_mod_cast this

/-- **A small ball is a slice at a point with finite orbit** (Bredon, *Introduction to Compact
Transformation Groups*, p. 207). For an orthogonal action of a compact group `K` on `ℝᵐ` and a
vector `v` with finite orbit, a ball `B(v, r)` small compared to the distances between the points
of `K(v)` is a slice at `v`, identified with `ℝᵐ` so that `K_v` acts by the restriction of the
representation. -/
theorem exists_ball_isSlice_orthogonal [IsTopologicalGroup K] (hρ : Continuous ρ)
    {v : EuclideanSpace ℝ (Fin m)} :
    letI := orthogonalMulAction ρ
    (orbit K v).Finite →
      ∃ r > 0, ∃ e : Metric.ball v r ≃ₜ EuclideanSpace ℝ (Fin m),
        IsSlice K v (Metric.ball v r) ∧
        ∀ (k : stabilizer K v) (w : EuclideanSpace ℝ (Fin m)),
          ((e.symm (orthogonalOp (ρ.comp (stabilizer K v).subtype) k w) : Metric.ball v r) :
            EuclideanSpace ℝ (Fin m)) = (k : K) • (e.symm w : EuclideanSpace ℝ (Fin m)) := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro hO
  have hdist := dist_orthogonalMulAction_smul (ρ := ρ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.sdiff (t := {v})).isClosed.isOpen_compl v
    fun h => h.2 rfl
  have hfix : ∀ k : K, dist (k • v) v < ε → k • v = v := fun k hk =>
    not_not.1 fun hne => hball (Metric.mem_ball.2 hk) ⟨mem_orbit v k, hne⟩
  have hr0 : 0 < ε / 2 := by positivity
  have hεr : ε / 2 + ε / 2 = ε := by ring
  refine ⟨ε / 2, hr0, ((ballHomeomorph hr0).trans ((Homeomorph.addLeft v).subtype fun w => by
    simp [Metric.mem_ball, dist_eq_norm])).symm,
    (isSlice_iff (Metric.mem_ball_self hr0)).2 ⟨fun y hy hcl => ?_, Metric.isOpen_ball.smul_left,
      fun k hk w hw => ?_, fun g w hw hgw => ?_⟩, fun k w => ?_⟩
  · obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hy
    have hcl' : dist y v ≤ ε / 2 := Metric.closure_ball_subset_closedBall hcl
    have hgv : g • v = v := hfix g (by
      calc dist (g • v) v ≤ dist (g • v) y + dist y v := dist_triangle _ _ _
        _ = dist v (g⁻¹ • y) + dist y v := by rw [← hdist g⁻¹ (g • v) y, inv_smul_smul]
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (by rw [dist_comm]; exact hg) hcl'
        _ = ε := hεr)
    rw [Metric.mem_ball, ← hdist g⁻¹, inv_smul_eq_iff.2 hgv.symm]
    exact hg
  · rw [Metric.mem_ball, ← mem_stabilizer_iff.1 hk, hdist]
    exact hw
  · refine mem_stabilizer_iff.2 (hfix g ?_)
    calc dist (g • v) v ≤ dist (g • v) (g • w) + dist (g • w) v := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [hdist, dist_comm]
        exact add_lt_add hw hgw
      _ = ε := hεr
  · change v + (ballHomeomorph hr0 (orthogonalOp ρ (k : K) w) : EuclideanSpace ℝ (Fin m)) =
      orthogonalOp ρ (k : K) (v + ballHomeomorph hr0 w)
    rw [coe_ballHomeomorph_map hr0 _ (norm_orthogonalOp_apply ρ (k : K)), map_add]
    congr 1
    exact (mem_stabilizer_iff.1 k.2).symm

end Orthogonal

/-! ### A slice inside a slice -/

section Slice

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **A linear slice inside a linear slice** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary II.4.6, p. 86, for linear slices). Let `S ≅ ℝᵐ` be a linear slice at `x`, with
`K = G_x` acting by `ρ`, and let `B` be a slice at `v` for `K` acting on `ℝᵐ`, identified with
`ℝᵐ'` so that `K_v` acts by `ρ_B`. Then the image of `B` in `S` is a linear slice at the point
`y` of `S` corresponding to `v`, with `G_y = K_v` acting by `ρ_B`; in particular its fixed
subspace is that of `ρ_B`. -/
theorem IsSlice.exists_linearSlice_coe_symm {x : X} {S : Set X} (hS : IsSlice G x S) {m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    ∀ {v : EuclideanSpace ℝ (Fin m)} {B : Set (EuclideanSpace ℝ (Fin m))} {m' : ℕ}
      (ρB : stabilizer (stabilizer G x) v →* Matrix.orthogonalGroup (Fin m') ℝ)
      (eB : B ≃ₜ EuclideanSpace ℝ (Fin m')), IsSlice (stabilizer G x) v B → Continuous ρB →
      (∀ (k : stabilizer (stabilizer G x) v) (w : EuclideanSpace ℝ (Fin m')),
        ((eB.symm (orthogonalOp ρB k w) : B) : EuclideanSpace ℝ (Fin m)) =
          (k : stabilizer G x) • (eB.symm w : EuclideanSpace ℝ (Fin m))) →
      ∃ (S' : Set X) (ρ' : stabilizer G (e.symm v : X) →* Matrix.orthogonalGroup (Fin m') ℝ)
        (e' : S' ≃ₜ EuclideanSpace ℝ (Fin m')), IsSlice G (e.symm v : X) S' ∧ Continuous ρ' ∧
        (∀ (g : stabilizer G (e.symm v : X)) (w : EuclideanSpace ℝ (Fin m')),
          ((e'.symm (orthogonalOp ρ' g w) : S') : X) = (g : G) • (e'.symm w : X)) ∧
        orthogonalFixed ρ' = orthogonalFixed ρB := by
  let _ := orthogonalMulAction ρ
  intro v B m' ρB eB hB hρB heB
  have := compactSpace_stabilizer (G := G) x
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hstab := stabilizer_coe_symm e hS he v
  have hg : ∀ g : stabilizer G (e.symm v : X),
      (g : G) ∈ (stabilizer (stabilizer G x) v).map (stabilizer G x).subtype := fun g => by
    rw [← hstab]
    exact g.2
  have hmem : ∀ g : stabilizer G (e.symm v : X), (g : G) ∈ stabilizer G x := fun g =>
    Subgroup.map_subtype_le _ (hg g)
  have hmemv : ∀ g : stabilizer G (e.symm v : X),
      (⟨g, hmem g⟩ : stabilizer G x) ∈ stabilizer (stabilizer G x) v := fun g =>
    (Subgroup.mem_map_iff_mem (stabilizer G x).subtype_injective).1 (hg g)
  let φ : stabilizer G (e.symm v : X) →* stabilizer (stabilizer G x) v :=
    { toFun := fun g => ⟨⟨g, hmem g⟩, hmemv g⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφc : Continuous φ := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hφs : Surjective φ := fun k => by
    have : ((k : stabilizer G x) : G) ∈ stabilizer G (e.symm v : X) := by
      rw [hstab]
      exact Subgroup.mem_map_of_mem _ k.2
    exact ⟨⟨_, this⟩, rfl⟩
  let T : SubMulAction (stabilizer G x) X :=
    { carrier := S
      smul_mem' := fun k _ hs => hS.smul_mem k.2 hs }
  let eT : EuclideanSpace ℝ (Fin m) ≃ₜ T :=
    { toFun := fun w => ⟨e.symm w, (e.symm w).2⟩
      invFun := fun t => e ⟨t, t.2⟩
      left_inv := fun w => by simp
      right_inv := fun t => Subtype.ext (by simp)
      continuous_toFun := (continuous_subtype_val.comp e.symm.continuous).subtype_mk _
      continuous_invFun := e.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have hT : ∀ (k : stabilizer G x) (w : EuclideanSpace ℝ (Fin m)), eT (k • w) = k • eT w :=
    fun k w => Subtype.ext (he k w)
  have hS' := IsSlice.trans T hS (hB.map eT.isOpenEmbedding hT)
  let j : B → X := fun b => (e.symm b : X)
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp IsEmbedding.subtypeVal)
  have hrange : range j = Subtype.val '' (eT '' B) := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨eT b, ⟨b, b.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  let e' : (Subtype.val '' (eT '' B) : Set X) ≃ₜ EuclideanSpace ℝ (Fin m') :=
    (hj.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.trans eB
  refine ⟨_, ρB.comp φ, e', hS', hρB.comp hφc, fun g w => ?_, ?_⟩
  · change (e.symm (eB.symm (orthogonalOp ρB (φ g) w) : EuclideanSpace ℝ (Fin m)) : X) =
      (g : G) • (e.symm (eB.symm w : EuclideanSpace ℝ (Fin m)) : X)
    rw [heB (φ g) w]
    exact he _ _
  · ext w
    simp only [mem_orthogonalFixed]
    refine ⟨fun h k => ?_, fun h g => h (φ g)⟩
    obtain ⟨g, rfl⟩ := hφs k
    exact h g

end Slice

/-! ### Points of the unit sphere -/

section Sphere

variable {K : Type*} [Group K] {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- A point of the unit sphere whose isotropy group acts trivially on `ℝᵐ` is on a principal
orbit of the sphere. -/
theorem isPrincipalOrbit_sphere_of_forall_smul_eq :
    letI := orthogonalMulAction ρ
    ∀ s : (isLinearIsometricAction_orthogonalMulAction ρ).sphere,
      (∀ k ∈ stabilizer K s, ∀ w : EuclideanSpace ℝ (Fin m), k • w = w) →
        IsPrincipalOrbit K s := by
  let _ := orthogonalMulAction ρ
  intro s hs
  refine ⟨⟨s, rfl⟩, fun y => ⟨1, ?_⟩⟩
  rw [map_conj_one]
  exact fun k hk => Subtype.ext (hs k hk y)

/-- If a point of the unit sphere is fixed by `K` and lies on a principal orbit of the sphere,
then `K` acts trivially on `ℝᵐ`. -/
theorem smul_eq_of_isPrincipalOrbit_sphere :
    letI := orthogonalMulAction ρ
    ∀ s : (isLinearIsometricAction_orthogonalMulAction ρ).sphere, (∀ k : K, k • s = s) →
      IsPrincipalOrbit K s → ∀ (k : K) (w : EuclideanSpace ℝ (Fin m)), k • w = w := by
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro s hs hP k w
  have : Nonempty h.sphere := ⟨s⟩
  obtain ⟨g, hg⟩ := hP.2 (h.sphereProj w)
  rw [show stabilizer K s = ⊤ from eq_top_iff.2 fun k _ => hs k, map_conj_top] at hg
  have hk : k • h.sphereProj w = h.sphereProj w := hg (Subgroup.mem_top k)
  conv_lhs => rw [← h.norm_smul_sphereProj w]
  rw [h.smul_real_smul, ← SubMulAction.val_smul, hk, h.norm_smul_sphereProj]

end Sphere

/-! ### The boundary of the orbit space -/

section OrbitSpace

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

omit [CompactSpace G] [ContinuousSMul G X] [T2Space X] in
/-- **Normalizing a linear slice.** The homeomorphism `e : S ≃ₜ ℝᵐ` of a linear slice may be
replaced, keeping the representation, by one with `e(x) = 0`. -/
theorem IsSlice.exists_homeomorph_zero {x : X} {S : Set X} (hS : IsSlice G x S) {m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} {e₀ : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he₀ : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e₀.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e₀.symm v : X)) :
    ∃ e : S ≃ₜ EuclideanSpace ℝ (Fin m),
      (∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
        ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) ∧
      e ⟨x, hS.mem⟩ = 0 := by
  set v₀ := e₀ ⟨x, hS.mem⟩
  have hfix := IsLinearSlice.orthogonalOp_apply_self he₀ hS.mem
  refine ⟨e₀.trans (Homeomorph.addRight (-v₀)), fun k v => ?_, by simp [v₀]⟩
  change ((e₀.symm (orthogonalOp ρ k v + -(-v₀)) : S) : X) =
    (k : G) • (e₀.symm (v + -(-v₀)) : X)
  have hf : orthogonalOp ρ k v₀ = v₀ := hfix k
  rw [neg_neg]
  conv_lhs => rw [← hf, ← map_add, he₀]

variable [IsTopologicalGroup G]

omit [CompactSpace G] [T2Space X] in
/-- **The orbit space near a normalized linear slice.** For a linear slice `S ≅ ℝᵐ` at `x` with
`x ↦ 0`, `G(x)` is a boundary point of `X/G` iff `K(0)` is a boundary point of `ℝᵐ/K`,
`K = G_x`, and the density of the points with a neighbourhood homeomorphic to `ℝ²` passes from
`X/G` to `ℝᵐ/K`. -/
theorem IsSlice.dense_and_mk_mem_manifoldBoundary_iff {x : X} {S : Set X} (hS : IsSlice G x S)
    {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X))
    (hx : e ⟨x, hS.mem⟩ = 0)
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 2}) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin m)) |
        IsLocallyEuclideanAt q 2} ∧
      (Quotient.mk (orbitRel G X) x ∈ manifoldBoundary (orbitRel.Quotient G X) 1 ↔
        Quotient.mk _ 0 ∈
          manifoldBoundary (orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin m))) 1) := by
  let _ := orthogonalMulAction ρ
  obtain ⟨f, hf, hfs⟩ := hS.exists_isOpenEmbedding_orbitSpace e he
  have hfx : f (Quotient.mk _ 0) = Quotient.mk _ x := by
    rw [← hx]
    exact hfs ⟨x, hS.mem⟩
  refine ⟨dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf, ?_⟩
  rw [← hfx, mem_manifoldBoundary_iff_of_isOpenEmbedding hf]

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
  [PreconnectedSpace (orbitRel.Quotient G X)]
  (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 2})
include hG hX hD

/-- **Nonsingular orbits in codimension two.** In the setting of
`TopComb.manifoldBoundary_eq_codimTwo`, let `G(x)` be nonsingular with a linear slice `ℝᵐ`.
Then `K = G_x` acts on `ℝᵐ` through a finite group, so every orbit of `K` on `ℝᵐ` is finite, and
`m = 2`: at a principal point the orbit space `ℝᵐ/K` is locally `ℝᵐ`. -/
theorem eq_two_of_not_isSingularOrbit {x : X} (hns : ¬IsSingularOrbit G x) {S : Set X}
    (hS : IsSlice G x S) {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)} (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    letI := orthogonalMulAction ρ
    m = 2 ∧ ∀ v : EuclideanSpace ℝ (Fin m), (orbit (stabilizer G x) v).Finite := by
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨H, hH, hHd⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  obtain ⟨-, hsing, hfin⟩ := isPrincipalIsotropy_slice ρ e hG hX hS hρ he H hH
  have hfi := hsing.1 hns
  obtain ⟨-, hker⟩ := hfin hfi
  have hfinorb : ∀ v : EuclideanSpace ℝ (Fin m), (orbit (stabilizer G x) v).Finite := fun v => by
    have : (stabilizer (stabilizer G x) v).FiniteIndex :=
      Subgroup.finiteIndex_of_le fun k hk => (hker k).1 hk v
    have : Finite (stabilizer G x ⧸ stabilizer (stabilizer G x) v) :=
      Subgroup.finiteIndex_iff_finite_quotient.1 this
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ (orbitEquivQuotientStabilizer _ v).symm)
  obtain ⟨w, hw⟩ := hHd.nonempty
  obtain ⟨r, -, eB, hB, heB⟩ := exists_ball_isSlice_orthogonal ρ hρ (hfinorb w)
  have hloc := isLocallyEuclideanAt_mk_of_isPrincipalOrbit
    ((isPrincipalOrbit_iff_mem_pointsOfType hH).2 hw)
    ⟨hB, ρ.comp (stabilizer (stabilizer G x) w).subtype, eB,
      hρ.comp continuous_subtype_val, heB⟩
  obtain ⟨f, hf, -⟩ := hS.exists_isOpenEmbedding_orbitSpace e he
  obtain ⟨q, hqm, hq2⟩ := (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf).inter_open_nonempty
    _ (isOpen_setOf_isLocallyEuclideanAt m) ⟨_, hloc⟩
  exact ⟨hqm.eq hq2, hfinorb⟩

omit [PreconnectedSpace (orbitRel.Quotient G X)] in
/-- **The orbit space in codimension two is a `2`-manifold with boundary** (Bredon,
*Introduction to Compact Transformation Groups*, Lemma IV.4.1, p. 186): near `G(x)` it is the
orbit space `ℝᵐ/G_x` of a linear slice. -/
theorem isManifoldWithBoundaryOfDim_orbitSpace_codimTwo :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G X) 1 := by
  refine isManifoldWithBoundaryOfDim_of_forall_exists_isOpen fun q => ?_
  induction q using Quotient.inductionOn with | h x => ?_
  obtain ⟨m, ρ, hρ, f, hf, hx⟩ := hX.exists_isOpenEmbedding_orbitSpace x
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hM := isManifoldWithBoundaryOfDim_orthogonal_one ρ (isFiniteDimRealLieGroup_stabilizer hG x)
    hρ (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf)
  exact ⟨range f, hf.isOpen_range, hx,
    (isManifoldWithBoundaryOfDim_congr hf.isEmbedding.toHomeomorph).1 hM⟩

/-- **Principal orbits are interior points** in codimension two (Bredon, *Introduction to
Compact Transformation Groups*, p. 207): the slice representation is trivial and `X/G` is locally
the plane. -/
theorem mk_notMem_manifoldBoundary_of_isPrincipalOrbit {x : X} (hx : IsPrincipalOrbit G x) :
    Quotient.mk (orbitRel G X) x ∉ manifoldBoundary (orbitRel.Quotient G X) 1 := by
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  obtain ⟨hDK, hiff⟩ := hS.1.dense_and_mk_mem_manifoldBoundary_iff he hx0 hD
  rw [hiff]
  exact mk_zero_notMem_manifoldBoundary_of_trivial ρ hDK
    ((isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS.1 hρ he).1 hx)

/-- **Singular orbits are boundary points** in codimension two (Bredon, *Introduction to Compact
Transformation Groups*, p. 207). For a singular orbit `G(x)` the unit sphere `S` of the slice has
dimension at least `2`, so `S/K` is not a circle and `G(x)` lies on the boundary of `X/G`. -/
theorem mk_mem_manifoldBoundary_of_isSingularOrbit {x : X} (hx : IsSingularOrbit G x) :
    Quotient.mk (orbitRel G X) x ∈ manifoldBoundary (orbitRel.Quotient G X) 1 := by
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  obtain ⟨hDK, hiff⟩ := hS.1.dense_and_mk_mem_manifoldBoundary_iff he hx0 hD
  rw [hiff]
  have hnp : ¬IsPrincipalOrbit G x := by
    obtain ⟨H, hH, -⟩ := id hx
    rcases hH.trichotomy hG x with h | h | h
    · exact absurd hx h.2.2
    · exact h.1
    · exact h.1
  rw [isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS.1 hρ he] at hnp
  push Not at hnp
  obtain ⟨k, v, hkv⟩ := hnp
  rcases orthogonal_codimTwo_cases ρ hK hρ hDK k v hkv with ⟨h, -⟩ | ⟨-, -, ⟨φ⟩⟩
  · exact h
  · obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
    have hfin : ¬H.FiniteIndex := fun hf =>
      (isPrincipalIsotropy_slice ρ e hG hX hS.1 hρ he H hH).2.1.2 hf hx
    exact ((isEmpty_sphere_quotient_homeomorph_circle ρ hρ
      (three_le_of_not_finiteIndex ρ hK hρ hDK H hH hfin)).false φ).elim

/-- **Special exceptional orbits are boundary points** in codimension two (Bredon, *Introduction
to Compact Transformation Groups*, p. 207). At a special exceptional orbit the fixed set of
`K = G_x` in the slice `ℝ²` is a line, whose unit vectors are not on principal orbits of the
unit circle, so `S/K` is an arc. -/
theorem mk_mem_manifoldBoundary_of_isSpecialExceptionalOrbit {x : X}
    (hx : IsSpecialExceptionalOrbit G x) :
    Quotient.mk (orbitRel G X) x ∈ manifoldBoundary (orbitRel.Quotient G X) 1 := by
  obtain ⟨hxE, S, m, ρ, e₀, hS, hρ, he₀, hdim⟩ := hx
  obtain ⟨e, he, hx0⟩ := hS.exists_homeomorph_zero he₀
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  obtain ⟨hDK, hiff⟩ := hS.dense_and_mk_mem_manifoldBoundary_iff he hx0 hD
  rw [hiff]
  have hns : ¬IsSingularOrbit G x := by
    obtain ⟨-, H, hH, -⟩ := id hxE
    rcases hH.trichotomy hG x with h | h | h
    · exact h.2.2
    · exact h.2.2
    · exact absurd hxE h.2.1
  obtain ⟨hm2, -⟩ := eq_two_of_not_isSingularOrbit hG hX hD hns hS hρ he
  have hnp := hxE.1
  rw [isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS hρ he] at hnp
  push Not at hnp
  obtain ⟨k, v, hkv⟩ := hnp
  rcases orthogonal_codimTwo_cases ρ hK hρ hDK k v hkv with ⟨hb, -⟩ | ⟨-, hall, -⟩
  · exact hb
  · exfalso
    have hne : orthogonalFixed ρ ≠ ⊥ := fun hb => by
      rw [hb, finrank_bot] at hdim
      omega
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hus : ∀ k : stabilizer G x, k • (⟨_, h.inv_norm_smul_mem_sphere hu0⟩ : h.sphere) =
        ⟨_, h.inv_norm_smul_mem_sphere hu0⟩ := fun k => Subtype.ext (by
      rw [SubMulAction.val_smul, h.smul_real_smul]
      exact congrArg _ (mem_orthogonalFixed.1 hu k))
    exact hkv (smul_eq_of_isPrincipalOrbit_sphere ρ _ hus (hall _) k v)

/-- **Exceptional boundary points are limits of special exceptional orbits** (Bredon,
*Introduction to Compact Transformation Groups*, p. 207). If `G(x)` is exceptional and a boundary
point of `X/G`, some point `s` of the unit circle `S` of the slice `ℝ²` is not on a principal
orbit of `S`; then `G(ts)` is special exceptional for `t > 0` (a slice at `ts` is a small disk on
which `G_{ts} = K_s` acts as a reflection), and `G(ts) → G(x)` as `t → 0`. -/
theorem mk_mem_closure_of_isExceptionalOrbit {x : X} (hx : IsExceptionalOrbit G x)
    (hb : Quotient.mk (orbitRel G X) x ∈ manifoldBoundary (orbitRel.Quotient G X) 1) :
    Quotient.mk (orbitRel G X) x ∈
      closure (Quotient.mk (orbitRel G X) '' {y | IsSpecialExceptionalOrbit G y}) := by
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨hDK, hiff⟩ := hS.1.dense_and_mk_mem_manifoldBoundary_iff he hx0 hD
  rw [hiff] at hb
  have hns : ¬IsSingularOrbit G x := by
    obtain ⟨-, H, hH, -⟩ := id hx
    rcases hH.trichotomy hG x with h | h | h
    · exact h.2.2
    · exact h.2.2
    · exact absurd hx h.2.1
  obtain ⟨hm2, hfinorb⟩ := eq_two_of_not_isSingularOrbit hG hX hD hns hS.1 hρ he
  have hnp := hx.1
  rw [isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS.1 hρ he] at hnp
  push Not at hnp
  obtain ⟨k, v, hkv⟩ := hnp
  obtain ⟨s, hs⟩ : ∃ s : h.sphere, ¬IsPrincipalOrbit (stabilizer G x) s := by
    rcases orthogonal_codimTwo_cases ρ hK hρ hDK k v hkv with ⟨-, hs⟩ | ⟨hnb, -⟩
    · exact hs
    · exact absurd hb hnb
  obtain ⟨k₁, hk₁, w₁, hw₁⟩ : ∃ k₁ ∈ stabilizer (stabilizer G x) s,
      ∃ w₁ : EuclideanSpace ℝ (Fin m), k₁ • w₁ ≠ w₁ := by
    by_contra hc
    push Not at hc
    exact hs (isPrincipalOrbit_sphere_of_forall_smul_eq ρ s hc)
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  obtain ⟨-, hsing, hfin⟩ := isPrincipalIsotropy_slice ρ e hG hX hS.1 hρ he H hH
  have hfi := hsing.1 hns
  obtain ⟨-, hker⟩ := hfin hfi
  have hSE : ∀ t : ℝ, 0 < t → IsSpecialExceptionalOrbit G (e.symm (t • (s : _)) : X) := by
    intro t ht
    set v := t • (s : EuclideanSpace ℝ (Fin m)) with hvdef
    have hv0 : v ≠ 0 := smul_ne_zero ht.ne' fun h0 => by
      simpa [h0] using h.norm_coe_sphere s
    have hk₁v : k₁ ∈ stabilizer (stabilizer G x) v := by
      rw [mem_stabilizer_iff, hvdef, h.smul_real_smul]
      exact congrArg _ (congrArg Subtype.val (mem_stabilizer_iff.1 hk₁))
    have hle : H ≤ stabilizer (stabilizer G x) v := fun k hk => (hker k).1 hk v
    have hE : IsExceptionalOrbit G (e.symm v : X) := by
      rw [← isExceptionalOrbit_coe_symm_iff ρ e hG hX hS.1 hρ he v,
        isExceptionalOrbit_iff hK hH hle]
      refine ⟨fun hP => ?_, inferInstance⟩
      rw [isPrincipalOrbit_iff_eq hH hle] at hP
      rw [← hP] at hk₁v
      exact hw₁ ((hker k₁).1 hk₁v w₁)
    obtain ⟨r, -, eB, hBsl, heB⟩ := exists_ball_isSlice_orthogonal ρ hρ (hfinorb v)
    obtain ⟨S', ρ', e', hS', hρ', he', hfix⟩ := hS.1.exists_linearSlice_coe_symm hρ he
      (ρ.comp (stabilizer (stabilizer G x) v).subtype) eB hBsl (hρ.comp continuous_subtype_val)
      heB
    refine ⟨hE, S', m, ρ', e', hS', hρ', he', ?_⟩
    rw [hfix]
    have h1 : 0 < finrank ℝ (orthogonalFixed (ρ.comp (stabilizer (stabilizer G x) v).subtype)) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, mem_orthogonalFixed.2 fun k =>
        mem_stabilizer_iff.1 k.2⟩, fun h0 => hv0 (congrArg Subtype.val h0)⟩
    have h2 : finrank ℝ (orthogonalFixed (ρ.comp (stabilizer (stabilizer G x) v).subtype)) < m := by
      refine (Submodule.finrank_lt fun htop => hw₁ ?_).trans_eq
        finrank_euclideanSpace_fin
      have := mem_orthogonalFixed.1 (htop ▸ Submodule.mem_top (x := w₁)) ⟨k₁, hk₁v⟩
      exact this
    omega
  have hc : Continuous fun t : ℝ =>
      Quotient.mk (orbitRel G X) (e.symm (t • (s : EuclideanSpace ℝ (Fin m))) : X) :=
    continuous_quotient_mk'.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_id.smul continuous_const)))
  have h0 : Quotient.mk (orbitRel G X)
      (e.symm ((0 : ℝ) • (s : EuclideanSpace ℝ (Fin m))) : X) = Quotient.mk _ x := by
    rw [zero_smul, ← hx0, e.symm_apply_apply]
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at ht
  exact mem_closure_of_tendsto ht
    (eventually_nhdsWithin_of_forall fun t ht => ⟨_, hSE t ht, rfl⟩)

/-- **Proposition IV.8.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 207). Let
a compact Lie group `G` act locally smoothly on a Hausdorff space `X` with preconnected orbit
space, and let the points of `X/G` with a neighbourhood homeomorphic to `ℝ²` be dense
(`d = n - 2`). Then the boundary of the `2`-manifold `X/G` consists exactly of `B* ∪ cl(SE*)`:
the images of the singular orbits and the closure of the image of the special exceptional
orbits. -/
theorem manifoldBoundary_eq_codimTwo :
    manifoldBoundary (orbitRel.Quotient G X) 1 =
      Quotient.mk (orbitRel G X) '' {x | IsSingularOrbit G x} ∪
        closure (Quotient.mk (orbitRel G X) '' {x | IsSpecialExceptionalOrbit G x}) := by
  have hM := isManifoldWithBoundaryOfDim_orbitSpace_codimTwo hG hX hD
  refine Subset.antisymm (fun q hq => ?_) (union_subset ?_ (closure_minimal ?_
    (isClosed_manifoldBoundary hM)))
  · induction q using Quotient.inductionOn with | h x => ?_
    have : Nonempty X := ⟨x⟩
    obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hX
    rcases hH.trichotomy hG x with ⟨hP, -, -⟩ | ⟨-, hE, -⟩ | ⟨-, -, hB⟩
    · exact absurd hq (mk_notMem_manifoldBoundary_of_isPrincipalOrbit hG hX hD hP)
    · exact Or.inr (mk_mem_closure_of_isExceptionalOrbit hG hX hD hE hq)
    · exact Or.inl ⟨x, hB, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mk_mem_manifoldBoundary_of_isSingularOrbit hG hX hD hx
  · rintro _ ⟨x, hx, rfl⟩
    exact mk_mem_manifoldBoundary_of_isSpecialExceptionalOrbit hG hX hD hx

end OrbitSpace

end TopComb
