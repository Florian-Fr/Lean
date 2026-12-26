module

public import TopComb.NonpositiveCurvatureGroups.Asphericity
public import TopComb.HadamardSpaces.DistanceFunctions

/-!
# Geodesics in homotopy classes of paths

Let `X` be a complete length space of nonpositive curvature with finite distances. In every homotopy
class of paths from `p` to `q` there is exactly one geodesic, parametrized on `[0, 1]` with constant
speed (`existsUnique_isConstSpeedGeodesicOn`), and it is the shortest path of the class
(`eVariationOn_le_of_isConstSpeedGeodesicOn`). For `p = q` this is the statement that every element
of the fundamental group contains exactly one geodesic loop. The space need not be locally compact.

The proof takes the shortest path in the universal covering, which is a CAT(0) space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Corollary 9.2.8.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces TopComb.MetricCoverings
open TopComb.HadamardSpaces
open scoped unitInterval

namespace TopComb.NonpositiveCurvatureGroups

/-- **Geodesics of constant speed and local isometries**: a continuous curve is a geodesic of speed
`c` if and only if its image under a local isometry is one. -/
theorem isConstSpeedGeodesicOn_comp_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    (hf : IsLocalIsometry f) {γ : ℝ → X} {s : Set ℝ} {c : ℝ} (hγ : ContinuousOn γ s) :
    IsConstSpeedGeodesicOn c (f ∘ γ) s ↔ IsConstSpeedGeodesicOn c γ s := by
  refine forall₂_congr fun t ht => ?_
  obtain ⟨U, hU, -, h⟩ := hf (γ t)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ t ht).preimage_mem_nhdsWithin hU)
  rw [Real.ball_eq_Ioo] at h1
  have key {δ : ℝ} (hδ : δ ≤ ε) {u v : ℝ} (hu : u ∈ s ∩ Ioo (t - δ) (t + δ))
      (hv : v ∈ s ∩ Ioo (t - δ) (t + δ)) : dist (f (γ u)) (f (γ v)) = dist (γ u) (γ v) := by
    have hs : Ioo (t - δ) (t + δ) ⊆ Ioo (t - ε) (t + ε) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    rw [dist_edist, dist_edist, h _ (h1 ⟨hs hu.2, hu.1⟩) _ (h1 ⟨hs hv.2, hv.1⟩)]
  have hs {δ : ℝ} : s ∩ Ioo (t - min ε δ) (t + min ε δ) ⊆ s ∩ Ioo (t - δ) (t + δ) :=
    inter_subset_inter_right _ (Ioo_subset_Ioo (by linarith [min_le_right ε δ])
      (by linarith [min_le_right ε δ]))
  constructor <;> rintro ⟨δ, hδ, h2⟩ <;> refine ⟨min ε δ, lt_min hε hδ, fun u hu v hv => ?_⟩
  · rw [← key (min_le_left _ _) hu hv]
    exact h2 u (hs hu) v (hs hv)
  · exact (key (min_le_left _ _) hu hv).trans (h2 u (hs hu) v (hs hv))

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompleteSpace X] {κ : ℝ} {p q : X}

/-- A geodesic from `p` to `q` lifts to the geodesic segment of the universal covering that joins
the base point with the point given by its class. -/
private theorem exists_lift [SemilocallySimplyConnectedSpace X] (hκ : κ ≤ 0) [CurvatureLE κ X]
    {γ : Path p q} {c : ℝ} (hγ : IsConstSpeedGeodesicOn c γ.extend (Icc 0 1)) :
    ∃ Γ : Path (⟨p, .refl p⟩ : UniversalCover p) ⟨q, .mk γ⟩, (∀ t, (Γ t).proj = γ t) ∧
      IsGeodesicSegment Γ.extend ⟨p, .refl p⟩ ⟨q, .mk γ⟩ := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have := isCATZeroSpace_universalCover hκ p
  obtain ⟨Γ, hΓ⟩ := exists_path_map_proj_eq (⟨p, .refl p⟩ : UniversalCover p) γ
  have hend : (⟨q, (Path.Homotopic.Quotient.refl p).trans (.mk γ)⟩ : UniversalCover p) =
      ⟨q, .mk γ⟩ := by rw [Path.Homotopic.Quotient.refl_trans]
  refine ⟨Γ.cast rfl hend.symm, hΓ, ?_⟩
  have h1 : UniversalCover.proj ∘ Γ.extend = γ.extend := funext fun t => hΓ _
  have h2 : IsConstSpeedGeodesicOn c Γ.extend (Icc 0 1) :=
    (isConstSpeedGeodesicOn_comp_iff (isLocalIsometry_proj p)
      Γ.continuous_extend.continuousOn).1 (h1 ▸ hγ)
  have h3 := isGeodesicSegment_of_dist_eq ordConnected_Icc
    (dist_eq_of_isConstSpeedGeodesicOn ordConnected_Icc h2)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [hend] using h3

/-- **Every homotopy class of paths contains exactly one geodesic** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Corollary 9.2.8). Let `X` be a complete length space of
nonpositive curvature, and let `u` be a homotopy class of paths from `p` to `q`. There is a unique
path in `u` that is a geodesic of constant speed on `[0, 1]`. -/
theorem existsUnique_isConstSpeedGeodesicOn (hκ : κ ≤ 0) [CurvatureLE κ X]
    (u : Path.Homotopic.Quotient p q) :
    ∃! γ : Path p q, .mk γ = u ∧ ∃ c, IsConstSpeedGeodesicOn c γ.extend (Icc 0 1) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have := isCATZeroSpace_universalCover hκ p
  have : IsCATSpace 0 (UniversalCover p) := isCATSpace_zero_iff.2 this
  obtain ⟨τ, hτ⟩ := IsGeodesicSpace.exists_isGeodesicSegment
    (⟨p, .refl p⟩ : UniversalCover p) ⟨q, u⟩
  let Γ : Path (⟨p, .refl p⟩ : UniversalCover p) ⟨q, u⟩ := ⟨⟨fun t => τ t,
    hτ.continuousOn.comp_continuous continuous_subtype_val fun t => t.2⟩, hτ.source, hτ.target⟩
  refine ⟨Γ.map (UniversalCover.continuous_proj p), ⟨?_, dist (⟨p, .refl p⟩ : UniversalCover p)
    ⟨q, u⟩, ?_⟩, ?_⟩
  · have h := mk_eq_mk_iff.1 (mk_trans_map_proj Γ)
    rwa [Path.Homotopic.Quotient.refl_trans] at h
  · have h1 : IsGeodesicSegment Γ.extend ⟨p, .refl p⟩ ⟨q, u⟩ := hτ.congr fun t ht =>
      Γ.extend_apply ht
    exact (isConstSpeedGeodesicOn_comp_iff (isLocalIsometry_proj p)
      Γ.continuous_extend.continuousOn).2 h1.isConstSpeedGeodesicOn
  · rintro γ ⟨rfl, c, hγ⟩
    obtain ⟨Γ', h1, h2⟩ := exists_lift hκ hγ
    ext t
    have h3 := IsCATSpace.eqOn_of_isGeodesicSegment (κ := 0) h2 hτ
      (by rw [Real.sqrt_zero, zero_mul]; exact Real.pi_pos) t.2
    rw [Γ'.extend_apply t.2] at h3
    exact (h1 t).symm.trans (congrArg UniversalCover.proj h3)

/-- **Geodesics are shortest in their homotopy classes** if `X` is a complete length space of
nonpositive curvature. -/
theorem eVariationOn_le_of_isConstSpeedGeodesicOn (hκ : κ ≤ 0) [CurvatureLE κ X] {γ δ : Path p q}
    {c : ℝ} (hγ : IsConstSpeedGeodesicOn c γ.extend (Icc 0 1)) (h : γ.Homotopic δ) :
    eVariationOn γ univ ≤ eVariationOn δ univ := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  obtain ⟨Γ, h1, h2⟩ := exists_lift hκ hγ
  have h3 := edist_mk_trans_le (⟨p, .refl p⟩ : UniversalCover p) δ
  rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.eq.2 h, ← h2.eVariationOn_eq,
    Γ.eVariationOn_extend, ← eVariationOn_path_proj, funext h1] at h3
  exact h3

end TopComb.NonpositiveCurvatureGroups
