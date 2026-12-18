module

public import TopComb.TransformationGroups.MappingCylinderAction
public import TopComb.TransformationGroups.TwistedProduct
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.OrthogonalAction
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Disk bundles `G ×_K D` as mapping cylinders

Let `K ⊆ G` act linearly and isometrically on a real normed space `V`, transitively on the unit
sphere, and let `H` be the isotropy group in `K` of a unit vector `v`. Then the disk bundle
`G ×_K D` over `G ⧸ K`, `D` the closed unit disk of `V`, is the mapping cylinder of the canonical
map `G ⧸ H → G ⧸ K`: the map `[t, g H] ↦ [g, (1 - t) v]` is an equivariant homeomorphism. This is
the remark after Theorem IV.8.1 of Bredon, *Introduction to Compact Transformation Groups*
(p. 206).

* `TopComb.closedBallSubMulAction`: a closed ball about the origin as an invariant set, for
  instance for an orthogonal action (`TopComb.norm_orthogonalMulAction_smul`);
* `TopComb.TwistedProduct.t2Space`: `G ×_K A` is Hausdorff for a closed subgroup `K` of a compact
  Hausdorff group and a Hausdorff `K`-space `A`;
* `TopComb.exists_equivariantHomeomorph_mappingCylinder_twistedProduct`: the remark.
-/

@[expose] public section

open Set MulAction Topology unitInterval TauCeti TauCeti.MappingCylinder

namespace TopComb

section Ball

variable {K V : Type*} [Group K] [SeminormedAddCommGroup V] [MulAction K V]

/-- The closed ball of radius `r` about the origin, as an invariant set of an isometric action
fixing the origin. -/
def closedBallSubMulAction (hnorm : ∀ (k : K) (w : V), ‖k • w‖ = ‖w‖) (r : ℝ) :
    SubMulAction K V where
  carrier := Metric.closedBall 0 r
  smul_mem' k w hw := by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rwa [hnorm]

theorem mem_closedBallSubMulAction {hnorm : ∀ (k : K) (w : V), ‖k • w‖ = ‖w‖} {r : ℝ} {w : V} :
    w ∈ closedBallSubMulAction hnorm r ↔ ‖w‖ ≤ r :=
  mem_closedBall_zero_iff

/-- An orthogonal action preserves norms. -/
theorem norm_orthogonalMulAction_smul {n : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) :
    letI := orthogonalMulAction ρ
    ∀ (k : K) (w : EuclideanSpace ℝ (Fin n)), ‖k • w‖ = ‖w‖ := fun k w =>
  ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ k) w

/-- An orthogonal action is linear. -/
theorem orthogonalMulAction_smul_smul {n : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) :
    letI := orthogonalMulAction ρ
    ∀ (k : K) (c : ℝ) (w : EuclideanSpace ℝ (Fin n)), k • (c • w) = c • (k • w) := fun k c w =>
  (orthogonalOp ρ k).map_smul c w

end Ball

namespace TwistedProduct

/-- `G ×_K A` is Hausdorff for a closed subgroup `K` of a compact Hausdorff group `G` and a
Hausdorff `K`-space `A`: it is the orbit space of the compact group `K` acting on `G × A`. -/
theorem t2Space {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {K : Subgroup G} (hK : IsClosed (K : Set G)) (A : Type*)
    [TopologicalSpace A] [T2Space A] [MulAction K A] [ContinuousSMul K A] :
    T2Space (TwistedProduct K A) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  exact t2Space_orbitRel_quotient (G := K) (X := G × A)

end TwistedProduct

section Remark

variable {G : Type*} [Group G] {H K : Subgroup G} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MulAction K V]
  (hnorm : ∀ (k : K) (w : V), ‖k • w‖ = ‖w‖) {v : V}

/-- The point `(1 - t) v` of the unit disk, for a unit vector `v`. -/
def diskRay (hnorm : ∀ (k : K) (w : V), ‖k • w‖ = ‖w‖) (hv : ‖v‖ = 1) (t : I) :
    closedBallSubMulAction hnorm 1 :=
  ⟨(1 - (t : ℝ)) • v, by
    rw [mem_closedBallSubMulAction, norm_smul, hv, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 t.2.2)]
    linarith [t.2.1]⟩

@[simp]
theorem coe_diskRay (hv : ‖v‖ = 1) (t : I) :
    (diskRay hnorm hv t : V) = (1 - (t : ℝ)) • v :=
  rfl

/-- The origin, as a point of the unit disk. -/
def diskCenter (hnorm : ∀ (k : K) (w : V), ‖k • w‖ = ‖w‖) : closedBallSubMulAction hnorm 1 :=
  ⟨0, by rw [mem_closedBallSubMulAction, norm_zero]; exact zero_le_one⟩

omit [NormedSpace ℝ V] in
@[simp]
theorem coe_diskCenter : (diskCenter hnorm : V) = 0 :=
  rfl

variable (hlin : ∀ (k : K) (c : ℝ) (w : V), k • (c • w) = c • (k • w)) (hHK : H ≤ K)
  (hv : ‖v‖ = 1) (hH : ∀ k : K, k • v = v ↔ (k : G) ∈ H)

include hlin hH in
theorem smul_diskRay (t : I) (k : K) (hk : (k : G) ∈ H) :
    k • diskRay hnorm hv t = diskRay hnorm hv t := by
  apply Subtype.ext
  change k • ((1 - (t : ℝ)) • v) = (1 - (t : ℝ)) • v
  rw [hlin, (hH k).2 hk]

include hlin in
theorem smul_diskCenter (k : K) : k • diskCenter hnorm = diskCenter hnorm := by
  apply Subtype.ext
  change k • (0 : V) = 0
  simpa using hlin k 0 0

include hlin hH hHK in
/-- The map `(t, g H) ↦ [g, (1 - t) v]` from the cylinder `I × G ⧸ H` to `G ×_K D`. -/
noncomputable def diskCylinderMap : I × G ⧸ H → TwistedProduct K (closedBallSubMulAction hnorm 1) :=
  fun p => Quotient.liftOn' p.2 (fun g => TwistedProduct.mk g (diskRay hnorm hv p.1))
    fun g g' hgg' => by
      rw [QuotientGroup.leftRel_apply] at hgg'
      have hg' : g' = g * ((⟨g⁻¹ * g', hHK hgg'⟩ : K) : G) := by simp
      change TwistedProduct.mk g _ = TwistedProduct.mk g' _
      rw [hg', TwistedProduct.mk_mul_smul, smul_diskRay hnorm hlin hv hH _ _ hgg']

theorem diskCylinderMap_mk (t : I) (g : G) :
    diskCylinderMap hnorm hlin hHK hv hH (t, (g : G ⧸ H)) =
      TwistedProduct.mk g (diskRay hnorm hv t) :=
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

include hlin hH hHK in
theorem continuous_diskCylinderMap [ContinuousSMul K V] :
    Continuous (diskCylinderMap hnorm hlin hHK hv hH) := by
  have hq : IsQuotientMap (Prod.map id ((↑) : G → G ⧸ H) : I × G → I × G ⧸ H) :=
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  rw [hq.continuous_iff]
  change Continuous fun p : I × G => TwistedProduct.mk' (p.2, diskRay hnorm hv p.1)
  refine TwistedProduct.continuous_mk'.comp (continuous_snd.prodMk ?_)
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    continuous_const).subtype_mk _)

include hlin in
/-- The map `g K ↦ [g, 0]` from `G ⧸ K` to `G ×_K D`. -/
noncomputable def diskBaseMap : G ⧸ K → TwistedProduct K (closedBallSubMulAction hnorm 1) :=
  fun q => Quotient.liftOn' q (fun g => TwistedProduct.mk g (diskCenter hnorm))
    fun g g' hgg' => by
      rw [QuotientGroup.leftRel_apply] at hgg'
      have hg' : g' = g * ((⟨g⁻¹ * g', hgg'⟩ : K) : G) := by simp
      change TwistedProduct.mk g _ = TwistedProduct.mk g' _
      rw [hg', TwistedProduct.mk_mul_smul, smul_diskCenter hnorm hlin]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem diskBaseMap_mk (g : G) :
    diskBaseMap hnorm hlin (g : G ⧸ K) = TwistedProduct.mk g (diskCenter hnorm) :=
  rfl

theorem continuous_diskBaseMap [ContinuousSMul K V] :
    Continuous (diskBaseMap hnorm hlin) := by
  rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff]
  change Continuous fun g : G => TwistedProduct.mk' (g, diskCenter hnorm)
  exact TwistedProduct.continuous_mk'.comp (continuous_id.prodMk continuous_const)

/-- The map `[t, g H] ↦ [g, (1 - t) v]` from the mapping cylinder of `G ⧸ H → G ⧸ K` to
`G ×_K D`, `D` the closed unit disk. -/
noncomputable def diskCylinderEquivMap [ContinuousSMul K V] :
    C(TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap,
      TwistedProduct K (closedBallSubMulAction hnorm 1)) :=
  lift ⟨diskCylinderMap hnorm hlin hHK hv hH, continuous_diskCylinderMap hnorm hlin hHK hv hH⟩
    ⟨diskBaseMap hnorm hlin, continuous_diskBaseMap hnorm hlin⟩ fun q => by
      induction q using QuotientGroup.induction_on with
      | H g =>
        change TwistedProduct.mk g (diskRay hnorm hv 1) = TwistedProduct.mk g (diskCenter hnorm)
        congr 1
        apply Subtype.ext
        simp

@[simp]
theorem diskCylinderEquivMap_mkCyl [ContinuousSMul K V] (t : I) (g : G) :
    diskCylinderEquivMap hnorm hlin hHK hv hH (mkCyl (cosetProjection hHK).toContinuousMap
      (t, (g : G ⧸ H))) = TwistedProduct.mk g (diskRay hnorm hv t) :=
  lift_mkCyl _ _

@[simp]
theorem diskCylinderEquivMap_mkBase [ContinuousSMul K V] (g : G) :
    diskCylinderEquivMap hnorm hlin hHK hv hH (mkBase (cosetProjection hHK).toContinuousMap
      (g : G ⧸ K)) = TwistedProduct.mk g (diskCenter hnorm) :=
  lift_mkBase _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem diskRay_one : diskRay hnorm hv 1 = diskCenter hnorm :=
  Subtype.ext (by simp)

include hnorm hlin hv in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem eq_of_diskRay_eq_smul {s t : I} {k : K}
    (h : (1 - (t : ℝ)) • v = k • ((1 - (s : ℝ)) • v)) : t = s := by
  have hn := congrArg norm h
  rw [hlin, norm_smul, norm_smul, hnorm, hv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 t.2.2), abs_of_nonneg (sub_nonneg.2 s.2.2)] at hn
  exact Subtype.ext (by linarith)

theorem eq_mkCyl_of_diskCylinderEquivMap_eq [ContinuousSMul K V]
    {m : TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap} {s : I} {g : G}
    (hm : diskCylinderEquivMap hnorm hlin hHK hv hH m = TwistedProduct.mk g (diskRay hnorm hv s)) :
    m = mkCyl (cosetProjection hHK).toContinuousMap (s, (g : G ⧸ H)) := by
  obtain ⟨t, g', rfl⟩ := exists_mkCyl_eq hHK m
  rw [diskCylinderEquivMap_mkCyl, TwistedProduct.mk_eq_mk_iff] at hm
  obtain ⟨k, rfl, hk⟩ := hm
  have hk' : (1 - (t : ℝ)) • v = k • ((1 - (s : ℝ)) • v) := congrArg Subtype.val hk
  obtain rfl := eq_of_diskRay_eq_smul hnorm hlin hv hk'
  by_cases ht : t = 1
  · subst ht
    rw [mkCyl_one, mkCyl_one]
    congr 1
    exact (QuotientGroup.eq.2 (by simp)).symm
  · have hne : (1 - (t : ℝ)) ≠ 0 := by
      intro h0
      exact ht (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))
    rw [hlin] at hk'
    have hkv : k • v = v := (smul_right_injective V hne hk').symm
    congr 2
    exact (QuotientGroup.eq.2 (by simpa using (hH k).1 hkv)).symm

theorem injective_diskCylinderEquivMap [ContinuousSMul K V] :
    Function.Injective (diskCylinderEquivMap hnorm hlin hHK hv hH) := by
  intro m m' hmm
  obtain ⟨s, g, rfl⟩ := exists_mkCyl_eq hHK m'
  rw [diskCylinderEquivMap_mkCyl] at hmm
  exact eq_mkCyl_of_diskCylinderEquivMap_eq hnorm hlin hHK hv hH hmm

theorem surjective_diskCylinderEquivMap [ContinuousSMul K V]
    (htrans : ∀ u : V, ‖u‖ = 1 → ∃ k : K, k • v = u) :
    Function.Surjective (diskCylinderEquivMap hnorm hlin hHK hv hH) := by
  intro z
  obtain ⟨g, w, rfl⟩ := TwistedProduct.mk_surjective z
  have hw : ‖(w : V)‖ ≤ 1 := mem_closedBallSubMulAction.1 w.2
  obtain ⟨k, hk⟩ : ∃ k : K, ‖(w : V)‖ • (k • v) = w := by
    by_cases h0 : (w : V) = 0
    · exact ⟨1, by rw [h0, norm_zero, zero_smul]⟩
    · have hn : ‖(w : V)‖ ≠ 0 := norm_ne_zero_iff.2 h0
      obtain ⟨k, hk⟩ := htrans (‖(w : V)‖⁻¹ • (w : V)) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      exact ⟨k, by rw [hk, smul_inv_smul₀ hn]⟩
  let t : I := ⟨1 - ‖(w : V)‖, by constructor <;> linarith [norm_nonneg (w : V)]⟩
  refine ⟨mkCyl (cosetProjection hHK).toContinuousMap (t, ((g * k : G) : G ⧸ H)), ?_⟩
  rw [diskCylinderEquivMap_mkCyl, TwistedProduct.mk_mul_smul]
  congr 1
  apply Subtype.ext
  change k • ((1 - (1 - ‖(w : V)‖)) • v) = w
  rw [sub_sub_cancel, hlin, hk]

theorem diskCylinderEquivMap_smul [ContinuousSMul K V] (g : G)
    (m : TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) :
    diskCylinderEquivMap hnorm hlin hHK hv hH (g • m) =
      g • diskCylinderEquivMap hnorm hlin hHK hv hH m := by
  obtain ⟨t, g', rfl⟩ := exists_mkCyl_eq hHK m
  rw [MappingCylinder.smul_mkCyl, MulAction.Quotient.smul_mk, smul_eq_mul,
    diskCylinderEquivMap_mkCyl, diskCylinderEquivMap_mkCyl, TwistedProduct.smul_mk]

include hlin hH in
/-- **The disk bundle `G ×_K D` is the mapping cylinder of `G ⧸ H → G ⧸ K`.** Let `K` be a closed
subgroup of a compact Hausdorff group `G`, acting linearly and isometrically on a real normed space
`V` and transitively on its unit sphere, and let `H ≤ K` be the isotropy group in `K` of a unit
vector `v`. Then `[t, g H] ↦ [g, (1 - t) v]` is an equivariant homeomorphism from the mapping
cylinder of `G ⧸ H → G ⧸ K`, `g H ↦ g K`, onto `G ×_K D`, `D` the closed unit disk; it sends
the base point `g K` to `[g, 0]`. This is the remark after Theorem IV.8.1 of Bredon,
*Introduction to Compact Transformation Groups* (p. 206). -/
theorem exists_equivariantHomeomorph_mappingCylinder_twistedProduct [CompactSpace G]
    [T2Space G] (hK : IsClosed (K : Set G)) [ContinuousSMul K V]
    (htrans : ∀ u : V, ‖u‖ = 1 → ∃ k : K, k • v = u) :
    ∃ Θ : EquivariantHomeomorph G (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap)
        (TwistedProduct K (closedBallSubMulAction hnorm 1)),
      (∀ (t : I) (g : G), Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) =
        TwistedProduct.mk g (diskRay hnorm hv t)) ∧
      ∀ g : G, Θ (mkBase (cosetProjection hHK).toContinuousMap (g : G ⧸ K)) =
        TwistedProduct.mk g (diskCenter hnorm) := by
  have := MappingCylinder.compactSpace (cosetProjection hHK).toContinuousMap
  have := TwistedProduct.t2Space hK (closedBallSubMulAction hnorm 1)
  refine ⟨equivariantHomeomorphOfBijective (diskCylinderEquivMap hnorm hlin hHK hv hH)
    ⟨injective_diskCylinderEquivMap hnorm hlin hHK hv hH,
      surjective_diskCylinderEquivMap hnorm hlin hHK hv hH htrans⟩
    (diskCylinderEquivMap_smul hnorm hlin hHK hv hH), fun t g => ?_, fun g => ?_⟩
  · exact diskCylinderEquivMap_mkCyl hnorm hlin hHK hv hH t g
  · exact diskCylinderEquivMap_mkBase hnorm hlin hHK hv hH g

end Remark

end TopComb
