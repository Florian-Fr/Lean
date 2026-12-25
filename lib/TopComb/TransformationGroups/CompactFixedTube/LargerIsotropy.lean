module

public import TopComb.TransformationGroups.CompactFixedTube.FixedChart
public import TopComb.TransformationGroups.CompactNonprincipalTube.ConicSets

/-!
# The points of `M^H` with a larger isotropy group form a conic set

Let a compact Lie group `G` act smoothly on the manifold `M`, let `H` be a closed subgroup, and let
`M^{>H}` be the set of the points of `M^H` whose isotropy group is larger than `H`
(`largerIsotropy`). It is closed (`isClosed_largerIsotropy`) and conic (`conicAt_largerIsotropy`):
in an embedding of `M` in a Euclidean space, with a smooth retraction of a neighbourhood of the
image of `M^H` to `M^H`, the preimage of `M^{>H}` is conic at the points of `M^H`.

The proof is an induction over the isotropy group `K` of the point. In a linear slice `S` at the
point the set `M^{>H}` corresponds to the set of the vectors of `S^H` whose isotropy group in `K` is
larger than `H`. This set is invariant under multiplication by positive numbers and translation by
the vectors fixed by `K`, and at the other vectors it is conic by induction.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Manifold Filter
open TopComb.CompactNonprincipalTube
open scoped ContDiff

namespace TopComb.CompactFixedTube

section Smul

variable {U : Ultrafilter ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : Set V}
  {t : V}

/-- A set that is invariant under multiplication by positive numbers is conic at `t` if it is conic
at `c t` for some `c > 0`. -/
theorem conicAt_of_smul {c : ℝ} (hc : 0 < c) (hZ : ∀ s : ℝ, 0 < s → ∀ z ∈ Z, s • z ∈ Z)
    (h : ConicAt U Z (c • t)) : ConicAt U Z t := by
  intro x l hx hl
  have h1 : blowUp U Z x l = blowUp U Z (fun n => c • x n) (fun n => l n / c) := by
    ext w
    constructor
    · rintro ⟨y, hyZ, hy⟩
      refine ⟨fun n => c • y n, hyZ.mono fun n hn => hZ c hc _ hn, hy.congr fun n => ?_⟩
      rw [← smul_sub, smul_smul, div_mul_cancel₀ _ hc.ne']
    · rintro ⟨y, hyZ, hy⟩
      refine ⟨fun n => c⁻¹ • y n, hyZ.mono fun n hn => hZ _ (inv_pos.mpr hc) _ hn,
        hy.congr fun n => ?_⟩
      change (l n / c) • (y n - c • x n) = l n • (c⁻¹ • y n - x n)
      rw [div_eq_mul_inv, mul_smul, smul_sub, inv_smul_smul₀ hc.ne']
  rw [h1]
  exact h _ _ (hx.const_smul c) (hl.atTop_div_const hc)

end Smul

/-- The points of `M^H` whose isotropy group is larger than `H`. -/
def largerIsotropy {G : Type*} (M : Type*) [Group G] [MulAction G M] (H : Subgroup G) : Set M :=
  {x | H < stabilizer G x}

section Algebra

variable {G M : Type*} [Group G] [MulAction G M] {H : Subgroup G}

theorem smul_mem_largerIsotropy {n : G} (hn : n ∈ Subgroup.normalizer (H : Set G)) {x : M}
    (hx : x ∈ largerIsotropy M H) : n • x ∈ largerIsotropy M H := by
  have hconj : ∀ g : G, n⁻¹ * g * n ∈ H ↔ g ∈ H := fun g => by
    have h1 := Subgroup.mem_normalizer_iff.mp hn (n⁻¹ * g * n)
    rwa [show n * (n⁻¹ * g * n) * n⁻¹ = g by group] at h1
  have hst : ∀ g : G, g ∈ stabilizer G (n • x) ↔ n⁻¹ * g * n ∈ stabilizer G x := fun g => by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  have hx' : H < stabilizer G x := hx
  obtain ⟨hle, g, hg, hgH⟩ := IsConcreteLE.lt_iff_le_and_exists.mp hx'
  change H < stabilizer G (n • x)
  refine IsConcreteLE.lt_iff_le_and_exists.mpr
    ⟨fun k hk => (hst k).mpr (hle ((hconj k).mpr hk)), n * g * n⁻¹, ?_, fun h => hgH ?_⟩
  · rw [hst, show n⁻¹ * (n * g * n⁻¹) * n = g by group]
    exact hg
  · have h1 := (hconj (n * g * n⁻¹)).mpr h
    rwa [show n⁻¹ * (n * g * n⁻¹) * n = g by group] at h1

theorem smul_mem_largerIsotropy_iff {n : G} (hn : n ∈ Subgroup.normalizer (H : Set G)) {x : M} :
    n • x ∈ largerIsotropy M H ↔ x ∈ largerIsotropy M H := by
  refine ⟨fun h => ?_, smul_mem_largerIsotropy hn⟩
  have h1 := smul_mem_largerIsotropy ((Subgroup.normalizer (H : Set G)).inv_mem hn) h
  rwa [inv_smul_smul] at h1

end Algebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M] {H : Subgroup G}

include I IM

/-- **The set `M^{>H}` is closed.** -/
theorem isClosed_largerIsotropy (hH : IsClosed (H : Set G)) :
    IsClosed (largerIsotropy M H) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have hfix : IsClosed {x : M | H ≤ stabilizer G x} := by
    have h1 : {x : M | H ≤ stabilizer G x} = ⋂ k ∈ H, {x | k • x = x} := by
      ext x
      simp only [mem_iInter]
      rfl
    rw [h1]
    exact isClosed_biInter fun k _ => isClosed_eq (continuous_const_smul k) continuous_id
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxH : H ≤ stabilizer G x
  · have hxK : stabilizer G x ≤ H := not_not.mp fun h => hx (lt_of_le_not_ge hxH h)
    obtain ⟨m, ρ, σ, p, hσ, -, -, hy⟩ := exists_fixedSliceCoordinates I IM hH hxH
    filter_upwards [hy] with y hy hyA
    obtain ⟨h1, n, hn, h2⟩ := hy (le_of_lt hyA)
    rw [← h2, smul_mem_largerIsotropy_iff hn] at hyA
    have hyA' : H < stabilizer G (σ (p y)) := hyA
    refine hyA'.not_ge fun g hg => ?_
    obtain ⟨k, rfl, -⟩ := hσ.mem_stabilizer_iff.mp hg
    exact hxK k.2
  · filter_upwards [hfix.isOpen_compl.mem_nhds hxH] with y hy hyA
    have hyA' : H < stabilizer G y := hyA
    exact hy hyA'.le

/-- **The set `M^{>H}` is conic.** Let `i` be a smooth map from `M` to a Euclidean space `V`, and
let `r` be a map from `V` to `M` that is smooth near `i(M^H)`, has values in `M^H` there and
satisfies `r(i(x)) = x` for `x ∈ M^H`. If near `i(M^H)` the set `Z` is the preimage of `M^{>H}`
under `r`, then it is conic at the points of `i(M^H)`. -/
theorem conicAt_largerIsotropy {U : Ultrafilter ℕ} (hH : IsClosed (H : Set G))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {i : M → V} {r : V → M} {Z : Set V} (hi : ContMDiff IM 𝓘(ℝ, V) ∞ i)
    (hr : ∀ x, H ≤ stabilizer G x → ContMDiffAt 𝓘(ℝ, V) IM ∞ r (i x))
    (hri : ∀ x, H ≤ stabilizer G x → r (i x) = x)
    (hZ : ∀ x, H ≤ stabilizer G x → ∀ᶠ z in 𝓝 (i x), H ≤ stabilizer G (r z) ∧
      (z ∈ Z ↔ r z ∈ largerIsotropy M H)) {x : M} (hx : H ≤ stabilizer G x) :
    ConicAt U Z (i x) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  suffices h : ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ x : M, H ≤ stabilizer G x →
      stabilizer G x = K → ConicAt U Z (i x) from
    h _ (isClosed_stabilizer_of_continuousSMul x) x hx rfl
  refine fun K hK => closedSubgroup_induction (isFiniteDimRealLieGroup_of_lieGroup I G)
    (P := fun K => ∀ x : M, H ≤ stabilizer G x → stabilizer G x = K → ConicAt U Z (i x))
    (fun K hK ih y hyH hy => ?_) K hK
  subst hy
  obtain ⟨m, ρ, σ, p, hσ, hp, hpσ, hy⟩ := exists_fixedSliceCoordinates I IM hH hyH
  let S := EuclideanSpace ℝ (Fin m)
  -- the vectors of the slice fixed by `H`
  let SH : Submodule ℝ S :=
    { carrier := {s | ∀ k : stabilizer G y, (k : G) ∈ H → orthogonalOp ρ k s = s}
      add_mem' := fun ha hb k hk => by rw [map_add, ha k hk, hb k hk]
      zero_mem' := fun k _ => map_zero _
      smul_mem' := fun c v hv k hk => by rw [map_smul, hv k hk] }
  have hSH (s : SH) : H ≤ stabilizer G (σ s) := fun g hg =>
    hσ.mem_stabilizer_iff.mpr ⟨⟨g, hyH hg⟩, rfl, s.2 ⟨g, hyH hg⟩ hg⟩
  let ZS : Set SH := {s | σ s ∈ largerIsotropy M H}
  let h : V → SH := fun z => SH.orthogonalProjectionOnto (p (r z))
  let j : SH → V := fun s => i (σ s)
  have hj : ContDiff ℝ ∞ j := ContMDiff.contDiff
    ((hi.comp hσ.smooth).comp SH.subtypeL.contDiff.contMDiff)
  have hj0 : j 0 = i y := by
    change i (σ 0) = i y
    rw [hσ.zero]
  have hjt : Tendsto j (𝓝 0) (𝓝 (i y)) := by
    have h1 := hj.continuous.tendsto 0
    rwa [hj0] at h1
  have hrt : Tendsto r (𝓝 (i y)) (𝓝 y) := by
    have h1 := (hr y hyH).continuousAt.tendsto
    rwa [hri y hyH] at h1
  have hh : ContDiffAt ℝ 1 h (i y) := by
    have h1 : ContMDiffAt IM 𝓘(ℝ, S) ∞ p (r (i y)) := by rwa [hri y hyH]
    exact (SH.orthogonalProjectionOnto.contDiff.contDiffAt.comp (i y)
      (h1.comp (i y) (hr y hyH)).contDiffAt).of_le (by simp)
  have hhj : ∀ᶠ s in 𝓝 (0 : SH), h (j s) = s := by
    have h1 : Tendsto (fun s : SH => (s : S)) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto 0
    filter_upwards [h1.eventually hpσ] with s hs
    change SH.orthogonalProjectionOnto (p (r (i (σ s)))) = s
    rw [hri _ (hSH s), hs, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hZh : ∀ᶠ z in 𝓝 (i y), z ∈ Z ↔ h z ∈ ZS := by
    filter_upwards [hZ y hyH, hrt.eventually hy] with z ⟨h1, h2⟩ h3
    obtain ⟨h4, n, hn, h5⟩ := h3 h1
    have h6 : (h z : S) = p (r z) := Submodule.starProjection_eq_self_iff.mpr h4
    change _ ↔ σ (h z) ∈ largerIsotropy M H
    rw [h2, h6, ← smul_mem_largerIsotropy_iff (x := σ (p (r z))) hn, h5]
  -- the comparison at the points of the slice near `y`
  have hslice : ∀ᶠ s in 𝓝 (0 : SH), ConicAt U Z (j s) ↔ ConicAt U ZS s := by
    filter_upwards [hhj.eventually_nhds, hjt.eventually hZh.eventually_nhds,
      hjt.eventually (hh.eventually (by simp))] with s h1 h2 h3
    have h4 := h3.hasStrictFDerivAt_fderiv one_ne_zero
    have h5 := h4.hasFDerivAt.comp s
      ((hj.contDiffAt (x := s)).differentiableAt (by simp)).hasFDerivAt
    have h6 := (h5.congr_of_eventuallyEq (h1.mono fun _ h => h.symm)).unique (hasFDerivAt_id s)
    have h7 := conicAt_iff_of_surjective (U := U) (Z' := ZS) h4
      (fun w => ⟨_, DFunLike.congr_fun h6 w⟩) h2
    rwa [h1.self_of_nhds] at h7
  -- the set is conic at the origin of the slice
  have hmem (v w : SH) (h : ∀ k : stabilizer G y, orthogonalOp ρ k (v : S) = v ↔
      orthogonalOp ρ k (w : S) = w) (hv : v ∈ ZS) : w ∈ ZS := by
    have h1 : stabilizer G (σ v) = stabilizer G (σ w) := by
      ext g
      rw [hσ.mem_stabilizer_iff, hσ.mem_stabilizer_iff]
      exact exists_congr fun k => and_congr_right fun _ => h k
    change H < _ at hv ⊢
    rwa [← h1]
  have hsmul (s : ℝ) (hs : s ≠ 0) (v : SH) (k : stabilizer G y) :
      orthogonalOp ρ k (v : S) = v ↔ orthogonalOp ρ k ((s • v : SH) : S) = (s • v : SH) := by
    rw [Submodule.coe_smul, map_smul]
    exact (smul_right_injective S hs).eq_iff.symm
  have hscale : ∀ s : ℝ, 0 < s → ∀ v ∈ ZS, s • v ∈ ZS := fun s hs v hv =>
    hmem v _ (hsmul s hs.ne' v) hv
  let F : Submodule ℝ SH :=
    { carrier := {s | ∀ k : stabilizer G y, orthogonalOp ρ k (s : S) = s}
      add_mem' := fun ha hb k => by rw [Submodule.coe_add, map_add, ha k, hb k]
      zero_mem' := fun k => map_zero _
      smul_mem' := fun c v hv k => by rw [Submodule.coe_smul, map_smul, hv k] }
  have hcone : ConicAt U ZS 0 := by
    refine ConicAt.of_cone ((isClosed_largerIsotropy I IM hH).preimage
      (hσ.smooth.continuous.comp continuous_subtype_val)) hscale F (fun a ha v hv => ?_)
      fun v hv => ?_
    · refine hmem v _ (fun k => ?_) hv
      rw [Submodule.coe_add, map_add, ha k, add_left_inj]
    · -- a small multiple of the vector
      have h1 : Tendsto (fun c : ℝ => c • v) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Continuous fun c : ℝ => c • v := continuous_id.smul continuous_const
        have h3 := h2.tendsto 0
        rw [zero_smul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      obtain ⟨c, h2, hc⟩ := ((h1.eventually hslice).and self_mem_nhdsWithin).exists
      refine conicAt_of_smul hc hscale (h2.mp ?_)
      refine ih (stabilizer G (σ (c • v : SH))) (isClosed_stabilizer_of_continuousSMul _) ?_ _
        (hSH _) rfl
      refine lt_of_le_of_ne (fun g hg => ?_) fun h3 => hv fun k => ?_
      · obtain ⟨k, rfl, -⟩ := hσ.mem_stabilizer_iff.mp hg
        exact k.2
      · have h4 : (k : G) ∈ stabilizer G (σ (c • v : SH)) := h3.symm ▸ k.2
        obtain ⟨k', h5, h6⟩ := hσ.mem_stabilizer_iff.mp h4
        rw [Subtype.ext h5] at h6
        exact (hsmul c hc.ne' v k).mpr h6
  have h1 := hslice.self_of_nhds.mpr hcone
  rwa [hj0] at h1

end TopComb.CompactFixedTube
