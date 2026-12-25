module

public import TopComb.Index.OrbitDegreeCompact.WeylAction
public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.TransformationGroups.SubgroupSpace.Classes
public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.TransformationGroups.StrataEstimates

/-!
# Points of generic isotropy in a fixed set

Let a compact Lie group `G` act locally smoothly on the compact space `M`, and let `H` be a closed
subgroup with finite Weyl group. For a closed subgroup `K` the set `(G/K)^H` is finite. Hence the
isotropy group is locally constant on an open dense subset of `M^L`, for each `L` which contains
`H`. The dimension of `M^L` at such a point `z` is that of `M^{G_z}`, so a comparison of the
dimensions of the fixed sets of the isotropy groups gives one for all groups between `H` and `N(H)`.

* `TopComb.OrbitDegreeCompact.finite_fixedCosets`: the finiteness of `(G/K)^H`;
* `TopComb.OrbitDegreeCompact.exists_isotropy_eventually_eq`: points of generic isotropy;
* `TopComb.OrbitDegreeCompact.exists_generic_fix`: such points in the charts for the action of the
  Weyl group;
* `TopComb.OrbitDegreeCompact.dimLE_weyl`: the comparison of the dimensions.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace Filter
open scoped Pointwise Manifold ContDiff

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- **Finiteness of the fixed cosets.** If the Weyl group of the closed subgroup `H` of a compact
Lie group is finite, the set of the `H`-fixed points of `G/K` is finite for each closed subgroup
`K`. -/
theorem finite_fixedCosets {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) [Finite (NormalizerQuotient H)] :
    {q : G ⧸ K | ∀ h ∈ H, h • q = q}.Finite := by
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  exact finite_coe_iff.mp (finite_fixedPointsNormalizer (K := H) (H := K) inferInstance
    (finite_orbitRel_fixedPointsNormalizer_of_lieGroup (𝓡 d) hH hK))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)

include hM

/-- A compact Hausdorff space with a locally smooth action is metrizable. -/
theorem metrizableSpace_of_isLocallySmooth : MetrizableSpace M :=
  (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt fun x : M => by
    obtain ⟨U, n, hU, hxU, ⟨e⟩⟩ := hM.exists_isOpen_homeomorph hG x
    exact ⟨n, Subtype.val ∘ e.symm, hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding,
      e ⟨x, hxU⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hxU⟩)⟩).1

/-- **Points of generic isotropy.** Let `H` have a finite Weyl group and let `K` contain `H`. Each
open set which meets `M^K` contains a point `y` of `M^K` such that all points of `M^K` near `y` have
the isotropy group of `y`. -/
theorem exists_isotropy_eventually_eq {H K : Subgroup G} (hH : IsClosed (H : Set G))
    [Finite (NormalizerQuotient H)] (hHK : H ≤ K) {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O)
    (hxK : x ∈ fixedSubMulAction K M) : ∃ y ∈ O, y ∈ fixedSubMulAction K M ∧
      ∀ᶠ z in 𝓝 y, z ∈ fixedSubMulAction K M → stabilizer G z = stabilizer G y := by
  have := hG.isTopologicalGroup
  have hcl (z : M) : IsClosed (stabilizer G z : Set G) :=
    TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const)
  have hf : (orbitTypeOf G '' (O ∩ fixedSubMulAction K M : Set M)).Finite :=
    (hM.finite_image_orbitTypeOf hG isCompact_univ).subset (image_mono (subset_univ _))
  obtain ⟨_, ⟨y, ⟨hyO, hyK⟩, rfl⟩, hmin⟩ := hf.exists_minimal ⟨_, x, ⟨hx, hxK⟩, rfl⟩
  refine ⟨y, hyO, hyK, ?_⟩
  let F := {q : G ⧸ stabilizer G y | ∀ h ∈ H, h • q = q}
  have hF : F.Finite := finite_fixedCosets hG hH (hcl y)
  have : IsClosed (stabilizer G y : Set G) := hcl y
  let q₀ : G ⧸ stabilizer G y := ((1 : G) : G ⧸ stabilizer G y)
  have hU : {u : G | (u : G ⧸ stabilizer G y) ∉ F \ {q₀}} ∈ 𝓝 (1 : G) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds
      ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨S, hS⟩ := hM y
  obtain ⟨V, hV, hVU⟩ := hS.1.exists_nhds_conj_le hU
  filter_upwards [hV, hO.mem_nhds hyO] with z hzV hzO hzK
  obtain ⟨u, hu, hle⟩ := hVU z hzV
  have h₁ : orbitTypeOf G z ≤ orbitTypeOf G y := orbitType_mk_le_mk_iff.mpr ⟨u⁻¹, hle⟩
  have h₂ : orbitTypeOf G y ≤ orbitTypeOf G z := hmin ⟨z, ⟨hzO, hzK⟩, rfl⟩ h₁
  have h₃ := orbitType_mk_eq_of_le_of_le (hcl z) h₁ h₂
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.mp h₃.symm
  have h₄ : (stabilizer G z).map (MulAut.conj u⁻¹).toMonoidHom = stabilizer G (u⁻¹ • z) :=
    (stabilizer_smul_eq_stabilizer_map_conj u⁻¹ z).symm
  have h₅ : stabilizer G y = (stabilizer G z).map (MulAut.conj u⁻¹).toMonoidHom := by
    refine eq_of_le_of_map_conj_eq (a := u⁻¹ * a) (by rw [h₄]; exact hcl _) hle ?_
    rw [← ha, Subgroup.map_map]
    congr 1
    ext g
    simp [mul_assoc]
  have h₆ : u ∈ stabilizer G y := by
    have h₇ : (u : G ⧸ stabilizer G y) ∈ F := fun h hh => by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, h₅]
      exact ⟨h, hzK h (hHK hh), by simp [mul_assoc]⟩
    have h₈ : (u : G ⧸ stabilizer G y) = q₀ := by
      by_contra h
      exact hu ⟨h₇, h⟩
    simpa using QuotientGroup.eq.mp h₈.symm
  ext g
  constructor
  · intro hg
    have h₇ : u⁻¹ * g * u ∈ stabilizer G y := by
      rw [h₅]
      exact ⟨g, hg, by simp⟩
    have := mul_mem (mul_mem h₆ h₇) (inv_mem h₆)
    simpa [mul_assoc] using this
  · intro hg
    have h₇ : u⁻¹ * g * u ∈ stabilizer G y := mul_mem (mul_mem (inv_mem h₆) hg) h₆
    rw [h₅] at h₇
    obtain ⟨g', hg', h₈⟩ := h₇
    have h₉ : u⁻¹ * g' * u = u⁻¹ * g * u := by simpa using h₈
    rw [mul_left_inj, mul_right_inj] at h₉
    exact h₉ ▸ hg'

end Generic

section Chart

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M) {H : Subgroup G} (hH : IsClosed (H : Set G))
  [Finite (NormalizerQuotient H)] {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] {L : Subgroup (NormalizerQuotient H)} {x : fixedSubMulAction H M}

include hG hM hH

/-- **Generic points in a chart for the action of the Weyl group.** In the directions of a linear
chart for `L ≤ W(H)` which are fixed by `L`, there is a point `z` arbitrarily near the centre such
that all points of `M` near `z` which are fixed by the preimage `K` of `L` have the same isotropy
group as `z`. The dimension of `M^{G_z}` is at least the dimension of these directions. -/
theorem exists_generic_fix (χ : LinearTube (fixedSubMulAction H M) T L x) {O : Set M}
    (hO : IsOpen O) (hx : (x : M) ∈ O) : ∃ w : χ.fix, (χ.e w : M) ∈ O ∧
      weylPreimage H L ≤ stabilizer G (χ.e w : M) ∧
      (∀ᶠ z in 𝓝 (χ.e w : M), z ∈ fixedSubMulAction (weylPreimage H L) M →
        stabilizer G z = stabilizer G (χ.e w : M)) ∧
      ((finrank ℝ χ.fix : ℕ) : WithBot ℕ∞) ≤
        coveringDim (fixedSubMulAction (stabilizer G (χ.e w : M)) M) := by
  have := hG.isTopologicalGroup
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  let j : χ.fix → fixedSubMulAction (weylPreimage H L) M :=
    weylFix M (fun _ => Iff.rfl) ∘ fun u : χ.fix => ⟨χ.e u, fun k hk => by
      rw [← χ.apply_smul ⟨k, hk⟩, LinearTube.mem_fix.mp u.2]⟩
  have hj : IsOpenEmbedding j :=
    (weylFix M fun _ => Iff.rfl).isOpenEmbedding.comp χ.isOpenEmbedding_fix
  have hjv (u : χ.fix) : (j u : M) = χ.e u := rfl
  obtain ⟨O₁, hO₁, hO₂⟩ := isOpen_induced_iff.mp hj.isOpen_range
  have hx₁ : ((j 0 : fixedSubMulAction (weylPreimage H L) M) : M) = x := by
    rw [hjv]
    exact congrArg Subtype.val χ.apply_zero
  have hx₂ : (x : M) ∈ O₁ := by
    rw [← hx₁]
    exact hO₂.ge (mem_range_self 0)
  obtain ⟨y, hy, hyK, hyn⟩ := exists_isotropy_eventually_eq hG hM hH (le_weylPreimage H L)
    (hO.inter hO₁) ⟨hx, hx₂⟩ (hx₁ ▸ (j 0).2)
  obtain ⟨w, hw⟩ : (⟨y, hyK⟩ : fixedSubMulAction (weylPreimage H L) M) ∈ range j :=
    hO₂.le (show y ∈ O₁ from hy.2)
  obtain rfl : (χ.e w : M) = y := (hjv w).symm.trans (congrArg Subtype.val hw)
  refine ⟨w, hy.1, fun g hg => hyK g hg, hyn, ?_⟩
  -- a small ball in the fixed directions
  let e := (toEuclidean (E := χ.fix)).symm
  have hloc : IsLocallyEuclideanAt (j w) (finrank ℝ χ.fix) :=
    ⟨j ∘ e, hj.comp e.toHomeomorph.isOpenEmbedding, toEuclidean w, congrArg j
      ((toEuclidean (E := χ.fix)).symm_apply_apply w)⟩
  obtain ⟨φ, hφ, -, hφW⟩ := hloc.exists_subset
    (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (show {z | z ∈ fixedSubMulAction (weylPreimage H L) M →
        stabilizer G z = stabilizer G (χ.e w : M)} ∈ 𝓝 ((j w : _) : M) from hyn))
  let f : EuclideanSpace ℝ (Fin (finrank ℝ χ.fix)) →
      fixedSubMulAction (stabilizer G (χ.e w : M)) M := fun v => ⟨φ v, fun g hg => by
    have h := hφW (mem_range_self v) (φ v).2
    rw [← h] at hg
    exact hg⟩
  have hf : IsEmbedding f := by
    have h : IsEmbedding fun v => (φ v : M) := IsEmbedding.subtypeVal.comp hφ.isEmbedding
    exact IsEmbedding.subtypeVal.of_comp_iff.mp h
  exact IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding hf (x := 0)
    ⟨id, IsOpenEmbedding.id, 0, rfl⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- **Comparison of the dimensions for the action of the Weyl group.** If `dim M^K ≤ dim S(V^K)` for
the isotropy groups `K` of the points of `M^H` in an open set, the corresponding inequality holds
for the action of `W(H)` on `M^H` at these points. -/
theorem dimLE_weyl {O : Set M} (hO : IsOpen O) (hd : ∀ y ∈ O, y ∈ fixedSubMulAction H M →
      ∀ n : ℕ, (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (stabilizer G y) M) →
        n + 1 ≤ finrank ℝ (fixedVec ρ (stabilizer G y))) (hx : (x : M) ∈ O) :
    DimLE (weylIsometry H ρ) x := by
  intro T _ _ _ χ
  obtain ⟨w, hwO, hle, -, hn⟩ := exists_generic_fix hG hM hH χ hO hx
  refine (hd _ hwO (χ.e w).2 _ hn).trans ?_
  rw [(weylVec ρ (K := weylPreimage H (stabilizer (NormalizerQuotient H) x))
    fun _ => Iff.rfl).toLinearEquiv.finrank_eq]
  exact Submodule.finrank_mono fun v hv g hg => hv g (hle hg)

end Chart

end TopComb.OrbitDegreeCompact
