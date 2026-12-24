module

public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# The coset `eN` is isolated in `(G/N)^H`

Let `H` be a closed subgroup of the compact Lie group `G` and `N` its normalizer. The coset `eN` is
an isolated point of the fixed point set `(G/N)^H` (`isOpen_singleton_normalizer_coset`), so its
component in `(G/N)^H` is a point (`connectedComponent_normalizer_coset`). It follows that `0` is
the only vector fixed by `H` in a linear `H`-space `L` which is a chart of `G/N` at `eN`
(`eq_zero_of_fixed_of_chart`). Compare T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
(II.7.8), Exercise 5.

The proof uses that an open `N`-invariant neighbourhood of `N/H` in `G/H` has an `N`-map to `N/H`
(`exists_coset_neighborhood`), which follows from the existence of a slice for the action of `N` on
`G/H` at `eH`. So the isotropy groups in `N` of the points near `eH` are contained in `H`. If `g N`
is fixed by `H`, then `g⁻¹ H g` is contained in the isotropy group in `N` of `g⁻¹ H`.
-/

@[expose] public section

open Set Function Topology MulAction

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

omit [IsTopologicalGroup G] in
/-- If `H ⊆ g⁻¹ H g` for a closed subgroup `H` of a compact Lie group, then `g` normalizes `H`. -/
theorem mem_normalizer_of_le_conjPreimage (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {g : G} (h : H ≤ conjPreimage g⁻¹ H) : g ∈ 𝒩 := by
  have h2 := conjPreimage_eq_of_le hG hH h
  have h3 : g⁻¹ ∈ 𝒩 := Subgroup.mem_normalizer_iff.2 fun h => by
    nth_rewrite 1 [← h2]
    exact mem_conjPreimage
  simpa using Subgroup.inv_mem _ h3

/-- **`N/H` is an `N`-neighbourhood retract in `G/H`** in the following form: there are an open
`N`-invariant subset `U` of `G/H` which contains `N/H` and an `N`-map `U → N/H`. -/
theorem exists_coset_neighborhood (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) :
    ∃ (U : SubMulAction 𝒩 (G ⧸ H)) (_ : EquivariantMap 𝒩 U (NormalizerQuotient H)),
      IsOpen (U : Set (G ⧸ H)) ∧ ∀ n : 𝒩, ((n : G) : G ⧸ H) ∈ U := by
  have := hH
  have hN : IsClosed (𝒩 : Set G) := isClosed_normalizer hH
  have : CompactSpace 𝒩 := isCompact_iff_compactSpace.1 hN.isCompact
  let x : G ⧸ H := ((1 : G) : G ⧸ H)
  obtain ⟨S, hS⟩ := exists_isSlice_of_isClosed_subgroup hG 𝒩 hN x
  obtain ⟨r, hrG, -, -⟩ := hS.exists_retraction
  obtain ⟨q⟩ := exists_orbit_toQuotient (G := 𝒩) x
  have hle : stabilizer 𝒩 x ≤ H.subgroupOf 𝒩 := fun n hn => by
    have h1 : (((n : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := hn
    have h2 := QuotientGroup.eq.1 h1.symm
    simpa [Subgroup.mem_subgroupOf] using h2
  let j : 𝒩 ⧸ stabilizer 𝒩 x → NormalizerQuotient H := Subgroup.quotientMapOfLE hle
  have hj : Continuous j :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 QuotientGroup.continuous_mk
  have hjG (n : 𝒩) (y : 𝒩 ⧸ stabilizer 𝒩 x) : j (n • y) = n • j y := by
    induction y using QuotientGroup.induction_on with
    | H n' => rfl
  refine ⟨saturation 𝒩 S, ⟨⟨fun y => j (q (r y)), hj.comp (q.continuous.comp r.continuous)⟩,
    fun n y => ?_⟩, hS.isOpen_smul isOpen_univ, fun n => ?_⟩
  · change j (q (r (n • y))) = n • j (q (r y))
    rw [hrG, q.map_smul, hjG]
  · have h1 := (saturation 𝒩 S).smul_mem n (subset_saturation S hS.mem)
    have h2 : n • x = ((n : G) : G ⧸ H) := congrArg QuotientGroup.mk (mul_one (n : G))
    rwa [h2] at h1

/-- There is an open neighbourhood `O` of `e` in the compact Lie group `G` such that every `g ∈ O`
for which `g N` is fixed by `H` belongs to the normalizer `N` of `H`. -/
theorem exists_open_mem_normalizer (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) : ∃ O : Set G, IsOpen O ∧ (1 : G) ∈ O ∧ ∀ g ∈ O,
      ((g : G) : G ⧸ 𝒩) ∈ MulAction.fixedPoints H (G ⧸ 𝒩) → g ∈ 𝒩 := by
  let x : G ⧸ H := ((1 : G) : G ⧸ H)
  obtain ⟨U, ρ, hU, hUN⟩ := exists_coset_neighborhood hG hH
  have hx {m : G} (hm : m ∈ H) : m • x = x :=
    (QuotientGroup.eq.2 (by simpa using hm) : ((1 : G) : G ⧸ H) = ((m * 1 : G) : G ⧸ H)).symm
  refine ⟨{g | g⁻¹ • x ∈ U}, hU.preimage (by fun_prop), ?_, fun g hg hgN => ?_⟩
  · change (1 : G)⁻¹ • x ∈ U
    rw [inv_one, one_smul]
    exact hUN 1
  · -- `g⁻¹ H g ⊆ H`
    refine mem_normalizer_of_le_conjPreimage hG hH fun h hh => ?_
    have h2 : ((h * g : G) : G ⧸ 𝒩) = ((g : G) : G ⧸ 𝒩) := hgN ⟨h, hh⟩
    let n : 𝒩 := ⟨g⁻¹ * (h * g), QuotientGroup.eq.1 h2.symm⟩
    let y : U := ⟨g⁻¹ • x, hg⟩
    have h4 : n • y = y := by
      refine Subtype.ext ?_
      change (g⁻¹ * (h * g)) • g⁻¹ • x = g⁻¹ • x
      rw [smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_smul, hx hh]
    have h5 : n • ρ y = ρ y := by rw [← ρ.map_smul, h4]
    obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective (ρ y)
    rw [← hm] at h5
    have h9 : (m : G)⁻¹ * (n * m) ∈ H := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h5.symm)
    have h10 := (Subgroup.mem_normalizer_iff.1 m.2 _).1 h9
    have h11 : (n : G) ∈ H := by simpa [mul_assoc] using h10
    simpa [mem_conjPreimage, n, mul_assoc] using h11

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The coset `eN` is fixed by `H`. -/
theorem normalizer_coset_mem_fixedPoints :
    (((1 : G) : G ⧸ 𝒩)) ∈ MulAction.fixedPoints H (G ⧸ 𝒩) := fun h => by
  change (((h : G) * 1 : G) : G ⧸ 𝒩) = ((1 : G) : G ⧸ 𝒩)
  refine (QuotientGroup.eq.2 ?_).symm
  simpa using Subgroup.le_normalizer h.2

/-- **`eN` is an isolated point of `(G/N)^H`** for a closed subgroup `H` of a compact Lie group with
normalizer `N`. -/
theorem isOpen_singleton_normalizer_coset (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) : IsOpen ({⟨((1 : G) : G ⧸ 𝒩), normalizer_coset_mem_fixedPoints⟩} :
      Set (MulAction.fixedPoints H (G ⧸ 𝒩))) := by
  obtain ⟨O, hO, h1, h⟩ := exists_open_mem_normalizer hG hH
  have hO' : IsOpen ((QuotientGroup.mk : G → G ⧸ 𝒩) '' O) := QuotientGroup.isOpenMap_coe O hO
  convert hO'.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H (G ⧸ 𝒩))))
    using 1
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨1, h1, rfl⟩
  · rintro ⟨g, hg, hgz⟩
    have hz : ((g : G) : G ⧸ 𝒩) ∈ MulAction.fixedPoints H (G ⧸ 𝒩) := by
      rw [show ((g : G) : G ⧸ 𝒩) = z from hgz]
      exact z.2
    refine Subtype.ext (hgz.symm.trans ?_)
    exact (QuotientGroup.eq.2 (by simpa using h g hg hz)).symm

/-- **The component of `(G/N)^H` which contains `eN` is a point** for a closed subgroup `H` of a
compact Lie group with normalizer `N`. -/
theorem connectedComponent_normalizer_coset (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) :
    connectedComponent (⟨((1 : G) : G ⧸ 𝒩), normalizer_coset_mem_fixedPoints⟩ :
      MulAction.fixedPoints H (G ⧸ 𝒩)) =
        {⟨((1 : G) : G ⧸ 𝒩), normalizer_coset_mem_fixedPoints⟩} := by
  have : IsClosed (𝒩 : Set G) := isClosed_normalizer hH
  refine Subset.antisymm ?_ (singleton_subset_iff.2 mem_connectedComponent)
  exact IsClopen.connectedComponent_subset
    ⟨isClosed_singleton, isOpen_singleton_normalizer_coset hG hH⟩ rfl

/-- **`L^H = {0}`.** Let `H` act linearly on the topological vector space `L`, and let
`φ : L → G/N` be a map with `φ(0) = eN` which is continuous at `0` and which is injective and
commutes with the action of `H` near `0`. Then `0` is the only vector of `L` fixed by `H`. -/
theorem eq_zero_of_fixed_of_chart (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {L : Type*} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    [ContinuousSMul ℝ L] [MulAction H L] (hlin : ∀ (h : H) (t : ℝ) (v : L), h • t • v = t • h • v)
    {φ : L → G ⧸ 𝒩} (h0 : φ 0 = ((1 : G) : G ⧸ 𝒩)) (hc : ContinuousAt φ 0) {V : Set L}
    (hV : V ∈ 𝓝 (0 : L)) (hinj : InjOn φ V) (heq : ∀ h : H, ∀ v ∈ V, φ (h • v) = h • φ v) {v : L}
    (hv : ∀ h : H, h • v = v) : v = 0 := by
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (isOpen_singleton_normalizer_coset hG hH)
  have hU1 : φ 0 ∈ U := by
    have h1 : (⟨((1 : G) : G ⧸ 𝒩), normalizer_coset_mem_fixedPoints⟩ :
        MulAction.fixedPoints H (G ⧸ 𝒩)) ∈ Subtype.val ⁻¹' U := hUe ▸ rfl
    rw [h0]
    exact h1
  have ht : Filter.Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Continuous fun t : ℝ => t • v := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_smul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((ht.eventually (Filter.inter_mem hV
    (hc.preimage_mem_nhds (hU.mem_nhds hU1)))).and self_mem_nhdsWithin).exists
  have hfix : φ (t • v) ∈ MulAction.fixedPoints H (G ⧸ 𝒩) := fun h => by
    rw [← heq h _ ht1, hlin, hv]
  have h1 : (⟨φ (t • v), hfix⟩ : MulAction.fixedPoints H (G ⧸ 𝒩)) ∈ Subtype.val ⁻¹' U := ht2
  rw [hUe] at h1
  have h2 : φ (t • v) = φ 0 := (congrArg Subtype.val h1).trans h0.symm
  exact (smul_eq_zero.1 (hinj ht1 (mem_of_mem_nhds hV) h2)).resolve_left ht0

end TopComb
