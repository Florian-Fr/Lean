module

public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.StrataEstimates
public import TopComb.TransformationGroups.LocallySmoothRestrict

/-!
# Principal orbits of finite locally smooth actions

On a connected space a principal isotropy subgroup of a finite group is the
kernel of the action. Indeed it fixes a neighbourhood of a principal point,
so the principal orbit theorem applied to the subgroup forces it to fix the
whole space. The dimension estimate of Bredon IV.3.8 then applies to the set
of points with stabilizer strictly larger than the kernel, as needed in
Kushkuley and Balanov, Corollaries 2.5 and 2.6 (p. 37).
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

/-- For finite actions, the points with isotropy larger than the kernel
form a closed set, without any assumption about linear slices. -/
theorem isClosed_ne_actionKernel {G X : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    IsClosed {x : X | stabilizer G x ≠ actionKernel G X} := by
  have he : {x : X | stabilizer G x ≠ actionKernel G X} =
      ⋃ g : {g : G // g ∉ actionKernel G X}, {x : X | g.val • x = x} := by
    ext x
    refine ⟨fun hx => ?_, fun hx h => ?_⟩
    · by_contra hn
      refine hx (le_antisymm (fun g hg => ?_) fun _ hg => mem_actionKernel_iff.mp hg x)
      by_contra hg'
      exact hn (mem_iUnion.mpr ⟨⟨g, hg'⟩, hg⟩)
    · obtain ⟨g, hg⟩ := mem_iUnion.mp hx
      change stabilizer G x = actionKernel G X at h
      exact g.2 ((congrArg (fun H : Subgroup G => g.val ∈ H) h).mp hg)
  rw [he]
  exact isClosed_iUnion_of_finite fun g =>
    isClosed_eq (continuous_const_smul g.val) continuous_id

/-- Having stabilizer strictly larger than the kernel is invariant. -/
theorem stabilizer_smul_ne_actionKernel {G X : Type*} [Group G] [MulAction G X] (g : G) {x : X}
    (hx : stabilizer G x ≠ actionKernel G X) : stabilizer G (g • x) ≠ actionKernel G X := by
  intro h
  apply hx
  rw [← inv_smul_smul g x, stabilizer_smul_eq_stabilizer_map_conj, h]
  exact Subgroup.Normal.map_conj_eq _ _

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [MulAction G X] [ContinuousSMul G X]

/-- For a finite locally smooth action, a principal stabilizer is the kernel.
Connectedness is needed for the action of the stabilizer itself. -/
theorem IsPrincipalIsotropy.eq_actionKernel (hX : IsLocallySmooth G X)
    {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) : H = actionKernel G X := by
  have : CompactSpace G := Finite.compactSpace
  have : CompactSpace H := Finite.compactSpace
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G
  obtain ⟨x, hx⟩ := hH.1
  let U := ⋂ g : {g : G // g ∉ H}, {y : X | g.val • y = y}ᶜ
  have ho : IsOpen U := isOpen_iInter_of_finite fun g =>
    (isClosed_eq (continuous_const_smul g.val) continuous_id).isOpen_compl
  have hu : x ∈ U := mem_iInter.mpr fun g h => g.2 (hx ▸ (show g.val ∈ stabilizer G x from h))
  obtain ⟨K, hK, -, hd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology H)
    (hX.subgroup hG H (toFinite _).isClosed)
  obtain ⟨y, hy, hyU⟩ := hd.exists_mem_open ho ⟨x, hu⟩
  have hle : stabilizer G y ≤ H := by
    intro g hg
    by_contra hg'
    exact mem_iInter.mp hyU ⟨g, hg'⟩ hg
  obtain ⟨a, ha⟩ := hH.2 y
  have he := eq_of_le_of_map_conj_eq (hH.map_conj a).isClosed (ha.trans hle) (a := a) rfl
  have hfix : stabilizer H y = ⊤ := eq_top_iff.mpr fun k _ => ha (he ▸ k.2)
  have hp : IsPrincipalIsotropy H X ⊤ :=
    hfix ▸ (isPrincipalOrbit_iff_mem_pointsOfType hK).mpr hy
  refine le_antisymm (fun g hg => mem_actionKernel_iff.mpr fun z => ?_)
    (fun g hg => hx ▸ (show g ∈ stabilizer G x from mem_actionKernel_iff.mp hg x))
  obtain ⟨k, hk⟩ := hp.2 z
  rw [Subgroup.map_top_of_surjective _ (MulAut.conj k).surjective] at hk
  exact mem_stabilizer_iff.mp (hk (Subgroup.mem_top (⟨g, hg⟩ : H)))

/-- Points of principal type are precisely the points with stabilizer the kernel. -/
theorem isPrincipalIsotropy_actionKernel (hX : IsLocallySmooth G X) :
    IsPrincipalIsotropy G X (actionKernel G X) := by
  have : CompactSpace G := Finite.compactSpace
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) hX
  exact hH.eq_actionKernel hX ▸ hH

/-- On a connected manifold of dimension `m + 1`, the locus of stabilizers
larger than the kernel has covering dimension at most `m`. -/
theorem hasCoveringDimLE_ne_actionKernel [SecondCountableTopology X] {m : ℕ}
    (hX : IsLocallySmooth G X) (hn : ∀ x : X, IsLocallyEuclideanAt x (m + 1)) :
    HasCoveringDimLE {x : X | stabilizer G x ≠ actionKernel G X} m := by
  have : CompactSpace G := Finite.compactSpace
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G
  have hK := isPrincipalIsotropy_actionKernel hX
  have h := coveringDim_setOf_not_isPrincipalOrbit_coveringDim_le hG hX hn hK 0
  have he : {x : X | ¬ IsPrincipalOrbit G x ∧ coveringDim (orbit G x) ≤ (0 : ℕ)} =
      {x : X | stabilizer G x ≠ actionKernel G X} := by
    ext x
    have hle : actionKernel G X ≤ stabilizer G x := fun _ hg => mem_actionKernel_iff.mp hg x
    have hf : Finite (orbit G x) := (finite_range fun g : G => g • x).to_subtype
    have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
    simp [isPrincipalOrbit_iff_eq hK hle, ne_comm]
  rw [he, coveringDim_eq_zero_of_finite_of_t1Space (G ⧸ actionKernel G X), add_zero,
    Nat.cast_zero, add_zero] at h
  apply coveringDim_le_iff.mp
  rw [← Nat.cast_one (R := WithBot ℕ∞)] at h
  exact (withBot_add_natCast_le_iff (k := 1) (n := m + 1) (Nat.succ_pos m)).mp h

end TopComb
