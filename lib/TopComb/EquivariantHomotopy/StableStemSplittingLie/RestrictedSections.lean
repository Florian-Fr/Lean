module

public import TopComb.EquivariantHomotopy.WirthmullerLie.CompactLieGroups

/-!
# Tangent sections for an open subgroup of a closed subgroup

Let `H ≤ K` be closed subgroups of a compact Lie group `G` such that `H` is open in `K`, for
example a subgroup of finite index. Then `H` and `K` have the same Lie algebra
(`TopComb.lieSubalgebraOfSubgroup_eq_of_isOpen`), hence the tangent representation `L` of `G/K` is,
as a representation of `H`, the tangent representation of `G/H`. A section `s : L → G` of `G → G/K`
near the unit coset is also a section of `G → G/H`:

* `TopComb.LocalSection.ofIsOpen`: the local section for `H`;
* `TopComb.IsTangentSection.ofIsOpen`: if `s` has the form `l ↦ exp(r ι(l))` for `K`, then it has
  this form for `H`, with respect to the isomorphism `TopComb.tangentEquivOfIsOpen`.

They are used for the composition of the transfers of the orbits `G/K` and `K/H`, see T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 158.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function Manifold Module TauCeti TauCeti.Lie

open scoped ContDiff Manifold

namespace TopComb

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G]
  {H K : Subgroup G}

/-- **The Lie algebra of an open subgroup** `H` of a closed subgroup `K` is the Lie algebra of
`K`. -/
theorem lieSubalgebraOfSubgroup_eq_of_isOpen (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K) (ho : IsOpen (H.subgroupOf K : Set K)) :
    lieSubalgebraOfSubgroup (I := I) H = lieSubalgebraOfSubgroup (I := I) K := by
  refine le_antisymm (lieSubalgebraOfSubgroup_mono hHK) fun X hX ↦ ?_
  rw [mem_lieSubalgebraOfSubgroup hK] at hX
  refine mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hc : Continuous fun t : ℝ ↦ lieExp (I := I) (t • X) :=
    (contMDiff_lieExp (I := I) (G := G)).continuous.comp (continuous_id.smul continuous_const)
  have h1 : IsClopen {t : ℝ | lieExp (I := I) (t • X) ∈ H} :=
    ⟨hH.preimage hc, ho.preimage (hc.subtype_mk hX)⟩
  exact (h1.eq_univ ⟨0, by simp⟩).symm.subset (mem_univ t)

end Algebra

/-! ### The local section -/

section Section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {H K : Subgroup G} [CompactSpace K] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [DistribMulAction K L] [DistribMulAction H L]

/-- **A local section of** `G → G/K` **is a local section of** `G → G/H`, for an open subgroup `H`
of the compact subgroup `K`. The action of `H` on `L` is the restriction of the action of `K`. -/
def LocalSection.ofIsOpen (s : LocalSection K L) (hHK : H ≤ K)
    (ho : IsOpen (H.subgroupOf K : Set K))
    (hL : ∀ (h : H) (l : L), h • l = (⟨h, hHK h.2⟩ : K) • l) : LocalSection H L where
  toFun := s
  continuous_toFun := s.continuous
  map_zero := s.map_zero
  map_smul h l := by rw [hL, s.map_smul]
  map_neg := s.map_neg
  norm_smul h l := by rw [hL, s.norm_smul]
  eq_of_mem l l' h h' e := s.eq_of_mem l l' h h' (hHK e)
  isOpen_image := by
    let C : Set G := (fun p : L × K ↦ s p.1 * (p.2 : G)) ''
      (Metric.closedBall 0 1 ×ˢ (H.subgroupOf K : Set K)ᶜ)
    have hC : IsClosed C := by
      refine IsCompact.isClosed ?_
      refine ((isCompact_closedBall 0 1).prod ho.isClosed_compl.isCompact).image ?_
      exact (s.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
    convert s.isOpen_image.sdiff hC using 1
    ext g
    constructor
    · rintro ⟨l, h, hl, rfl⟩
      refine ⟨⟨l, ⟨h, hHK h.2⟩, hl, rfl⟩, ?_⟩
      rintro ⟨⟨l', k⟩, ⟨hl', hk⟩, e⟩
      have h1 := (s.eq_and_eq (mem_closedBall_zero_iff.1 hl') hl.le
        (h := k) (h' := ⟨h, hHK h.2⟩) e).2
      exact hk (by rw [h1]; exact h.2)
    · rintro ⟨⟨l, k, hl, rfl⟩, hg⟩
      by_cases hk : (k : G) ∈ H
      · exact ⟨l, ⟨k, hk⟩, hl, rfl⟩
      · exact absurd ⟨(l, k), ⟨mem_closedBall_zero_iff.2 hl.le, hk⟩, rfl⟩ hg

/-- The local section for the open subgroup `H` of `K` has the same values as the one for `K`. -/
theorem LocalSection.ofIsOpen_apply (s : LocalSection K L) (hHK : H ≤ K)
    (ho : IsOpen (H.subgroupOf K : Set K))
    (hL : ∀ (h : H) (l : L), h • l = (⟨h, hHK h.2⟩ : K) • l) (l : L) :
    s.ofIsOpen hHK ho hL l = s l := rfl

end Section

/-! ### The tangent representation -/

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G]
  {H K : Subgroup G} (hH : IsClosed (H : Set G)) {hK : IsClosed (K : Set G)}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [DistribMulAction K L] [DistribMulAction H L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I K} {ι : L →ₗ[ℝ] LeftInvariantDerivation I G}

/-- **The tangent space of** `G/H` for an open subgroup `H` of `K`: a linear lift `ι : L → 𝔤` of an
isomorphism of `L` with the tangent space of `G/K` gives an isomorphism of `L` with the tangent
space of `G/H`. -/
def tangentEquivOfIsOpen (hHK : H ≤ K) (ho : IsOpen (H.subgroupOf K : Set K))
    (hι : IsTangentLift I hK θ.toLinearMap ι) : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H :=
  LinearEquiv.ofBijective ((cosetDifferential I hH).comp ι) (by
    have h1 := lieSubalgebraOfSubgroup_eq_of_isOpen (I := I) hH hK hHK ho
    have h2 := hι.isCompl.2
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun l hl ↦ ?_
      have h3 : ι l ∈ lieSubalgebraOfSubgroup (I := I) K := by
        rw [← h1]
        exact (cosetDifferential_eq_zero_iff I hH _).1 hl
      refine θ.injective ((hι.cosetDifferential_apply l).symm.trans ?_)
      exact ((cosetDifferential_eq_zero_iff I hK _).2 h3).trans (map_zero θ).symm
    · intro y
      obtain ⟨X, rfl⟩ := surjective_cosetDifferential I hH y
      obtain ⟨_, ⟨l, rfl⟩, Z, hZ, rfl⟩ := Submodule.mem_sup.1
        (h2.sup_eq_top.symm ▸ Submodule.mem_top : X ∈ _)
      refine ⟨l, ?_⟩
      have h4 : cosetDifferential I hH Z = 0 :=
        (cosetDifferential_eq_zero_iff I hH _).2 (by rw [h1]; exact hZ)
      rw [map_add, h4, add_zero]
      rfl)

/-- The lift `ι` is a lift of the isomorphism for `H`. -/
theorem IsTangentLift.ofIsOpen (hHK : H ≤ K) (ho : IsOpen (H.subgroupOf K : Set K))
    (hL : ∀ (h : H) (l : L), h • l = (⟨h, hHK h.2⟩ : K) • l)
    (hι : IsTangentLift I hK θ.toLinearMap ι) :
    IsTangentLift I hH (tangentEquivOfIsOpen hH hHK ho hι).toLinearMap ι where
  cosetDifferential_apply _ := rfl
  map_smul h l := by rw [hL, hι.map_smul]

/-- The isomorphism of `L` with the tangent space of `G/H` is equivariant. -/
theorem tangentEquivOfIsOpen_smul (hHK : H ≤ K) (ho : IsOpen (H.subgroupOf K : Set K))
    (hL : ∀ (h : H) (l : L), h • l = (⟨h, hHK h.2⟩ : K) • l)
    (hι : IsTangentLift I hK θ.toLinearMap ι) (h : H) (l : L) :
    letI := cosetIsotropyAction I hH
    tangentEquivOfIsOpen hH hHK ho hι (h • l) = h • tangentEquivOfIsOpen hH hHK ho hι l := by
  let _ := cosetIsotropyAction I hH
  change cosetDifferential I hH (ι (h • l)) = h • cosetDifferential I hH (ι l)
  rw [hL, hι.map_smul]
  exact cosetDifferential_Ad I hH h (ι l)

/-- **Sections of the form** `l ↦ exp(r ι(l))`: a section of this form for `K` has this form for the
open subgroup `H` of `K`. -/
theorem IsTangentSection.ofIsOpen [IsTopologicalGroup G] [CompactSpace K] [FiniteDimensional ℝ L]
    {s : LocalSection K L} (hs : IsTangentSection I hK θ s) (hHK : H ≤ K)
    (ho : IsOpen (H.subgroupOf K : Set K))
    (hL : ∀ (h : H) (l : L), h • l = (⟨h, hHK h.2⟩ : K) • l) :
    ∃ θ' : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H,
      IsTangentSection I hH θ' (s.ofIsOpen hHK ho hL) ∧
        letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ' (h • l) = h • θ' l := by
  obtain ⟨ι, hι, r, hr, h⟩ := hs
  exact ⟨tangentEquivOfIsOpen hH hHK ho hι, ⟨ι, hι.ofIsOpen hH hHK ho hL, r, hr, h⟩,
    tangentEquivOfIsOpen_smul hH hHK ho hL hι⟩

end Tangent

end TopComb
