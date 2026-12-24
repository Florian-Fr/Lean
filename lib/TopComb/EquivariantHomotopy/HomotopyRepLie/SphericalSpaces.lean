module

public import TopComb.EquivariantHomotopy.HomotopyRep.HomotopyTypes
public import TopComb.EquivariantRetracts.Characterization
public import TopComb.TransformationGroups.LashofComplex

/-!
# Homotopy representations of compact Lie groups and spaces with spherical fixed sets

T. tom Dieck, *Transformation Groups*, II (10.1)–(10.3), pp. 168–169, and the conventions of p. 171,
for a topological group `G`, in the applications a compact Lie group.

* `HomotopyRep.IsHomotopyRep X d`: the space `X` is `G`-homotopy equivalent to a `G`-complex which
  satisfies the conditions (i)–(iv) of (10.1) with the dimension function `d`. As in the source, a
  homotopy representation is considered up to `G`-homotopy equivalence.
* `HomotopyRep.SphericalSpace X d`: a paracompact Hausdorff `G`-space with finitely many orbit types
  for which `X^H` is a homotopy `(d(H) - 1)`-sphere of covering dimension `d(H) - 1`, for all
  subgroups `H`. No cells are required. The results (10.12)–(10.17) hold for these spaces.
* `HomotopyRep.Geometric.spherical`: the complexes which satisfy (10.1)(i)–(iv) are such spaces.
* `HomotopyRep.sphericalSpace_linear`: unit spheres of orthogonal representations of compact Lie
  groups are such spaces.
* `HomotopyRep.closureDim d`: the function `H ↦ d(H̄)`. The fixed sets of `H` and of its closure
  agree, so that only the values at closed subgroups are relevant.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u v

namespace TopComb

section OrbitTypes

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- A subgroup of a topological group and its closure have the same fixed points on a Hausdorff
space. -/
theorem fixedPoints_topologicalClosure [IsTopologicalGroup G] (H : Subgroup G) :
    fixedPoints H.topologicalClosure X = fixedPoints H X := by
  ext x
  rw [mem_fixedPoints_iff_le_stabilizer, mem_fixedPoints_iff_le_stabilizer]
  refine ⟨H.le_topologicalClosure.trans, fun h => H.topologicalClosure_minimal h ?_⟩
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const :
    Continuous fun g : G => g • x)

/-- **Orbit types of a closed subgroup.** If a compact Lie group `G` acts on a Hausdorff space
with finitely many orbit types, so does every closed subgroup of `G`. -/
theorem finite_orbitTypes_subgroup [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : (range (orbitTypeOf H : X → OrbitType H)).Finite := by
  have := hG.isTopologicalGroup
  have := hX.to_subtype
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hc (x : X) : IsClosed (stabilizer G x : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const :
      Continuous fun g : G => g • x)
  choose x hx using fun τ : range (orbitTypeOf G : X → OrbitType G) => τ.2
  refine (finite_iUnion fun τ => ?_ :
    (⋃ τ, range (orbitTypeOf H : G ⧸ stabilizer G (x τ) → OrbitType H)).Finite).subset ?_
  · have : IsClosed (stabilizer G (x τ) : Set G) := hc _
    have h : IsGENR G (G ⧸ stabilizer G (x τ)) := isGENR_of_isPretransitive hG
    exact IsGENR.finite_range_orbitTypeOf (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hH)
      (h.of_monoidHom H.subtype continuous_subtype_val fun _ _ => rfl)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hx ⟨_, y, rfl⟩).symm
    refine mem_iUnion.2 ⟨⟨_, y, rfl⟩, (a⁻¹ : G), ?_⟩
    refine congrArg OrbitType.mk (Subgroup.ext fun h => ?_)
    have h1 : stabilizer G y =
        (stabilizer G (x ⟨_, y, rfl⟩)).map (MulAut.conj a⁻¹).toMonoidHom := by
      rw [← ha, Subgroup.map_map]
      ext g
      simp [mul_assoc]
    have h2 : h • y = y ↔ (h : G) ∈ stabilizer G y := Iff.rfl
    rw [mem_stabilizer_iff, mem_stabilizer_iff, h2, h1, Subgroup.mem_map_equiv]
    change ((h : G) • ((a⁻¹ : G) : G ⧸ stabilizer G (x ⟨_, y, rfl⟩))) = _ ↔ _
    rw [MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq]
    simp [mul_assoc]

end OrbitTypes

namespace HomotopyRep

open HomotopySphere GHType

section Definition

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Homotopy representations** (tom Dieck, II (10.1), with the condition (iv) of p. 171). The
`G`-space `X` is a homotopy representation with the dimension function `d` if it is `G`-homotopy
equivalent to a finite-dimensional `G`-complex `Z` with finitely many orbit types such that, for
each closed subgroup `H`, the space `Z^H` is a homotopy `(d(H) - 1)`-sphere of covering dimension
`d(H) - 1`. -/
def IsHomotopyRep (X : Type u) [TopologicalSpace X] [MulAction G X] (d : Subgroup G → ℕ) : Prop :=
  ∃ Z : GSpaceCat.{u} G, Geometric Z d ∧ GHomotopyEquivalent G X Z

variable {X Y : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  {d d' : Subgroup G → ℕ}

/-- A `G`-complex with the conditions (10.1)(i)–(iv) is a homotopy representation. -/
theorem Geometric.isHomotopyRep (h : Geometric X d) : IsHomotopyRep X d :=
  have := h.continuous
  ⟨⟨X⟩, h, .refl G X⟩

/-- Being a homotopy representation is a property of the `G`-homotopy type. -/
theorem IsHomotopyRep.congr (h : IsHomotopyRep X d) (e : GHomotopyEquivalent G Y X) :
    IsHomotopyRep Y d :=
  let ⟨Z, hZ, e'⟩ := h
  ⟨Z, hZ, e.trans e'⟩

/-- The function `d` is the dimension function of a homotopy representation. -/
theorem IsHomotopyRep.hasDimensions (h : IsHomotopyRep X d) : HasDimensions X d :=
  let ⟨_, hZ, e⟩ := h
  e.hasDimensions hZ.spheres

end Definition

section Spherical

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  [MulAction G X] {d : Subgroup G → ℕ}

/-- **Spaces with spherical fixed sets.** The paracompact Hausdorff `G`-space `X` has finitely
many orbit types, and for every subgroup `H` the fixed set `X^H` is a homotopy
`(d(H) - 1)`-sphere of covering dimension `d(H) - 1`. -/
structure SphericalSpace (X : Type v) [TopologicalSpace X] [MulAction G X]
    (d : Subgroup G → ℕ) : Prop where
  continuous : ContinuousSMul G X
  t2 : T2Space X
  paracompact : ParacompactSpace X
  orbitTypes : (range (orbitTypeOf G : X → OrbitType G)).Finite
  spheres : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H)
  dimension : ∀ H : Subgroup G, HasExpectedDimension (fixedPoints H X) (d H)

/-- The function `H ↦ d(H̄)`, which depends only on the values of `d` at closed subgroups. -/
def closureDim [IsTopologicalGroup G] (d : Subgroup G → ℕ) (H : Subgroup G) : ℕ :=
  d H.topologicalClosure

/-- At closed subgroups the functions `d` and `closureDim d` agree. -/
theorem closureDim_of_isClosed [IsTopologicalGroup G] (d : Subgroup G → ℕ) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : closureDim d H = d H := by
  rw [closureDim, le_antisymm (H.topologicalClosure_minimal le_rfl hH) H.le_topologicalClosure]

/-- **Homotopy representations have spherical fixed sets**: a `G`-complex with the conditions
(10.1)(i)–(iv), `G` a compact group, is a `SphericalSpace`. -/
theorem Geometric.spherical [IsTopologicalGroup G] [CompactSpace G] (h : Geometric X d) :
    SphericalSpace X (closureDim d) := by
  have := h.continuous
  obtain ⟨K, -⟩ := h.bounded
  have := Lashof.t2_of_complex K
  refine ⟨h.continuous, inferInstance, Lashof.paracompact_of_complex K, h.orbitTypes,
    fun H => ?_, fun H => ?_⟩
  · have h1 := h.spheres _ H.isClosed_topologicalClosure
    rwa [fixedPoints_topologicalClosure] at h1
  · have h1 := h.dimension _ H.isClosed_topologicalClosure
    rwa [fixedPoints_topologicalClosure] at h1

namespace SphericalSpace

variable (h : SphericalSpace X d)

include h

/-- The function `d` is the dimension function in the sense of (10.3). -/
theorem hasDimensions : HasDimensions X d := fun H _ => h.spheres H

/-- `d(H)` is zero exactly if `X^H` is empty. -/
theorem dim_eq_zero_iff {H : Subgroup G} : d H = 0 ↔ fixedPoints H X = ∅ := by
  rw [(h.spheres H).zero_iff, isEmpty_coe_sort]

/-- The covering dimension of `X^H` is less than `d(H)`. -/
theorem hasCoveringDimLT (H : Subgroup G) : HasCoveringDimLT (fixedPoints H X) (d H) :=
  (hasExpectedDimension_iff.1 (h.dimension H)).1

/-- A number `k` with `dim X^H < k` is at least `d(H)`. -/
theorem le_of_hasCoveringDimLT {H : Subgroup G} {k : ℕ}
    (hk : HasCoveringDimLT (fixedPoints H X) k) : d H ≤ k :=
  not_lt.1 fun hlt => (hasExpectedDimension_iff.1 (h.dimension H)).2 k hlt hk

/-- The fixed sets are closed. -/
theorem isClosed_fixedPoints (H : Subgroup G) : IsClosed (fixedPoints H X) := by
  have := h.continuous
  have := h.t2
  exact isClosed_fixedPoints_of_subgroup H

/-- The isotropy groups are closed. -/
theorem isClosed_stabilizer (x : X) : IsClosed (stabilizer G x : Set G) := by
  have := h.continuous
  have := h.t2
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const :
    Continuous fun g : G => g • x)

/-- The dimension of the fixed sets decreases when the group increases. -/
theorem antitone {H K : Subgroup G} (hle : H ≤ K) : d K ≤ d H := by
  refine h.le_of_hasCoveringDimLT ?_
  have hs : fixedPoints K X ⊆ fixedPoints H X := fun x hx g => hx ⟨g, hle g.2⟩
  let f : fixedPoints K X → fixedPoints H X := Set.inclusion hs
  have hf : IsClosedEmbedding f :=
    ⟨.inclusion hs, by
      rw [range_inclusion]
      exact (h.isClosed_fixedPoints K).preimage continuous_subtype_val⟩
  exact hf.hasCoveringDimLT (h.hasCoveringDimLT H)

/-- A subgroup and its closure have the same dimension. -/
theorem dim_topologicalClosure [IsTopologicalGroup G] (H : Subgroup G) :
    d H.topologicalClosure = d H := by
  have := h.continuous
  have := h.t2
  have h1 := h.spheres H.topologicalClosure
  rw [fixedPoints_topologicalClosure] at h1
  exact h1.unique (h.spheres H)

/-- Subgroups with the same fixed set have the same dimension. -/
theorem dim_eq_of_fixedPoints_eq {H K : Subgroup G} (he : fixedPoints H X = fixedPoints K X) :
    d H = d K := by
  have h1 := h.spheres H
  rw [he] at h1
  exact h1.unique (h.spheres K)

end SphericalSpace

end Spherical

section Linear

variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MulAction G V] [ContinuousSMul G V]

/-- **Linear spheres.** The unit sphere of an orthogonal representation of a compact Lie group is a
`SphericalSpace`; its dimension function is `H ↦ dim V^H` (tom Dieck, II (10.2)). -/
theorem sphericalSpace_linear (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsLinearIsometricAction G V) (ha : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v) :
    SphericalSpace h.sphere (LinearSphere.dim h ha) := by
  have : CompactSpace h.sphere := by
    have h1 : (h.sphere : Set V) = Metric.sphere 0 1 := Set.ext fun v => by
      rw [SetLike.mem_coe, h.mem_sphere_iff, mem_sphere_zero_iff_norm]
    exact isCompact_iff_compactSpace.1 (h1 ▸ isCompact_sphere 0 1)
  refine ⟨⟨?_⟩, inferInstance, inferInstance, finite_range_orbitTypeOf_sphere hG h ha,
    fun H => (LinearSphere.spheres h ha H).1, fun H => (LinearSphere.spheres h ha H).2⟩
  exact (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

end Linear

end HomotopyRep

end TopComb
