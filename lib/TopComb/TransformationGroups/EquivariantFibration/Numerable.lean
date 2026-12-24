module

public import TopComb.TransformationGroups.EquivariantFibration.Basic
public import TopComb.TransformationGroups.EquivariantFibration.PartialLifts
public import TopComb.TransformationGroups.InvariantPartitions

/-!
# Equivariant fibrations over a numerable covering

**The uniformization theorem of Hurewicz for `G`-maps** (T. tom Dieck, *Transformation Groups*,
Exercise I.(7.5).5). A `G`-map `p : E → B` is a `G`-fibration if its restrictions
`p⁻¹(V_j) → V_j` to the members of a numerable covering of `B` by `G`-subsets are `G`-fibrations.

* `TopComb.isEquivariantFibration_of_partitionOfUnity`: for an arbitrary group `G` and a partition
  of unity on `B` by `G`-invariant functions.
* `TopComb.isEquivariantFibration_of_partitionOfUnity_of_compactSpace`: for a compact group and an
  arbitrary locally finite partition of unity, which is made invariant by averaging.
* `TopComb.isEquivariantFibration_of_paracompactSpace`: for a compact group and an open covering of
  a paracompact Hausdorff space.

In all three statements the hypothesis and the conclusion refer to test spaces in the same
universe `w`, which is arbitrary: the test spaces for the restrictions are open `G`-subsets of the
test space for `p`. The proof follows A. Dold, *Partitions of unity in the theory of fibrations*,
Ann. of Math. 78 (1963), Theorem 4.8.
-/

@[expose] public section

open Set Topology unitInterval Function

universe w u v

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] {E : Type u} {B : Type v} [TopologicalSpace E]
  [TopologicalSpace B] [MulAction G E] [MulAction G B] {ι : Type*} {p : EquivariantMap G E B}

/-- A `G`-homotopy with values in `B` can be lifted over the set of those `(x, t)` at which it takes
values in a `G`-subset `V` of `B` over which `p` is a `G`-fibration. -/
theorem IsEquivariantFibration.liftsOver {V : SubMulAction G B}
    (hV : IsEquivariantFibration.{w} (p.restrictPreimage V)) {X : Type w} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {H : C(I × X, B)}
    (hH : ∀ (g : G) t x, H (t, g • x) = g • H (t, x)) :
    LiftsOver G p H {z | H (z.2, z.1) ∈ V} := by
  intro O _ θ hθ hV' k hk h0
  obtain ⟨K, hKe, hKp, hK0⟩ := hV O
    ⟨⟨fun x => ⟨k x, by
      rw [mem_equivariantPreimage, h0]
      exact hV' 0 x⟩, by fun_prop⟩, fun g x => Subtype.ext (hk g x)⟩
    ⟨fun z => ⟨H (θ z, z.2), hV' z.1 z.2⟩, by fun_prop⟩
    (fun g t x => Subtype.ext (by
      change H (θ (t, g • x), g • (x : X)) = g • H (θ (t, x), x)
      rw [hθ, hH]))
    (fun x => Subtype.ext (h0 x).symm)
  exact ⟨⟨fun z => (K z : E), by fun_prop⟩, fun g s x => congrArg Subtype.val (hKe g s x),
    fun s x => congrArg Subtype.val (hKp (s, x)), fun x => congrArg Subtype.val (hK0 x)⟩

/-- **Local-to-global theorem for `G`-fibrations** (tom Dieck, *Transformation Groups*, Exercise
I.(7.5).5, for every topological group `G`). Let `(V_j)` be `G`-subsets of `B` and `(ρ_j)` a
locally finite partition of unity on `B` by `G`-invariant functions with `{ρ_j ≠ 0} ⊆ V_j`. If each
restriction `p⁻¹(V_j) → V_j` is a `G`-fibration, for test spaces in a universe `w`, then `p` is a
`G`-fibration, for test spaces in the same universe. -/
theorem isEquivariantFibration_of_partitionOfUnity (V : ι → SubMulAction G B)
    (ρ : PartitionOfUnity ι B) (hρ : ∀ i (g : G) b, ρ i (g • b) = ρ i b)
    (hρV : ∀ i, support (ρ i) ⊆ V i)
    (hp : ∀ i, IsEquivariantFibration.{w} (p.restrictPreimage (V i))) :
    IsEquivariantFibration.{w} p := by
  intro X _ _ _ f φ hφ h0
  let h : C(X × I, B) := ⟨fun z => φ (z.2, z.1), by fun_prop⟩
  let π : PartitionOfUnity ι (X × I) :=
    { toFun := fun i => (ρ i).comp h
      locallyFinite' := ρ.locallyFinite.preimage_continuous h.continuous
      nonneg' := fun i x => ρ.nonneg i (h x)
      sum_eq_one' := fun x _ => ρ.sum_eq_one (mem_univ (h x))
      sum_le_one' := fun x => ρ.sum_le_one (h x) }
  refine exists_lift_of_liftsOver (G := G) (p := p) (H := φ) π (fun i g x t => ?_) (fun i => ?_)
    f.continuous f.map_smul h0
  · change ρ i (φ (t, g • x)) = ρ i (φ (t, x))
    rw [hφ, hρ]
  · intro O hO θ hθ hW
    exact (hp i).liftsOver hφ O hO θ hθ fun s x => hρV i (hW s x)

/-- **Local-to-global theorem for `G`-fibrations, `G` compact** (tom Dieck, *Transformation
Groups*, Exercise I.(7.5).5). Let `G` be compact and `(V_j)` a numerable covering of `B` by
`G`-subsets: there is a locally finite partition of unity `(ρ_j)` with `{ρ_j ≠ 0} ⊆ V_j`. If each
restriction `p⁻¹(V_j) → V_j` is a `G`-fibration, for test spaces in a universe `w`, then `p` is a
`G`-fibration, for test spaces in the same universe. -/
theorem isEquivariantFibration_of_partitionOfUnity_of_compactSpace [IsTopologicalGroup G]
    [CompactSpace G] [ContinuousSMul G B] (V : ι → SubMulAction G B) (ρ : PartitionOfUnity ι B)
    (hρV : ∀ i, support (ρ i) ⊆ V i)
    (hp : ∀ i, IsEquivariantFibration.{w} (p.restrictPreimage (V i))) :
    IsEquivariantFibration.{w} p := by
  refine isEquivariantFibration_of_partitionOfUnity V (averagePartitionOfUnity (G := G) ρ)
    (fun i g b => invariantAverage_smul _ g b) (fun i b hb => ?_) hp
  obtain ⟨g, hg⟩ := exists_ne_zero_of_invariantAverage_ne_zero hb
  simpa using (V i).smul_mem g⁻¹ (hρV i hg)

/-- For a compact group `G` and a paracompact Hausdorff `G`-space `B`, a `G`-map `p : E → B` is a
`G`-fibration if it is one over the members of an open covering of `B` by `G`-subsets. -/
theorem isEquivariantFibration_of_paracompactSpace [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G B] [T2Space B] [ParacompactSpace B] (V : ι → SubMulAction G B)
    (hVo : ∀ i, IsOpen (V i : Set B)) (hV : ∀ b, ∃ i, b ∈ V i)
    (hp : ∀ i, IsEquivariantFibration.{w} (p.restrictPreimage (V i))) :
    IsEquivariantFibration.{w} p := by
  obtain ⟨ρ, hρ, hρi⟩ := exists_invariant_partitionOfUnity_isSubordinate (G := G)
    (fun i => (V i : Set B)) hVo (fun i g x hx => (V i).smul_mem g hx)
    (eq_univ_of_forall fun b => mem_iUnion.2 (hV b))
  exact isEquivariantFibration_of_partitionOfUnity V ρ hρi
    (fun i => (subset_tsupport _).trans (hρ i)) hp

end TopComb
