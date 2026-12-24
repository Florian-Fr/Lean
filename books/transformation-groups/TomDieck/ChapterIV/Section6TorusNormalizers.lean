module

public import TopComb.TransformationGroups.TorusNormalizers.BorelSerre

/-!
# Chapter IV, Section 6: subgroups of normalizers of maximal tori

Proposition (6.13) of Chapter IV of T. tom Dieck, *Transformation Groups* (pp. 265–266), due to
A. Borel and J.-P. Serre: a subgroup of a compact Lie group with a chain of normal subgroups whose
factors are tori or finite cyclic groups is contained in the normalizer of a maximal torus.

* `TopComb.IsTorusOrCyclicFactor K H` says that `K` is normal in `H` and that `H/K`, with the
  quotient topology, is isomorphic as a topological group to a product of circles, or is a finite
  cyclic group;
* `TauCeti.Lie.IsMaximalTorus T` says that `T` is maximal among the compact connected commutative
  subgroups of `G`.
-/

public section

open TauCeti.Lie TopComb

open scoped ContDiff Manifold

namespace TomDieck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

include I in
/-- **Proposition IV.(6.13)** (p. 265). Let `A` be a subgroup of a compact Lie group `G` which has a
chain `{e} = A_n ⊆ … ⊆ A_0 = A` of normal subgroups of `A` such that each `A_i / A_{i+1}` is either
a torus or finite cyclic. Then `A` is contained in the normalizer of a suitable maximal torus
of `G`. -/
theorem proposition_IV_6_13 (A : Subgroup G) (n : ℕ) (F : ℕ → Subgroup G) (h0 : F 0 = A)
    (hn : F n = ⊥) (hle : ∀ i < n, F (i + 1) ≤ F i)
    (hnormal : ∀ i ≤ n, ((F i).subgroupOf A).Normal)
    (hfactor : ∀ i < n, IsTorusOrCyclicFactor (F (i + 1)) (F i)) :
    ∃ T : Subgroup G, IsMaximalTorus T ∧ A ≤ Subgroup.normalizer (T : Set G) :=
  exists_isMaximalTorus_le_normalizer I h0 hn hle hnormal hfactor

end TomDieck
