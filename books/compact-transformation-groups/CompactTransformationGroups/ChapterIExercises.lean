module

public import TopComb.TransformationGroups.ExercisesIOrbitSpaces
public import TopComb.TransformationGroups.ExercisesIInvariantMetric

/-!
# Exercises for Chapter I

Statements of Exercises 1, 2, 4, 9, 12 and 13 of Chapter I of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), pp. 67–69.

Encodings, as in `ChapterI.lean`. A `G`-space is a Hausdorff space `X` with a continuous action of
a Hausdorff topological group `G`; "map" means continuous map. The orbit space `X/G` is
`MulAction.orbitRel.Quotient G X`. For a normal subgroup `N`, the action of `G/N` on `X/N`,
`(g N)(N x) = N (g x)`, is `TopComb.normalQuotientMulAction X N`. For `A ⊆ X`, the subgroup
`G_A = {g | g a = a for all a ∈ A}` is Mathlib's `fixingSubgroup G A`, and the fixed set `X^H` of
a subgroup `H` is `MulAction.fixedPoints H X`. The orbit types `𝒪_G` are `OrbitType G`, the
conjugacy classes of subgroups, ordered by subconjugacy; the book orders orbit types the other
way (`type(G/H) ≤ type(G/K)` when `K` is conjugate to a subgroup of `H`, p. 42), so the set of
types `≤ type(G/H)` is `Set.Ici (OrbitType.mk H)`. The orbit structure `τ : X/G → 𝒪_G` is
`TopComb.orbitStructure G`. The space `Map^G(G/H, G/K)` of equivariant maps with the
compact-open topology is the subspace of equivariant maps of `C(G ⧸ H, G ⧸ K)`. A metric
`G`-space is a `MetricSpace X` with a continuous action, and an equivalent metric is a metric
structure on `X` with the same topology.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb

namespace CompactTransformationGroups

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- **Exercise I.1** (p. 67). Let `X` be a `G`-space and let `N` be a normal subgroup of `G`. Then
`(g N)(N x) = N (g x)` is a (continuous) action of `G/N` on `X/N`, and there is a natural
homeomorphism `(X/N)/(G/N) ≈ X/G`, `G/N (N x) ↦ G x`. -/
theorem exercise_I_1 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    (N : Subgroup G) [N.Normal] :
    letI := normalQuotientMulAction X N
    ContinuousSMul (G ⧸ N) (orbitRel.Quotient N X) ∧
      (∀ (g : G) (x : X),
        (g : G ⧸ N) • Quotient.mk (orbitRel N X) x = Quotient.mk (orbitRel N X) (g • x)) ∧
      ∃ e : orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X) ≃ₜ orbitRel.Quotient G X,
        ∀ x : X, e (Quotient.mk _ (Quotient.mk (orbitRel N X) x)) = Quotient.mk (orbitRel G X) x :=
  ⟨continuousSMul_normalQuotient X N, normalQuotient_smul_mk X N,
    normalQuotientOrbitHomeomorph X N, normalQuotientOrbitHomeomorph_mk X N⟩

/-- **Exercise I.2** (p. 67), parts (i)–(iv) and the closure operator. For a `G`-space `X` and
`A ⊆ X` let `G_A = {g | g a = a for all a ∈ A}` and `A' = X^{G_A}`. Then (i) `A ⊆ B` implies
`G_A ⊇ G_B`; (ii) `H ⊆ K` implies `X^H ⊇ X^K`; (iii) `A' ⊇ A`; (iv) `A'' = A'`; and `A ↦ A'` is a
closure operator (monotone, extensive and idempotent). -/
theorem exercise_I_2 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X] :
    (∀ A B : Set X, A ⊆ B → fixingSubgroup G B ≤ fixingSubgroup G A) ∧
      (∀ H K : Subgroup G, H ≤ K → fixedPoints K X ⊆ fixedPoints H X) ∧
      (∀ A : Set X, A ⊆ fixedPoints (fixingSubgroup G A) X) ∧
      (∀ A : Set X, fixedPoints (fixingSubgroup G (fixedPoints (fixingSubgroup G A) X)) X =
        fixedPoints (fixingSubgroup G A) X) ∧
      ∃ c : ClosureOperator (Set X), ∀ A, c A = fixedPoints (fixingSubgroup G A) X :=
  ⟨fun _ _ => fixingSubgroup_anti, fun _ _ => fixedPoints_anti, subset_fixedClosure,
    fixedClosure_fixedClosure, fixedClosureOperator G X, fun _ => rfl⟩

/-- **Exercise I.2** (p. 67), part (v): `A' ∪ B' ⊆ (A ∪ B)'`, with `A' = X^{G_A}`. -/
theorem exercise_I_2_union [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    (A B : Set X) :
    fixedPoints (fixingSubgroup G A) X ∪ fixedPoints (fixingSubgroup G B) X ⊆
      fixedPoints (fixingSubgroup G (A ∪ B)) X :=
  union_fixedClosure_subset A B

/-- **Exercise I.2** (p. 67), part (v), the reverse inclusion. For the symmetric group of
`{0, 1, 2}` acting on `{0, 1, 2}`, `A = {0}` and `B = {1}`, the sets `(A ∪ B)'` and `A' ∪ B'`
are different. -/
theorem exercise_I_2_union_example :
    fixedPoints (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} ∪ {1} : Set (Fin 3))) (Fin 3) ≠
      fixedPoints (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))) (Fin 3) ∪
        fixedPoints (fixingSubgroup (Equiv.Perm (Fin 3)) ({1} : Set (Fin 3))) (Fin 3) :=
  fixedClosure_union_ne_perm

/-- **Exercise I.4** (p. 68). For a compact group `G`, `TopComb.orbitTypeTopology G` is the
smallest topology on the set `𝒪_G` of orbit types in which `{t | t ≤ type(G/H)}` is closed for
every subgroup `H` of `G`, closed or not. With this topology the orbit structure `X/G → 𝒪_G` of a
`G`-space `X`, which sends an orbit to its type, is continuous. -/
theorem exercise_I_4 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] :
    (∀ H : Subgroup G, IsClosed[orbitTypeTopology G] (Ici (OrbitType.mk H))) ∧
      (∀ t : TopologicalSpace (OrbitType G),
        (∀ H : Subgroup G, IsClosed[t] (Ici (OrbitType.mk H))) → t ≤ orbitTypeTopology G) ∧
      Continuous[_, orbitTypeTopology G] (orbitStructure G (X := X)) :=
  ⟨isClosed_Ici_orbitTypeTopology G, fun t => (le_orbitTypeTopology_iff G t).2,
    continuous_orbitStructure⟩

/-- **Exercise I.9** (p. 69). For a compact group `G`, each neighbourhood `U` of an orbit `G(x)`
in a `G`-space contains an invariant (open) neighbourhood of `G(x)`. -/
theorem exercise_I_9 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] {x : X} {U : Set X} (hU : U ∈ 𝓝ˢ (orbit G x)) :
    ∃ V : Set X, IsOpen V ∧ (∀ g : G, ∀ y ∈ V, g • y ∈ V) ∧ orbit G x ⊆ V ∧ V ⊆ U :=
  exists_isOpen_invariant_subset hU

/-- **Exercise I.12** (p. 69). For subgroups `H`, `K` of `G`, `a⁻¹K ↦ R_a^{K,H}`, with
`R_a^{K,H}(gH) = g a⁻¹ K`, is a homeomorphism `(G/K)^H ≅ Map^G(G/H, G/K)` of the fixed set of
`H` on `G/K` onto the space of equivariant maps `G/H → G/K` with the compact-open topology. -/
theorem exercise_I_12 [IsTopologicalGroup G] [T2Space G] (H K : Subgroup G) :
    ∃ e : fixedPoints H (G ⧸ K) ≃ₜ {f : C(G ⧸ H, G ⧸ K) // ∀ (g : G) r, f (g • r) = g • f r},
      ∀ (a : G) (ha : ((a⁻¹ : G) : G ⧸ K) ∈ fixedPoints H (G ⧸ K)) (g : G),
        (e ⟨_, ha⟩).1 (g : G ⧸ H) = ((g * a⁻¹ : G) : G ⧸ K) :=
  ⟨fixedCosetEquivariantMapHomeomorph H K, fixedCosetEquivariantMapHomeomorph_apply H K⟩

/-- **Exercise I.13** (p. 69), first part. For a compact group `G` acting on a metric space `X`, the
topology of `X` is also given by a metric for which every element of `G` acts as an isometry. -/
theorem exercise_I_13_part1 {Y : Type*} [hY : MetricSpace Y] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ m : MetricSpace Y,
      m.toUniformSpace.toTopologicalSpace = hY.toUniformSpace.toTopologicalSpace ∧
        ∀ (g : G) (x y : Y), @dist Y m.toDist (g • x) (g • y) = @dist Y m.toDist x y :=
  ⟨invariantMetric G, invariantMetric_topology_eq G, dist_invariantMetric_smul G⟩

/-- **Exercise I.13** (p. 69), second part: the invariant metric cannot in general be chosen
uniformly equivalent. The compact group `ℤˣ = {±1}` acts continuously on the positive reals
`(0, ∞)` (with the metric of `ℝ`) by `x ↦ x^{±1}`, and no invariant metric on `(0, ∞)` gives the
same uniform structure as the metric of `ℝ`. -/
theorem exercise_I_13_part2 :
    CompactSpace ℤˣ ∧ ContinuousSMul ℤˣ InversionSpace ∧
      (∀ (u : ℤˣ) (x : InversionSpace), (u • x).val = x.val ^ (u : ℤ)) ∧
      ∀ m : MetricSpace InversionSpace,
        (∀ (u : ℤˣ) (x y : InversionSpace),
          @dist _ m.toDist (u • x) (u • y) = @dist _ m.toDist x y) →
        m.toUniformSpace ≠ InversionSpace.instMetricSpace.toUniformSpace :=
  ⟨inferInstance, inferInstance, InversionSpace.val_smul, invariantMetric_uniformSpace_ne⟩

end CompactTransformationGroups
