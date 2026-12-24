module

public import TopComb.BorelCech.FiniteGroups

/-!
# Chapter VII, Section 1: the definition of `Ȟⁿ(X_G; K)`

Bredon, *Introduction to Compact Transformation Groups*, pp. 369–370. The book takes a compact Lie
group `G`, a universal bundle `EG → BG` over a CW complex with finite skeleta `BG^N`, the preimages
`E_G^N` of the skeleta and the associated spaces `X_G^N = X ×_G E_G^N`. The restriction
`Ȟⁿ(X_G^{N+1}; K) → Ȟⁿ(X_G^N; K)` is an isomorphism for `n < N`, and the book defines
`Ȟⁿ(X_G; K) = lim_N Ȟⁿ(X_G^N; K)`.

* `EG` is Milnor's join `MilnorJoin G` of countably many copies of `G`. The space `E_N`,
  `TopComb.JoinStages.stage G N`, is the join of the first `N + 1` copies; for compact `G` it is
  compact. These spaces take the place of `E_G^N`.
* `X_G^N` is `E_N ×_G X`, the orbit space of the diagonal action on `E_N × X`, and `A_G^N` is the
  image of `E_N × A`. `Ȟⁿ(X_G^N, A_G^N; M)` is `TopComb.BorelCech.stageCohomology G X N A M n`, the
  Čech cohomology with all open coverings.
* `lim_N Ȟⁿ(X_G^N, A_G^N; M)` is `TopComb.BorelCech.limitCohomology G A M n`: the compatible
  families of classes.
* `Ȟⁿ(EG ×_G X, EG ×_G A; M)` is `TopComb.BorelCech.cohomology G X A M n`.

The results:

* `remark_VII_1_stability`: the restriction to the stage before is an isomorphism for `n < N`;
  `remark_VII_1_limit`: the limit is the group of the stage `N` for `n < N`;
* `remark_VII_1_borel`: the limit is the Čech cohomology of the pair `(EG ×_G X, EG ×_G A)`;
* `remark_VII_1_finite`: for a finite group, for example `ℤ_p`, and a paracompact Hausdorff space
  the limit is the group defined by the invariant coverings of `X`, which is used in the statements
  of `CompactTransformationGroups.ChapterVII.CechBorel` and of the sections after it.

The first three results hold for every topological group `G` and every `G`-space `X`; the case of
the book is that of a compact Lie group and a paracompact space.
-/

@[expose] public section

noncomputable section

open Function MulAction TopComb TopComb.BorelCech TopComb.CechBorel TopComb.JoinStages
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

section Stages

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {A : Set X} (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) {n N : ℕ}

include hA hA' in
/-- **Stability of the groups of the stages** (p. 370). Let `G` be a topological group, for example
a compact Lie group, `X` a `G`-space and `A ⊆ X` closed and invariant. The restriction
`Ȟⁿ(X_G^{N+1}, A_G^{N+1}; M) → Ȟⁿ(X_G^N, A_G^N; M)` is an isomorphism for `n < N`. -/
theorem remark_VII_1_stability (h : n < N) :
    Bijective (stageRestrict (G := G) N.le_succ A M n).hom :=
  bijective_stageRestrict ⟨A, fun g _ hx => hA' g ⟨_, hx, rfl⟩⟩ hA h N.le_succ

include hA hA' in
/-- **The limit is reached at the stages `N > n`** (p. 370): the projection
`lim_N Ȟⁿ(X_G^N, A_G^N; M) → Ȟⁿ(X_G^N, A_G^N; M)` is bijective for `n < N`. -/
theorem remark_VII_1_limit (h : n < N) :
    Bijective fun x : limitCohomology G A M n => x.1 N :=
  bijective_limit_eval ⟨A, fun g _ hx => hA' g ⟨_, hx, rfl⟩⟩ hA h

include hA hA' in
/-- **The limit is the cohomology of the whole space** (cf. p. 370). The restrictions to the stages
induce an isomorphism `Ȟⁿ(EG ×_G X, EG ×_G A; M) → lim_N Ȟⁿ(X_G^N, A_G^N; M)`. Here `EG` is Milnor's
join, and Čech cohomology is formed with all open coverings; no condition on `X × EG` is needed. -/
theorem remark_VII_1_borel : Bijective (toLimit (G := G) A M n) :=
  bijective_toLimit ⟨A, fun g _ hx => hA' g ⟨_, hx, rfl⟩⟩ hA

end Stages

section Finite

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {X : Type}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {R : Type v} [CommRing R]

/-- **The definition by stages and the definition by invariant coverings.** Let `G` be a finite
group, for example `ℤ_p`, let `X` be paracompact Hausdorff and `A ⊆ X` closed and invariant. Then
the group `Ȟⁿ_G(X, A; M)` of the invariant coverings is isomorphic to `lim_N Ȟⁿ(X_G^N, A_G^N; M)`.

The isomorphism `Φ` is determined by the projections `X ← E_N × X → X_G^N`: the pullback of `x` and
the pullback of the component of `Φ x` at `N` agree in `Ȟⁿ_G(E_N × X, E_N × A; M)`, and the second
pullback is an isomorphism for every `N`. -/
theorem remark_VII_1_finite (M : ModuleCat.{v} R) {A : Set X} (hA : IsClosed A)
    (hA' : ∀ g : G, g • A ⊆ A) (n : ℕ) :
    ∃ Φ : CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M) n ≃ₗ[R] limitCohomology G A M n,
      ∀ N, Bijective (orbitsOver.{0, v} (G := G) (stage G N) A M n).hom ∧
        ∀ x, (orbitsOver (stage G N) A M n).hom ((Φ x).1 N) =
          (pullOver (stage G N) A M n).hom x := by
  have : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  refine ⟨(comparison hA hA' M n).trans
    (limitEquiv ⟨A, fun g _ hx => hA' g ⟨_, hx, rfl⟩⟩ hA M n), fun N => ⟨?_, fun x =>
      orbitsOver_toStage_comparison hA hA' N x⟩⟩
  have := Lashof.t2_join G
  have : CompactSpace (stage G N) := isCompact_iff_compactSpace.1 (isCompact_stage N)
  exact bijective_orbitsOver _ (fun g e h => eq_one_of_smul_join g e.1 (congrArg Subtype.val h)) hA'
    M n

end Finite

end CompactTransformationGroups
