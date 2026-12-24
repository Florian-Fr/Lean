module

public import TopComb.TransformationGroups.FixedPointFree.ConnectedLieGroups
public import TopComb.TransformationGroups.FixedPointFree.IcosahedralGroup
public import TopComb.TransformationGroups.FixedPointFree.PeriodicHomeomorphisms

/-!
# Chapter I, Section 8: actions on disks and euclidean spaces with given fixed point set

Bredon, *Introduction to Compact Transformation Groups*, Section I.8.

* Theorem I.8.1 (p. 58): `theorem_I_8_1`, and `theorem_I_8_1_empty` for the empty fixed point set.
* Theorem I.8.3 (p. 61): `theorem_I_8_3`, and `theorem_I_8_3_empty` for the empty fixed point set.
* Theorem I.8.4 (p. 61): `theorem_I_8_4`, and `theorem_I_8_4_empty` for the empty fixed point set.

Encodings. A "finite complex" is a finite simplicial complex: an abstract simplicial complex `K` on
a finite set, with its geometric realization; the complex without vertices is included. "Has the
homotopy type of" is the existence of a homotopy equivalence. "For `n` large" is the existence of a
bound `m` such that the statement holds for all `n ≥ m`; in Theorems I.8.1 and I.8.3 the bound is
explicit. The disk `Dⁿ` is the closed unit ball of `ℝⁿ`, and the icosahedral group is the
alternating group on five letters; this group is finite, so that the continuity of the action is the
continuity of each of its transformations. The period of a self-homeomorphism is its order in the
group of self-homeomorphisms; the period `r` in Theorem I.8.3 is greater than `1`, as in Theorem
I.8.2. A compact Lie group is a compact topological group which is a finite-dimensional real Lie
group (`TopologicalGroup.IsFiniteDimRealLieGroup`).
-/

@[expose] public section

open Metric TopComb
open scoped ContinuousMap

namespace CompactTransformationGroups

/-- **Theorem I.8.1** (p. 58): for every finite complex `K` and every sufficiently large `n` there
is an action of the icosahedral group on the disk `Dⁿ` whose fixed point set has the homotopy type
of `K`. -/
theorem theorem_I_8_1 {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι) {n : ℕ}
    (hn : 2 * Fintype.card ι + 32 < n) :
    ∃ _ : MulAction (alternatingGroup (Fin 5)) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ContinuousConstSMul (alternatingGroup (Fin 5))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        Nonempty (MulAction.fixedPoints (alternatingGroup (Fin 5))
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₕ K.Realization) :=
  exists_mulAction_alternatingGroup_closedBall K hn

/-- **Theorem I.8.1, the empty fixed point set** (p. 58): the icosahedral group acts without a
common fixed point on the disk `Dⁿ`, for every `n > 32`. -/
theorem theorem_I_8_1_empty {n : ℕ} (hn : 32 < n) :
    ∃ _ : MulAction (alternatingGroup (Fin 5)) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ContinuousConstSMul (alternatingGroup (Fin 5))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        MulAction.fixedPoints (alternatingGroup (Fin 5))
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = ∅ :=
  exists_mulAction_alternatingGroup_closedBall_fixedPointFree hn

/-- **Theorem I.8.3** (p. 61): if `r > 1` is not a prime power and `K` is a finite complex, then for
every sufficiently large `n` there is a homeomorphism of `ℝⁿ` of period `r` whose fixed point set
has the homotopy type of `K`. -/
theorem theorem_I_8_3 {r : ℕ} (hr : 1 < r) (hnp : ¬ IsPrimePow r) {ι : Type*} [Fintype ι]
    (K : AbstractSimplicialComplex ι) {n : ℕ} (hn : 8 + 2 * Fintype.card ι ≤ n) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      orderOf T = r ∧ Nonempty ({x // T x = x} ≃ₕ K.Realization) :=
  exists_periodic_homeomorph hr hnp K hn

/-- **Theorem I.8.3, the empty fixed point set** (p. 61): if `r > 1` is not a prime power, then `ℝⁿ`
admits a homeomorphism of period `r` without fixed points, for every `n ≥ 8`. -/
theorem theorem_I_8_3_empty {r : ℕ} (hr : 1 < r) (hnp : ¬ IsPrimePow r) {n : ℕ} (hn : 8 ≤ n) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), orderOf T = r ∧ ∀ x, T x ≠ x :=
  exists_periodic_homeomorph_fixedPointFree hr hnp hn

section Lie

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ConnectedSpace G]

/-- **Theorem I.8.4** (p. 61): if `G` is a compact, connected, nonabelian Lie group and `K` is a
finite complex, then for every sufficiently large `n` there is an action of `G` on `ℝⁿ` whose fixed
point set has the homotopy type of `K`. -/
theorem theorem_I_8_4 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hc : ¬ ∀ a b : G, a * b = b * a) {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ _ : MulAction G (EuclideanSpace ℝ (Fin n)),
      ContinuousSMul G (EuclideanSpace ℝ (Fin n)) ∧
        Nonempty (MulAction.fixedPoints G (EuclideanSpace ℝ (Fin n)) ≃ₕ K.Realization) :=
  exists_mulAction_euclideanSpace_of_connected hG hc K

/-- **Theorem I.8.4, the empty fixed point set** (p. 61): a compact, connected, nonabelian Lie group
acts without a common fixed point on `ℝⁿ` for every sufficiently large `n`. -/
theorem theorem_I_8_4_empty (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hc : ¬ ∀ a b : G, a * b = b * a) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ _ : MulAction G (EuclideanSpace ℝ (Fin n)),
      ContinuousSMul G (EuclideanSpace ℝ (Fin n)) ∧
        MulAction.fixedPoints G (EuclideanSpace ℝ (Fin n)) = ∅ :=
  exists_mulAction_euclideanSpace_fixedPointFree_of_connected hG hc

end Lie

end CompactTransformationGroups
