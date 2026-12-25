module

public import TopComb.Index.PrincipalGenusCategory
public import TopComb.Index.GroupGenusGIndex
public import TopComb.Index.GIndexBounds
public import TopComb.Dimension.FreeActionGenus
public import TopComb.TransformationGroups.ExercisesIVDimensionBound
public import TopComb.TransformationGroups.PrimeOrder
public import TopComb.CompactLie.LieBridge

/-!
# Lower bounds for the genus of a free action of a compact Lie group

Let `G` be a nontrivial compact Lie group of dimension `m` acting freely on an `(N - 1)`-connected
normal Hausdorff space `X`. Then the genus of `X` (`TopComb.PrincipalGenus.genus`) is at least
`(N + 1) / (m + 1)` (`TopComb.PrincipalGenus.GenusLE.lt_mul_of_isConnBelow_lie`).

The proof restricts the action to a subgroup `S` of prime order. The slice genus of `X` for `S` is
at least `N + 1` by Dold's theorem. The group `G` with the left translations by elements of `S` is a
free `S`-space of dimension `m`, so its slice genus is at most `m + 1`; the equivariant maps to `G`
over the trivializing sets pull its slices back to `X`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module TopologicalSpace
open scoped Manifold ContDiff

namespace TopComb.PrincipalGenus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- The slice genus of `G` for the left translations by a finite subgroup is at most
`dim G + 1`. -/
theorem genusLE_subgroup [T2Space G] {m : ℕ} (hG : HasCoveringDimLE G m) (S : Subgroup G)
    [Finite S] : GroupGenus.GenusLE S G (m + 1) :=
  GroupGenus.genusLE_succ_of_coveringDimLE
    (fun g x h => Subtype.ext (mul_eq_right.1 (h : (g : G) * x = x)))
    (coveringDimLE_iff_hasCoveringDimLE.2 hG)

omit [T2Space X] [IsTopologicalGroup G] [CompactSpace G] in
/-- An `(N - 1)`-connected normal space with a continuous action of a nontrivial finite group has
slice genus at least `N + 1`. -/
theorem lt_of_groupGenusLE_of_isConnBelow [NormalSpace X] {r N : ℕ} (S : Subgroup G) [Finite S]
    [Nontrivial S] (h : GroupGenus.GenusLE S X r) (hX : IsConnBelow N X) : N < r := by
  let e : Shrink.{0} S ≃* S := Shrink.mulEquiv
  let _ : MulAction (Shrink.{0} S) X := MulAction.compHom X e.toMonoidHom
  have : ContinuousConstSMul (Shrink.{0} S) X := ⟨fun g => continuous_const_smul (e g : G)⟩
  have : Finite (Shrink.{0} S) := Finite.of_equiv S e.symm.toEquiv
  have : Nontrivial (Shrink.{0} S) := e.toEquiv.nontrivial
  have h1 : GroupGenus.GenusLE (Shrink.{0} S) X r := by
    obtain ⟨V, hV, hc⟩ := h
    refine ⟨V, fun i => ⟨(hV i).1, fun g x hx hgx => ?_⟩, fun x => ?_⟩
    · exact e.injective (((hV i).2 (e g) x hx hgx).trans (map_one e).symm)
    · obtain ⟨i, g, hg⟩ := hc x
      refine ⟨i, e.symm g, ?_⟩
      change e (e.symm g) • x ∈ V i
      rwa [e.apply_symm_apply]
  have h2 := GIndex.natCast_le_gIndex_of_isConnBelow (G := Shrink.{0} S) hX
  cases r with
  | zero => exact ((GroupGenus.genusLE_zero_iff.1 h).false hX.1.some).elim
  | succ r =>
    have h3 := h2.trans (GroupGenus.genus_le_succ_iff_gIndex_le.1 (GroupGenus.genus_le_iff.2 h1))
    exact Nat.lt_succ_of_le (by exact_mod_cast h3)

/-- If a compact group `G` of covering dimension at most `m` has a nontrivial finite subgroup and
acts freely on an `(N - 1)`-connected normal space `X` of genus at most `n`, then
`N + 1 ≤ n (m + 1)`. -/
theorem GenusLE.lt_mul_of_isConnBelow [T2Space G] [NormalSpace X] {m n N : ℕ}
    (h : GenusLE G X n) (hfree : IsFreeAction G X) (hG : HasCoveringDimLE G m)
    (hX : IsConnBelow N X) (S : Subgroup G) [Finite S] [Nontrivial S] : N < n * (m + 1) :=
  lt_of_groupGenusLE_of_isConnBelow S (h.groupGenus hfree S (genusLE_subgroup hG S)) hX

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

variable (J : ModelWithCorners ℝ E H) [ChartedSpace H G] [LieGroup J ∞ G]
include J

omit [IsTopologicalGroup G] in
/-- **Lower bound for the genus.** If a nontrivial compact Lie group `G` acts freely on an
`(N - 1)`-connected normal space `X` of genus at most `n`, then `N + 1 ≤ n (dim G + 1)`. -/
theorem GenusLE.lt_mul_of_isConnBelow_lie [Nontrivial G] [NormalSpace X] {n N : ℕ}
    (h : GenusLE G X n) (hfree : IsFreeAction G X) (hX : IsConnBelow N X) :
    N < n * (finrank ℝ E + 1) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have hG := isFiniteDimRealLieGroup_of_lieGroup J G
  have := hG.t2Space
  obtain ⟨g, hg⟩ := exists_prime_orderOf_of_isFiniteDimRealLieGroup hG
  have : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers]; exact hg.ne_zero)
  have : Nontrivial (Subgroup.zpowers g) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [Nat.card_zpowers]; exact hg.one_lt)
  exact h.lt_mul_of_isConnBelow hfree
    (coveringDim_le_iff.1 (coveringDim_eq_finrank_of_lieGroup J).le) hX (Subgroup.zpowers g)

end Lie

end TopComb.PrincipalGenus
