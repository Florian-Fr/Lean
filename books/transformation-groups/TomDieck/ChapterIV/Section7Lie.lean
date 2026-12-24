module

public import TopComb.BurnsideRingLie.Idempotents

/-!
# Chapter IV, Section 7: idempotent elements for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV (7.1)–(7.3) and (7.7), pp. 266–269, for a compact Lie
group `G`. The notation is the one of `ChapterIV/Section4Lie.lean`; `S(G)` is `SubgroupSpace G`.

* `H⁽¹⁾`, the closure of the commutator subgroup, is `H.closedDerived 1`; `H_s`, the smallest closed
  normal subgroup of `H` with solvable quotient, is `H.solvableResidual`.
* The space `P` of the perfect subgroups is `perfectSubgroups G`.
-/

@[expose] public section

open TopComb TopologicalSpace

namespace TomDieck

section Space

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Proposition IV(7.2)**: the maps `H ↦ H⁽¹⁾` and `H ↦ H_s` are continuous maps `S(G) → S(G)`,
and the space `P` of the perfect subgroups is closed in `S(G)`. -/
theorem proposition_IV_7_2 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Continuous (SubgroupSpace.closedDerived (G := G) 1) ∧
      Continuous (SubgroupSpace.solvableResidual (G := G)) ∧ IsClosed (perfectSubgroups G) :=
  ⟨SubgroupSpace.continuous_closedDerived_one hG, SubgroupSpace.continuous_solvableResidual hG,
    isClosed_perfectSubgroups hG⟩

/-- **Proposition IV(7.3)**: for a perfect subgroup `H` the sets `{K | K_s = H}` and `{K | K_s ∼ H}`
are closed in `S(G)`. This holds for every closed subgroup `H`; if `H` is not perfect, both sets are
empty. -/
theorem proposition_IV_7_3 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) :
    IsClosed {K : SubgroupSpace G | K.solvableResidual = H} ∧
      IsClosed {K : SubgroupSpace G | ∃ g : G, g • H = K.solvableResidual} :=
  ⟨isClosed_setOf_solvableResidual_eq hG H, isClosed_setOf_isConj_solvableResidual hG H⟩

end Space

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- An element `e` of `A(G)` is idempotent if and only if `φ_H(e) ∈ {0, 1}` for all `H` (p. 267). -/
theorem isIdempotentElem_IV_7 (e : LieBurnsideRing G) :
    IsIdempotentElem e ↔
      ∀ H : SubgroupSpace G, LieBurnsideRing.mark H e = 0 ∨ LieBurnsideRing.mark H e = 1 := by
  have h : IsIdempotentElem e ↔ IsIdempotentElem e.1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [h, isIdempotentElem_iff_forall_eq]
  exact SubgroupClassSpace.isOpenQuotientMap_mk.surjective.forall

/-- **Proposition IV(7.1)** for a compact Lie group: an idempotent `e ∈ C'(G)` is contained in
`A(G)` if and only if `e(H) = e(H_s)` for all closed subgroups `H` of `G`. -/
theorem proposition_IV_7_1_lie {e : LocallyConstant (SubgroupClassSpace G) ℤ}
    (he : IsIdempotentElem e) :
    e ∈ burnsideSubring G ↔ ∀ H : SubgroupSpace G, e (.mk H) = e (.mk H.solvableResidual) :=
  mem_burnsideSubring_iff_of_isIdempotentElem he

variable (G) in
/-- **Proposition IV(7.7)** for a compact Lie group (Dress): `G` is solvable if and only if `0` and
`1` are the only idempotents of `A(G)`. -/
theorem proposition_IV_7_7_lie :
    Group.IsSolvable G ↔ ∀ e : LieBurnsideRing G, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  isSolvable_iff_forall_isIdempotentElem G

end TomDieck
