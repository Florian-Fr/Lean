module

public import TopComb.Arrangement.ChainConeCohomology
public import TopComb.Prime.DomainJoin

/-!
# Joins of copies of a finite group as free spaces

For a finite group `G` the join `G * ⋯ * G` of `N + 1` copies of `G` is a finite simplicial complex
with a free action of `G`. It is `N`-connected in the sense of `TopologicalSpace.IsConnBelow`, a
compact space and a Euclidean neighbourhood retract. It replaces the contractible free `G`-space
`EG` in the Borel constructions of Section 3 of arXiv:2610.32086.

* `TopComb.BoxCriterion.FreeJoin G N`: the join, with its action;
* `TopComb.BoxCriterion.FreeJoin.eq_one_of_smul_eq`: the action is free;
* `TopComb.BoxCriterion.FreeJoin.isENR`, `TopComb.BoxCriterion.FreeJoin.isConnBelow`.
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopologicalSpace

namespace TopComb.BoxCriterion

variable (G : Type) [Group G] [Finite G] (N : ℕ)

/-- The complex of the join of `N + 1` copies of `G`. -/
abbrev freeJoinComplex : AbstractSimplicialComplex (Σ _ : Fin (N + 1), G) :=
  indexedJoin fun _ : Fin (N + 1) => G

instance : (freeJoinComplex G N).IsSimplicialAction G := by
  refine ⟨fun g σ hσ ↦ ?_⟩
  rw [mem_indexedJoin_iff] at hσ ⊢
  refine ⟨hσ.1.map, fun v hv w hw hvw ↦ ?_⟩
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
  exact congrArg (g • ·) (hσ.2 hv' hw' hvw)

/-- The join of `N + 1` copies of the finite group `G`. -/
def FreeJoin : Type := (freeJoinComplex G N).Realization

namespace FreeJoin

instance : TopologicalSpace (FreeJoin G N) :=
  inferInstanceAs (TopologicalSpace (freeJoinComplex G N).Realization)

instance : MulAction G (FreeJoin G N) := (freeJoinComplex G N).realizationMulAction G

instance : ContinuousConstSMul G (FreeJoin G N) :=
  (freeJoinComplex G N).continuousConstSMul_realization G

instance : T2Space (FreeJoin G N) :=
  inferInstanceAs (T2Space (freeJoinComplex G N).Realization)

instance : CompactSpace (FreeJoin G N) :=
  (freeJoinComplex G N).compactSpace_realization_of_finite_faces (Set.toFinite _)

omit [Group G] in
/-- The join is a Euclidean neighbourhood retract. -/
theorem isENR : IsENR (FreeJoin G N) :=
  isENR_realization_of_finite (freeJoinComplex G N)

omit [Finite G] in
/-- The join of `N + 1` copies of `G` is `(N - 1)`-connected. -/
theorem isConnBelow : IsConnBelow N (FreeJoin G N) :=
  isConnBelow_indexedJoin_realization_succ _

instance : Nonempty (FreeJoin G N) := (isConnBelow G N).1

variable {G N}

omit [Finite G] in
/-- The action of `G` on the join is free. -/
theorem eq_one_of_smul_eq (g : G) (x : FreeJoin G N) (h : g • x = x) : g = 1 := by
  obtain ⟨v, hv⟩ := (mem_indexedJoin_iff.1 (support_mem _ x)).1
  have hx : Finsupp.mapDomain (g • ·) x.1 = x.1 :=
    ((freeJoinComplex G N).realizationMulAction_smul_val g x).symm.trans (congrArg Subtype.val h)
  have h1 : x.1 (g • v) = x.1 v := by
    conv_lhs => rw [← hx]
    exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ v
  have h2 : g • v ∈ x.1.support := by
    rw [Finsupp.mem_support_iff] at hv ⊢
    rwa [h1]
  have h3 : g • v = v := realization_support_injOn_fst (A := fun _ : Fin (N + 1) => G) x h2 hv rfl
  have h4 : g * v.2 = v.2 := eq_of_heq (Sigma.mk.inj_iff.1 h3).2
  exact mul_eq_right.1 h4

end FreeJoin

end TopComb.BoxCriterion
