module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TopComb.MetricGraphs.Cayley
public import TopComb.MetricGraphs.Trees

/-!
# The Cayley graph of a free group

The Cayley graph of a free group with the set of its free generators is a tree
(`isTree_cayleyMultigraph_freeGroup`), so the metric Cayley graph is a real tree
(`isRealTree_cayleySpace_freeGroup`). For two generators every vertex is the end of four edges
(`card_ends_cayleyMultigraph_freeGroup`).

## Implementation notes

The edge from `g` to `g * a` is the only edge between the two sets of elements `h` for which the
reduced word of `g⁻¹ * h` starts with `a` and does not start with `a`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Example 3.2.19.
-/

@[expose] public section

noncomputable section

open Set Metric Group TopComb.GromovHyperbolic

namespace TopComb.MetricGraphs

/-- If all edges except `e` have both ends inside or both ends outside of a set `A` of vertices,
then a walk from a vertex outside of `A` to a vertex in `A` uses the edge `e`. -/
theorem IsWalk.exists_mem_of_forall_iff {V E : Type*} {Γ : Multigraph V E} {A : Set V} {e : E}
    (hA : ∀ e', e' ≠ e → (Γ.ends e' false ∈ A ↔ Γ.ends e' true ∈ A)) {L : List (E × Bool)}
    {u v : V} (h : IsWalk Γ u L v) (hu : u ∉ A) (hv : v ∈ A) : ∃ b, (e, b) ∈ L := by
  induction L generalizing u with
  | nil => exact absurd ((show u = v from h) ▸ hv) hu
  | cons q L ih =>
    obtain ⟨rfl, h⟩ := h
    by_cases hq : q.1 = e
    · exact ⟨q.2, hq ▸ List.mem_cons_self⟩
    · obtain ⟨b, hb⟩ := ih h (by
        obtain ⟨e', _ | _⟩ := q
        · exact fun h => hu ((hA e' hq).2 h)
        · exact fun h => hu ((hA e' hq).1 h))
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

variable {α : Type*}

private theorem head_toWord_mul_of_iff [DecidableEq α] {a b : α} {y : FreeGroup α}
    (h : ¬ (y = 1 ∧ b = a)) :
    y.toWord.head? = some (a, true) ↔ (y * .of b).toWord.head? = some (a, true) := by
  rw [show FreeGroup.of b = FreeGroup.mk [(b, true)] from rfl, FreeGroup.toWord_mul_mk_eq]
  rcases hy : y.toWord with _ | ⟨q, L⟩
  · rw [FreeGroup.toWord_eq_nil_iff] at hy
    have hab : b ≠ a := fun hab => h ⟨hy, hab⟩
    simp [hab]
  · rcases L.eq_nil_or_concat with rfl | ⟨L, q', rfl⟩
    · split_ifs with h1
      · simp only [List.getLast?_singleton, Option.some.injEq] at h1
        simp [h1]
      · simp
    · split_ifs with h1
      · rw [List.concat_eq_append, ← List.cons_append, List.dropLast_concat]
        simp
      · simp

/-- **The Cayley graph of a free group is a tree** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Example 3.2.19), for any set of free generators. -/
theorem isTree_cayleyMultigraph_freeGroup :
    IsTree (cayleyMultigraph (range (FreeGroup.of : α → FreeGroup α))) := by
  classical
  refine ⟨isConnected_cayleyMultigraph_iff.2 (FreeGroup.closure_range_of α), ?_⟩
  rintro ⟨g, ⟨_, a, rfl⟩⟩ L hL
  refine hL.exists_mem_of_forall_iff (A := {h | (g⁻¹ * h).toWord.head? = some (a, true)}) ?_
    (by simp) (by simp)
  rintro ⟨h, ⟨_, b, rfl⟩⟩ hne
  simp only [cayleyMultigraph_ends_false, cayleyMultigraph_ends_true, mem_ofPred_eq, ← mul_assoc]
  refine head_toWord_mul_of_iff ?_
  rintro ⟨h1, rfl⟩
  exact hne (by rw [inv_mul_eq_one.1 h1])

/-- **The metric Cayley graph of a free group is a real tree.** -/
theorem isRealTree_cayleySpace_freeGroup
    [Fact (Subgroup.closure (range (FreeGroup.of : α → FreeGroup α)) = ⊤)] :
    IsRealTree (CayleySpace (range (FreeGroup.of : α → FreeGroup α))) :=
  MetricGraph.isRealTree isTree_cayleyMultigraph_freeGroup

/-- In the Cayley graph of the free group with two generators every vertex is the end of four
edges. -/
theorem card_ends_cayleyMultigraph_freeGroup (g : FreeGroup (Fin 2)) :
    Nat.card {p : (FreeGroup (Fin 2) × range (FreeGroup.of : Fin 2 → _)) × Bool //
      (cayleyMultigraph _).ends p.1 p.2 = g} = 4 := by
  rw [Nat.card_congr (endsCayleyEquiv g), Nat.card_prod,
    Nat.card_congr (Equiv.ofInjective _ FreeGroup.of_injective).symm]
  simp

end TopComb.MetricGraphs
