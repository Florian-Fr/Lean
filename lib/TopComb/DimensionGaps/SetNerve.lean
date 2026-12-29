module

public import TopComb.Leray.Wegner
public import TopComb.Leray.ExclusionSequences

/-!
# Collapsibility of a nerve of small sets

In any exclusion sequence of length `k`, the last `k` maximal faces have distinct
witnesses in the first chosen set. This gives Proposition 1.3 of arXiv:0803.3520.
-/

@[expose] public section
noncomputable section
namespace TopComb.Leray.DimensionGaps

open Finset

variable {ι V : Type*} {U : ι → Set V}

theorem mem_nerve {s : Finset ι} :
    s ∈ nerveFaces U ↔ ∃ v, ∀ i ∈ s, v ∈ U i := by
  simp [nerveFaces, Set.Nonempty]

private theorem witness {s : Finset ι}
    (hs : Maximal (· ∈ nerveFaces U) s) : ∃ v, ∀ i, i ∈ s ↔ v ∈ U i := by
  classical
  obtain ⟨v, hv⟩ := mem_nerve.mp hs.prop
  refine ⟨v, fun i => ⟨hv i, fun hi => ?_⟩⟩
  have h : insert i s ∈ nerveFaces U := by
    rw [mem_nerve]
    exact ⟨v, by simpa using And.intro hi hv⟩
  exact hs.2 h (subset_insert i s) (mem_insert_self i s)

/-- Proposition 1.3 of arXiv:0803.3520. If each member of a finite family has at most
`d` elements, its nerve is `d`-collapsible. -/
theorem isCollapsible_nerveFaces_of_card_le [Finite ι] (F : ι → Finset V) {d : ℕ}
    (h : ∀ i, #(F i) ≤ d) : IsCollapsible d (nerveFaces fun i => (F i : Set V)) := by
  classical
  apply isCollapsible_of_isExclusionSequence_le (Set.toFinite _) (isLowerSet_nerveFaces _)
  intro k v t ht
  obtain _|k := k
  · exact Nat.zero_le _
  choose w hw using fun i => witness (ht.maximal i)
  have diff (i j : Fin (k+1+1)) (hij : i < j) : w i ≠ w j := by
    have hi : i.val < k+1 := by omega
    let a : Fin (k+1) := ⟨i.val, hi⟩
    have he : a.castSucc = i := Fin.ext rfl
    intro hwe
    have hm := (hw j _).mp (ht.mem a j (by rwa [he]))
    rw [← hwe, ← he] at hm
    exact ht.notMem a ((hw _ _).mpr hm)
  let f (j : Fin (k+1)) : ↥(F (v 0)) :=
    ⟨w j.succ, (hw j.succ _).mp (ht.mem 0 j.succ (by simp))⟩
  have hinj : Function.Injective f := by
    intro i j he
    have eq : w i.succ = w j.succ := congrArg Subtype.val he
    exact le_antisymm (le_of_not_gt fun h => diff j.succ i.succ (by simpa) eq.symm)
      (le_of_not_gt fun h => diff i.succ j.succ (by simpa) eq)
  exact le_trans (by simpa using Fintype.card_le_of_injective f hinj) (h _)

end TopComb.Leray.DimensionGaps
