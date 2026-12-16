module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.LocallyFinite
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Shrinking an open cover along a locally finite closed cover

`TopComb.exists_shrinking_of_locallyFinite_steps`: let `U` be an open cover of a space `Y` and
`D` a locally finite cover of `Y` by sets. Suppose that for every `t` and every open cover `U'`
with `U' i ⊆ U i`, one can remove closed sets `E i ⊆ D t` from the `U' i` so that the rest still
covers `Y` and every point of `D t` lies in at most `m` of the remaining sets. Then there is an
open cover `W` with `W i ⊆ U i` in which every point lies in at most `m` members.

The proof is a transfinite recursion along a well-order of the index set of `D`: at step `t` the
step is applied to the cover left by the earlier steps. Since `D` is locally finite, the union of
the removed closed sets is closed, so every intermediate family is open, and a point is affected
by finitely many steps, so every intermediate family covers. This is the argument of the sum
theorem for locally finite closed covers (R. Engelking, *General Topology*, 1989, Section 7.2).
A predicate `P` (in the application, invariance under a group) is carried along.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

variable {Y : Type*} [TopologicalSpace Y] {S T : Type*}

/-- **Shrinking along a locally finite cover.** See the module docstring. -/
theorem exists_shrinking_of_locallyFinite_steps (U : S → Set Y) (hUo : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) (D : T → Set Y) (hDlf : LocallyFinite D) (hDc : ⋃ t, D t = univ)
    (P : Set Y → Prop) (hPU : ∀ i, P (U i)) (hPdiff : ∀ A B, P A → P B → P (A \ B))
    (hPunion : ∀ A : T → Set Y, (∀ t, P (A t)) → P (⋃ t, A t)) (hPempty : P ∅) (m : ℕ∞)
    (step : ∀ (t : T) (U' : S → Set Y), (∀ i, IsOpen (U' i)) → (∀ i, U' i ⊆ U i) →
      (∀ i, P (U' i)) → ⋃ i, U' i = univ →
      ∃ E : S → Set Y, (∀ i, IsClosed (E i)) ∧ (∀ i, E i ⊆ D t) ∧ (∀ i, P (E i)) ∧
        ⋃ i, (U' i \ E i) = univ ∧ ∀ y ∈ D t, {i | y ∈ U' i \ E i}.encard ≤ m) :
    ∃ W : S → Set Y, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ (∀ i, P (W i)) ∧
      ⋃ i, W i = univ ∧ ∀ y, {i | y ∈ W i}.encard ≤ m := by
  classical
  let : LinearOrder T := IsWellOrder.linearOrder WellOrderingRel
  have : WellFoundedLT T := ⟨(WellOrderingRel.isWellOrder (α := T)).wf.apply⟩
  -- the cover before step `t`, given the removals of the earlier steps
  let cur : ∀ t, (∀ r, r < t → S → Set Y) → S → Set Y := fun t prev i =>
    U i \ ⋃ (r : T) (h : r < t), prev r h i
  let Good : (S → Set Y) → Prop := fun U' => (∀ i, IsOpen (U' i)) ∧ (∀ i, U' i ⊆ U i) ∧
    (∀ i, P (U' i)) ∧ ⋃ i, U' i = univ
  let F : ∀ t, (∀ r, r < t → S → Set Y) → S → Set Y := fun t prev =>
    if hg : Good (cur t prev) then Classical.choose (step t _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
    else fun _ => ∅
  let E : T → S → Set Y := WellFoundedLT.fix F
  have hE : ∀ t, E t = F t fun r _ => E r := WellFoundedLT.fix_eq F
  let Cur : T → S → Set Y := fun t i => U i \ ⋃ (r : T) (_ : r < t), E r i
  have hCur : ∀ t, cur t (fun r _ => E r) = Cur t := fun t => rfl
  -- the step property, when the current cover is good
  have hstep : ∀ t, Good (Cur t) → (∀ i, IsClosed (E t i)) ∧ (∀ i, E t i ⊆ D t) ∧
      (∀ i, P (E t i)) ∧ ⋃ i, (Cur t i \ E t i) = univ ∧
        ∀ y ∈ D t, {i | y ∈ Cur t i \ E t i}.encard ≤ m := by
    intro t hg
    rw [hE t]
    simp only [F, hCur, hg, ↓reduceDIte]
    exact Classical.choose_spec (step t _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
  have hEbasic : ∀ t, (∀ i, IsClosed (E t i)) ∧ (∀ i, E t i ⊆ D t) ∧ ∀ i, P (E t i) := by
    intro t
    by_cases hg : Good (Cur t)
    · exact ⟨(hstep t hg).1, (hstep t hg).2.1, (hstep t hg).2.2.1⟩
    · rw [hE t]
      simp only [F, hCur, hg, ↓reduceDIte]
      exact ⟨fun _ => isClosed_empty, fun _ => empty_subset _, fun _ => hPempty⟩
  -- unions of removals over a set of steps are closed and satisfy `P`
  have hclosed : ∀ (p : T → Prop) i, IsClosed (⋃ (r) (_ : p r), E r i) := by
    intro p i
    refine (hDlf.subset fun r => iUnion_subset fun _ => (hEbasic r).2.1 i).isClosed_iUnion
      fun r => ?_
    by_cases hp : p r
    · simpa [hp] using (hEbasic r).1 i
    · simp [hp]
  have hPu : ∀ (p : T → Prop) i, P (⋃ (r) (_ : p r), E r i) := by
    intro p i
    refine hPunion _ fun r => ?_
    by_cases hp : p r
    · simpa [hp] using (hEbasic r).2.2 i
    · simpa [hp] using hPempty
  -- a point lies in finitely many `D t`
  have hfin : ∀ y, {t | y ∈ D t}.Finite := hDlf.point_finite
  -- covering: a point is in the cover after the last step before `s` that affects it
  have hcover : ∀ p : T → Prop, (∀ r, p r → Good (Cur r)) →
      ∀ y, ∃ i, y ∈ U i ∧ ∀ r, p r → y ∉ E r i := by
    intro p hgood y
    let R := (hfin y).toFinset.filter p
    by_cases hR : R.Nonempty
    · let r₀ := R.max' hR
      have hr₀ : r₀ ∈ R := R.max'_mem hR
      have hr₀p : p r₀ := (Finset.mem_filter.1 hr₀).2
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hstep r₀ (hgood r₀ hr₀p)).2.2.2.1 ▸ mem_univ y)
      refine ⟨i, hi.1.1, fun r hr hyr => ?_⟩
      have hyD : y ∈ D r := (hEbasic r).2.1 i hyr
      have hrR : r ∈ R := Finset.mem_filter.2 ⟨(hfin y).mem_toFinset.2 hyD, hr⟩
      rcases lt_or_eq_of_le (R.le_max' r hrR) with hlt | heq
      · exact hi.1.2 (mem_iUnion₂.2 ⟨r, hlt, hyr⟩)
      · exact hi.2 (by rw [show r₀ = r from heq.symm]; exact hyr)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUc ▸ mem_univ y)
      refine ⟨i, hi, fun r hr hyr => hR ⟨r, Finset.mem_filter.2
        ⟨(hfin y).mem_toFinset.2 ((hEbasic r).2.1 i hyr), hr⟩⟩⟩
  -- every intermediate cover is good
  have hgood : ∀ t, Good (Cur t) := by
    intro t
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      refine ⟨fun i => (hUo i).sdiff (hclosed (· < t) i), fun i => sdiff_subset,
        fun i => hPdiff _ _ (hPU i) (hPu (· < t) i), eq_univ_of_forall fun y => ?_⟩
      obtain ⟨i, hi, hiE⟩ := hcover (· < t) ih y
      exact mem_iUnion.2 ⟨i, hi, fun h => by
        obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 h
        exact hiE r hr hyr⟩
  -- the final cover
  refine ⟨fun i => U i \ ⋃ (r) (_ : True), E r i, fun i => (hUo i).sdiff (hclosed _ i),
    fun i => sdiff_subset, fun i => hPdiff _ _ (hPU i) (hPu _ i), ?_, fun y => ?_⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi, hiE⟩ := hcover (fun _ => True) (fun r _ => hgood r) y
    exact mem_iUnion.2 ⟨i, hi, fun h => by
      obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 h
      exact hiE r hr hyr⟩
  · obtain ⟨t, ht⟩ := mem_iUnion.1 (hDc ▸ mem_univ y)
    refine le_trans (encard_le_encard fun i hi => ?_) ((hstep t (hgood t)).2.2.2.2 y ht)
    refine ⟨⟨hi.1, fun h => ?_⟩, fun h => hi.2 (mem_iUnion₂.2 ⟨t, trivial, h⟩)⟩
    obtain ⟨r, -, hyr⟩ := mem_iUnion₂.1 h
    exact hi.2 (mem_iUnion₂.2 ⟨r, trivial, hyr⟩)

end TopComb
