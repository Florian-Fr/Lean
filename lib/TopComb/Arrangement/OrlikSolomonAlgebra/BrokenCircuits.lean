module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Lattice

/-!
# Broken circuits of a matroid

Let `M` be a finitary matroid on a linearly ordered set, for instance a finite matroid. A broken
circuit is a circuit without its least element. A set `S` of elements is an nbc set ("no broken
circuit") if it contains no broken circuit.

* `TopComb.IsBrokenCircuit`, `TopComb.IsNBC`: broken circuits and nbc sets.
* `TopComb.isNBC_iff_forall_notMem_closure`: `S` is an nbc set if and only if no element `x` lies in
  the closure of the elements of `S` that are greater than `x`.
* `TopComb.IsNBC.indep`: nbc sets are independent.
* `TopComb.isNBC_delete_iff`, `TopComb.isNBC_contract_iff`: **deletion and contraction of the
  greatest element `e`**. The nbc sets of `M ＼ {e}` are the nbc sets of `M` without `e`, and the nbc
  sets of `M ／ {e}` are the sets `S` without `e` for which `insert e S` is an nbc set of `M`.
* `TopComb.IsNBC.exists_isBase_superset`: every nbc set is contained in an nbc basis.
* `TopComb.IsNBC.insert_isLeast`: the least element of a matroid without loops can be added to every
  nbc set.

## References

* H. Whitney, *A logical expansion in mathematics*, Bull. Amer. Math. Soc. 38 (1932), 572–579.
* T. Brylawski, *The broken-circuit complex*, Trans. Amer. Math. Soc. 234 (1977), 417–433.
* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, Section 7.4.
-/

@[expose] public section

open Set Matroid

namespace TopComb

variable {α : Type*} [LinearOrder α] {M : Matroid α} {S T : Set α} {e x y : α}

variable (M) in
/-- **Broken circuits**: the circuits of a matroid without their least element. -/
def IsBrokenCircuit (B : Set α) : Prop :=
  ∃ C x, M.IsCircuit C ∧ IsLeast C x ∧ B = C \ {x}

variable (M) in
/-- **The nbc sets**: the sets of elements of a matroid that contain no broken circuit. -/
def IsNBC (S : Set α) : Prop := S ⊆ M.E ∧ ∀ B, IsBrokenCircuit M B → ¬ B ⊆ S

theorem IsNBC.subset_ground (h : IsNBC M S) : S ⊆ M.E := h.1

theorem IsNBC.subset (h : IsNBC M S) (hT : T ⊆ S) : IsNBC M T :=
  ⟨hT.trans h.1, fun B hB hBT => h.2 B hB (hBT.trans hT)⟩

/-- **The nbc sets in terms of the closure**: `S` contains no broken circuit if and only if no
element `x` lies in the closure of the elements of `S` that are greater than `x`. -/
theorem isNBC_iff_forall_notMem_closure :
    IsNBC M S ↔ S ⊆ M.E ∧ ∀ x, x ∉ M.closure (S ∩ Ioi x) := by
  refine and_congr_right fun hS => ⟨fun h x hx => ?_, ?_⟩
  · have hx' : x ∉ S ∩ Ioi x := fun h => lt_irrefl _ h.2
    obtain ⟨C, hCS, hC, hxC⟩ := exists_isCircuit_of_mem_closure hx hx'
    have hsub : C \ {x} ⊆ S ∩ Ioi x := by
      rintro y ⟨hy, hyx⟩
      exact (hCS hy).resolve_left hyx
    refine h _ ⟨C, x, hC, ⟨hxC, fun y hy => ?_⟩, rfl⟩ (hsub.trans inter_subset_left)
    by_cases hyx : y = x
    · exact hyx.ge
    · exact (hsub ⟨hy, hyx⟩).2.le
  · rintro h _ ⟨C, x, hC, hx, rfl⟩ hCS
    refine h x (M.closure_subset_closure ?_ (hC.mem_closure_sdiff_singleton_of_mem hx.1))
    exact fun y hy => ⟨hCS hy, lt_of_le_of_ne (hx.2 hy.1) (Ne.symm hy.2)⟩

theorem IsNBC.notMem_closure (h : IsNBC M S) (x : α) : x ∉ M.closure (S ∩ Ioi x) :=
  (isNBC_iff_forall_notMem_closure.1 h).2 x

/-- **The sets without broken circuits are independent.** -/
theorem IsNBC.indep [M.Finitary] (h : IsNBC M S) : M.Indep S := by
  rw [indep_iff_forall_subset_not_isCircuit h.1]
  intro C hCS hC
  obtain ⟨x, hx⟩ := hC.finite.exists_minimal hC.nonempty
  refine h.2 _ ⟨C, x, hC, ⟨hx.1, fun y hy => ?_⟩, rfl⟩ (sdiff_subset.trans hCS)
  exact (le_total x y).elim id fun h' => hx.2 hy h'

/-- The empty set is an nbc set if and only if the matroid has no loops. -/
theorem isNBC_empty_iff : IsNBC M ∅ ↔ M.Loopless := by
  rw [isNBC_iff_forall_notMem_closure, loopless_iff_forall_not_isLoop,
    and_iff_right (empty_subset _)]
  simp only [empty_inter]
  exact ⟨fun h x _ => h x, fun h x hx => h x (M.closure_subset_ground _ hx) hx⟩

/-- A matroid with an nbc set has no loops. -/
theorem IsNBC.loopless (h : IsNBC M S) : M.Loopless :=
  isNBC_empty_iff.1 (h.subset (empty_subset _))

/-! ### Deletion and contraction of the greatest element -/

/-- **Deletion of the greatest element.** The nbc sets of `M ＼ {e}` are the nbc sets of `M` that do
not contain `e`. -/
theorem isNBC_delete_iff (he : e ∈ upperBounds M.E) (hl : M.IsNonloop e) :
    IsNBC (M ＼ {e}) S ↔ IsNBC M S ∧ e ∉ S := by
  rw [isNBC_iff_forall_notMem_closure, isNBC_iff_forall_notMem_closure, delete_ground,
    subset_sdiff, disjoint_singleton_right, and_assoc, and_assoc, and_congr_right_iff]
  intro hS
  refine and_comm.trans (and_congr_left fun heS => ?_)
  refine forall_congr' fun x => ?_
  have hd : Disjoint (S ∩ Ioi x) {e} := disjoint_singleton_right.2 fun h => heS h.1
  rw [delete_closure_eq_of_disjoint _ hd, mem_sdiff, mem_singleton_iff, not_and_not_right]
  refine ⟨fun h hx => ?_, fun h hx => (h hx).elim⟩
  obtain rfl := h hx
  have : S ∩ Ioi x = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hy => he (hS hy)
  rw [this] at hx
  exact hl.not_isLoop hx

/-- **Contraction of the greatest element.** The nbc sets of `M ／ {e}` are the sets `S` with
`e ∉ S` for which `insert e S` is an nbc set of `M`. -/
theorem isNBC_contract_iff (he : e ∈ upperBounds M.E) (hl : M.IsNonloop e) :
    IsNBC (M ／ {e}) S ↔ IsNBC M (insert e S) ∧ e ∉ S := by
  rw [isNBC_iff_forall_notMem_closure, isNBC_iff_forall_notMem_closure, contract_ground,
    subset_sdiff, disjoint_singleton_right, insert_subset_iff, and_iff_right hl.mem_ground,
    and_assoc, and_assoc, and_congr_right_iff]
  intro hS
  refine and_comm.trans (and_congr_left fun heS => ?_)
  refine forall_congr' fun x => ?_
  rw [contract_closure_eq, mem_sdiff, mem_singleton_iff, not_and_not_right]
  by_cases hx : x ∈ M.E
  swap
  · exact ⟨fun _ h => hx (M.closure_subset_ground _ h),
      fun _ h => (hx (M.closure_subset_ground _ h)).elim⟩
  rcases (he hx).eq_or_lt with rfl | hxe
  · refine ⟨fun _ h => ?_, fun _ _ => rfl⟩
    have : insert x S ∩ Ioi x = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_insert_iff, mem_Ioi, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      rintro (rfl | hy)
      exacts [le_rfl, he (hS hy)]
    rw [this] at h
    exact hl.not_isLoop h
  · have : insert e S ∩ Ioi x = S ∩ Ioi x ∪ {e} := by
      rw [insert_inter_of_mem (mem_Ioi.2 hxe), union_singleton]
    rw [this]
    exact ⟨fun h h' => hxe.ne (h h'), fun h h' => (h h').elim⟩

/-! ### Extension to bases, and the least element -/

/-- If an nbc set `S` does not span, then the least element outside the closure of `S` can be added.
-/
theorem IsNBC.insert_of_isLeast (h : IsNBC M S)
    (hx : IsLeast (M.E \ M.closure S) x) : IsNBC M (insert x S) := by
  refine isNBC_iff_forall_notMem_closure.2 ⟨insert_subset hx.1.1 h.1, fun y hy => ?_⟩
  by_cases hxy : y < x
  · rw [insert_inter_of_mem (mem_Ioi.2 hxy)] at hy
    have hyS : y ∈ M.closure S := by
      by_contra hn
      exact hxy.not_ge (hx.2 ⟨M.closure_subset_ground _ hy, hn⟩)
    have h1 := (closure_exchange ⟨hy, h.notMem_closure y⟩).1
    refine hx.1.2 (M.closure_subset_closure_of_subset_closure ?_ h1)
    exact insert_subset hyS (inter_subset_left.trans (M.subset_closure S h.1))
  · rw [insert_inter_of_notMem hxy] at hy
    exact h.notMem_closure y hy

/-- **Every nbc set of a finite matroid is contained in an nbc basis.** -/
theorem IsNBC.exists_isBase_superset [M.Finite] (h : IsNBC M S) :
    ∃ B, M.IsBase B ∧ IsNBC M B ∧ S ⊆ B := by
  have hfin : {T | IsNBC M T ∧ S ⊆ T}.Finite :=
    M.ground_finite.finite_subsets.subset fun T hT => hT.1.1
  obtain ⟨B, hB⟩ := hfin.exists_maximal ⟨S, h, subset_rfl⟩
  refine ⟨B, hB.1.1.indep.isBase_of_ground_subset_closure ?_, hB.1⟩
  by_contra hn
  obtain ⟨x, hx⟩ := (M.ground_finite.subset (sdiff_subset (t := M.closure B))).exists_minimal
    (sdiff_nonempty.2 hn)
  have hx' : IsLeast (M.E \ M.closure B) x :=
    ⟨hx.1, fun y hy => (le_total x y).elim id fun h' => hx.2 hy h'⟩
  have h1 := hB.2 ⟨hB.1.1.insert_of_isLeast hx', hB.1.2.trans (subset_insert _ _)⟩
    (subset_insert _ _)
  exact hx.1.2 (M.subset_closure B hB.1.1.1 (h1 (mem_insert _ _)))

/-- **The least element can be added to every nbc set.** -/
theorem IsNBC.insert_isLeast (h : IsNBC M S) (hx : IsLeast M.E x) :
    IsNBC M (insert x S) := by
  refine isNBC_iff_forall_notMem_closure.2 ⟨insert_subset hx.1 h.1, fun y hy => ?_⟩
  rw [insert_inter_of_notMem fun h' => (hx.2 (M.closure_subset_ground _ hy)).not_gt h'] at hy
  exact h.notMem_closure y hy

/-- A one-element set is an nbc set if and only if the matroid has no loops and the element is the
least element of its parallel class. -/
theorem isNBC_singleton_iff [M.Loopless] (hx : x ∈ M.E) :
    IsNBC M {x} ↔ ∀ y < x, y ∉ M.closure {x} := by
  rw [isNBC_iff_forall_notMem_closure, and_iff_right (singleton_subset_iff.2 hx)]
  refine forall_congr' fun y => ?_
  by_cases hy : y < x
  · rw [singleton_inter_of_mem (mem_Ioi.2 hy)]
    exact ⟨fun h _ => h, fun h => h hy⟩
  · rw [singleton_inter_of_notMem hy, closure_empty, loops_eq_empty]
    exact iff_of_true (notMem_empty y) fun h => (hy h).elim

/-- The greatest elements of an nbc set span a flat whose least element belongs to the set: if
`x ∈ S`, then `x` is the least element of the closure of the elements of `S` that are not smaller
than `x`. -/
theorem IsNBC.isLeast_closure (h : IsNBC M S) (hx : x ∈ S) :
    IsLeast (M.closure (S ∩ Ici x)) x := by
  refine ⟨M.subset_closure _ (inter_subset_left.trans h.1) ⟨hx, le_rfl⟩, fun y hy => ?_⟩
  by_contra! hyx
  exact h.notMem_closure y (M.closure_subset_closure
    (inter_subset_inter_right S fun z hz => hyx.trans_le hz) hy)

end TopComb
