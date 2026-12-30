module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Alternating colourings of pairs of faces

For two disjoint faces `s` and `t` of a linearly ordered vertex set, `altPair s t ∈ ZMod 2` is `1`
exactly when, listing the vertices of `s ∪ t` in increasing order, they alternate between `s` and
`t`, starting with `s`. The coboundary of `altPair` on disjoint pairs is its symmetrization
(`TopComb.BorelDiagonal.Alternation.altPair_delta`); this rests on the count of alternating sublists
of a list of colours (`TopComb.BorelDiagonal.Alternation.alt_erase_sum`).
-/

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace TopComb.BorelDiagonal.Alternation
/-- The coefficient field `ZMod 2`. -/
abbrev F := ZMod 2

/-- Indicator of an alternating list of colors, beginning with b. -/
def alt (b : Bool) : List Bool → F
 | [] => 1
 | x::xs => if x=b then alt (!b) xs else 0

theorem alt_compl (b : Bool) (l : List Bool) :
 alt b (l.map (!·)) = alt (!b) l := by
 induction l generalizing b with
 | nil => rfl
 | cons x xs ih =>
  cases b <;> cases x <;> simp [alt,ih]

theorem alt_erase_sum {V : Type*} [DecidableEq V] (c : V→Bool)
 (l : List V) (hn : l.Nodup) (b : Bool) :
 (∑ x∈l.toFinset, alt b ((l.erase x).map c)) = alt b (l.map c)+alt (!b) (l.map c) := by
 classical
 induction l generalizing b with
 | nil => simp [alt,show (1:F)+1=0 by decide]
 | cons x l ih =>
  have hx := (List.nodup_cons.mp hn).1
  have hl := (List.nodup_cons.mp hn).2
  rw [List.toFinset_cons,sum_insert (by simpa using hx),List.erase_cons_head]
  have hsum :
    (∑ y∈l.toFinset, alt b (((x::l).erase y).map c)) =
       ∑ y∈l.toFinset, if c x=b then alt (!b) ((l.erase y).map c) else 0 := by
    apply sum_congr rfl
    intro y hy
    have hne : x≠y := fun h=>hx (h ▸ List.mem_toFinset.mp hy)
    rw [List.erase_cons_tail (by simpa using hne)]
    rfl
  rw [hsum]
  cases b <;> cases hc : c x <;> simp [hc,alt,ih hl] <;> ring_nf <;> simp [show (2:F)=0 by decide]

variable {V : Type*} [LinearOrder V]

/-- `1` if the vertices of `s ∪ t`, in increasing order, alternate between `s` and `t`, starting
with `s`. -/
def altPair (s t : Finset V) : F :=
 alt true ((s∪t).sort (·≤·) |>.map fun x=>decide (x∈s))

theorem sort_erase (s : Finset V) (x : V) :
 (s.erase x).sort (·≤·)=(s.sort (·≤·)).erase x := by
 apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _)
 · rw [List.sortedLT_iff_pairwise]
   exact (List.sortedLT_iff_pairwise.mp (sortedLT_sort s)).erase x
 · intro a
   rw [Finset.mem_sort, (sort_nodup s (·≤·)).mem_erase_iff,Finset.mem_sort]
   exact mem_erase

/-- The elementary parity recursion on all disjoint ordered pairs.
No dimension condition is required. -/
theorem altPair_delta (s t : Finset V) (h : Disjoint s t) :
 (∑ x∈s, altPair (s.erase x) t) + (∑ y∈t, altPair s (t.erase y)) =
       altPair s t+altPair t s := by
 classical
 let c : V→Bool := fun x=>decide (x∈s)
 let l := (s∪t).sort (·≤·)
 have hs (x : V) (hx : x∈s) : altPair (s.erase x) t = alt true ((l.erase x).map c) := by
  have hn : x∉t := fun hxt=>Finset.disjoint_left.mp h hx hxt
  unfold altPair l
  rw [show s.erase x∪t=(s∪t).erase x by rw [erase_union_distrib,erase_eq_of_notMem hn],sort_erase]
  congr 1
  apply List.map_congr_left
  intro y hy
  have hne := ((sort_nodup (s∪t) (·≤·)).mem_erase_iff.mp hy).1
  simp [c,mem_erase,hne]
 have ht (y : V) (hy : y∈t) : altPair s (t.erase y) = alt true ((l.erase y).map c) := by
  have hn : y∉s := fun hys=>Finset.disjoint_left.mp h hys hy
  unfold altPair l c
  rw [show s∪t.erase y=(s∪t).erase y by rw [erase_union_distrib,erase_eq_of_notMem hn],sort_erase]
 have hsum : (∑ x∈s, altPair (s.erase x) t) + (∑ y∈t, altPair s (t.erase y)) =
     ∑ x∈l.toFinset, alt true ((l.erase x).map c) := by
  rw [sum_congr rfl hs,sum_congr rfl ht]
  unfold l
  rw [sort_toFinset,sum_union h]
 rw [hsum,alt_erase_sum c l (sort_nodup _ _)]
 have hswap : ((t∪s).sort (·≤·)).map (fun x=>decide (x∈t)) =
       (l.map c).map (!·) := by
  rw [List.map_map]
  unfold l
  rw [union_comm]
  apply List.map_congr_left
  intro x hx
  have hx' := (mem_sort (·≤·)).mp hx
  rcases mem_union.mp hx' with hxs | hxt
  · have hn := Finset.disjoint_left.mp h hxs
    simp [c,hxs,show x∉t from hn]
  · have hn : x∉s := fun hxs=>Finset.disjoint_left.mp h hxs hxt
    simp [c,hxt,hn]
 unfold altPair
 rw [hswap,alt_compl]

end TopComb.BorelDiagonal.Alternation
