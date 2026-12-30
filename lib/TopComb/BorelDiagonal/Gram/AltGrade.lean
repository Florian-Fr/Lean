module

public import TopComb.BorelDiagonal.Gram.Alternation
public import TopComb.BorelDiagonal.Gram.Descent

/-!
# The graded alternating cochains

`altGrade q` is the alternating cochain `altPair` restricted to pairs of total size `q + 2`. On
disjoint pairs its coboundary is the symmetrization of `altGrade (q + 1)`
(`TopComb.BorelDiagonal.Gram.altGrade_delta`); it vanishes when one face is empty, and the
symmetrization of `altGrade 0` is `1` on every pair of distinct vertices
(`TopComb.BorelDiagonal.Gram.altGrade_zero_norm`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V]
/-- The alternating cochain restricted to pairs of total size `q + 2`. -/
def altGrade (q : ℕ) : Cochain V := fun s t=>
 if s.card+t.card=q+2 then Alternation.altPair s t else 0

theorem altGrade_delta (U : Set (Finset V)) (q : ℕ) :
 EqDeleted U (delta (altGrade q)) (norm (altGrade (q+1))) := by
 intro s hs t ht hd
 by_cases h : s.card+t.card=q+3
 · have hs' (x : V) (hx : x∈s) : altGrade q (s.erase x) t=Alternation.altPair (s.erase x) t := by
     unfold altGrade; rw [ite_eq_left (by
         have hc := card_pos.mpr ⟨x,hx⟩; rw [card_erase_of_mem hx]; omega)]
   have ht' (y : V) (hy : y∈t) : altGrade q s (t.erase y)=Alternation.altPair s (t.erase y) := by
     unfold altGrade; rw [ite_eq_left (by
         have hc := card_pos.mpr ⟨y,hy⟩; rw [card_erase_of_mem hy]; omega)]
   unfold delta norm
   rw [sum_congr rfl hs',sum_congr rfl ht']
   simp only [altGrade,show s.card+t.card=q+1+2 by omega,ite_true,show t.card+s.card=q+1+2 by omega]
   exact Alternation.altPair_delta s t hd
 · have hs' (x : V) (hx : x∈s) : altGrade q (s.erase x) t=0 := by
     unfold altGrade; rw [ite_eq_right (by
         have hc := card_pos.mpr ⟨x,hx⟩; rw [card_erase_of_mem hx]; omega)]
   have ht' (y : V) (hy : y∈t) : altGrade q s (t.erase y)=0 := by
     unfold altGrade; rw [ite_eq_right (by
         have hc := card_pos.mpr ⟨y,hy⟩; rw [card_erase_of_mem hy]; omega)]
   unfold delta norm
   rw [sum_congr rfl hs',sum_congr rfl ht']
   simp [altGrade,show s.card+t.card≠q+1+2 by omega,show t.card+s.card≠q+1+2 by omega]

theorem altGrade_empty (q : ℕ) : EmptyZero (altGrade (V:=V) q) := by
 constructor
 · intro s
   by_cases h : s.card=q+2
   · have hlen : 2≤(s.sort (·≤·)).length := by rw [length_sort]; omega
     unfold altGrade Alternation.altPair
     simp only [card_empty,add_zero,h,ite_true,union_empty]
     have hm : ((s.sort (·≤·)).map fun x=>decide (x∈s)) = List.replicate s.card true := by
       apply List.ext_getElem
       · simp
       · intro i hi1 hi2
         simp only [List.getElem_map,List.getElem_replicate]
         exact decide_eq_true_eq.mpr (mem_sort _ |>.mp (List.getElem_mem _))
     rw [hm,show s.card=(s.card-2)+2 by omega,List.replicate_succ,List.replicate_succ]
     simp [Alternation.alt]
   · simp [altGrade,h]
 · intro t
   by_cases h : t.card=q+2
   · have hpos : 0<t.card := by omega
     unfold altGrade Alternation.altPair
     simp only [card_empty,zero_add,h,ite_true,empty_union,notMem_empty,decide_false]
     rw [List.map_const',length_sort]
     rw [show t.card=(t.card-1)+1 by omega,List.replicate_succ]
     simp [Alternation.alt]
   · simp [altGrade,h]

theorem altGrade_zero_norm (s t : Finset V) (hs : s.card=1) (ht : t.card=1) (hd : Disjoint s t) :
 norm (altGrade 0) s t=1 := by
 obtain ⟨a,rfl⟩ := card_eq_one.mp hs
 obtain ⟨b,rfl⟩ := card_eq_one.mp ht
 have hab : a≠b := by simpa using hd
 unfold norm altGrade Alternation.altPair
 simp only [card_singleton,zero_add,ite_true]
 rw [union_comm ({b}:Finset V) {a}]
 have hsort (h : a≤b) : (({a} : Finset V)∪{b}).sort (·≤·)=[a,b] := by
   apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _)
   · simp [List.sortedLT_iff_pairwise,lt_of_le_of_ne h hab]
   · intro x; simp
 have hsort' (h : b≤a) : (({a} : Finset V)∪{b}).sort (·≤·)=[b,a] := by
   apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _)
   · simp [List.sortedLT_iff_pairwise,lt_of_le_of_ne h hab.symm]
   · intro x; simp [or_comm]
 rcases le_total a b with h | h
 · rw [hsort h]
   simp [Alternation.alt,hab,hab.symm]
 · rw [hsort' h]
   simp [Alternation.alt,hab,hab.symm]

end TopComb.BorelDiagonal.Gram
