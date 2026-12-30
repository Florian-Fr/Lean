module

public import TopComb.BorelDiagonal.Gram.TopCount

/-!
# The alternating partition of an even set

Splitting a list into the elements at odd and at even positions gives a partition into two parts of
equal size or sizes differing by one, and it is the only colouring of the list that alternates
starting with the first part. Hence a set `B` of `2k` linearly ordered elements has exactly one
partition `B = s ∪ t` into two disjoint parts with `altPair s t = 1`, and both parts have `k`
elements (`TopComb.BorelDiagonal.Gram.altPair_partition`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The partition of a list into the elements at odd and at even positions. -/
abbrev alternatePartition : List V→Finset V×Finset V
 | [] => (∅,∅)
 | a::l => (insert a (alternatePartition l).2,(alternatePartition l).1)

omit [Fintype V] in
theorem alternate_union (l : List V) :
 (alternatePartition l).1∪(alternatePartition l).2=l.toFinset := by
 induction l with
 | nil => simp
 | cons a l ih =>
   simp only [List.toFinset_cons,insert_union]
   rw [union_comm,ih]

omit [Fintype V] in
theorem alternate_disjoint (l : List V) (hl : l.Nodup) :
 Disjoint (alternatePartition l).1 (alternatePartition l).2 := by
 induction l with
 | nil => simp
 | cons a l ih =>
   have hn := (List.nodup_cons.mp hl).1
   have hl' := (List.nodup_cons.mp hl).2
   have ha : a∉(alternatePartition l).1 := by
     intro h
     have h' := mem_union_left (alternatePartition l).2 h
     rw [alternate_union] at h'
     exact hn (List.mem_toFinset.mp h')
   simpa [alternatePartition,ha] using (ih hl').symm

omit [Fintype V] in
theorem alternate_balance (l : List V) (hl : l.Nodup) :
 (alternatePartition l).1.card=(alternatePartition l).2.card ∨
 (alternatePartition l).1.card=(alternatePartition l).2.card+1 := by
 induction l with
 | nil => simp
 | cons a l ih =>
   have hn := (List.nodup_cons.mp hl).1
   have hl' := (List.nodup_cons.mp hl).2
   have ha : a∉(alternatePartition l).2 := by
     intro h
     have h' := mem_union_right (alternatePartition l).1 h
     rw [alternate_union] at h'
     exact hn (List.mem_toFinset.mp h')
   simp only [card_insert_of_notMem ha]
   rcases ih hl' with h|h <;> omega

omit [Fintype V] in
theorem alternate_even_cards (l : List V) (hl : l.Nodup) (k : ℕ)
 (h : l.length=2*k) :
 (alternatePartition l).1.card=k ∧ (alternatePartition l).2.card=k := by
 have hb := alternate_balance l hl
 have hc := congrArg Finset.card (alternate_union l)
 rw [card_union_of_disjoint (alternate_disjoint l hl),List.toFinset_card_of_nodup hl,h] at hc
 omega

omit [Fintype V] in
theorem alternate_list_alt (l : List V) (hl : l.Nodup) :
 Alternation.alt true (l.map (fun x=>decide (x∈(alternatePartition l).1)))=1 := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   have hn := (List.nodup_cons.mp hl).1
   have hl' := (List.nodup_cons.mp hl).2
   simp only [List.map_cons,mem_insert_self,decide_true,Alternation.alt,ite_true,Bool.not_true]
   have hm : (l.map fun x=>decide (x∈insert a (alternatePartition l).2)) =
      (l.map fun x=>decide (x∈(alternatePartition l).1)).map (!·) := by
     rw [List.map_map]
     apply List.map_congr_left
     intro x hx
     have hxa : x≠a := fun h=>hn (h ▸ hx)
     have hmem : x∈(alternatePartition l).1 ∪ (alternatePartition l).2 := by
       rw [alternate_union]; exact List.mem_toFinset.mpr hx
     rcases mem_union.mp hmem with h|h
     · have hn' : x∉(alternatePartition l).2 := fun h'=>disjoint_left.mp (alternate_disjoint l hl')
           h h'
       simp [hxa,h,hn']
     · have hn' : x∉(alternatePartition l).1 := fun h'=>disjoint_left.mp (alternate_disjoint l hl')
           h' h
       simp [h,hn']
   rw [hm,Alternation.alt_compl]
   exact ih hl'

omit [LinearOrder V] [Fintype V] in
theorem alt_list_unique {l : List V} {b : Bool} {c d : V→Bool}
 (hc : Alternation.alt b (l.map c)=1) (hd : Alternation.alt b (l.map d)=1) :
 ∀ x∈l,c x=d x := by
 induction l generalizing b with
 | nil => simp
 | cons a l ih =>
   simp only [List.map_cons,Alternation.alt] at hc hd
   have hca : c a=b := by
     by_contra h; rw [ite_eq_right h] at hc; exact zero_ne_one hc
   have hda : d a=b := by
     by_contra h; rw [ite_eq_right h] at hd; exact zero_ne_one hd
   rw [ite_eq_left hca] at hc
   rw [ite_eq_left hda] at hd
   intro x hx
   rcases List.mem_cons.mp hx with rfl|hx
   · exact hca.trans hda.symm
   · exact ih hc hd x hx

omit [Fintype V] in
theorem altPair_partition (B : Finset V) (k : ℕ) (hc : B.card=2*k) :
 ∃ s t : Finset V, s.card=k ∧ t.card=k ∧ Disjoint s t ∧ s∪t=B ∧
   Alternation.altPair s t=1 ∧
   ∀ s' t', Disjoint s' t' → s'∪t'=B → Alternation.altPair s' t'=1 → s'=s ∧ t'=t := by
 let l := B.sort (·≤·)
 let s := (alternatePartition l).1
 let t := (alternatePartition l).2
 have hn : l.Nodup := sort_nodup _ _
 have hlen : l.length=2*k := by simp [l,hc]
 have hcards := alternate_even_cards l hn k hlen
 have hd : Disjoint s t := alternate_disjoint l hn
 have hu : s∪t=B := by simpa [s,t,l] using alternate_union l
 have ha : Alternation.altPair s t=1 := by
   unfold Alternation.altPair
   rw [hu]
   exact alternate_list_alt l hn
 refine ⟨s,t,hcards.1,hcards.2,hd,hu,ha,?_⟩
 intro s' t' hd' hu' ha'
 have hc' : Alternation.alt true (l.map (fun x=>decide (x∈s')))=1 := by
   unfold Alternation.altPair at ha'; rwa [hu'] at ha'
 have hm := alt_list_unique hc' (alternate_list_alt l hn)
 have hs' : s'=s := by
   ext x
   by_cases hx : x∈B
   · have h := hm x (mem_sort _ |>.mpr hx)
     exact decide_eq_decide.mp h
   · have h1 : x∉s' := fun h=>hx (hu' ▸ mem_union_left _ h)
     have h2 : x∉s := fun h=>hx (hu ▸ mem_union_left _ h)
     simp [h1,h2]
 subst s'
 refine ⟨rfl,?_⟩
 ext x
 have h1 : x∈t' → x∈t := by
   intro h
   have hx : x∈B := hu' ▸ mem_union_right _ h
   rcases mem_union.mp (hu.symm ▸ hx) with h'|h'
   · exact False.elim (disjoint_left.mp hd' h' h)
   · exact h'
 have h2 : x∈t → x∈t' := by
   intro h
   have hx : x∈B := hu ▸ mem_union_right _ h
   rcases mem_union.mp (hu'.symm ▸ hx) with h'|h'
   · exact False.elim (disjoint_left.mp hd h' h)
   · exact h'
 exact ⟨h1,h2⟩

end TopComb.BorelDiagonal.Gram
