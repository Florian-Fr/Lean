module

public import TopComb.BorelDiagonal.Gram.Normalized

/-!
# Oriented sums over pairs of top faces

On a vertex set with `2k + 3` elements, `sumTop k f` sums `f s t` over the disjoint pairs of faces
with `k + 1` vertices, each weighted by the orientation `orientation s t` (whether the smallest
vertex of `s ∪ t` lies in `s`). It vanishes on the coboundary of every cochain whose symmetrization
vanishes on the deleted pairs (`TopComb.BorelDiagonal.Gram.sumTop_delta_zero`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- All sets of `n` vertices. -/
def fixedSize (n : ℕ) : Finset (Finset V) := univ.powersetCard n

omit [LinearOrder V] in
theorem mem_fixedSize (s : Finset V) (n : ℕ) :
 s∈fixedSize n ↔ s.card=n := by simp [fixedSize]

/-- `1` if the smallest vertex of `s ∪ t` lies in `s`. -/
def orientation (s t : Finset V) : F :=
 if h : (s∪t).Nonempty then if (s∪t).min' h∈s then 1 else 0 else 0

omit [Fintype V] in
theorem orientation_sum (s t : Finset V) (hd : Disjoint s t) (hne : (s∪t).Nonempty) :
 orientation s t+orientation t s=1 := by
 have hne' : (t∪s).Nonempty := by simpa [union_comm] using hne
 have hmin : (t∪s).min' hne'=(s∪t).min' hne := by congr 1; exact union_comm _ _
 rcases mem_union.mp (min'_mem (s∪t) hne) with h | h
 · have ht' : (s∪t).min' hne∉t := fun ht'=>disjoint_left.mp hd h ht'
   simp [orientation,hne,hne',hmin,h,ht']
 · have hs' : (s∪t).min' hne∉s := fun hs'=>disjoint_left.mp hd hs' h
   simp [orientation,hne,hne',hmin,h,hs']

/-- The oriented sum of a cochain over the disjoint pairs of sets of `k + 1` vertices. -/
def sumTop (k : ℕ) (f : Cochain V) : F :=
 ∑ s∈fixedSize (k+1), ∑ t∈fixedSize (k+1),
   if Disjoint s t then orientation s t*f s t else 0

theorem sumTop_congr (k : ℕ) {f g : Cochain V}
 (h : EqDeleted (skeleton k) f g) : sumTop k f=sumTop k g := by
 unfold sumTop
 apply sum_congr rfl
 intro s hs
 apply sum_congr rfl
 intro t ht
 split_ifs with hd
 · rw [h s (by simp [skeleton,(mem_fixedSize _ _).mp hs]) t (by
       simp [skeleton,(mem_fixedSize _ _).mp ht]) hd]
 · rfl

theorem sumTop_add (k : ℕ) (f g : Cochain V) : sumTop k (f+g)=sumTop k f+sumTop k g := by
 unfold sumTop
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro s hs
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro t ht
 split_ifs <;> simp [mul_add]

theorem sumTop_zero (k : ℕ) : sumTop k (0 : Cochain V)=0 := by simp [sumTop]

theorem sumTop_delta_reduce (k : ℕ) (f : Cochain V)
 (hsym : EqDeleted (skeleton k) (norm f) 0) :
 sumTop k (delta f) =
   ∑ t∈fixedSize (k+1), ∑ s∈fixedSize (k+1),
      if Disjoint s t then ∑ x∈s, f (s.erase x) t else 0 := by
 have hs' (s : Finset V) (hs : s∈fixedSize (k+1)) : s∈skeleton k := by
   simp [skeleton,(mem_fixedSize _ _).mp hs]
 have hsymm (s t : Finset V) (hs : s∈skeleton k) (ht : t∈skeleton k) (hd : Disjoint s t) :
     f s t=f t s := by
   have h := hsym s hs t ht hd
   change f s t+f t s=0 at h
   have h' := congrArg (fun z : F=>z+f t s) h
   rw [add_assoc,sum_self_zmod2,add_zero,zero_add] at h'
   exact h'
 have hsum : sumTop k (delta f)=
   (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),if Disjoint s t then orientation s t*(∑ x∈s,f (s.erase
       x) t) else 0)+
   (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),if Disjoint s t then orientation s t*(∑ x∈t,f s (t.erase
       x)) else 0) := by
   unfold sumTop delta
   rw [← sum_add_distrib]
   apply sum_congr rfl
   intro s hs
   rw [← sum_add_distrib]
   apply sum_congr rfl
   intro t ht
   split_ifs <;> simp [mul_add]
 rw [hsum]
 conv_lhs => lhs; rw [Finset.sum_comm]
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro t ht
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro s hs
 by_cases hd : Disjoint s t
 · rw [ite_eq_left hd,ite_eq_left hd.symm,ite_eq_left hd]
   have hswap : (∑ x∈s, f t (s.erase x))=∑ x∈s, f (s.erase x) t := by
     apply sum_congr rfl
     intro x hx
     exact hsymm t (s.erase x) (hs' t ht) (skeleton_closed k s (hs' s hs) _ (erase_subset _ _))
       (hd.symm.mono_right (erase_subset _ _))
   rw [hswap,← add_mul,orientation_sum s t hd
      (Finset.Nonempty.mono (subset_union_left) (card_pos.mp (by
          rw [(mem_fixedSize _ _).mp hs]; omega))),one_mul]
 · rw [ite_eq_right hd,ite_eq_right (fun h=>hd h.symm),ite_eq_right hd,zero_add]

theorem sum_top_erase_zero (k : ℕ) (hV : Fintype.card V=2*k+3)
 (f : Cochain V) (t : Finset V) (ht : t∈fixedSize (k+1)) :
 (∑ s∈fixedSize (k+1), if Disjoint s t then ∑ x∈s, f (s.erase x) t else 0)=0 := by
 classical
 let A := (fixedSize (k+1)).filter (fun s=>Disjoint s t)
 let B := (fixedSize k).filter (fun s=>Disjoint s t)
 have hA : ∀ s, s∈A ↔ s.card=k+1 ∧ Disjoint s t := by intro s; simp [A,mem_fixedSize]
 have hB : ∀ s, s∈B ↔ s.card=k ∧ Disjoint s t := by intro s; simp [B,mem_fixedSize]
 rw [← sum_filter]
 change (∑ s∈A, ∑ x∈s, f (s.erase x) t)=0
 have heq : (∑ s∈A, ∑ x∈s, f (s.erase x) t)=
     ∑ s∈B, ∑ x∈univ\(s∪t), f s t := by
   rw [Finset.sum_sigma',Finset.sum_sigma']
   refine sum_nbij' (fun p=>⟨p.1.erase p.2,p.2⟩) (fun p=>⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
   · intro p hp
     obtain ⟨s,x⟩:=p
     rw [mem_sigma] at hp ⊢
     have hs := (hA s).mp hp.1
     have hx := hp.2
     refine ⟨(hB _).mpr ⟨by
         rw [card_erase_of_mem hx,hs.1]; omega,hs.2.mono_left (erase_subset _ _)⟩,?_⟩
     simp [mem_sdiff,show x∉t from fun h=>disjoint_left.mp hs.2 hx h]
   · intro p hp
     obtain ⟨s,x⟩:=p
     rw [mem_sigma] at hp ⊢
     have hs := (hB s).mp hp.1
     have hx : x∉s ∧ x∉t := by simpa using hp.2
     refine ⟨(hA _).mpr ⟨by rw [card_insert_of_notMem hx.1,hs.1],?_⟩,mem_insert_self _ _⟩
     simpa [hx.2] using hs.2
   · intro p hp
     obtain ⟨s,x⟩:=p
     have hx := (mem_sigma.mp hp).2
     simp [insert_erase hx]
   · intro p hp
     obtain ⟨s,x⟩:=p
     have hx : x∉s ∧ x∉t := by simpa using (mem_sigma.mp hp).2
     simp [erase_insert hx.1]
   · intro p hp; rfl
 rw [heq]
 apply sum_eq_zero
 intro s hs
 have hs' := (hB s).mp hs
 have hc : (univ\(s∪t)).card=2 := by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,hV,card_union_of_disjoint
       hs'.2,hs'.1,(mem_fixedSize _ _).mp ht]
   omega
 rw [sum_const,hc,two_nsmul,sum_self_zmod2]

theorem sumTop_delta_zero (k : ℕ) (hV : Fintype.card V=2*k+3)
 (f : Cochain V) (hsym : EqDeleted (skeleton k) (norm f) 0) :
 sumTop k (delta f)=0 := by
 rw [sumTop_delta_reduce k f hsym]
 exact sum_eq_zero (fun t ht=>sum_top_erase_zero k hV f t ht)

end TopComb.BorelDiagonal.Gram
