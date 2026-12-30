module

public import TopComb.BorelDiagonal.Gram.AltPartition

/-!
# The Euler parity of the complete skeleton

On a vertex set with `2k + 3` elements, the oriented sum over pairs of top faces of the symmetrized
alternating cochain `altGrade (2k)` is `1`: every set of `2k + 2` vertices has exactly one
alternating partition (`TopComb.BorelDiagonal.Gram.sumTop_euler`). Combined with the parity of the
cone projection, the oriented top sum of the cone-projected pullback of a graded periodic diagonal
class of length `2k` on the complete `k`-skeleton is `1`
(`TopComb.BorelDiagonal.Gram.complete_skeleton_projected_parity`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem sumTop_norm (k : ℕ) (f : Cochain V) :
 sumTop k (norm f)=
   ∑ s∈fixedSize (V:=V) (k+1), ∑ t∈fixedSize (V:=V) (k+1), if Disjoint s t then f s t else 0 := by
 have hs : ∀ s∈fixedSize (V:=V) (k+1), s.Nonempty := by
   intro s hs
   rw [← card_pos,(mem_fixedSize _ _).mp hs]; omega
 have hsum : sumTop k (norm f)=
    (∑ s∈fixedSize (V:=V) (k+1),∑ t∈fixedSize (V:=V) (k+1),if Disjoint s t then orientation s t*f s
        t else 0)+
    ∑ s∈fixedSize (V:=V) (k+1),∑ t∈fixedSize (V:=V) (k+1),if Disjoint s t then orientation s t*f t s
        else 0 := by
   unfold sumTop norm
   rw [←sum_add_distrib]
   apply sum_congr rfl
   intro s hs
   rw [←sum_add_distrib]
   apply sum_congr rfl
   intro t ht
   split_ifs <;> simp [mul_add]
 rw [hsum]
 conv_lhs => rhs; rw [Finset.sum_comm]
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro s hs'
 rw [← sum_add_distrib]
 apply sum_congr rfl
 intro t ht'
 by_cases hd : Disjoint s t
 · rw [ite_eq_left hd,ite_eq_left hd.symm,ite_eq_left hd,← add_mul,
       orientation_sum s t hd ((hs s hs').mono subset_union_left),one_mul]
 · rw [ite_eq_right hd,ite_eq_right (fun h=>hd h.symm),ite_eq_right hd,zero_add]

theorem each_union_alt (k : ℕ) (B : Finset V) (hB : B.card=2*(k+1)) :
 (∑ s∈fixedSize (V:=V) (k+1), ∑ t∈fixedSize (V:=V) (k+1),
   if Disjoint s t ∧ s∪t=B then Alternation.altPair s t else 0)=1 := by
 obtain ⟨s0,t0,hs,ht,hd,hu,ha,huniq⟩ := altPair_partition B (k+1) hB
 have hsz : s0∈fixedSize (V:=V) (k+1) := (mem_fixedSize _ _).mpr hs
 have htz : t0∈fixedSize (V:=V) (k+1) := (mem_fixedSize _ _).mpr ht
 have hz (s t : Finset V) (hne : s≠s0 ∨ t≠t0) :
   (if Disjoint s t ∧ s∪t=B then Alternation.altPair s t else 0)=0 := by
   split_ifs with h
   · by_contra hne'
     have hone : Alternation.altPair s t=1 := by
       apply ZMod.val_injective 2
       have hv := ZMod.val_lt (Alternation.altPair s t)
       have hz : (Alternation.altPair s t).val≠0 := fun h=>hne' ((ZMod.val_eq_zero _).mp h)
       rw [ZMod.val_one]; omega
     have hh := huniq s t h.1 h.2 hone
     tauto
   · rfl
 rw [Finset.sum_eq_single s0]
 · rw [Finset.sum_eq_single t0]
   · simp [hd,hu,ha]
   · intro t ht hne
     exact hz s0 t (Or.inr hne)
   · exact fun h=>False.elim (h htz)
 · intro s hs hne
   exact sum_eq_zero (fun t ht=>hz s t (Or.inl hne))
 · exact fun h=>False.elim (h hsz)

theorem sumTop_euler (k : ℕ) (hV : Fintype.card V=2*k+3) :
 sumTop k (norm (altGrade (V:=V) (2*k)))=1 := by
 rw [sumTop_norm]
 have hG : (∑ s∈fixedSize (V:=V) (k+1),∑ t∈fixedSize (V:=V) (k+1),
    if Disjoint s t then altGrade (2*k) s t else 0) =
    ∑ s∈fixedSize (V:=V) (k+1),∑ t∈fixedSize (V:=V) (k+1),
    if Disjoint s t then Alternation.altPair s t else 0 := by
   apply sum_congr rfl
   intro s hs
   apply sum_congr rfl
   intro t ht
   have hc : s.card+t.card=2*k+2 := by
       rw [(mem_fixedSize _ _).mp hs,(mem_fixedSize _ _).mp ht]; omega
   simp [altGrade,hc]
 rw [hG]
 have hcount : (∑ s∈fixedSize (V:=V) (k+1),∑ t∈fixedSize (V:=V) (k+1),
    if Disjoint s t then Alternation.altPair s t else 0) =
    ∑ B∈fixedSize (V:=V) (2*k+2), ∑ s∈fixedSize (V:=V) (k+1), ∑ t∈fixedSize (V:=V) (k+1),
      if Disjoint s t ∧ s∪t=B then Alternation.altPair s t else 0 := by
   conv_rhs => rw [Finset.sum_comm]
   apply sum_congr rfl
   intro s hs
   rw [Finset.sum_comm]
   apply sum_congr rfl
   intro t ht
   by_cases hd : Disjoint s t
   · have hb : s∪t∈fixedSize (V:=V) (2*k+2) := by
       rw [mem_fixedSize,card_union_of_disjoint hd,(mem_fixedSize _ _).mp hs,(mem_fixedSize _ _).mp
           ht]; omega
     simp only [hd,true_and,ite_true]
     rw [Finset.sum_ite_eq,ite_eq_left hb]
   · simp [hd]
 rw [hcount]
 have hterms : ∀ B∈fixedSize (V:=V) (2*k+2), (∑ s∈fixedSize (V:=V) (k+1), ∑ t∈fixedSize (V:=V)
     (k+1),
      if Disjoint s t ∧ s∪t=B then Alternation.altPair s t else 0)=1 := by
   intro B hB; apply each_union_alt; rw [(mem_fixedSize _ _).mp hB]; omega
 rw [sum_congr rfl hterms,sum_const]
 have hcard : (fixedSize (V:=V) (2*k+2)).card=2*k+3 := by
   rw [fixedSize,card_powersetCard,card_univ,hV,
      show 2*k+2=2*k+3-1 by omega,Nat.choose_symm (by omega : 1≤2*k+3),Nat.choose_one_right]
 rw [hcard]
 -- odd multiples of 1 in F₂ are 1.
 simp only [nsmul_eq_mul]
 push_cast
 rw [show (2:F)=0 by decide,zero_mul,zero_add,show (3:F)=1 by decide,one_mul]

theorem complete_skeleton_projected_parity (v : V) (k : ℕ) (hk : 0<k)
 (hV : Fintype.card V=2*k+3) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u)
 (hdiag : DiagonalData (skeleton k) u (2*k)) :
 sumTop k (projected v k u 0)=1 := by
 obtain ⟨p,hp,hsym,hδ⟩ := projection_parity v k hk hu hdiag
 have h := sumTop_congr k hδ
 rw [sumTop_delta_zero k hV p hsym,sumTop_add,sumTop_euler k hV] at h
 have h' := congrArg (fun x : F=>x+1) h
 rw [zero_add,add_assoc,sum_self_zmod2,add_zero] at h'
 exact h'.symm

end TopComb.BorelDiagonal.Gram
