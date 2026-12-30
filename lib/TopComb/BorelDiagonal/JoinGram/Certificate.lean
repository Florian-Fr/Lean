module

public import TopComb.BorelDiagonal.JoinGram.Projection

/-!
# Rooted certificates for joins of three-point sets

A three-point set `A` with a chosen point `a` has an explicit pair certificate of length `1`
starting with the pair `({a}, ∅)` (`TopComb.BorelDiagonal.JoinGram.rooted_triple_certificate`), and
a join of `m` disjoint three-point sets has a certificate of length `2m - 1` starting with
`({a}, ∅)` for a point `a` of its first block
(`TopComb.BorelDiagonal.JoinGram.rooted_block_certificate`). The tensor projection of the join kills
the empty face and the least point of the first block
(`TopComb.BorelDiagonal.JoinGram.joinP_empty_zero`,
`TopComb.BorelDiagonal.JoinGram.joinP_root_zero`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]
theorem rooted_triple_certificate (A : Finset V) (hc : A.card=3) (a : V) (ha : a∈A) :
    ∃ b c : V, b∈A ∧ c∈A ∧ b≠a ∧ c≠a ∧ c≠b ∧ ∃ X, PairCertificate (DiscreteK A) 1 X ∧ X 0=pe {a} ∅ ∧
        X 1=pe {a} {b}+pe {c} {b}+pe {c} {a} := by
  have hB : (A.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha,hc]; omega)
  obtain ⟨b,hb⟩ := hB
  have hab := (mem_erase.mp hb).1
  have hbA := (mem_erase.mp hb).2
  have hC : ((A.erase a).erase b).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hb,card_erase_of_mem ha,hc]; omega)
  obtain ⟨c,hc'⟩ := hC
  have hcb := (mem_erase.mp hc').1
  have hca := (mem_erase.mp (mem_erase.mp hc').2).1
  have hcA := (mem_erase.mp (mem_erase.mp hc').2).2
  let X : ℕ→PairChains V := fun j=>if j=0 then pe {a} ∅ else
    pe {a} {b}+pe {c} {b}+pe {c} {a}
  refine ⟨b,c,hbA,hcA,hab,hca,hcb,X,⟨?_,?_,?_⟩,by simp [X],by simp [X]⟩
  · intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · unfold X
      simp only [ite_true]
      exact psupp_e ⟨discrete_vertex ha,discrete_empty _,by simp,by simp⟩
    · unfold X
      simp only [ite_eq_right (show (1 : ℕ)≠0 by decide)]
      exact psupp_add (psupp_add
        (psupp_e ⟨discrete_vertex ha,discrete_vertex hbA,by simp,by simp [hab.symm]⟩)
        (psupp_e ⟨discrete_vertex hcA,discrete_vertex hbA,by simp,by simp [hcb]⟩))
        (psupp_e ⟨discrete_vertex hcA,discrete_vertex ha,by simp,by simp [hca]⟩)
  · simp [X,pBd_e]
  · intro j hj
    have hj' : j=0 := by omega
    subst j
    simp only [X,ite_eq_right (show (0+1 : ℕ)≠0 by decide),ite_true,map_add,pBd_e,
      sum_singleton,erase_singleton,pNorm_e]
    -- Three consecutive edges from a-left to a-right in the hexagon.
    calc
      _ = (pe {a} ∅+pe ∅ {a})+
          ((pe ∅ {b}+pe ∅ {b})+(pe {c} ∅+pe {c} ∅)) := by abel
      _ = _ := by rw [pair_add_self,pair_add_self,add_zero,add_zero]

omit [LinearOrder V] in
theorem all_triple_capacity (L : List (Finset V)) (hc : ∀ A∈L,A.card=3) :
 totalCapacity L=2*L.length := by
 induction L with
 | nil => simp [totalCapacity]
 | cons A L ih =>
   rw [totalCapacity,blockCapacity,ite_eq_left (hc A (by simp)),ih (fun B hB=>hc B (by
       simp [hB])),List.length_cons]
   omega

theorem rooted_block_certificate (A : Finset V) (L : List (Finset V))
 (hp : (A::L).Pairwise Disjoint) (hc : ∀ B∈A::L,B.card=3)
 (a : V) (ha : a∈A) :
 ∃ X, PairCertificate (blockJoin (A::L)) (2*(A::L).length-1) X ∧ X 0=pe {a} ∅ := by
 obtain ⟨b,c,hb,hc',hba,hca,hcb,X,hX,hX0,hX1⟩ := rooted_triple_certificate A (hc A (by simp)) a ha
 by_cases he : L=[]
 · subst L
   rw [blockJoin_one]
   exact ⟨X,by simpa using hX,hX0⟩
 · obtain ⟨Y,hY⟩ := block_certificate L he (List.pairwise_cons.mp hp).2
      (fun B hB=>Or.inr (hc B (by simp [hB])))
   have hAB := disjoint_blockCarrier A L (List.pairwise_cons.mp hp).1
   have hh := join_certificate (discrete_carrier A) (blockJoin_carrier L)
      hAB (blockJoin_empty L) hX hY
   have hcap := all_triple_capacity L (fun B hB=>hc B (by simp [hB]))
   have hL : 0<L.length := by cases L <;> simp_all
   rw [hcap,show 1+(2*L.length-1)+1=2*(A::L).length-1 by simp; omega] at hh
   exact ⟨_,hh,by simp [joinCertificate,hX0]⟩

theorem joinH_empty_root (A : Finset V) (L : List (Finset V)) (hA : A.Nonempty) :
 joinH (A::L) (e ∅)=e {A.min' hA} := by
 change blockH A (e ∅)+joinH L (blockP A (e ∅))=_
 rw [blockP_missing A ∅ hA (by simp),map_zero,add_zero,blockH_e]
 simp [hA]

theorem blockP_root_zero (A : Finset V) (hA : A.Nonempty) :
 blockP A (e {A.min' hA})=0 := by
 have hv : A.min' hA∈A := min'_mem _ _
 rw [blockP_apply]
 have hd : ¬Disjoint ({A.min' hA}:Finset V) A := fun h=>disjoint_left.mp h (by simp) hv
 rw [blockH_e, dite_eq_left hA,ite_eq_right hd,map_zero,add_zero,
     chainBd_e,sum_singleton,erase_singleton,blockH_e]
 simp [hA,chain_add_self]

theorem joinH_root_zero (A : Finset V) (L : List (Finset V)) (hA : A.Nonempty) :
 joinH (A::L) (e {A.min' hA})=0 := by
 change blockH A (e {A.min' hA})+joinH L (blockP A (e {A.min' hA}))=0
 rw [blockP_root_zero A hA,map_zero,add_zero,blockH_e,dite_eq_left hA]
 simp [min'_mem]

theorem joinP_root_zero (A : Finset V) (L : List (Finset V)) (hA : A.Nonempty) :
 joinP (A::L) (e {A.min' hA})=0 := by
 change joinP L (blockP A (e {A.min' hA}))=0
 rw [blockP_root_zero A hA,map_zero]

theorem joinP_empty_zero (A : Finset V) (L : List (Finset V)) (hA : A.Nonempty) :
 joinP (A::L) (e ∅)=0 := by
 change joinP L (blockP A (e ∅))=0
 rw [blockP_missing A ∅ hA (by simp),map_zero]

end TopComb.BorelDiagonal.JoinGram
