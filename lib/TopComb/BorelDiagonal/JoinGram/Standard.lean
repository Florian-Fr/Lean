module

public import TopComb.BorelDiagonal.JoinGram.Root

/-!
# The standard anchored half-symmetrization

For a list of disjoint triples, `standardHalf` is the sum of the `2^k` ordered pairs of disjoint top
faces that avoid all roots and, in the last triple, take the right point first. It differs from the
explicit top chain `explicitHalf` by pairs containing a root of some triple
(`TopComb.BorelDiagonal.JoinGram.explicit_standard_difference`), on which the pulled-back cochain
vanishes. Hence the pulled-back diagonal cocycle takes the value `1` on `standardHalf`
(`TopComb.BorelDiagonal.JoinGram.triple_standard_parity`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]

/-- The two ordered pairs of the non-root points of a triple. -/
def Triple.good (A : Triple V) : PairChains V :=
 pe {A.left} {A.right}+pe {A.right} {A.left}

/-- The ordered pair `(right, left)` of the non-root points of a triple. -/
def Triple.last (A : Triple V) : PairChains V := pe {A.right} {A.left}

/-- Exactly the 2^k ordered pairs of non-root choices, oriented in the
last factor. This is the DS half-symmetrization on an anchored triple
system. -/
def standardHalf : List (Triple V)→PairChains V
 | [] => pe ∅ ∅
 | [A] => A.last
 | A::B::L => pJoin A.good (standardHalf (B::L))

/-- A chain on pairs of faces of the block join, each pair containing the root of some triple. -/
def rootBad (L : List (Triple V)) (z : PairChains V) : Prop :=
 PSupp (fun p=>p.1∈blockJoin (blocks L) ∧ p.2∈blockJoin (blocks L) ∧
    ∃ A∈L, A.root∈p.1 ∨ A.root∈p.2) z

theorem triple_good_support (A : Triple V) :
 PDeleted (DiscreteK A.labels) 2 A.good := by
 have hb : A.left∈A.labels := by simp [Triple.labels]
 have hc : A.right∈A.labels := by simp [Triple.labels]
 exact psupp_add (psupp_e ⟨discrete_vertex hb,discrete_vertex hc,by simp,by simp [A.distinct.symm]⟩)
   (psupp_e ⟨discrete_vertex hc,discrete_vertex hb,by simp,by simp [A.distinct]⟩)

theorem triple_last_support (A : Triple V) :
 PDeleted (DiscreteK A.labels) 2 A.last := by
 have hb : A.left∈A.labels := by simp [Triple.labels]
 have hc : A.right∈A.labels := by simp [Triple.labels]
 exact psupp_e ⟨discrete_vertex hc,discrete_vertex hb,by simp,by simp [A.distinct]⟩

theorem standardHalf_support (L : List (Triple V)) (hn : L≠[])
 (hp : (blocks L).Pairwise Disjoint) :
 PDeleted (blockJoin (blocks L)) (2*L.length) (standardHalf L) := by
 induction L with
 | nil => exact (hn rfl).elim
 | cons A L ih =>
   cases L with
   | nil =>
     change PDeleted (blockJoin [A.labels]) 2 A.last
     rw [blockJoin_one]
     exact triple_last_support A
   | cons B L =>
     let R := B::L
     have hR : R≠[] := by simp [R]
     have hAB := disjoint_blockCarrier A.labels (blocks R) (List.pairwise_cons.mp hp).1
     have h := pJoin_deleted (discrete_carrier _) (blockJoin_carrier _)
       hAB (triple_good_support A) (ih hR (List.pairwise_cons.mp hp).2)
     change PDeleted (blockJoin (blocks (A::R))) (2+2*R.length) (pJoin A.good (standardHalf R)) at h
     rw [show 2+2*R.length=2*(A::R).length by simp only [R,List.length_cons]; omega] at h
     exact h

theorem explicitHalf_support (L : List (Triple V)) (hn : L≠[])
 (hp : (blocks L).Pairwise Disjoint) :
 PDeleted (blockJoin (blocks L)) (2*L.length) (explicitHalf L) := by
 have hL : 0<L.length := by cases L <;> simp_all
 have h := (explicitCert_valid L hn hp).1 (2*L.length-1) (by omega)
 rw [explicitCert_top L hn,show 2*L.length-1+1=2*L.length by omega] at h
 exact h

theorem triple_half_bad (A : Triple V) : rootBad [A] (A.half+A.last) := by
 have he : A.half+A.last=pe {A.root} {A.left}+pe {A.right} {A.root} := by
   unfold Triple.half Triple.last
   rw [show pe {A.root} {A.left}+pe {A.right} {A.left}+pe {A.right} {A.root}+pe {A.right} {A.left}
      =pe {A.root} {A.left}+pe {A.right} {A.root}+(pe {A.right} {A.left}+pe {A.right} {A.left}) by
          abel,
       pair_add_self,add_zero]
 rw [he]
 have ha := A.root_mem
 have hb : A.left∈A.labels := by simp [Triple.labels]
 have hc : A.right∈A.labels := by simp [Triple.labels]
 have hm (x : V) (hx : x∈A.labels) : ({x}:Finset V)∈blockJoin (blocks [A]) := by
   change ({x}:Finset V)∈blockJoin [A.labels]
   rw [blockJoin_one]; exact discrete_vertex hx
 exact psupp_add (psupp_e ⟨hm _ ha,hm _ hb,A,by simp,Or.inl (by simp)⟩)
   (psupp_e ⟨hm _ hc,hm _ ha,A,by simp,Or.inr (by simp)⟩)

theorem triple_norm_bad (A : Triple V) : rootBad [A] (pNorm A.half+A.good) := by
 have he : pNorm A.half+A.good =
    pe {A.root} {A.left}+pe {A.left} {A.root}+
       pe {A.right} {A.root}+pe {A.root} {A.right} := by
   unfold Triple.half Triple.good
   rw [map_add,map_add,pNorm_e,pNorm_e,pNorm_e]
   rw [show (pe {A.root} {A.left}+pe {A.left} {A.root}+(pe {A.right} {A.left}+pe {A.left}
       {A.right})+
          (pe {A.right} {A.root}+pe {A.root} {A.right}))+
          (pe {A.left} {A.right}+pe {A.right} {A.left}) =
       pe {A.root} {A.left}+pe {A.left} {A.root}+pe {A.right} {A.root}+pe {A.root} {A.right}+
          (pe {A.right} {A.left}+pe {A.right} {A.left})+
          (pe {A.left} {A.right}+pe {A.left} {A.right}) by
              abel,pair_add_self,pair_add_self,add_zero,add_zero]
 rw [he]
 have hm (x : V) (hx : x∈A.labels) : ({x}:Finset V)∈blockJoin (blocks [A]) := by
   change ({x}:Finset V)∈blockJoin [A.labels]
   rw [blockJoin_one]; exact discrete_vertex hx
 have ha := hm _ A.root_mem
 have hb := hm A.left (by simp [Triple.labels])
 have hc := hm A.right (by simp [Triple.labels])
 exact psupp_add (psupp_add (psupp_add
    (psupp_e ⟨ha,hb,A,by simp,Or.inl (by simp)⟩)
    (psupp_e ⟨hb,ha,A,by simp,Or.inr (by simp)⟩))
    (psupp_e ⟨hc,ha,A,by simp,Or.inr (by simp)⟩))
    (psupp_e ⟨ha,hc,A,by simp,Or.inl (by simp)⟩)

theorem rootBad_join_left (A : Triple V) (L : List (Triple V))
 {x y : PairChains V} (hx : rootBad [A] x)
 {n : ℕ} (hy : PGood (blockJoin (blocks L)) n y) :
 rootBad (A::L) (pJoin x y) := by
 unfold rootBad
 let Q : Finset V × Finset V→Prop := fun p=>p.1∈blockJoin (blocks (A::L)) ∧ p.2∈blockJoin (blocks
     (A::L)) ∧ ∃ B∈A::L,B.root∈p.1 ∨ B.root∈p.2
 apply psupp_map (pJoin.flip y) (z:=x) (Q:=Q)
 intro p hp
 apply psupp_map (pJoin (pe p.1 p.2)) (z:=y) (Q:=Q)
 intro q hq
 rw [pJoin_e]
 have h1 := hx p hp
 have h2 := hy q hq
 have hp1 : p.1∈DiscreteK A.labels := by simpa [blocks,blockJoin_one] using h1.1
 have hp2 : p.2∈DiscreteK A.labels := by simpa [blocks,blockJoin_one] using h1.2.1
 obtain ⟨B,hB,hv⟩ := h1.2.2
 have he : B=A := by simpa using hB
 subst B
 apply psupp_e
 refine ⟨⟨p.1,hp1,q.1,h2.1,rfl⟩,⟨p.2,hp2,q.2,h2.2.1,rfl⟩,A,by simp,?_⟩
 rcases hv with hv|hv
 · exact Or.inl (mem_union_left _ hv)
 · exact Or.inr (mem_union_left _ hv)

theorem rootBad_join_right (A : Triple V) (L : List (Triple V))
 {x y : PairChains V} {n : ℕ} (hx : PGood (DiscreteK A.labels) n x)
 (hy : rootBad L y) : rootBad (A::L) (pJoin x y) := by
 unfold rootBad
 let Q : Finset V × Finset V→Prop := fun p=>p.1∈blockJoin (blocks (A::L)) ∧ p.2∈blockJoin (blocks
     (A::L)) ∧ ∃ B∈A::L,B.root∈p.1 ∨ B.root∈p.2
 apply psupp_map (pJoin.flip y) (z:=x) (Q:=Q)
 intro p hp
 apply psupp_map (pJoin (pe p.1 p.2)) (z:=y) (Q:=Q)
 intro q hq
 rw [pJoin_e]
 have h1 := hx p hp
 have h2 := hy q hq
 obtain ⟨B,hB,hv⟩ := h2.2.2
 apply psupp_e
 refine ⟨⟨p.1,h1.1,q.1,h2.1,rfl⟩,⟨p.2,h1.2.1,q.2,h2.2.1,rfl⟩,B,by simp [hB],?_⟩
 rcases hv with hv|hv
 · exact Or.inl (mem_union_right _ hv)
 · exact Or.inr (mem_union_right _ hv)

theorem explicit_standard_difference (L : List (Triple V)) (hn : L≠[])
 (hp : (blocks L).Pairwise Disjoint) :
 rootBad L (explicitHalf L+standardHalf L) := by
 induction L with
 | nil => exact (hn rfl).elim
 | cons A L ih =>
   cases L with
   | nil => exact triple_half_bad A
   | cons B L =>
     let R := B::L
     have hR : R≠[] := by simp [R]
     have hp' : (blocks R).Pairwise Disjoint := (List.pairwise_cons.mp hp).2
     change rootBad (A::R) (pJoin (pNorm A.half) (explicitHalf R)+pJoin A.good (standardHalf R))
     have he : pJoin (pNorm A.half) (explicitHalf R)+pJoin A.good (standardHalf R)=
          pJoin (pNorm A.half+A.good) (explicitHalf R)+pJoin A.good (explicitHalf R+standardHalf
              R) := by
       simp only [map_add,LinearMap.add_apply]
       rw [show ∀ x y z : PairChains V, x+y+(y+z)=x+(y+y)+z by intro x y z; abel,
         pair_add_self,add_zero]
     rw [he]
     exact psupp_add
       (rootBad_join_left A R (triple_norm_bad A) (pdeleted_good (explicitHalf_support R hR hp')))
       (rootBad_join_right A R (pdeleted_good (triple_good_support A)) (ih hR hp'))

theorem pEval_rootBad (L : List (Triple V)) (hp : (blocks L).Pairwise Disjoint)
 {f : Cochain V} {z : PairChains V} (hz : rootBad L z) :
 pEval (pullback (joinP (blocks L)) f) z=0 := by
 rw [←show pEval (0 : Cochain V) z=0 by rw [pEval_zero]; rfl]
 apply pEval_congr
 intro p hp'
 have h := hz p hp'
 obtain ⟨A,hA,ha⟩ := h.2.2
 have hm : A.labels∈blocks L := List.mem_map.mpr ⟨A,hA,rfl⟩
 have hn : A.labels.Nonempty := ⟨A.root,A.root_mem⟩
 have hne : ∀ B∈blocks L,B.Nonempty := fun B hB=>card_pos.mp (by rw [blocks_card L B hB]; omega)
 unfold pullback
 rcases ha with h1|h2
 · rw [joinP_kills_root (blocks L) hp hne hm hn h.1 (by
       rwa [A.root_min hn]),map_zero,LinearMap.zero_apply]
   rfl
 · rw [joinP_kills_root (blocks L) hp hne hm hn h.2.1 (by rwa [A.root_min hn]),map_zero]
   rfl

/-- The explicit 2^k-term anchored half-symmetrization is odd. Its terms
are pairs of actual projected top cycles; the root-containing terms
cancel because the tensor contraction kills each such top face. -/
theorem triple_standard_parity (A : Triple V) (L : List (Triple V)) (k : ℕ) (hk : 0<k)
 (hlen : (A::L).length=k+1) (hp : (blocks (A::L)).Pairwise Disjoint)
 {u : ℕ→Cochain V} (hu : DiagonalData (blockJoin (blocks (A::L))) u (2*k)) :
 pEval (pullback (joinP (blocks (A::L))) (u 0)) (standardHalf (A::L))=1 := by
 have hh := pEval_rootBad (A::L) hp (explicit_standard_difference (A::L) (by simp) hp)
    (f:=u 0)
 rw [map_add,triple_explicit_parity A L k hk hlen hp hu] at hh
 have he := congrArg (fun x : F=>x+1) hh
 rw [show 1+pEval (pullback (joinP (blocks (A::L))) (u 0)) (standardHalf (A::L))+1=
       (1+1)+pEval (pullback (joinP (blocks (A::L))) (u 0)) (standardHalf (A::L)) by abel,
       sum_self_zmod2,zero_add,zero_add] at he
 exact he

end TopComb.BorelDiagonal.JoinGram
