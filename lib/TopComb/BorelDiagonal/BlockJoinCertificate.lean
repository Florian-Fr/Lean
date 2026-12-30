module

public import TopComb.BorelDiagonal.PairCertificate

/-!
# Joins of three-point blocks and points as forbidden minors

Pair certificates are preserved by joins of face families on disjoint vertex sets
(`TopComb.BorelDiagonal.Pair.join_certificate`); a point has a certificate of length `0` and a
three-point discrete set one of length `1` (`TopComb.BorelDiagonal.Pair.triple_certificate`). Hence
the join of disjoint blocks of one and of three points has a certificate whose length is one less
than its capacity: one for each point block and two for each three-point block
(`TopComb.BorelDiagonal.Pair.block_certificate`).

*  `TopComb.BorelDiagonal.Pair.no_map_block_certificate`,
  `TopComb.BorelDiagonal.Pair.forbidden_near_half_blocks`: if one block is a point and the capacity
  is `d + 2`, there is no chain map from the augmented chains of the block join to those of a finite
  mod-two homology `d`-manifold that preserves dimensions and the empty face and sends disjoint
  faces to chains supported on pairwise disjoint faces;
*  `TopComb.BorelDiagonal.Pair.forbidden_triple_simplex_join`: the join of `r` three-point sets and
  an `s`-simplex has dimension at most `r + s` and admits no such chain map into a homology
  `d`-manifold with `d + 1 = 2r + s`.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical

namespace TopComb.BorelDiagonal.Pair

variable {V : Type*} [DecidableEq V]

/-- The join of two face families: all unions of a face of `K` and a face of `L`. -/
def JoinK (K L : Set (Finset V)) : Set (Finset V) :=
  {s | ∃ a∈K, ∃ b∈L, s=a∪b}

/-- All faces of `K` are contained in `A`. -/
def Carrier (K : Set (Finset V)) (A : Finset V) : Prop :=
  ∀ s∈K, s⊆A

theorem join_closed {K L : Set (Finset V)} (hK : ClosedFaces K) (hL : ClosedFaces L) :
    ClosedFaces (JoinK K L) := by
  intro s hs t hts
  obtain ⟨a,ha,b,hb,rfl⟩ := hs
  refine ⟨t∩a,hK a ha _ inter_subset_right,t∩b,hL b hb _ inter_subset_right,?_⟩
  ext x
  have hh : x∈t → x∈a ∨ x∈b := fun hx=>mem_union.mp (hts hx)
  simp only [mem_union,mem_inter]
  tauto

theorem join_carrier {K L : Set (Finset V)} {A B : Finset V}
    (hK : Carrier K A) (hL : Carrier L B) : Carrier (JoinK K L) (A∪B) := by
  intro s hs
  obtain ⟨a,ha,b,hb,rfl⟩ := hs
  exact union_subset_union (hK a ha) (hL b hb)

theorem join_left {K L : Set (Finset V)} (he : (∅ : Finset V)∈L) {s : Finset V}
    (hs : s∈K) : s∈JoinK K L := ⟨s,hs,∅,he,by simp⟩

theorem join_right {K L : Set (Finset V)} (he : (∅ : Finset V)∈K) {s : Finset V}
    (hs : s∈L) : s∈JoinK K L := ⟨∅,he,s,hs,by simp⟩

/-- The join of chains on pairs: the union of the first and of the second factors. -/
def pJoin : PairChains V →ₗ[F] PairChains V →ₗ[F] PairChains V :=
  Finsupp.linearCombination F (fun p =>
    Finsupp.linearCombination F (fun q=>pe (p.1∪q.1) (p.2∪q.2)))

theorem pJoin_e (s t u w : Finset V) :
    pJoin (pe s t) (pe u w)=pe (s∪u) (t∪w) := by simp [pJoin,pe]

theorem pJoin_empty_right (z : PairChains V) : pJoin z (pe ∅ ∅)=z := by
  have h : (pJoin.flip (pe (∅ : Finset V) ∅) : PairChains V→ₗ[F] PairChains V)=LinearMap.id := by
    ext p : 2
    obtain ⟨s,t⟩ := p
    change pJoin (pe s t) (pe ∅ ∅)=pe s t
    simp [pJoin_e]
  exact LinearMap.congr_fun h z

theorem pSwap_join (x y : PairChains V) :
    pSwap (pJoin x y)=pJoin (pSwap x) (pSwap y) := by
  have h : ((pJoin : PairChains V→ₗ[F] PairChains V→ₗ[F] PairChains V).compr₂ pSwap) =
      LinearMap.compl₂ (pJoin.comp pSwap) pSwap := by
    ext p q : 4
    obtain ⟨s,t⟩ := p
    obtain ⟨u,w⟩ := q
    change pSwap (pJoin (pe s t) (pe u w))=pJoin (pSwap (pe s t)) (pSwap (pe u w))
    simp [pJoin_e,pSwap_e]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

omit [DecidableEq V] in
theorem pSwap_norm (z : PairChains V) : pSwap (pNorm z)=pNorm z := by
  have h : (pSwap : PairChains V→ₗ[F] PairChains V).comp pNorm=pNorm := by
    ext p : 2
    obtain ⟨s,t⟩ := p
    change pSwap (pNorm (pe s t))=pNorm (pe s t)
    simp [pNorm_e,pSwap_e,add_comm]
  exact LinearMap.congr_fun h z

theorem pNorm_join_inv_left (x y : PairChains V) (h : pSwap x=x) :
    pNorm (pJoin x y)=pJoin x (pNorm y) := by
  simp only [pNorm,LinearMap.add_apply,LinearMap.id_apply,map_add,pSwap_join,h]

theorem pBd_join_e (s t u w : Finset V) (hs : Disjoint s u) (ht : Disjoint t w) :
    pBd (pJoin (pe s t) (pe u w)) =
      pJoin (pBd (pe s t)) (pe u w)+pJoin (pe s t) (pBd (pe u w)) := by
  simp only [pJoin_e,pBd_e,map_add,map_sum,pJoin_e,sum_union hs,sum_union ht]
  have h1 : (∑ x∈s, pe ((s∪u).erase x) (t∪w)) =
      ∑ x∈s, pe ((s.erase x)∪u) (t∪w) := by
    apply sum_congr rfl
    intro x hx
    rw [erase_union_distrib,erase_eq_of_notMem (Finset.disjoint_left.mp hs hx)]
  have h2 : (∑ x∈u, pe ((s∪u).erase x) (t∪w)) =
      ∑ x∈u, pe (s∪(u.erase x)) (t∪w) := by
    apply sum_congr rfl
    intro x hx
    rw [erase_union_distrib,erase_eq_of_notMem (Finset.disjoint_left.mp hs.symm hx)]
  have h3 : (∑ x∈t, pe (s∪u) ((t∪w).erase x)) =
      ∑ x∈t, pe (s∪u) ((t.erase x)∪w) := by
    apply sum_congr rfl
    intro x hx
    rw [erase_union_distrib,erase_eq_of_notMem (Finset.disjoint_left.mp ht hx)]
  have h4 : (∑ x∈w, pe (s∪u) ((t∪w).erase x)) =
      ∑ x∈w, pe (s∪u) (t∪(w.erase x)) := by
    apply sum_congr rfl
    intro x hx
    rw [erase_union_distrib,erase_eq_of_notMem (Finset.disjoint_left.mp ht.symm hx)]
  rw [h1,h2,h3,h4]
  simp only [LinearMap.add_apply,LinearMap.sum_apply,pJoin_e]
  abel

theorem pBd_join (x y : PairChains V) (h : ∀ p∈x.support, ∀ q∈y.support,
    Disjoint p.1 q.1 ∧ Disjoint p.2 q.2) :
    pBd (pJoin x y)=pJoin (pBd x) y + pJoin x (pBd y) := by
  have he (p : Finset V × Finset V) (hp : p∈x.support) :
      pBd (pJoin (pe p.1 p.2) y)=pJoin (pBd (pe p.1 p.2)) y+pJoin (pe p.1 p.2) (pBd y) := by
    calc
      _ = pBd (pJoin (pe p.1 p.2) (∑ q∈y.support,y q • pe q.1 q.2)) := by rw [← pair_sum_e y]
      _ = pJoin (pBd (pe p.1 p.2)) (∑ q∈y.support,y q • pe q.1 q.2)+
          pJoin (pe p.1 p.2) (pBd (∑ q∈y.support,y q • pe q.1 q.2)) := by
        simp only [map_sum,map_smul,← sum_add_distrib]
        apply sum_congr rfl
        intro q hq
        rw [pBd_join_e _ _ _ _ (h p hp q hq).1 (h p hp q hq).2,smul_add]
      _ = _ := by rw [← pair_sum_e y]
  calc
    _ = pBd (pJoin (∑ p∈x.support,x p • pe p.1 p.2) y) := by rw [← pair_sum_e x]
    _ = pJoin (pBd (∑ p∈x.support,x p • pe p.1 p.2)) y+
        pJoin (∑ p∈x.support,x p • pe p.1 p.2) (pBd y) := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      rw [he p hp,smul_add]
    _ = _ := by rw [← pair_sum_e x]

theorem pBd_join_carriers {K L : Set (Finset V)} {A B : Finset V} {n m : ℕ}
    (hA : Carrier K A) (hB : Carrier L B) (hAB : Disjoint A B)
    {x y : PairChains V} (hx : PGood K n x) (hy : PGood L m y) :
    pBd (pJoin x y)=pJoin (pBd x) y + pJoin x (pBd y) := by
  apply pBd_join
  intro p hp q hq
  exact ⟨hAB.mono (hA _ (hx p hp).1) (hB _ (hy q hq).1),
    hAB.mono (hA _ (hx p hp).2.1) (hB _ (hy q hq).2.1)⟩

theorem pJoin_deleted {K L : Set (Finset V)} {A B : Finset V} {n m : ℕ}
    (hA : Carrier K A) (hB : Carrier L B) (hAB : Disjoint A B)
    {x y : PairChains V} (hx : PDeleted K n x) (hy : PDeleted L m y) :
    PDeleted (JoinK K L) (n+m) (pJoin x y) := by
  unfold PDeleted
  let Q : Finset V × Finset V→Prop := fun p =>
    p.1∈JoinK K L ∧ p.2∈JoinK K L ∧ p.1.card+p.2.card=n+m ∧ Disjoint p.1 p.2
  apply psupp_map (pJoin.flip y) (z:=x) (Q:=Q)
  intro p hp
  apply psupp_map (pJoin (pe p.1 p.2)) (z:=y) (Q:=Q)
  intro q hq
  rw [pJoin_e]
  apply psupp_e
  have hp' := hx p hp
  have hq' := hy q hq
  refine ⟨⟨p.1,hp'.1,q.1,hq'.1,rfl⟩,⟨p.2,hp'.2.1,q.2,hq'.2.1,rfl⟩,?_,?_⟩
  · change (p.1∪q.1).card+(p.2∪q.2).card=n+m
    rw [card_union_of_disjoint (hAB.mono (hA _ hp'.1) (hB _ hq'.1)),
        card_union_of_disjoint (hAB.mono (hA _ hp'.2.1) (hB _ hq'.2.1))]
    have h1 := hp'.2.2.1
    have h2 := hq'.2.2.1
    omega
  · change Disjoint (p.1∪q.1) (p.2∪q.2)
    simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨hp'.2.2.2,hAB.symm.mono (hB _ hq'.1) (hA _ hp'.2.1)⟩,
      ⟨hAB.mono (hA _ hp'.1) (hB _ hq'.2.1),hq'.2.2.2⟩⟩

omit [DecidableEq V] in
theorem pNorm_empty : pNorm (pe (∅ : Finset V) ∅)=0 := by
  rw [pNorm_e,pair_add_self]

theorem pBd_empty : pBd (pe (∅ : Finset V) ∅)=0 := by simp [pBd_e]

theorem certificate_top_cycle {K : Set (Finset V)} {p : ℕ} {X : ℕ→PairChains V}
    (hX : PairCertificate K p X) : pBd (pNorm (X p))=0 := by
  rw [pBd_norm]
  by_cases hp : p=0
  · subst p
    rw [hX.2.1,pNorm_empty]
  · have h := hX.2.2 (p-1) (by omega)
    rw [show p-1+1=p by omega] at h
    rw [h,pNorm_norm]

/-- The join of a certificate `X` of length `p` with a certificate `Y`. -/
def joinCertificate (p : ℕ) (X Y : ℕ→PairChains V) (j : ℕ) : PairChains V :=
  if j≤p then X j else pJoin (pNorm (X p)) (Y (j-(p+1)))

/-- The deleted-join certificate is preserved by disjoint joins,
with the usual dimension addition. -/
theorem join_certificate {K L : Set (Finset V)} {A B : Finset V}
    (hA : Carrier K A) (hB : Carrier L B) (hAB : Disjoint A B)
    (he : (∅ : Finset V)∈L) {p q : ℕ} {X Y : ℕ→PairChains V}
    (hX : PairCertificate K p X) (hY : PairCertificate L q Y) :
    PairCertificate (JoinK K L) (p+q+1) (joinCertificate p X Y) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    unfold joinCertificate
    split
    · rename_i hj'
      intro s hs
      have h := hX.1 j hj' s hs
      exact ⟨join_left he h.1,join_left he h.2.1,h.2.2⟩
    · rename_i hj'
      have hjq : j-(p+1)≤q := by omega
      have h := pJoin_deleted hA hB hAB (pdeleted_norm (hX.1 p le_rfl)) (hY.1 _ hjq)
      rwa [show p+1+(j-(p+1)+1)=j+1 by omega] at h
  · simp [joinCertificate,hX.2.1]
  · intro j hj
    by_cases hjp : j<p
    · simp [joinCertificate,show j+1≤p by omega,show j≤p by omega,hX.2.2 j hjp]
    · by_cases hje : j=p
      · subst j
        simp only [joinCertificate,ite_eq_right (show ¬p+1≤p by
            omega),Nat.sub_self,ite_eq_left le_rfl]
        rw [pBd_join_carriers hA hB hAB (pdeleted_good (pdeleted_norm (hX.1 p le_rfl)))
          (pdeleted_good (hY.1 0 (Nat.zero_le _))),
          certificate_top_cycle hX,hY.2.1,map_zero,LinearMap.zero_apply,zero_add,pJoin_empty_right]
      · have hjp' : p<j := by omega
        have hq' : j-(p+1)<q := by omega
        have hk : j+1-(p+1)=j-(p+1)+1 := by omega
        simp only [joinCertificate,ite_eq_right (show ¬j+1≤p by omega),
          ite_eq_right (show ¬j≤p by omega),hk]
        rw [pBd_join_carriers hA hB hAB (pdeleted_good (pdeleted_norm (hX.1 p le_rfl)))
          (pdeleted_good (hY.1 (j-(p+1)+1) (by omega))),certificate_top_cycle hX,
          map_zero,LinearMap.zero_apply,zero_add,hY.2.2 _ hq',
          pNorm_join_inv_left _ _ (pSwap_norm (X p))]

/-- The discrete face family on `A`: the empty face and the points of `A`. -/
def DiscreteK (A : Finset V) : Set (Finset V) := {s | s⊆A ∧ s.card≤1}

omit [DecidableEq V] in
theorem discrete_carrier (A : Finset V) : Carrier (DiscreteK A) A := fun _s hs=>hs.1

omit [DecidableEq V] in
theorem discrete_empty (A : Finset V) : (∅ : Finset V)∈DiscreteK A := by
  simp [DiscreteK]

omit [DecidableEq V] in
theorem discrete_closed (A : Finset V) : ClosedFaces (DiscreteK A) := by
  intro s hs t ht
  exact ⟨ht.trans hs.1,(card_le_card ht).trans hs.2⟩

omit [DecidableEq V] in
theorem discrete_vertex {A : Finset V} {v : V} (hv : v∈A) : ({v} : Finset V)∈DiscreteK A :=
  ⟨singleton_subset_iff.mpr hv,by simp⟩

theorem singleton_certificate (A : Finset V) (hc : A.card=1) :
    ∃ X, PairCertificate (DiscreteK A) 0 X := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp hc
  let X : ℕ→PairChains V := fun _=>pe {v} ∅
  refine ⟨X,⟨?_,?_,?_⟩⟩
  · intro j hj
    have hj' : j=0 := by omega
    subst j
    exact psupp_e ⟨discrete_vertex (mem_singleton_self _),discrete_empty _,by simp,by simp⟩
  · simp [X,pBd_e]
  · intro j hj
    omega

theorem triple_certificate (A : Finset V) (hc : A.card=3) :
    ∃ X, PairCertificate (DiscreteK A) 1 X := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hA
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
  refine ⟨X,⟨?_,?_,?_⟩⟩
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

/-- The join of the discrete face families of a list of blocks. -/
def blockJoin : List (Finset V) → Set (Finset V)
  | [] => {s | s=∅}
  | A::L => JoinK (DiscreteK A) (blockJoin L)

/-- The union of a list of blocks. -/
def blockCarrier : List (Finset V) → Finset V
  | [] => ∅
  | A::L => A ∪ blockCarrier L

/-- The capacity of a block: `2` for a three-point block and `1` otherwise. -/
def blockCapacity (A : Finset V) : ℕ := if A.card=3 then 2 else 1

/-- The sum of the capacities of a list of blocks. -/
def totalCapacity : List (Finset V) → ℕ
  | [] => 0
  | A::L => blockCapacity A + totalCapacity L

theorem blockJoin_empty (L : List (Finset V)) : (∅ : Finset V)∈blockJoin L := by
  induction L with
  | nil => rfl
  | cons A L ih => exact join_left ih (discrete_empty A)

theorem blockJoin_closed (L : List (Finset V)) : ClosedFaces (blockJoin L) := by
  induction L with
  | nil =>
    intro s hs t ht
    change s=∅ at hs
    subst s
    exact subset_empty.mp ht
  | cons A L ih => exact join_closed (discrete_closed A) ih

theorem blockJoin_carrier (L : List (Finset V)) :
    Carrier (blockJoin L) (blockCarrier L) := by
  induction L with
  | nil =>
    intro s hs
    change s=∅ at hs
    subst s
    rfl
  | cons A L ih => exact join_carrier (discrete_carrier A) ih

theorem disjoint_blockCarrier (A : Finset V) (L : List (Finset V))
    (h : ∀ B∈L, Disjoint A B) : Disjoint A (blockCarrier L) := by
  induction L with
  | nil => simp [blockCarrier]
  | cons B L ih =>
    rw [blockCarrier,disjoint_union_right]
    exact ⟨h B (by simp),ih (fun C hC=>h C (by simp [hC]))⟩

theorem blockJoin_one (A : Finset V) : blockJoin [A] = DiscreteK A := by
  ext s
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,he⟩ := h
    change b=∅ at hb
    subst b
    simpa [he] using ha
  · intro h
    exact ⟨s,h,∅,rfl,by simp⟩

omit [DecidableEq V] in
theorem totalCapacity_pos (L : List (Finset V)) (h : L≠[]) : 0<totalCapacity L := by
  cases L with
  | nil => exact (h rfl).elim
  | cons A L =>
    simp [totalCapacity,blockCapacity]
    split <;> omega

/-- Explicit deleted-join sphere certificate for any disjoint collection
of singleton and triple blocks. -/
theorem block_certificate (L : List (Finset V)) (hn : L≠[])
    (hp : L.Pairwise Disjoint) (hc : ∀ A∈L,A.card=1 ∨ A.card=3) :
    ∃ X, PairCertificate (blockJoin L) (totalCapacity L-1) X := by
  induction L with
  | nil => exact (hn rfl).elim
  | cons A L ih =>
    have hAc := hc A (by simp)
    have hcap : ∃ X, PairCertificate (DiscreteK A) (blockCapacity A-1) X := by
      rcases hAc with h|h
      · simpa [blockCapacity,h] using singleton_certificate A h
      · simpa [blockCapacity,h] using triple_certificate A h
    obtain ⟨X,hX⟩ := hcap
    by_cases hL : L=[]
    · subst L
      simpa [blockJoin_one,totalCapacity] using (show ∃ X, PairCertificate (DiscreteK A)
          (blockCapacity A-1) X from ⟨X,hX⟩)
    · obtain ⟨Y,hY⟩ := ih hL (List.pairwise_cons.mp hp).2
        (fun B hB=>hc B (by simp [hB]))
      have hAB : Disjoint A (blockCarrier L) := disjoint_blockCarrier A L
        (List.pairwise_cons.mp hp).1
      have h := join_certificate (discrete_carrier A) (blockJoin_carrier L)
        hAB (blockJoin_empty L) hX hY
      have hp' := totalCapacity_pos L hL
      have hcap' : 0<blockCapacity A := by unfold blockCapacity; split <;> omega
      have hdim : blockCapacity A-1+(totalCapacity L-1)+1=totalCapacity (A::L)-1 := by
        rw [totalCapacity]
        omega
      rw [hdim] at h
      exact ⟨_,h⟩

theorem blockJoin_cone (L : List (Finset V)) (v : V)
    (hv : ({v} : Finset V)∈L) :
    ∀ s∈blockJoin L, insert v s∈blockJoin L := by
  induction L with
  | nil => simp at hv
  | cons A L ih =>
    intro s hs
    obtain ⟨a,ha,b,hb,rfl⟩ := hs
    rcases List.mem_cons.mp hv with h|h
    · subst A
      have he : insert v a ∈ DiscreteK {v} := by
        have hsub := ha.1
        have h' : insert v a={v} := eq_of_subset_of_card_le (insert_subset (mem_singleton_self _)
            hsub)
          (by simp)
        rw [h']
        exact discrete_vertex (mem_singleton_self _)
      exact ⟨insert v a,he,b,hb,by rw [insert_union]⟩
    · exact ⟨a,ha,insert v b,ih h b hb,by rw [union_insert]⟩

theorem blockJoin_vertex (L : List (Finset V)) (v : V)
    (hv : ({v} : Finset V)∈L) : ({v} : Finset V)∈blockJoin L := by
  have h := blockJoin_cone L v hv ∅ (blockJoin_empty L)
  simpa using h

theorem blockJoin_dimension (L : List (Finset V)) (s : Finset V) (hs : s∈blockJoin L) :
    s.card≤L.length := by
  induction L generalizing s with
  | nil =>
    change s=∅ at hs
    subst s
    simp
  | cons A L ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hs
    have hcard := card_union_le a b
    have ha' := ha.2
    have hb' := ih b hb
    simp
    omega

omit [DecidableEq V] in
theorem totalCapacity_eq_count (L : List (Finset V)) :
    totalCapacity L=L.length+L.countP (fun A=>A.card=3) := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    rw [totalCapacity,ih]
    by_cases h : A.card=3
    · simp [blockCapacity,h]; omega
    · simp [blockCapacity,h]; omega

/-- A near-half-dimensional conic forbidden minor: any disjoint
collection of triple-blocks and singleton-blocks including a cone vertex
and total deleted-join capacity d+2 is forbidden as an augmentation-
preserving disjoint-support homological minor of the finite closed
mod-two homology-manifold target. -/
theorem no_map_block_certificate {W : Type*} [LinearOrder W] [Fintype W]
    (L : List (Finset V)) (v : V) (hv : ({v} : Finset V)∈L)
    (hp : L.Pairwise Disjoint) (hc : ∀ A∈L,A.card=1∨A.card=3)
    {d : ℕ} (hcap : totalCapacity L=d+2)
    {T : Set (Finset W)} (hT : ClosedFaces T) (hb : FaceBound T d)
    (hL : SetChainLinkHomologySphere T d)
    {a : Chains V→ₗ[F] Chains W}
    (ha : ChainMapOn a (blockJoin L)) (hs : SupportedMapOn a (blockJoin L) T)
    (hdis : AlmostDisjointOn a (blockJoin L)) (haug : AugmentedVerticesOn a (blockJoin L)) :
    False := by
  have hn : L≠[] := by
    intro he
    simp [he,totalCapacity] at hcap
  obtain ⟨X,hX⟩ := block_certificate L hn hp hc
  have he : totalCapacity L-1=d+1 := by omega
  rw [he] at hX
  obtain ⟨u,hu⟩ := diagonal_of_homologySphere T d hT hb
    ((linkHomologySphere_iff_setChain T d).mpr hL)
  exact no_map_cone_certificate ha hs hdis haug hu v
    (blockJoin_vertex L v hv) (blockJoin_empty L) (blockJoin_cone L v hv) X hX

section SetChainSource

variable {V W : Type*} [LinearOrder V] [LinearOrder W] [Fintype W]

omit [Fintype W] in
theorem augmentedVerticesOn_of_setChain {a : Chains V→ₗ[F] Chains W}
    {K : Set (Finset V)} {T : Set (Finset W)}
    (ha : ∀ s∈K, TopComb.SetChain.bd F (a (e s))=a (TopComb.SetChain.bd F (e s)))
    (hgrade : ∀ s∈K, TopComb.SetChain.supp F T s.card (a (e s)))
    (hemp : a (e ∅)=e ∅) : AugmentedVerticesOn a K := by
  intro v hv
  have hg : ∀ t∈(a (e {v})).support,t.card=1 := by
    intro t ht
    have h := (TopComb.SetChain.supp_iff F).mp (hgrade {v} hv) t (Finsupp.mem_support_iff.mp ht)
    simpa using h.2
  refine ⟨hg,?_⟩
  have h := ha {v} hv
  rw [← chainBd_eq_setChain_bd,← chainBd_eq_setChain_bd,chainBd_vertex,hemp,chainBd_aug _ hg] at h
  have h' := congrArg (fun x : Chains W=>x ∅) h
  simpa [e] using h'

/-- Complete near-half block forbidden-minor result, stated entirely in
actual TopComb augmented set chains on the source's actual faces. -/
theorem forbidden_near_half_blocks (L : List (Finset V)) (v : V)
    (hv : ({v} : Finset V)∈L) (hp : L.Pairwise Disjoint)
    (hc : ∀ A∈L,A.card=1∨A.card=3)
    {d : ℕ} (hcap : totalCapacity L=d+2)
    {T : Set (Finset W)} (hT : ClosedFaces T) (hb : FaceBound T d)
    (hL : SetChainLinkHomologySphere T d) :
    ¬ ∃ a : Chains V→ₗ[F] Chains W,
      (∀ s∈blockJoin L, TopComb.SetChain.bd F (a (e s))=a (TopComb.SetChain.bd F (e s))) ∧
      (∀ s∈blockJoin L, TopComb.SetChain.supp F T s.card (a (e s))) ∧
      a (e ∅)=e ∅ ∧ AlmostDisjointOn a (blockJoin L) := by
  rintro ⟨a,ha,hgrade,hemp,hdis⟩
  apply no_map_block_certificate L v hv hp hc hcap hT hb hL
    (a:=a) ?_ ?_ hdis (augmentedVerticesOn_of_setChain ha hgrade hemp)
  · intro s hs
    simpa only [chainBd_eq_setChain_bd] using ha s hs
  · intro s hs t ht
    exact ((TopComb.SetChain.supp_iff F).mp (hgrade s hs) t (Finsupp.mem_support_iff.mp ht)).1

/-- The explicit family [3]^{*r} * Δ^s, represented as disjoint triple
and singleton blocks. Its dimension is at most r+s; the forbidden
target dimension d is 2r+s-1 (written d+1=2r+s). -/
theorem forbidden_triple_simplex_join (L : List (Finset V)) (v : V)
    (r s d : ℕ) (hv : ({v} : Finset V)∈L) (hp : L.Pairwise Disjoint)
    (hc : ∀ A∈L,A.card=1∨A.card=3)
    (hlen : L.length=r+s+1) (htrip : L.countP (fun A=>A.card=3)=r)
    (hd : d+1=2*r+s)
    {T : Set (Finset W)} (hT : ClosedFaces T) (hb : FaceBound T d)
    (hL : SetChainLinkHomologySphere T d) :
    (∀ σ∈blockJoin L, σ.card≤r+s+1) ∧
    ¬ ∃ a : Chains V→ₗ[F] Chains W,
      (∀ σ∈blockJoin L, TopComb.SetChain.bd F (a (e σ))=a (TopComb.SetChain.bd F (e σ))) ∧
      (∀ σ∈blockJoin L, TopComb.SetChain.supp F T σ.card (a (e σ))) ∧
      a (e ∅)=e ∅ ∧ AlmostDisjointOn a (blockJoin L) := by
  refine ⟨?_,forbidden_near_half_blocks L v hv hp hc ?_ hT hb hL⟩
  · intro σ hσ
    simpa [hlen] using blockJoin_dimension L σ hσ
  · rw [totalCapacity_eq_count,hlen,htrip]
    omega

end SetChainSource
end TopComb.BorelDiagonal.Pair
