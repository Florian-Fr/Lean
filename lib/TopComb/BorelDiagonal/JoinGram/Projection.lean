module

public import TopComb.BorelDiagonal.Gram.Clique
public import TopComb.BorelDiagonal.BlockJoinCertificate

/-!
# Tensor projections of a block join

For a block `A` with least vertex `r`, coning from `r` the faces that miss `A` gives a homotopy
`blockH A` from the identity to a chain map `blockP A`
(`TopComb.BorelDiagonal.JoinGram.blockP_homotopy`, `TopComb.BorelDiagonal.JoinGram.blockP_chain`)
that kills the faces missing `A`. Composing over the blocks of a disjoint list `L` gives a chain map
`joinP L` homotopic to the identity (`TopComb.BorelDiagonal.JoinGram.joinP_homotopy`) that preserves
dimensions on the block join (`TopComb.BorelDiagonal.JoinGram.join_shift`), kills every face missing
some block (`TopComb.BorelDiagonal.JoinGram.joinP_below`) and sends every face meeting all blocks to
a cycle (`TopComb.BorelDiagonal.JoinGram.joinP_top_cycle`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]

/-- Grade shift on actual face-supported chains. -/
def Shift (K : Set (Finset V)) (r : ℕ) (a : Chains V→ₗ[F] Chains V) : Prop :=
 ∀ s∈K, a (e s)∈chainGrade K (s.card+r)

omit [LinearOrder V] in
theorem shift_map {K : Set (Finset V)} {r : ℕ} {a : Chains V→ₗ[F] Chains V}
 (ha : Shift K r a) {n : ℕ} {z : Chains V} (hz : z∈chainGrade K n) :
 a z∈chainGrade K (n+r) := by
 classical
 have hsum : z=∑ s∈z.support,z s • e s := by
   conv_lhs => rw [←Finsupp.sum_single z]
   unfold Finsupp.sum
   apply sum_congr rfl
   intro s hs; simp [e]
 rw [hsum,map_sum]
 apply Submodule.sum_mem
 intro s hs
 rw [map_smul]
 apply Submodule.smul_mem
 have h := (chainGrade_iff _ _ _).mp hz s hs
 exact h.2 ▸ ha s h.1

omit [LinearOrder V] in
theorem shift_comp {K : Set (Finset V)} {r s : ℕ} {a b : Chains V→ₗ[F] Chains V}
 (ha : Shift K r a) (hb : Shift K s b) :
 Shift K (s+r) (a.comp b) := by
 intro t ht
 rw [LinearMap.comp_apply,← Nat.add_assoc]
 exact shift_map ha (hb t ht)

omit [LinearOrder V] in
theorem shift_add {K : Set (Finset V)} {r : ℕ} {a b : Chains V→ₗ[F] Chains V}
 (ha : Shift K r a) (hb : Shift K r b) : Shift K r (a+b) := by
 intro s hs
 exact Submodule.add_mem _ (ha s hs) (hb s hs)

omit [LinearOrder V] in
theorem shift_id (K : Set (Finset V)) : Shift K 0 LinearMap.id := by
 intro s hs
 exact chainGrade_e _ _ _ hs (by omega)

omit [LinearOrder V] in
theorem shift_zero (K : Set (Finset V)) (r : ℕ) : Shift K r 0 := by
 intro s hs
 exact Submodule.zero_mem _

/-- Coning from the least point of `A` the faces that miss `A`. -/
def blockH (A : Finset V) : Chains V→ₗ[F] Chains V :=
 Finsupp.linearCombination F (fun s=>if h : A.Nonempty then
   if Disjoint s A then e (insert (A.min' h) s) else 0 else 0)

@[simp] theorem blockH_e (A s : Finset V) :
 blockH A (e s)=(if h : A.Nonempty then if Disjoint s A then e (insert (A.min' h) s) else 0 else
     0) := by
 simp [blockH,e]

/-- The chain map homotopic to the identity by `blockH A`. -/
def blockP (A : Finset V) : Chains V→ₗ[F] Chains V :=
 (LinearMap.id : Chains V→ₗ[F] Chains V)+chainBd.comp (blockH A)+(blockH A).comp chainBd

theorem blockP_apply (A : Finset V) (x : Chains V) :
 blockP A x=x+chainBd (blockH A x)+blockH A (chainBd x) := rfl

omit [LinearOrder V] in
theorem chain_add_self (x : Chains V) : x+x=0 := by
 ext s
 exact sum_self_zmod2 (x s)

theorem blockP_chain (A : Finset V) : IsChainMap (blockP A) := by
 intro x
 rw [blockP_apply,blockP_apply,map_add,map_add,chainBd_sq,chainBd_sq,map_zero,add_zero,add_zero]

theorem blockP_homotopy (A : Finset V) (x : Chains V) :
 chainBd (blockH A x)+blockH A (chainBd x)=x+blockP A x := by
 rw [blockP_apply,show x+(x+chainBd (blockH A x)+blockH A (chainBd x))=
      (x+x)+chainBd (blockH A x)+blockH A (chainBd x) by abel,chain_add_self,zero_add]

theorem blockP_missing (A s : Finset V) (hA : A.Nonempty) (hs : Disjoint s A) :
 blockP A (e s)=0 := by
 let v := A.min' hA
 have hv : v∈A := min'_mem _ _
 have hvs : v∉s := fun h=>disjoint_left.mp hs h hv
 have h1 : blockH A (e s)=Gram.cone v (e s) := by simp [blockH_e,hA,hs,Gram.cone_e,hvs,v]
 have h2 : blockH A (chainBd (e s))=Gram.cone v (chainBd (e s)) := by
    rw [chainBd_e,map_sum,map_sum]
    apply sum_congr rfl
    intro x hx
    have hxs : Disjoint (s.erase x) A := hs.mono_left (erase_subset _ _)
    have hvx : v∉s.erase x := fun h=>hvs (mem_of_mem_erase h)
    simp [blockH_e,hA,hxs,Gram.cone_e,hvx,v]
 rw [blockP_apply,h1,h2,add_assoc,Gram.cone_contract,chain_add_self]

/-- Inserting a block root is valid exactly when that block is missing. -/
theorem insert_missing_block (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 {A : Finset V} (hA : A∈L) {v : V} (hv : v∈A) {s : Finset V}
 (hs : s∈blockJoin L) (hd : Disjoint s A) :
 insert v s∈blockJoin L := by
 induction L generalizing s with
 | nil => simp at hA
 | cons B L ih =>
   obtain ⟨a,ha,b,hb,rfl⟩ := hs
   rcases List.mem_cons.mp hA with rfl|hAL
   · have he : a=∅ := by
       apply eq_empty_iff_forall_notMem.mpr
       intro x hx
       exact disjoint_left.mp hd (mem_union_left _ hx) (ha.1 hx)
     subst a
     exact ⟨{v},discrete_vertex hv,b,hb,by simp⟩
   · have hdb : Disjoint b A := hd.mono_left subset_union_right
     exact ⟨a,ha,insert v b,ih (List.pairwise_cons.mp hp).2 hAL hb hdb,by rw [union_insert]⟩

theorem blockH_shift {L : List (Finset V)} (hp : L.Pairwise Disjoint) {A : Finset V}
 (hA : A∈L) : Shift (blockJoin L) 1 (blockH A) := by
 intro s hs
 rw [blockH_e]
 split_ifs with hne hd
 · have hv : A.min' hne∈A := min'_mem _ _
   exact chainGrade_e _ _ _ (insert_missing_block L hp hA hv hs hd)
     (card_insert_of_notMem (fun h=>disjoint_left.mp hd h hv))
 · exact Submodule.zero_mem _
 · exact Submodule.zero_mem _

theorem blockP_shift {K : Set (Finset V)} (hK : ClosedFaces K)
 (A : Finset V) (hH : Shift K 1 (blockH A)) :
 Shift K 0 (blockP A) := by
 intro s hs
 change blockP A (e s)∈chainGrade K s.card
 rw [blockP_apply]
 apply Submodule.add_mem
 · apply Submodule.add_mem
   · exact chainGrade_e _ _ _ hs rfl
   · exact bd_grade K hK _ (hH s hs)
 · rw [chainBd_e,map_sum]
   apply Submodule.sum_mem
   intro x hx
   have h := hH (s.erase x) (hK s hs _ (erase_subset _ _))
   rw [card_erase_add_one hx] at h
   exact h

/-- The chains supported on faces disjoint from `A`. -/
def Avoids (A : Finset V) : Submodule F (Chains V) where
 carrier := {z | ∀ s ∈ z.support, Disjoint s A}
 zero_mem' := by simp
 add_mem' := by
   intro x y hx hy s hs
   rcases mem_union.mp (Finsupp.support_add hs) with hx'|hy'
   · exact hx s hx'
   · exact hy s hy'
 smul_mem' := by
   intro a z hz s hs
   exact hz s (Finsupp.support_smul hs)

theorem avoids_e {A s : Finset V} (hs : Disjoint s A) : e s∈Avoids A := by
 intro t ht
 have h : t=s := by simpa [e,Finsupp.support_single,one_ne_zero] using ht
 subst t
 exact hs

theorem avoids_map {A : Finset V} {a : Chains V→ₗ[F] Chains V}
 (ha : ∀ s, Disjoint s A → a (e s)∈Avoids A) {x : Chains V} (hx : x∈Avoids A) :
 a x∈Avoids A := by
 classical
 have hsum : x=∑ s∈x.support,x s • e s := by
   conv_lhs => rw [←Finsupp.sum_single x]
   unfold Finsupp.sum
   apply sum_congr rfl
   intro s hs; simp [e]
 rw [hsum,map_sum]
 apply Submodule.sum_mem
 intro s hs
 rw [map_smul]
 exact Submodule.smul_mem _ _ (ha s (hx s hs))

theorem avoids_bd (A : Finset V) {x : Chains V} (hx : x∈Avoids A) :
 chainBd x∈Avoids A := by
 apply avoids_map _ hx
 intro s hs
 rw [chainBd_e]
 exact Submodule.sum_mem _ (fun v hv=>avoids_e (hs.mono_left (erase_subset _ _)))

theorem avoids_blockH {A B : Finset V} (hd : Disjoint A B) {x : Chains V}
 (hx : x∈Avoids B) : blockH A x∈Avoids B := by
 apply avoids_map _ hx
 intro s hs
 rw [blockH_e]
 split_ifs with hn hdis
 · apply avoids_e
   rw [disjoint_insert_left]
   exact ⟨fun h=>disjoint_left.mp hd (min'_mem _ _) h,hs⟩
 · exact Submodule.zero_mem _
 · exact Submodule.zero_mem _

theorem avoids_blockP {A B : Finset V} (hd : Disjoint A B) {x : Chains V}
 (hx : x∈Avoids B) : blockP A x∈Avoids B := by
 rw [blockP_apply]
 exact Submodule.add_mem _ (Submodule.add_mem _ hx (avoids_bd _ (avoids_blockH hd hx)))
   (avoids_blockH hd (avoids_bd _ hx))

theorem blockP_avoid_zero {A : Finset V} (hA : A.Nonempty) {x : Chains V}
 (hx : x∈Avoids A) : blockP A x=0 := by
 classical
 have hsum : x=∑ s∈x.support,x s • e s := by
   conv_lhs => rw [←Finsupp.sum_single x]
   unfold Finsupp.sum
   apply sum_congr rfl
   intro s hs; simp [e]
 rw [hsum,map_sum]
 apply sum_eq_zero
 intro s hs
 rw [map_smul,blockP_missing A s hA (hx s hs),smul_zero]

/-- The tensor projection of a list of blocks: the composite of the block projections. -/
def joinP : List (Finset V)→(Chains V→ₗ[F] Chains V)
 | [] => LinearMap.id
 | A::L => (joinP L).comp (blockP A)

/-- The chain homotopy from the identity to the tensor projection. -/
def joinH : List (Finset V)→(Chains V→ₗ[F] Chains V)
 | [] => 0
 | A::L => blockH A + (joinH L).comp (blockP A)

theorem joinP_chain (L : List (Finset V)) : IsChainMap (joinP L) := by
 induction L with
 | nil => intro x; rfl
 | cons A L ih =>
   intro x
   change chainBd (joinP L (blockP A x))=joinP L (blockP A (chainBd x))
   rw [ih,blockP_chain A]

theorem joinP_homotopy (L : List (Finset V)) (x : Chains V) :
 chainBd (joinH L x)+joinH L (chainBd x)=x+joinP L x := by
 induction L generalizing x with
 | nil => simp [joinP,joinH,chain_add_self]
 | cons A L ih =>
   change chainBd (blockH A x+joinH L (blockP A x))+
        (blockH A (chainBd x)+joinH L (blockP A (chainBd x))) =
      x+joinP L (blockP A x)
   rw [map_add,←blockP_chain A,
     show chainBd (blockH A x)+chainBd (joinH L (blockP A x))+
       (blockH A (chainBd x)+joinH L (chainBd (blockP A x))) =
       (chainBd (blockH A x)+blockH A (chainBd x))+
       (chainBd (joinH L (blockP A x))+joinH L (chainBd (blockP A x))) by abel,
     blockP_homotopy,ih,
     show x+blockP A x+(blockP A x+joinP L (blockP A x)) =
       x+(blockP A x+blockP A x)+joinP L (blockP A x) by abel,
     chain_add_self,add_zero]

theorem join_shift (K : Set (Finset V)) (hK : ClosedFaces K) (L : List (Finset V))
 (h : ∀ A∈L, Shift K 1 (blockH A)) :
 Shift K 0 (joinP L) ∧ Shift K 1 (joinH L) := by
 induction L with
 | nil => exact ⟨shift_id K,shift_zero K 1⟩
 | cons A L ih =>
   have hA := h A (by simp)
   have ht := ih (fun B hB=>h B (by simp [hB]))
   have hp := blockP_shift hK A hA
   exact ⟨shift_comp ht.1 hp,shift_add hA (shift_comp ht.2 hp)⟩

theorem joinP_missing (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hL : ∀ A∈L, A.Nonempty) {A : Finset V} (hA : A∈L) {x : Chains V}
 (hx : x∈Avoids A) : joinP L x=0 := by
 induction L generalizing x with
 | nil => simp at hA
 | cons B L ih =>
   change joinP L (blockP B x)=0
   rcases List.mem_cons.mp hA with he | he
   · subst B
     rw [blockP_avoid_zero (hL A (by simp)) hx,map_zero]
   · exact ih (List.pairwise_cons.mp hp).2 (fun C hC=>hL C (by simp [hC])) he
      (avoids_blockP ((List.pairwise_cons.mp hp).1 A he) hx)

theorem exists_missing_block (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 {s : Finset V} (hs : s∈blockJoin L) (hcard : s.card<L.length) :
 ∃ A∈L, Disjoint s A := by
 induction L generalizing s with
 | nil => simp at hcard
 | cons A L ih =>
   obtain ⟨a,ha,b,hb,rfl⟩ := hs
   have hAB := disjoint_blockCarrier A L (List.pairwise_cons.mp hp).1
   have hab : Disjoint a b := hAB.mono ha.1 (blockJoin_carrier L _ hb)
   rw [card_union_of_disjoint hab,List.length_cons] at hcard
   by_cases he : a=∅
   · subst a
     exact ⟨A,by simp,by simpa using (hAB.mono_right (blockJoin_carrier L _ hb)).symm⟩
   · have hapos : 0<a.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
     obtain ⟨B,hB,hdb⟩ := ih (List.pairwise_cons.mp hp).2 hb (by omega)
     have hda : Disjoint a B := ((List.pairwise_cons.mp hp).1 B hB).mono_left ha.1
     exact ⟨B,by simp [hB],disjoint_union_left.mpr ⟨hda,hdb⟩⟩

theorem joinP_below (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hL : ∀ A∈L,A.Nonempty) (s : Finset V) (hs : s∈blockJoin L)
 (hcard : s.card<L.length) : joinP L (e s)=0 := by
 obtain ⟨A,hA,hdis⟩ := exists_missing_block L hp hs hcard
 exact joinP_missing L hp hL hA (avoids_e hdis)

theorem joinP_top_cycle (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hL : ∀ A∈L,A.Nonempty) (s : Finset V) (hs : s∈blockJoin L)
 (hcard : s.card=L.length) :
 chainBd (joinP L (e s))=0 := by
 rw [joinP_chain L,chainBd_e,map_sum]
 apply sum_eq_zero
 intro v hv
 exact joinP_below L hp hL _ (blockJoin_closed L _ hs _ (erase_subset _ _))
   (by have hpos := card_pos.mpr ⟨v,hv⟩; rw [card_erase_of_mem hv,hcard]; omega)

end TopComb.BorelDiagonal.JoinGram
