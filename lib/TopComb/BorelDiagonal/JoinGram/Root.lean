module

public import TopComb.BorelDiagonal.JoinGram.Explicit

/-!
# Tensor projections kill faces through a root

Every face of a block join meets each block in at most one point
(`TopComb.BorelDiagonal.JoinGram.face_block_card`). The projection `blockP A` kills every chain
supported on faces through the least point of `A`, and the other block projections preserve such
chains; hence the tensor projection `joinP L` kills every face of the block join that contains the
least point of some block (`TopComb.BorelDiagonal.JoinGram.joinP_kills_root`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]

theorem face_block_card (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 {A : Finset V} (hA : A∈L) {s : Finset V} (hs : s∈blockJoin L) :
 (s∩A).card≤1 := by
 induction L generalizing s with
 | nil => simp at hA
 | cons B L ih =>
   obtain ⟨a,ha,b,hb,rfl⟩ := hs
   have hBL := disjoint_blockCarrier B L (List.pairwise_cons.mp hp).1
   rcases List.mem_cons.mp hA with rfl|hA
   · have hdb : Disjoint b A := (hBL.mono_right (blockJoin_carrier L _ hb)).symm
     rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hdb,union_empty,
       inter_eq_left.mpr ha.1]
     exact ha.2
   · have hda : Disjoint a A := ((List.pairwise_cons.mp hp).1 A hA).mono_left ha.1
     rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hda,empty_union]
     exact ih (List.pairwise_cons.mp hp).2 hA hb

theorem blockP_present (A s : Finset V) (hA : A.Nonempty) (x : V)
 (hx : x∈s∩A) (hcard : (s∩A).card≤1) :
 blockP A (e s)=e s+e (insert (A.min' hA) (s.erase x)) := by
 have hx' := mem_inter.mp hx
 have he : s∩A={x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by
     simpa using hcard)).symm
 have hd : ¬Disjoint s A := fun h=>disjoint_left.mp h hx'.1 hx'.2
 rw [blockP_apply,blockH_e,dite_eq_left hA,ite_eq_right hd,map_zero,add_zero,chainBd_e,map_sum]
 rw [Finset.sum_eq_single x]
 · have hd' : Disjoint (s.erase x) A := by
     apply disjoint_left.mpr
     intro y hy hy'
     have h : y∈s∩A := mem_inter.mpr ⟨mem_of_mem_erase hy,hy'⟩
     rw [he,mem_singleton] at h
     exact (mem_erase.mp hy).1 h
   rw [blockH_e,dite_eq_left hA,ite_eq_left hd']
 · intro y hy hyx
   have h : ¬Disjoint (s.erase y) A := fun hh=>disjoint_left.mp hh
      (mem_erase.mpr ⟨hyx.symm,hx'.1⟩) hx'.2
   rw [blockH_e,dite_eq_left hA,ite_eq_right h]
 · exact fun h=>False.elim (h hx'.1)

theorem blockP_contains_root_zero (A s : Finset V) (hA : A.Nonempty)
 (hv : A.min' hA∈s) (hcard : (s∩A).card≤1) :
 blockP A (e s)=0 := by
 rw [blockP_present A s hA _ (mem_inter.mpr ⟨hv,min'_mem _ _⟩) hcard,
     insert_erase hv,chain_add_self]

/-- The chains supported on faces of `U` containing `v`. -/
def RootChains (U : Set (Finset V)) (v : V) : Submodule F (Chains V) where
 carrier := {z | ∀ s∈z.support,s∈U ∧ v∈s}
 zero_mem' := by simp
 add_mem' := by
   intro x y hx hy s hs
   rcases mem_union.mp (Finsupp.support_add hs) with hs'|hs'
   · exact hx s hs'
   · exact hy s hs'
 smul_mem' := by
   intro a z hz s hs
   exact hz s (Finsupp.support_smul hs)

theorem rootChains_e {U : Set (Finset V)} {v : V} {s : Finset V}
 (hs : s∈U) (hv : v∈s) : e s∈RootChains U v := by
 intro t ht
 have h : t=s := by simpa [e,Finsupp.support_single,one_ne_zero] using ht
 subst t
 exact ⟨hs,hv⟩

theorem rootChains_map {U : Set (Finset V)} {v : V} {a : Chains V→ₗ[F] Chains V}
 (ha : ∀ s∈U, v∈s → a (e s)∈RootChains U v) {x : Chains V} (hx : x∈RootChains U v) :
 a x∈RootChains U v := by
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
 exact Submodule.smul_mem _ _ (ha s (hx s hs).1 (hx s hs).2)

theorem rootChains_blockP (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 {B : Finset V} (hB : B∈L) (hBn : B.Nonempty) {v : V} (hvB : v∉B)
 {z : Chains V} (hz : z∈RootChains (blockJoin L) v) :
 blockP B z∈RootChains (blockJoin L) v := by
 apply rootChains_map _ hz
 intro s hs hv
 by_cases h : Disjoint s B
 · rw [blockP_missing B s hBn h]
   exact Submodule.zero_mem _
 · have he : (s∩B).Nonempty := by rwa [←not_disjoint_iff_nonempty_inter]
   obtain ⟨x,hx⟩ := he
   have hx' := mem_inter.mp hx
   have hneq : v≠x := fun h=>hvB (h ▸ hx'.2)
   have hcard := face_block_card L hp hB hs
   have hs' : insert (B.min' hBn) (s.erase x)∈blockJoin L := by
     apply insert_missing_block L hp hB (min'_mem _ _) (blockJoin_closed L s hs _ (erase_subset _
         _))
     have he' : s∩B={x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
       (by simpa using hcard)).symm
     apply disjoint_left.mpr
     intro y hy hy'
     have hym := mem_inter.mpr ⟨mem_of_mem_erase hy,hy'⟩
     rw [he',mem_singleton] at hym
     exact (mem_erase.mp hy).1 hym
   rw [blockP_present B s hBn x hx hcard]
   exact Submodule.add_mem _ (rootChains_e hs hv) (rootChains_e hs' (mem_insert_of_mem
       (mem_erase.mpr ⟨hneq,hv⟩)))

theorem rootChains_killed (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 {A : Finset V} (hA : A∈L) (hAn : A.Nonempty)
 {z : Chains V} (hz : z∈RootChains (blockJoin L) (A.min' hAn)) :
 blockP A z=0 := by
 classical
 have hsum : z=∑ s∈z.support,z s • e s := by
   conv_lhs => rw [←Finsupp.sum_single z]
   unfold Finsupp.sum
   apply sum_congr rfl
   intro s hs; simp [e]
 rw [hsum,map_sum]
 apply sum_eq_zero
 intro s hs
 rw [map_smul,blockP_contains_root_zero A s hAn (hz s hs).2 (face_block_card L hp hA (hz s
     hs).1),smul_zero]

/-- The tensor projection kills a face containing a chosen root in any
block, not merely the first block. The ambient list remains fixed. -/
theorem joinP_kills_root_aux (L R : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hR : R.Pairwise Disjoint) (hsub : ∀ B∈R,B∈L)
 (hne : ∀ B∈L,B.Nonempty) {A : Finset V} (hA : A∈R)
 (hAn : A.Nonempty) {z : Chains V} (hz : z∈RootChains (blockJoin L) (A.min' hAn)) :
 joinP R z=0 := by
 induction R generalizing z with
 | nil => simp at hA
 | cons B R ih =>
   change joinP R (blockP B z)=0
   rcases List.mem_cons.mp hA with he | he
   · subst B
     rw [rootChains_killed L hp (hsub A (by simp)) hAn hz,map_zero]
   · have hd : Disjoint B A := (List.pairwise_cons.mp hR).1 A he
     have hvB : A.min' hAn∉B := fun h=>disjoint_left.mp hd h (min'_mem _ _)
     exact ih (List.pairwise_cons.mp hR).2 (fun C hC=>hsub C (by simp [hC])) he
       (rootChains_blockP L hp (hsub B (by simp)) (hne B (hsub B (by simp))) hvB hz)

theorem joinP_kills_root (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hne : ∀ B∈L,B.Nonempty) {A : Finset V} (hA : A∈L) (hAn : A.Nonempty)
 {s : Finset V} (hs : s∈blockJoin L) (hv : A.min' hAn∈s) :
 joinP L (e s)=0 :=
 joinP_kills_root_aux L L hp hp (fun _ h=>h) hne hA hAn (rootChains_e hs hv)

end TopComb.BorelDiagonal.JoinGram
