module

public import TopComb.BorelDiagonal.Gram.Pairing
public import TopComb.BorelDiagonal.Gram.Homotopy

/-!
# Cone projections in the complete skeleton

Coning from a vertex `v` contracts the mod-two chains of finite sets
(`TopComb.BorelDiagonal.Gram.cone_contract`). Truncating the cone at faces with `k + 1` vertices
gives a chain homotopy from the identity to a chain map `coneProjection v k` of the complete
`k`-skeleton `skeleton k` (`TopComb.BorelDiagonal.Gram.coneProjection_homotopy`,
`TopComb.BorelDiagonal.Gram.coneProjection_chainMap`). It fixes the empty face, sends every vertex
to `v`, kills the faces with `2, …, k` vertices, and sends a face `s` with `k + 1` vertices to the
cycle `s + v * ∂s` (`TopComb.BorelDiagonal.Gram.coneProjection_top`,
`TopComb.BorelDiagonal.Gram.coneProjection_top_cycle`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [DecidableEq V]

/-- Coning from the vertex `v`. -/
def cone (v : V) : Chains V→ₗ[F] Chains V :=
 Finsupp.linearCombination F (fun s=>if v∈s then 0 else e (insert v s))

@[simp] theorem cone_e (v : V) (s : Finset V) :
 cone v (e s)=(if v∈s then 0 else e (insert v s)) := by simp [cone,e]

theorem cone_contract (v : V) (x : Chains V) :
 chainBd (cone v x)+cone v (chainBd x)=x := by
 classical
 induction x using Finsupp.induction_linear with
 | zero => simp
 | add a b ha hb =>
   simp only [map_add]
   rw [show chainBd (cone v a)+chainBd (cone v b)+(cone v (chainBd a)+cone v (chainBd b))=
          (chainBd (cone v a)+cone v (chainBd a))+(chainBd (cone v b)+cone v (chainBd b)) by
              abel,ha,hb]
 | single s r =>
   rw [← smul_single_one,← e,map_smul,map_smul,map_smul,map_smul,← smul_add]
   congr 1
   by_cases hv : v∈s
   · rw [cone_e,ite_eq_left hv,map_zero,zero_add,chainBd_e,map_sum]
     rw [Finset.sum_eq_single v]
     · rw [cone_e,ite_eq_right (notMem_erase _ _),insert_erase hv]
     · intro a ha hne
       rw [cone_e,ite_eq_left (mem_erase.mpr ⟨hne.symm,hv⟩)]
     · exact fun hn=>False.elim (hn hv)
   · rw [cone_e,ite_eq_right hv,chainBd_e,sum_insert hv,erase_insert hv,chainBd_e,map_sum]
     have h (a : V) (ha : a∈s) :
       e ((insert v s).erase a)=cone v (e (s.erase a)) := by
       have hne : a≠v := fun h=>hv (h ▸ ha)
       rw [erase_insert_of_ne hne.symm,cone_e,ite_eq_right (fun h=>hv (mem_of_mem_erase h))]
     rw [sum_congr rfl h,add_assoc]
     have hzero (z : Chains V) : z+z=0 := by
       ext t
       exact sum_self_zmod2 (z t)
     rw [hzero,add_zero]

/-- Coning from `v` the faces with between `1` and `k` vertices. -/
def truncatedCone (v : V) (k : ℕ) : Chains V→ₗ[F] Chains V :=
 Finsupp.linearCombination F (fun s=>if 1≤s.card ∧ s.card≤k then cone v (e s) else 0)

@[simp] theorem truncatedCone_e (v : V) (k : ℕ) (s : Finset V) :
 truncatedCone v k (e s)=(if 1≤s.card ∧ s.card≤k then cone v (e s) else 0) := by
 simp [truncatedCone,e]

/-- The chain map homotopic to the identity by the truncated cone. -/
def coneProjection (v : V) (k : ℕ) : Chains V→ₗ[F] Chains V :=
 (LinearMap.id : Chains V→ₗ[F] Chains V) + chainBd.comp (truncatedCone v k)+(truncatedCone v k).comp
     chainBd

theorem coneProjection_apply (v : V) (k : ℕ) (x : Chains V) :
 coneProjection v k x = x+chainBd (truncatedCone v k x)+truncatedCone v k (chainBd x) := rfl

theorem coneProjection_homotopy (v : V) (k : ℕ) (x : Chains V) :
 chainBd (truncatedCone v k x)+truncatedCone v k (chainBd x)=
   (LinearMap.id : Chains V→ₗ[F] Chains V) x+coneProjection v k x := by
 rw [coneProjection_apply,LinearMap.id_apply]
 have h : x+x=0 := by ext t; exact sum_self_zmod2 (x t)
 rw [show x+(x+chainBd (truncatedCone v k x)+truncatedCone v k (chainBd x)) =
    (x+x)+chainBd (truncatedCone v k x)+truncatedCone v k (chainBd x) by abel,h,zero_add]

theorem coneProjection_chainMap (v : V) (k : ℕ) :
 IsChainMap (coneProjection v k) := by
 intro x
 rw [coneProjection_apply,coneProjection_apply,map_add,map_add,chainBd_sq,add_zero,
     chainBd_sq,map_zero,add_zero]

/-- The complete `k`-skeleton: all finite sets with at most `k + 1` elements. -/
def skeleton (k : ℕ) : Set (Finset V) := {s | s.card≤k+1}

omit [DecidableEq V] in
theorem skeleton_closed (k : ℕ) : ClosedFaces (skeleton (V:=V) k) :=
 fun _s hs _t ht=>Nat.le_trans (card_le_card ht) hs

omit [DecidableEq V] in
theorem skeleton_empty (k : ℕ) : (∅ : Finset V)∈skeleton k := by simp [skeleton]

theorem skeleton_grade (v : V) (k : ℕ) (s : Finset V) (_hs : s∈skeleton k) :
 truncatedCone v k (e s)∈chainGrade (skeleton k) (s.card+1) := by
 classical
 rw [truncatedCone_e]
 split_ifs with h
 · rw [cone_e]; split_ifs with hv
   · exact Submodule.zero_mem _
   · apply chainGrade_e
     · change (insert v s).card≤k+1
       rw [card_insert_of_notMem hv]; omega
     · exact card_insert_of_notMem hv
 · exact Submodule.zero_mem _

theorem skeleton_supported_cone (v : V) (k : ℕ) :
 SupportsOn (skeleton k) (skeleton k) (truncatedCone v k) :=
 fun s hs t ht=>((chainGrade_iff _ _ _).mp (skeleton_grade v k s hs) t ht).1

theorem skeleton_projection_grade (v : V) (k : ℕ) (s : Finset V) (hs : s∈skeleton k) :
 coneProjection v k (e s)∈chainGrade (skeleton k) s.card := by
 classical
 rw [coneProjection_apply]
 apply Submodule.add_mem
 · apply Submodule.add_mem
   · exact chainGrade_e _ _ _ hs rfl
   · exact bd_grade _ (skeleton_closed k) _ (skeleton_grade v k s hs)
 · rw [chainBd_e,map_sum]
   apply Submodule.sum_mem
   intro a ha
   have h := skeleton_grade v k (s.erase a) (skeleton_closed k s hs _ (erase_subset _ _))
   rw [card_erase_add_one ha] at h
   exact h

theorem skeleton_supported_projection (v : V) (k : ℕ) :
 SupportsOn (skeleton k) (skeleton k) (coneProjection v k) :=
 fun s hs t ht=>((chainGrade_iff _ _ _).mp (skeleton_projection_grade v k s hs) t ht).1

theorem coneProjection_empty (v : V) (k : ℕ) :
 coneProjection v k (e ∅)=e ∅ := by simp [coneProjection_apply,truncatedCone_e]

theorem coneProjection_vertex (v a : V) (k : ℕ) (hk : 0<k) :
 coneProjection v k (e {a})=e {v} := by
 have hv := cone_contract v (e {a})
 rw [coneProjection_apply,truncatedCone_e,card_singleton,ite_eq_left (by omega),chainBd_e,
     sum_singleton,erase_singleton,truncatedCone_e,card_empty,ite_eq_right (by omega),add_zero]
 rw [chainBd_e,sum_singleton,erase_singleton] at hv
 have hce : cone v (e ∅)=e {v} := by simp
 rw [hce] at hv
 have hzero (z : Chains V) : z+z=0 := by ext t; exact sum_self_zmod2 (z t)
 conv_lhs => lhs; rw [← hv]
 rw [show chainBd (cone v (e {a}))+e {v}+chainBd (cone v (e {a}))=
   (chainBd (cone v (e {a}))+chainBd (cone v (e {a})))+e {v} by abel,hzero,zero_add]

theorem coneProjection_lower (v : V) (k : ℕ) (s : Finset V)
 (hs : 2≤s.card) (hsk : s.card≤k) :
 coneProjection v k (e s)=0 := by
 have hh := cone_contract v (e s)
 rw [coneProjection_apply,truncatedCone_e,ite_eq_left (by omega : 1≤s.card ∧ s.card≤k)]
 have h : truncatedCone v k (chainBd (e s))=cone v (chainBd (e s)) := by
   rw [chainBd_e,map_sum,map_sum]
   apply sum_congr rfl
   intro a ha
   rw [truncatedCone_e,ite_eq_left (by rw [card_erase_of_mem ha]; omega)]
 rw [h,add_assoc,hh]
 ext t
 exact sum_self_zmod2 (e s t)

theorem coneProjection_top (v : V) (k : ℕ) (hk : 0<k) (s : Finset V)
 (hs : s.card=k+1) :
 coneProjection v k (e s)=e s+cone v (chainBd (e s)) := by
 rw [coneProjection_apply,truncatedCone_e,ite_eq_right (by
     omega : ¬(1≤s.card ∧ s.card≤k)),map_zero,add_zero]
 rw [chainBd_e,map_sum,map_sum]
 apply congrArg (e s+·)
 apply sum_congr rfl
 intro a ha
 rw [truncatedCone_e,ite_eq_left (by rw [card_erase_of_mem ha,hs]; omega)]

theorem coneProjection_top_cycle (v : V) (k : ℕ) (hk : 0<k) (s : Finset V)
 (hs : s.card=k+1) :
 coneProjection v k (e s)∈cycles (skeleton k) k := by
 refine ⟨by simpa [hs] using skeleton_projection_grade v k s (by simp [skeleton,hs]),?_⟩
 change chainBd (coneProjection v k (e s))=0
 rw [coneProjection_top v k hk s hs,map_add]
 have hh := cone_contract v (chainBd (e s))
 rw [chainBd_sq,map_zero,add_zero] at hh
 rw [hh]
 ext t
 exact sum_self_zmod2 (chainBd (e s) t)

end TopComb.BorelDiagonal.Gram
