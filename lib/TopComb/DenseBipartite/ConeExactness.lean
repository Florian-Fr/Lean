module

public import TopComb.ExteriorRank.DisjointChains

@[expose] public section

/-!
# Cone exactness of rectangle chains

Chains on finite subsets with coefficients in a field, their boundary, and exactness results for
the chains on four-tuples of faces (`QuadChains`), graded in each coordinate.

* `cone_exact`: augmented exactness of the chains on the faces of a simplex with an apex.
* `quad_exact`: every coordinate fibre with a cone vertex is exact in the given grading, on the
  space of supported four-tuple chains.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
namespace TopComb.DenseBipartite

variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]
/-- Chains with coefficients in `F` on finite subsets of `α`, as functions. -/
abbrev Chains (F α : Type*) := Finset α → F
/-- Pair chains: functions on ordered pairs of finite subsets of `α`. -/
abbrev PairChains (F α : Type*) := Finset α → Finset α → F

/-- Finite set-indexed chains as a function space. -/
def chainEquiv : (Finset α →₀ F) ≃ₗ[F] Chains F α :=
  Finsupp.linearEquivFunOnFinite F F (Finset α)

/-- The simplicial boundary on function chains, transported along `chainEquiv`. -/
def functionBd : Chains F α →ₗ[F] Chains F α :=
  (chainEquiv (F:=F) (α:=α)).toLinearMap.comp
    ((bd F).comp (chainEquiv (F:=F) (α:=α)).symm.toLinearMap)

omit [LinearOrder α] in
lemma chainEquiv_apply (z : Finset α →₀ F) (s : Finset α) :
    chainEquiv z s = z s := rfl

omit [LinearOrder α] in
lemma chainEquiv_symm_apply (z : Chains F α) (s : Finset α) :
    (chainEquiv.symm z : Finset α →₀ F) s = z s := by
  change ((chainEquiv (F:=F) (α:=α)) ((chainEquiv (F:=F) (α:=α)).symm z)) s = z s
  rw [LinearEquiv.apply_symm_apply]

lemma functionBd_apply (z : Chains F α) (s : Finset α) :
    functionBd z s = ∑ t : Finset α, z t * bdFace F t s := by
  let y := (chainEquiv (F:=F) (α:=α)).symm z
  have h : bd F y = ∑ t : Finset α, y t • bdFace F t := by
    change Finsupp.linearCombination F (bdFace F) y = _
    rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype]
    intro t
    simp
  change bd F y s = _
  rw [h]
  change (Finsupp.lapply s : (Finset α →₀ F) →ₗ[F] F) (∑ t : Finset α, y t • bdFace F t) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [y,chainEquiv_symm_apply]

lemma functionBd_squared (z : Chains F α) :
    functionBd (functionBd z) = 0 := by
  unfold functionBd
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [bd_bd,map_zero]

/-- `z` is supported on faces of `S` with `n` vertices. -/
def chainDegree (S : Set (Finset α)) (n : ℕ) (z : Chains F α) : Prop :=
  ∀ s, z s ≠ 0 → s ∈ S ∧ s.card = n

omit [LinearOrder α] in
lemma chainDegree_iff (S : Set (Finset α)) (n : ℕ) (z : Chains F α) :
    chainDegree S n z ↔ supp F S n (chainEquiv.symm z) := by
  rw [supp_iff]
  simp only [chainDegree,chainEquiv_symm_apply]

lemma functionBd_degree (S : Set (Finset α))
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (n : ℕ) (z : Chains F α)
    (hz : chainDegree S (n+1) z) : chainDegree S n (functionBd z) := by
  rw [chainDegree_iff] at hz ⊢
  change supp F S n (chainEquiv.symm (chainEquiv (bd F (chainEquiv.symm z))))
  rw [LinearEquiv.symm_apply_apply]
  exact supp_bd F hS hz

lemma functionBd_degree_zero (S : Set (Finset α)) (z : Chains F α)
    (hz : chainDegree S 0 z) : functionBd z = 0 := by
  funext s
  rw [functionBd_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : z t = 0
  · simp [ht]
  · have ht' : t=∅ := Finset.card_eq_zero.mp (hz _ ht).2
    simp [ht',bdFace]

omit [Fintype α] in
/-- Augmented cone contraction on a simplex, including faces containing the apex. -/
lemma cone_homotopy_all (v : α) (z : Finset α →₀ F) :
    bd F (cone F v z) + cone F v (bd F z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc
      _ = (bd F (cone F v x) + cone F v (bd F x)) +
          (bd F (cone F v y) + cone F v (bd F y)) := by abel
      _ = x+y := by rw [hx,hy]
  | single t r =>
    have h : bd F (coneFace F v t) + cone F v (bdFace F t) = single t 1 := by
      by_cases hv : v∈t
      · rw [coneFace_of_mem F hv,map_zero,zero_add,bdFace,map_sum]
        simp_rw [map_smul,cone_single,one_smul]
        rw [Finset.sum_eq_single v]
        · rw [coneFace_of_notMem F (Finset.notMem_erase v t),smul_smul,
            Finset.insert_erase hv,sgn_sq,one_smul]
        · intro a ha hne
          rw [coneFace_of_mem F (Finset.mem_erase.mpr ⟨Ne.symm hne,hv⟩),smul_zero]
        · intro hn
          exact False.elim (hn hv)
      · rw [bd_coneFace F hv,bd_single_one,sub_add_cancel]
    rw [cone_single,bd_single,map_smul,map_smul,← smul_add,h,Finsupp.smul_single_one]

omit [Fintype α] in
lemma cone_closed_support (S : Set (Finset α)) (v : α)
    (hcone : ∀ t ∈ S, insert v t ∈ S) (n : ℕ) (z : Finset α →₀ F)
    (hz : supp F S n z) : supp F S (n+1) (cone F v z) := by
  rw [supp_iff] at hz
  have hsum : z = ∑ t ∈ z.support, single t (z t) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    rfl
  rw [hsum,map_sum]
  change (∑ t∈z.support, cone F v (single t (z t))) ∈ Finsupp.supported F F (faces S (n+1))
  apply Submodule.sum_mem
  intro t ht
  obtain ⟨htS,htn⟩ := hz t (Finsupp.mem_support_iff.mp ht)
  rw [cone_single]
  by_cases hv : v∈t
  · rw [coneFace_of_mem F hv,smul_zero]; exact Submodule.zero_mem _
  · rw [coneFace_of_notMem F hv]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    apply Finsupp.single_mem_supported
    exact ⟨hcone t htS, by rw [Finset.card_insert_of_notMem hv,htn]⟩

lemma cone_exact (S : Set (Finset α)) (v : α) (hc : ∀ t∈S, insert v t∈S)
    (p : ℕ) (z : Chains F α) (hz : chainDegree S p z) (hb : functionBd z=0) :
    ∃ a : Chains F α, chainDegree S (p+1) a ∧ functionBd a=z := by
  let c := (chainEquiv (F:=F) (α:=α)).symm z
  have hbc : bd F c=0 := by
    apply (chainEquiv (F:=F) (α:=α)).injective
    exact hb.trans (chainEquiv.map_zero.symm)
  have hh : bd F (cone F v c)=c := by
    have h := cone_homotopy_all v c
    simpa only [hbc,map_zero,add_zero] using h
  refine ⟨chainEquiv (cone F v c), ?_, ?_⟩
  · apply (chainDegree_iff _ _ _).mpr
    rw [LinearEquiv.symm_apply_apply]
    exact cone_closed_support S v hc p c ((chainDegree_iff _ _ _).mp hz)
  · change chainEquiv (bd F (chainEquiv.symm (chainEquiv (cone F v c))))=z
    rw [LinearEquiv.symm_apply_apply,hh,LinearEquiv.apply_symm_apply]

end TopComb.DenseBipartite


namespace TopComb.DenseBipartite
noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- Four-tuples of finite subsets of `α`. -/
abbrev FaceTuple (α : Type*) := Fin 4 → Finset α
/-- Chains on four-tuples of finite subsets of `α`. -/
abbrev QuadChains (F α : Type*) := FaceTuple α → F
/-- A grading of four-tuples: one cardinality for each coordinate. -/
abbrev Grading := Fin 4 → ℕ

/-- Raise the `i`-th degree of a grading by one. -/
def raise (n : Grading) (i : Fin 4) : Grading := Function.update n i (n i+1)

/-- The boundary of four-tuple chains in the `i`-th coordinate. -/
def quadBoundary (i : Fin 4) : QuadChains F α →+ QuadChains F α where
  toFun z t := functionBd (fun s => z (Function.update t i s)) (t i)
  map_zero' := by
    funext t
    change functionBd (0 : Chains F α) (t i)=0
    simp
  map_add' z w := by
    funext t
    change functionBd ((fun s => z (Function.update t i s))+
      (fun s => w (Function.update t i s))) (t i)=_
    rw [map_add]
    rfl

lemma quadBoundary_apply (i : Fin 4) (z : QuadChains F α) (t : FaceTuple α) :
    quadBoundary i z t = ∑ s : Finset α, z (Function.update t i s) * bdFace F s (t i) :=
  functionBd_apply _ _

lemma quadBoundary_squared (i : Fin 4) (z : QuadChains F α) :
    quadBoundary i (quadBoundary i z)=0 := by
  funext t
  change functionBd (fun s => functionBd
    (fun u => z (Function.update (Function.update t i s) i u))
    ((Function.update t i s) i)) (t i)=0
  simp only [Function.update_idem,Function.update_self]
  exact congrFun (functionBd_squared (fun s => z (Function.update t i s))) (t i)

lemma quadBoundary_commute (i j : Fin 4) (hij : i≠j) (z : QuadChains F α) :
    quadBoundary i (quadBoundary j z)=quadBoundary j (quadBoundary i z) := by
  funext t
  simp only [quadBoundary_apply,Function.update_of_ne hij,Function.update_of_ne hij.symm,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.update_comm hij]
  ring

omit [Fintype α] [LinearOrder α] in
/-- The four-tuple chains supported on `good` tuples with coordinate cardinalities `n`. -/
def quadDegree (good : FaceTuple α → Prop) (n : Grading) :
    AddSubgroup (QuadChains F α) where
  carrier := {z | ∀ t, z t≠0 → good t ∧ ∀ i, (t i).card=n i}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw t hn
    by_cases h : z t=0
    · apply hw t
      intro h'
      exact hn (by simp [h,h'])
    · exact hz t h
  neg_mem' := by
    intro z hz t hn
    exact hz t (by intro h; exact hn (by simp [h]))

omit [Fintype α] [LinearOrder α] in
lemma mem_quadDegree (good : FaceTuple α → Prop) (n : Grading) (z : QuadChains F α) :
    z ∈ quadDegree good n ↔ ∀ t, z t≠0 → good t ∧ ∀ i, (t i).card=n i :=
  Iff.rfl

omit [Fintype α] in
/-- Nonzero coefficient of the ordinary set-chain boundary is a vertex deletion. -/
lemma bdFace_nonzero_erase (s t : Finset α) (h : bdFace F s t≠0) :
    ∃ v∈s, s.erase v=t := by
  rw [bdFace_apply] at h
  by_contra! hn
  exact h (Finset.sum_eq_zero fun v hv => by simp [hn v hv])

lemma quadBoundary_mem (good : FaceTuple α → Prop)
    (down : ∀ s t : FaceTuple α, (∀ j, s j ⊆ t j) → good t → good s)
    (n : Grading) (i : Fin 4) (z : QuadChains F α) (hz : z∈quadDegree good (raise n i)) :
    quadBoundary i z∈quadDegree good n := by
  intro t ht
  rw [quadBoundary_apply] at ht
  obtain ⟨s,hs⟩ : ∃ s : Finset α, z (Function.update t i s)*bdFace F s (t i)≠0 := by
    by_contra! hn
    exact ht (Finset.sum_eq_zero fun s _ => hn s)
  obtain ⟨hgood,hdeg⟩ := hz _ (left_ne_zero_of_mul hs)
  obtain ⟨v,hv,he⟩ := bdFace_nonzero_erase _ _ (right_ne_zero_of_mul hs)
  refine ⟨down t (Function.update t i s) ?_ hgood,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      rw [Function.update_self,← he]
      exact Finset.erase_subset _ _
    · rw [Function.update_of_ne hj]
  · intro j
    by_cases hj : j=i
    · subst j
      have hd := hdeg i
      simp only [raise,Function.update_self] at hd
      rw [← he,Finset.card_erase_of_mem hv,hd]
      omega
    · have hd := hdeg j
      simpa only [raise,Function.update_of_ne hj] using hd

lemma quadBoundary_zero (good : FaceTuple α → Prop) (n : Grading) (i : Fin 4)
    (hi : n i=0) (z : QuadChains F α) (hz : z∈quadDegree good n) :
    quadBoundary i z=0 := by
  funext t
  rw [quadBoundary_apply]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : z (Function.update t i s)=0
  · simp [hs]
  · have hd := (hz _ hs).2 i
    simp only [Function.update_self,hi] at hd
    have he : s=∅ := Finset.card_eq_zero.mp hd
    simp [he,bdFace]

/-- Every coordinate fibre with a cone vertex is exact in the indicated grading,
on the actual space of supported multi-chains. -/
lemma quad_exact (good : FaceTuple α → Prop) (n : Grading) (i : Fin 4)
    (apex : ∀ t : FaceTuple α, (∀ j≠i, (t j).card=n j) →
      (∃ s, good (Function.update t i s)) →
      ∃ v, ∀ s, good (Function.update t i s) → good (Function.update t i (insert v s)))
    (z : QuadChains F α) (hz : z∈quadDegree good n) (hbd : quadBoundary i z=0) :
    ∃ a∈quadDegree good (raise n i), quadBoundary i a=z := by
  classical
  let S (t : FaceTuple α) : Set (Finset α) := {s | good (Function.update t i s)}
  let slice (t : FaceTuple α) : Chains F α := fun s => z (Function.update t i s)
  have fibre (t : FaceTuple α) :
      ∃ a : Chains F α, chainDegree (S t) (n i+1) a ∧
        (slice t=0 → a=0) ∧ functionBd a = slice t := by
    by_cases hslice : slice t=0
    · refine ⟨0,?_,fun _=>rfl,by rw [hslice,map_zero]⟩
      intro s h; exact False.elim (h rfl)
    · obtain ⟨s,hs⟩ : ∃ s, slice t s≠0 := by
        by_contra! h
        exact hslice (funext h)
      have hgood := hz _ hs
      have hdeg : ∀ j≠i, (t j).card=n j := by
        intro j hj
        simpa only [Function.update_of_ne hj] using hgood.2 j
      obtain ⟨v,hv⟩ := apex t hdeg ⟨s,hgood.1⟩
      have hchain : chainDegree (S t) (n i) (slice t) := by
        intro u hu
        exact ⟨(hz _ hu).1,by simpa only [Function.update_self] using (hz _ hu).2 i⟩
      have hcycle : functionBd (slice t)=0 := by
        funext u
        have hh := congrFun hbd (Function.update t i u)
        change functionBd (fun w => z (Function.update (Function.update t i u) i w))
          ((Function.update t i u) i)=0 at hh
        simpa only [slice,Function.update_idem,Function.update_self,Pi.zero_apply] using hh
      obtain ⟨a,ha,he⟩ := cone_exact (S t) v hv (n i) (slice t) hchain hcycle
      exact ⟨a,ha,fun h => False.elim (hslice h),he⟩
  choose a ha hazero hae using fibre
  refine ⟨fun t => a (Function.update t i ∅) (t i),?_,?_⟩
  · intro t ht
    have hn : slice (Function.update t i ∅)≠0 := by
      intro h
      exact ht (congrFun (hazero _ h) (t i))
    obtain ⟨s,hs⟩ : ∃ s, slice (Function.update t i ∅) s≠0 := by
      by_contra! h
      exact hn (funext h)
    have hgood := hz _ hs
    have ht' := ha (Function.update t i ∅) (t i) ht
    refine ⟨?_,?_⟩
    · have htgood := ht'.1
      change good (Function.update (Function.update t i ∅) i (t i)) at htgood
      simpa only [Function.update_idem,Function.update_eq_self] using htgood
    · intro j
      by_cases hj : j=i
      · subst j
        simpa only [raise,Function.update_self] using ht'.2
      · simpa only [raise,Function.update_idem,Function.update_of_ne hj] using hgood.2 j
  · funext t
    change functionBd (fun s => a (Function.update (Function.update t i s) i ∅)
      ((Function.update t i s) i)) (t i)=z t
    simp only [Function.update_idem,Function.update_self]
    rw [show functionBd (a (Function.update t i ∅)) = slice (Function.update t i ∅) from hae _]
    simp [slice,Function.update_idem]

end
end TopComb.DenseBipartite
