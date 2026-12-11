module

public import TopologicalFLM.OptimalPairs

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Exchange.Family
open LP AbstractSimplicialComplex TauCeti.SetLike
variable {α : Type*} [Fintype α] [DecidableEq α] (F : Family α)

abbrev D := {w : F.Duo // F.Full w}
def back (w : F.D) : F.D := ⟨w.val.swap,w.property.swap F⟩

omit [Fintype α] in
theorem unsigned_cont : Continuous F.unsigned := continuous_fst.add continuous_snd
omit [Fintype α] in
theorem mass_cont : Continuous F.mass := F.cost.continuous_of_finiteDimensional.comp F.unsigned_cont
theorem output_cont : Continuous F.output :=
  (F.M.continuous_of_finiteDimensional.comp continuous_fst).sub (F.M.continuous_of_finiteDimensional.comp continuous_snd)

theorem ok_closed : IsClosed {w | F.OK w} := by
  have close (s : Set F.V) : IsClosed {p : F.Wt | supported p ⊆ s} := by
    have eq : {p : F.Wt | supported p ⊆ s} = ⋂ i ∈ sᶜ, {p | p i ≤ 0} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
      exact ⟨fun h i hi => le_of_not_gt (fun hh => hi (h hh)),fun h i hi => by
        by_contra he; exact (h i he).not_gt hi⟩
    rw [eq]; exact isClosed_biInter (fun i _ => isClosed_le (continuous_apply i) continuous_const)
  have eq : {w : F.Duo | F.Valid (supported w.1) (supported w.2)} =
      ⋃ s : Set F.V, ⋃ t : Set F.V, ⋃ (_ : F.Valid s t),
        {w : F.Duo | supported w.1 ⊆ s ∧ supported w.2 ⊆ t} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun h => ⟨_,_,h,Subset.rfl,Subset.rfl⟩,fun ⟨_,_,h,hs,ht⟩ => h.sub F hs ht⟩
  have hv : IsClosed {w : F.Duo | F.Valid (supported w.1) (supported w.2)} := by
    rw [eq]
    exact isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      ((close s).preimage continuous_fst).inter ((close t).preimage continuous_snd)
  exact (isClosed_Ici.preimage continuous_fst).inter ((isClosed_Ici.preimage continuous_snd).inter hv)

instance : CompactSpace F.D := by
  change CompactSpace ↥{w | F.Full w}
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : F.Duo)) (b := (1,1))).of_isClosed_subset
    (F.ok_closed.inter (isClosed_eq F.mass_cont continuous_const))
  rintro w ⟨hw,he⟩
  have hu : 0 ≤ w.1+w.2 := add_nonneg hw.1 hw.2.1
  have hp (i) : w.1 i + w.2 i ≤ 1 := (F.le_cost _ hu i).trans_eq he
  exact ⟨⟨hw.1,hw.2.1⟩,⟨fun i => (le_add_of_nonneg_right (hw.2.1 i)).trans (hp i),
    fun i => (le_add_of_nonneg_left (hw.1 i)).trans (hp i)⟩⟩

def complex : AbstractSimplicialComplex F.V where
  faces := {u | u.Nonempty ∧ ∃ s t, F.Valid s t ∧ (↑u : Set F.V) ⊆ s ∪ t}
  isRelLowerSet_faces := by
    rintro _ ⟨ha,s,t,hv,hs⟩
    exact ⟨ha,fun _ h hn => ⟨hn,s,t,hv,fun _ hi => hs (h hi)⟩⟩
  singleton_mem a := by
    refine ⟨Finset.singleton_nonempty _,{a},∅,⟨F.singleton _,(F.singleton a).sub (empty_subset _),?_⟩,by simp⟩
    simp [Apart]

def bary (w : F.D) : F.complex.Realization := by
  classical
  let x : F.V →₀ ℝ := Finsupp.equivFunOnFinite.symm (F.unsigned w.val)
  have he (i) : x i = w.val.1 i + w.val.2 i := rfl
  have nn (i) : 0 ≤ x i := add_nonneg (w.property.1.1 i) (w.property.1.2.1 i)
  have hu : x.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact w.property.2
  refine ⟨x,mem_realization_iff.mpr ⟨x.support,?_,?_⟩⟩
  · refine ⟨Finsupp.support_nonempty_iff.mpr (by intro h; simp [h] at hu),_,_,w.property.1.2.2,?_⟩
    intro i hi
    have e := (nn i).lt_of_ne' (Finsupp.mem_support_iff.mp hi)
    rw [he] at e
    change 0 < w.val.1 i ∨ 0 < w.val.2 i
    by_contra! hh
    linarith [hh.1,hh.2]
  let _ : DecidableEq F.V := Classical.decEq _
  rw [Finset.coe_image,mem_standardSimplex_iff]
  exact ⟨nn,hu,Finset.Subset.rfl⟩

theorem bary_cont : Continuous F.bary :=
  (F.complex.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr
    (F.unsigned_cont.comp continuous_subtype_val)

theorem bary_onto : Function.Surjective F.bary := by
  classical
  intro x
  obtain ⟨_,s,t,hv,hs⟩ := F.complex.support_mem x
  let p (i : F.V) := if i ∈ s then x.val i else 0
  let q (i : F.V) := if i ∈ s then 0 else x.val i
  have he : F.unsigned (p,q) = x.val := funext fun i => by
    change p i + q i = x.val i
    unfold p q; split_ifs <;> simp
  have nn (i) := Realization.nonneg F.complex x i
  have ok : F.OK (p,q) := by
    refine ⟨fun i => ?_,fun i => ?_,hv.sub F ?_ ?_⟩
    · change 0 ≤ p i; unfold p; split_ifs <;> simp [nn]
    · change 0 ≤ q i; unfold q; split_ifs <;> simp [nn]
    · intro i hi; by_contra h; simp [supported,p,h] at hi
    · intro i hi
      by_cases h : i ∈ s
      · simp [supported,q,h] at hi
      have hh : 0 < x.val i := by simpa [supported,q,h] using hi
      exact (hs (Finsupp.mem_support_iff.mpr hh.ne')).resolve_left h
  have hm : F.mass (p,q) = 1 := by
    unfold mass; rw [he]
    change (∑ i, x.val i) = 1
    rw [← Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)]
    exact Realization.sum_eq_one _ _
  exact ⟨⟨(p,q),ok,hm⟩,F.complex.injective_realization_coe he⟩

theorem bary_eq (w z : F.D) : F.bary w = F.bary z ↔ w = z ∨ w = F.back z := by
  constructor
  · intro he
    have := congrArg (fun a : F.complex.Realization => (a.val : F.Wt)) he
    exact (F.unsigned_inj w.property z.property this).imp Subtype.ext Subtype.ext
  · rintro (rfl|rfl)
    · rfl
    exact F.complex.injective_realization_coe (F.unsigned_swap _)

end Exchange.Family

end TopologicalFLM
