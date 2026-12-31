import RandomThresholds.LocalAtlasCode
import RandomThresholds.MergerLedger
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
variable {V ι : Type} [DecidableEq V] [Fintype V] [DecidableEq ι]

structure MergerNode (V ι : Type) where
  children : Finset (Finset V)
  tests : Finset ι

def MergerNode.labels (support : ι→Finset V) (N : MergerNode V ι) : Finset V :=
  N.tests.biUnion support

def MergerNode.arity (N : MergerNode V ι) := N.children.card
def MergerNode.excess (d : ℕ) (N : MergerNode V ι) :=
  N.tests.card-d*(N.arity-1)

theorem MergerLedger.nonempty_label_class
    {elig : Finset (Finset V)→Finset ι→Prop} {support : ι→Finset V} {d k : ℕ}
    {A : Finset V} {T : Finset ι} {J H : ℕ}
    (h : MergerLedger elig support d k A T J H) : A.Nonempty := by
  induction h with
  | singleton => simp
  | combine F top T J H hF hdis hel htop hb hc ih =>
    obtain ⟨B,hB⟩ := card_pos.mp (by omega : 0<F.card)
    obtain ⟨v,hv⟩ := ih B hB
    exact ⟨v,mem_biUnion.mpr ⟨B,hB,hv⟩⟩

/-- Flatten a true adaptive merger witness to a finite indexed family of
local blocks. This is only an enumeration of the nodes: no fixed ordering
of original labels or incidence tree is assumed. -/
theorem MergerLedger.node_family
    {elig : Finset (Finset V)→Finset ι→Prop} {support : ι→Finset V} {d k : ℕ}
    (htouch : ∀ F top,elig F top → ∀ A∈F,∃ v∈A,v∈top.biUnion support)
    {A : Finset V} {T : Finset ι} {J H : ℕ}
    (h : MergerLedger elig support d k A T J H) :
    ∃ N : Fin J→MergerNode V ι,
      (∀ i,elig (N i).children (N i).tests ∧ 2≤(N i).arity ∧
        d*((N i).arity-1)+k≤(N i).tests.card) ∧
      (∑ i,((N i).arity-1))=A.card-1 ∧
      (∑ i,(N i).excess d)=H ∧
      (univ.biUnion fun i => (N i).tests)=T ∧
      (univ.biUnion fun i => (N i).labels support)⊆A ∧
      (2≤A.card → (univ.biUnion fun i => (N i).labels support)=A) := by
  induction h with
  | singleton v =>
    refine ⟨Fin.elim0,?_,?_,?_,?_,?_,?_⟩ <;> simp
  | combine F top T J H hF hdis hel htop hb hchild ih =>
    have hnon (A : Finset V) (hA : A∈F) : A.Nonempty :=
      (hchild A hA).nonempty_label_class
    choose N hN hdef hsur htest hloc hcover using ih
    let I := (Σ A : ↑F,Fin (J A.val)) ⊕ Unit
    let M : I→MergerNode V ι := Sum.elim
      (fun x => N x.1.val x.1.property x.2) (fun _ => ⟨F,top⟩)
    have hcard : Fintype.card I=(∑ A∈F,J A)+1 := by
      rw [Fintype.card_sum,Fintype.card_sigma]
      simp [Finset.sum_attach]
    let e := (Fintype.equivFin I).trans (finCongr hcard)
    let N' : Fin ((∑ A∈F,J A)+1)→MergerNode V ι := fun i => M (e.symm i)
    have hN' (i : I) : elig (M i).children (M i).tests ∧ 2≤(M i).arity ∧
        d*((M i).arity-1)+k≤(M i).tests.card := by
      rcases i with ⟨A,i⟩|u
      · exact hN A.val A.property i
      · exact ⟨hel,hF,hb⟩
    have hAdef : (∑ A∈F,(A.card-1))+(F.card-1)=(mergeUnion F).card-1 := by
      have hcard : (mergeUnion F).card=∑ A∈F,A.card := card_biUnion hdis
      have hh : (∑ A∈F,(A.card-1))+F.card=(mergeUnion F).card := by
        rw [hcard]
        calc
          _ = (∑ A∈F,(A.card-1)) + ∑ _A∈F,1 := by simp
          _ = ∑ A∈F,((A.card-1)+1) := (sum_add_distrib).symm
          _ = _ := sum_congr rfl fun A hA => by have := (hnon A hA).card_pos; omega
      omega
    refine ⟨N',fun i => hN' (e.symm i),?_,?_,?_,?_,?_⟩
    · change (∑ i,((M (e.symm i)).arity-1))=_
      rw [← Equiv.sum_comp e (fun i => (M (e.symm i)).arity-1)]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_sum_type,Fintype.sum_sigma]
      simp only [M,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,MergerNode.arity]
      -- reindex the child subtype sum into F.
      have hsum : (∑ A : ↑F,(∑ i : Fin (J A.val), ((N A.val A.property i).children.card-1))) =
          ∑ A : ↑F,(A.val.card-1) := by
        apply sum_congr rfl
        intro A _
        exact hdef A.val A.property
      rw [hsum]
      change (∑ A∈F.attach, (A.val.card-1))+(F.card-1)=_
      have hh := Finset.sum_attach F (fun A : Finset V => A.card-1)
      rw [hh]
      exact hAdef
    · change (∑ i,(M (e.symm i)).excess d)=_
      rw [← Equiv.sum_comp e (fun i => (M (e.symm i)).excess d)]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_sum_type,Fintype.sum_sigma]
      simp only [M,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
      have hsum : (∑ A : ↑F,(∑ i : Fin (J A.val), (N A.val A.property i).excess d)) =
          ∑ A : ↑F,H A.val := by
        apply sum_congr rfl
        intro A _
        exact hsur A.val A.property
      rw [hsum]
      simp [MergerNode.excess,MergerNode.arity,Finset.sum_attach]
    · ext t
      constructor
      · intro ht
        obtain ⟨i,_,ht⟩ := mem_biUnion.mp ht
        change t∈(M (e.symm i)).tests at ht
        rcases h : e.symm i with ⟨B,j⟩|u
        · have h' : t∈univ.biUnion (fun i => (N B.val B.property i).tests) :=
            mem_biUnion.mpr ⟨j,mem_univ _,by simpa [M,h] using ht⟩
          rw [htest B.val B.property] at h'
          exact mem_union_left _ (mem_biUnion.mpr ⟨B.val,B.property,h'⟩)
        · exact mem_union_right _ (by simpa [M,h] using ht)
      · intro ht
        rcases mem_union.mp ht with ht|ht
        · obtain ⟨B,hB,htB⟩ := mem_biUnion.mp ht
          rw [← htest B hB] at htB
          obtain ⟨i,_,hi⟩ := mem_biUnion.mp htB
          exact mem_biUnion.mpr ⟨e (.inl ⟨⟨B,hB⟩,i⟩),mem_univ _,by simpa [N',M] using hi⟩
        · exact mem_biUnion.mpr ⟨e (.inr ()),mem_univ _,by simpa [N',M] using ht⟩
    · intro v hv
      obtain ⟨i,_,hv⟩ := mem_biUnion.mp hv
      change v∈(M (e.symm i)).labels support at hv
      rcases hi : e.symm i with ⟨B,j⟩|u
      · have h := hloc B.val B.property (mem_biUnion.mpr ⟨j,mem_univ _,by simpa [M,hi] using hv⟩)
        exact mem_biUnion.mpr ⟨B.val,B.property,h⟩
      · obtain ⟨t,ht,hv'⟩ := mem_biUnion.mp (show v∈top.biUnion support from by simpa [M,hi,MergerNode.labels] using hv)
        exact (htop t ht).1 hv'
    · intro _
      apply le_antisymm
      · intro v hv
        obtain ⟨i,_,hv⟩ := mem_biUnion.mp hv
        change v∈(M (e.symm i)).labels support at hv
        rcases hi : e.symm i with ⟨B,j⟩|u
        · have h := hloc B.val B.property (mem_biUnion.mpr ⟨j,mem_univ _,by simpa [M,hi] using hv⟩)
          exact mem_biUnion.mpr ⟨B.val,B.property,h⟩
        · obtain ⟨t,ht,hv'⟩ := mem_biUnion.mp (show v∈top.biUnion support from by simpa [M,hi,MergerNode.labels] using hv)
          exact (htop t ht).1 hv'
      · intro v hv
        obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
        by_cases hB2 : 2≤B.card
        · have hv' : v∈univ.biUnion (fun i => (N B hB i).labels support) := (hcover B hB hB2).symm ▸ hvB
          obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv'
          refine mem_biUnion.mpr ⟨e (.inl ⟨⟨B,hB⟩,i⟩),mem_univ _,?_⟩
          simpa [N',M] using hi
        · obtain ⟨w,hwB,hw⟩ := htouch F top hel B hB
          have hvw : v=w := by
            by_contra hne
            have ht : ({v,w}:Finset V)⊆B := by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl; exact hvB; exact hwB
            have ha := card_le_card ht
            simp [hne] at ha
            omega
          refine mem_biUnion.mpr ⟨e (.inr ()),mem_univ _,?_⟩
          simpa [N',M,MergerNode.labels,hvw] using hw
end RandomThresholds
