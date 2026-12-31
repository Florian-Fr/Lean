module

public import TopComb.Evasive.FourFifths.OrbitTopology
public import TopComb.Evasive.FourFifths.MarkedCore

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false
open Set Finset TopComb TopComb.EvasiveProperties TauCeti
open AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Smith
namespace TopComb.Evasive.FourFifths

open Classical in
theorem familyEuler {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : Set (Finset κ)) (hA : IsLowerSet A) (hne : A.Nonempty)
    (hχ : TauCeti.eulerChar (familyComplex A hA).vertexComplex.Realization=1) :
    ∑ T : Finset κ with T∈A, (-1:ℤ)^T.card=0 := by
  let : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
  let K := familyComplex A hA
  have he : ∑ T : Finset κ with T.Nonempty ∧ T∈A, (-1:ℤ)^(T.card+1)=1 := by
    rw [eulerChar_realization] at hχ
    have hfin : (Set.toFinite {T : Finset κ | T.Nonempty ∧ T∈A}).toFinset =
        ({T : Finset κ | T.Nonempty ∧ T∈A} : Finset (Finset κ)) := by ext T; simp
    rw [← hfin,← finsum_mem_eq_finite_toFinset_sum _,← finsum_set_coe_eq_finsum_mem]
    refine Eq.trans ?_ hχ
    let F : {T : Finset κ // T.Nonempty ∧ T∈A} → TauCeti.SetLike.Face K.vertexComplex :=
      fun T => by
        have hT : T.val ∈ K := T.2
        let s := (ghostFace_exists K hT).choose
        have hs := (ghostFace_exists K hT).choose_spec
        refine ⟨s,mem_vertexComplex.mpr ?_⟩
        have hmap : s.image Subtype.val = ghostFaceMap K s := by
          unfold ghostFaceMap
          rw [Finset.map_eq_image]
          rfl
        rw [hmap,hs]
        exact hT
    refine finsum_eq_of_bijective F ⟨?_,?_⟩ fun T => ?_
    · intro T S h
      have hval : (F T).val=(F S).val := congrArg Subtype.val h
      apply Subtype.ext
      exact (ghostFace_exists K (show T.val∈K from T.2)).choose_spec.symm.trans
        ((congrArg (ghostFaceMap K) hval).trans (ghostFace_exists K (show S.val∈K from S.2)).choose_spec)
    · intro S
      have hS := mem_vertexComplex.mp S.property
      let T : {T : Finset κ // T.Nonempty ∧ T∈A} := ⟨ghostFaceMap K S.val, by
        rw [ghostFaceMap,Finset.map_eq_image]
        exact hS⟩
      refine ⟨T,Subtype.ext ?_⟩
      apply ghostFaceMap_inj K
      exact (ghostFace_exists K T.2).choose_spec
    · change (-1:ℤ)^(T.val.card+1)=(-1:ℤ)^((F T).val.card+1)
      rw [←ghostFaceMap_card K (F T).val]
      rw [(ghostFace_exists K T.2).choose_spec]
  have h0 : (∅ : Finset κ)∈A := hA (Finset.empty_subset hne.choose) hne.choose_spec
  have hs : ({T : Finset κ | T∈A}:Finset (Finset κ)) =
      insert ∅ ({T : Finset κ | T.Nonempty ∧ T∈A}:Finset (Finset κ)) := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro hT
      exact T.eq_empty_or_nonempty.elim Or.inl (fun hn=>Or.inr ⟨hn,hT⟩)
    · rintro (rfl|hT)
      · exact h0
      · exact hT.2
  rw [hs,Finset.sum_insert (by simp),Finset.card_empty,pow_zero]
  simp only [pow_succ,mul_neg,mul_one,Finset.sum_neg_distrib] at he
  linarith

open Classical in
theorem cyclicEuler {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : ℕ} [Fact p.Prime]
    (A : Set (Finset ι)) (hA : IsLowerSet A) (hne : A.Nonempty)
    (hD : Cech.IsModCohomologyDisk p (origK A hA).vertexComplex.Realization ∅ 0)
    {G : Type} [Group G] [Finite G] [IsCyclic G] [MulAction G ι]
    (hinv : ∀ g : G, ∀ S∈A, S.map ⟨(g•·),MulAction.injective g⟩∈A)
    (q : ι→κ) (hq : Function.Surjective q)
    (horb : ∀ x y, q x=q y ↔ ∃g:G,g•x=y) :
    ∑ T : Finset κ with orbitUnion q T ∈ A, (-1:ℤ)^T.card=0 := by
  let : IsInvariant (origK A hA) G := isInvariant_familyComplex hA hinv
  let K := (origK A hA).vertexComplex
  let : MulAction G (origK A hA).vertices := vertAction A hA
  let : K.IsSimplicialAction G := vertSimplicial A hA
  have hsing : IsSingularModAcyclic p K.Realization :=
    (isENR_realization_of_finite K).isModCohomologyDisk_iff_isSingularModAcyclic.mp hD
  have hbot : IsPGroup p (⊥ : Subgroup G) := IsPGroup.of_card (n:=0) (by simp)
  let : IsCyclic (G ⧸ (⊥ : Subgroup G)) := isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have hh := eulerChar_fixedPoints_realization_eq_one K (⊥ : Subgroup G) hbot hsing
  have he := orbitHomeo (G:=G) A hA q hq horb
  have hχ : TauCeti.eulerChar (reducedK A hA q).vertexComplex.Realization=1 := by
    rw [← he.eulerChar_eq]
    exact hh
  have hne' : (orbitFamily A q).Nonempty := ⟨∅,by
    change orbitUnion q ∅∈A
    rw [orbitUnion_empty]
    exact hA (Finset.empty_subset hne.choose) hne.choose_spec⟩
  have h := familyEuler (orbitFamily A q) (orbitFamily_lower A hA q) hne' hχ
  convert h using 1
  apply Finset.sum_congr
  · ext T
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · intro T _; rfl

end TopComb.Evasive.FourFifths

/-- info: 'TopComb.Evasive.FourFifths.familyEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.familyEuler

/-- info: 'TopComb.Evasive.FourFifths.cyclicEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.cyclicEuler
