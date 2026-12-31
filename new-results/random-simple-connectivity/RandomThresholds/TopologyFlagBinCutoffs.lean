import RandomThresholds.TopologyFlagRelativeBins

/-! Polynomial cutoffs for actual support bin parameters. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (S : Finset (FlagQFace G P))
noncomputable local instance flagCutoffFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance flagCutoffEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance flagCutoffVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flagSupport_face_card_le_cube : S.card≤(flagSupportQ G P S)^3 := by
  classical
  let V := (FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))
  have hcorner (f : (↑S : Set (FlagQFace G P))) (i : Fin 3) : (FlagQX G P).corner f.val i∈V := by
    apply ((FlagQX G P).supportLabels_mem_iff _ _).mpr
    exact ⟨⟨((FlagQX G P).boundary f.val i).1,⟨f.val,f.property,i,rfl⟩⟩,
      ((FlagQX G P).boundary f.val i).2,rfl⟩
  let inj (f : (↑S : Set (FlagQFace G P))) : Fin 3→↥V :=
    fun i=>⟨(FlagQX G P).corner f.val i,hcorner f i⟩
  have hinj : Function.Injective inj := by
    intro a b h
    apply Subtype.ext
    apply originalTriangleTest_injective (FlagQK G P)
    have hc (i : Fin 3) : (FlagQX G P).corner a.val i=(FlagQX G P).corner b.val i :=
      congrArg Subtype.val (congrFun h i)
    have h0 : a.val.val.1=b.val.val.1 := hc 0
    have h1 : a.val.val.2.1=b.val.val.2.1 := hc 1
    have h2 : a.val.val.2.2=b.val.val.2.2 := hc 2
    simp only [originalTriangleTest,h0,h1,h2]
  have h := Nat.card_le_card_of_injective inj hinj
  rw [show Nat.card (↑S : Set (FlagQFace G P))=S.card by simp,
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  exact h

theorem flagActualTests_card_le_three_cube : (flagActualTests G P S).card≤3*(flagSupportQ G P S)^3 := by
  unfold flagActualTests
  calc
    _ ≤ ∑ f∈S,((flagFaceLift G P f).tests G P).card := card_biUnion_le
    _ ≤ ∑ _f∈S,3 := by
      apply sum_le_sum
      intro f _
      unfold FlagFaceLift.tests
      have h := card_insert_le (s:={s((flagFaceLift G P f).a,(flagFaceLift G P f).c)})
        (a:=s((flagFaceLift G P f).b,(flagFaceLift G P f).c))
      have h' := card_insert_le (s:={s((flagFaceLift G P f).b,(flagFaceLift G P f).c),s((flagFaceLift G P f).a,(flagFaceLift G P f).c)})
        (a:=s((flagFaceLift G P f).a,(flagFaceLift G P f).b))
      simp only [card_singleton] at h
      omega
    _ = 3*S.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 3 (flagSupport_face_card_le_cube G P S)

end
end RandomThresholds
