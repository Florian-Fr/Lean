import RandomThresholds.ActualFlagRoles
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))

def flagTestLabels : Finset (Fin n) := (flagActualTests G P S).biUnion Sym2.toFinset

abbrev FlagNonRep := {t : FlagTestRole G P S // t≠flagTestRep G P S (flagTestProj G P S t)}

abbrev FlagMismatch := {z : FlagTestRole G P S × Bool //
  z.1≠flagTestRep G P S (flagTestProj G P S z.1) ∧
  flagRoleEndpoint G P S z.1 z.2≠
    flagRoleEndpoint G P S (flagTestRep G P S (flagTestProj G P S z.1)) z.2}

theorem flagNonRep_card :
    Nat.card (FlagNonRep G P S)=(flagActualTests G P S).card-Nat.card (FlagSupportEdge G P S) := by
  let T := FlagTestRole G P S
  let E := FlagSupportEdge G P S
  letI : Fintype E := Fintype.ofFinite _
  letI : Fintype (FlagNonRep G P S) := Fintype.ofFinite _
  have hrep : Function.Injective (flagTestRep G P S) := by
    intro e f h
    exact (flagTestRep_spec G P S e).symm.trans ((congrArg (flagTestProj G P S) h).trans (flagTestRep_spec G P S f))
  let R : Finset T := univ.image (flagTestRep G P S)
  have hrep' (t : T) : t∈R ↔ t=flagTestRep G P S (flagTestProj G P S t) := by
    constructor
    · intro ht
      obtain ⟨e,_,rfl⟩ := mem_image.mp ht
      rw [flagTestRep_spec]
    · intro ht
      exact mem_image.mpr ⟨flagTestProj G P S t,mem_univ _,ht.symm⟩
  have hcard : R.card=Nat.card E := by rw [show R=univ.image (flagTestRep G P S) from rfl,
    card_image_of_injective _ hrep,card_univ,Nat.card_eq_fintype_card]
  have H : Fintype.card (FlagNonRep G P S)=(univ\R).card :=
    Fintype.card_of_subtype _ (fun t => by simp [hrep'])
  rw [Nat.card_eq_fintype_card,H,card_sdiff_of_subset (subset_univ _),card_univ,hcard]
  change Fintype.card (↑(flagActualTests G P S)) - _ = _
  rw [Fintype.card_coe]

theorem flagMismatch_card :
    Nat.card (FlagMismatch G P S)≤2*((flagActualTests G P S).card-Nat.card (FlagSupportEdge G P S)) := by
  let f : FlagMismatch G P S→FlagNonRep G P S × Bool := fun z => (⟨z.val.1,z.property.1⟩,z.val.2)
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : FlagNonRep G P S × Bool => z.1.val) h) (congrArg (fun z : FlagNonRep G P S × Bool => z.2) h)
  have H := Nat.card_le_card_of_injective f hinj
  rwa [Nat.card_prod,flagNonRep_card,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool,Nat.mul_comm] at H

theorem flagRoleLabel_mem (t : FlagTestRole G P S) (b : Bool) :
    flagRoleEndpoint G P S t b∈flagTestLabels G P S :=
  mem_biUnion.mpr ⟨t.val,t.property,flagRoleEndpoint_mem G P S t b⟩

/-- Actual original-label graph with at most two edges for each duplicate
original edge representative above a quotient support edge. -/
def flagRoleGraph : TriComplex (↑(flagTestLabels G P S)) (FlagMismatch G P S) PEmpty.{1} where
  endpoint z b := if b then
    ⟨flagRoleEndpoint G P S (flagTestRep G P S (flagTestProj G P S z.val.1)) z.val.2,
      flagRoleLabel_mem G P S _ _⟩
    else ⟨flagRoleEndpoint G P S z.val.1 z.val.2,flagRoleLabel_mem G P S _ _⟩
  endpoint_ne z h := z.property.2 (congrArg Subtype.val h)
  boundary f := f.elim
  cyclic f := f.elim
  edge_inj f := f.elim
  corner_inj f := f.elim

def flagRoleClass (t : FlagTestRole G P S) (b : Bool) :
    (flagRoleGraph G P S).GraphClass :=
  (flagRoleGraph G P S).graphClass ⟨flagRoleEndpoint G P S t b,flagRoleLabel_mem G P S t b⟩

theorem flagRoleClass_rep (t : FlagTestRole G P S) (b : Bool) :
    flagRoleClass G P S t b =
      flagRoleClass G P S (flagTestRep G P S (flagTestProj G P S t)) b := by
  by_cases h : t=flagTestRep G P S (flagTestProj G P S t)
  · exact congrArg (fun t => flagRoleClass G P S t b) h
  by_cases he : flagRoleEndpoint G P S t b =
      flagRoleEndpoint G P S (flagTestRep G P S (flagTestProj G P S t)) b
  · exact congrArg (flagRoleGraph G P S).graphClass (Subtype.ext he)
  · exact (flagRoleGraph G P S).graphClass_edge ⟨(t,b),h,he⟩

def flagGermRoleValue (d : Dart (FlagSupportEdge G P S)) :
    (flagRoleGraph G P S).GraphClass :=
  flagRoleClass G P S (flagTestRep G P S d.1) d.2

theorem flagGermRoleValue_eq (d : Dart (FlagSupportEdge G P S))
    (t : FlagTestRole G P S) (ht : flagTestProj G P S t=d.1) :
    flagGermRoleValue G P S d=flagRoleClass G P S t d.2 := by
  have H := flagRoleClass_rep G P S t d.2
  rw [ht] at H
  exact H.symm

/-- Actual corner of the selected original trigon lift. -/
def flagLiftCorner (f : FlagQFace G P) (i : Fin 3) : Fin n :=
  ![(flagFaceLift G P f).a,(flagFaceLift G P f).b,(flagFaceLift G P f).c] i

def flagLiftSide (f : ↑S) (i : Fin 3) : FlagTestRole G P S :=
  ⟨s(flagLiftCorner G P f.val i,flagLiftCorner G P f.val (i+1)),by
    apply mem_biUnion.mpr
    refine ⟨f.val,f.property,?_⟩
    fin_cases i
    · simp [flagLiftCorner,FlagFaceLift.tests]
    · simp [flagLiftCorner,FlagFaceLift.tests]
    · simp [flagLiftCorner,FlagFaceLift.tests,Sym2.eq_swap]⟩

theorem flagLiftSide_proj (f : ↑S) (i : Fin 3) :
    flagTestProj G P S (flagLiftSide G P S f i)=((FlagSupport G P S).boundary f i).1 := by
  apply Subtype.ext
  apply originalEdgeTest_injective (FlagQK G P)
  rw [← flagTestProj_spec]
  let L := flagFaceLift G P f.val
  fin_cases i
  · change s(P.classLabel L.a,P.classLabel L.b)=s(f.val.val.1,f.val.val.2.1)
    rw [L.aclass,L.bclass]
  · change s(P.classLabel L.b,P.classLabel L.c)=s(f.val.val.2.1,f.val.val.2.2)
    rw [L.bclass,L.cclass]
  · change s(P.classLabel L.c,P.classLabel L.a)=s(f.val.val.1,f.val.val.2.2)
    rw [L.cclass,L.aclass,Sym2.eq_swap]

theorem flagLiftSide_endpoint (f : ↑S) (i : Fin 3) :
    flagRoleEndpoint G P S (flagLiftSide G P S f i) ((FlagSupport G P S).boundary f i).2 =
      flagLiftCorner G P f.val i := by
  apply flagRoleEndpoint_eq
  · change flagLiftCorner G P f.val i∈s(flagLiftCorner G P f.val i,flagLiftCorner G P f.val (i+1)).toFinset
    simp [Sym2.toFinset_mk_eq]
  · rw [flagLiftSide_proj]
    let L := flagFaceLift G P f.val
    fin_cases i
    · exact L.aclass
    · exact L.bclass
    · exact L.cclass

theorem flagLiftSide_endpoint_rev (f : ↑S) (i : Fin 3) :
    flagRoleEndpoint G P S (flagLiftSide G P S f i) ((FlagSupport G P S).boundary f i).rev.2 =
      flagLiftCorner G P f.val (i+1) := by
  apply flagRoleEndpoint_eq
  · change flagLiftCorner G P f.val (i+1)∈s(flagLiftCorner G P f.val i,flagLiftCorner G P f.val (i+1)).toFinset
    simp [Sym2.toFinset_mk_eq]
  · rw [flagLiftSide_proj]
    let L := flagFaceLift G P f.val
    fin_cases i
    · exact L.bclass
    · exact L.cclass
    · exact L.aclass

theorem flagGermRoleValue_corner (f : ↑S) (i : Fin 3) :
    flagGermRoleValue G P S ((FlagSupport G P S).boundary f i).rev =
      flagGermRoleValue G P S ((FlagSupport G P S).boundary f (i+1)) := by
  rw [flagGermRoleValue_eq G P S ((FlagSupport G P S).boundary f i).rev (flagLiftSide G P S f i) (flagLiftSide_proj G P S f i),
    flagGermRoleValue_eq G P S ((FlagSupport G P S).boundary f (i+1)) (flagLiftSide G P S f (i+1)) (flagLiftSide_proj G P S f (i+1))]
  apply congrArg (flagRoleGraph G P S).graphClass
  apply Subtype.ext
  exact (flagLiftSide_endpoint_rev G P S f i).trans (flagLiftSide_endpoint G P S f (i+1)).symm

/-- Actual normalized corner links map to actual-label graph components. -/
def flagNormalizedRoleClass : (FlagSupport G P S).NormalVertex→(flagRoleGraph G P S).GraphClass :=
  Quotient.lift (flagGermRoleValue G P S) (by
    intro u v h
    induction h with
    | rel u v h => obtain ⟨f,i,rfl,rfl⟩ := h; exact flagGermRoleValue_corner G P S f i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem flagNormalizedRoleClass_surj : Function.Surjective (flagNormalizedRoleClass G P S) := by
  intro g
  obtain ⟨v,rfl⟩ := Quotient.exists_rep g
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp v.property
  let t : FlagTestRole G P S := ⟨e,he⟩
  obtain ⟨b,hb⟩ := flagRoleEndpoint_covers G P S t v.val hv
  refine ⟨(FlagSupport G P S).normalEndpoint (flagTestProj G P S t) b,?_⟩
  change flagGermRoleValue G P S (flagTestProj G P S t,b)=_
  exact (flagGermRoleValue_eq G P S _ t rfl).trans
    (congrArg (flagRoleGraph G P S).graphClass (Subtype.ext hb))

/-- Exact flag original-role lift charge W≤k+2d, with d the difference
between distinct original graph edge tests and actual quotient support edges. -/
theorem flag_actual_role_charge :
    (flagTestLabels G P S).card ≤ Nat.card (FlagSupport G P S).NormalVertex+
      2*((flagActualTests G P S).card-Nat.card (FlagSupportEdge G P S)) := by
  let H := flagRoleGraph G P S
  letI : Fintype (FlagMismatch G P S) := Fintype.ofFinite _
  letI : Fintype H.GraphClass := Fintype.ofSurjective (Quotient.mk H.graphSetoid) Quotient.mk_surjective
  letI : Finite (FlagSupport G P S).NormalVertex := by unfold NormalVertex; infer_instance
  have h := H.graphRank_nonnegative
  have hc := Nat.card_le_card_of_surjective _ (flagNormalizedRoleClass_surj G P S)
  change Nat.card H.GraphClass≤Nat.card (FlagSupport G P S).NormalVertex at hc
  have hm := flagMismatch_card G P S
  unfold graphRank at h
  simp only [← Nat.card_eq_fintype_card] at h
  have hv : Nat.card (↑(flagTestLabels G P S))=(flagTestLabels G P S).card := by simp
  rw [hv] at h
  omega

end RandomThresholds
