import RandomThresholds.ActualSeamLabels
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))

noncomputable local instance flagSeamAtlasLocal1 : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance flagSeamAtlasLocal2 : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance flagSeamAtlasLocal3 : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

/-- Actual side representatives of the chosen original triangle lifts,
coherent corner by corner before cutting inconsistent shared seams. -/
def flagSideLabels : (FlagSupport G P S).ActualSideLabels (FlagTestRole G P S) (Fin n) where
  representative := flagLiftSide G P S
  endpoint := flagRoleEndpoint G P S
  coherentCorner f i := (flagLiftSide_endpoint_rev G P S f i).trans
    (flagLiftSide_endpoint G P S f (i+1)).symm

def flagMismatchSeams : Set (FlagSupportEdge G P S) :=
  {e | (FlagSupport G P S).degree e ≠ 2 ∨
    ∃ (f g : ↑S) (i j : Fin 3),
      ((FlagSupport G P S).boundary f i).1=e ∧
      ((FlagSupport G P S).boundary g j).1=e ∧
      flagLiftSide G P S f i≠flagLiftSide G P S g j}

theorem flagMismatchSeams_coherent :
    (flagSideLabels G P S).SeamCoherent (flagMismatchSeams G P S) := by
  intro f g i j he hQ
  by_contra hn
  exact hQ (Or.inr ⟨f,g,i,j,rfl,he.symm,hn⟩)

theorem flagMismatchSeams_uncut (e : FlagSupportEdge G P S) (he : e∉flagMismatchSeams G P S) :
    (FlagSupport G P S).degree e=2 := by
  by_contra hn
  exact he (Or.inl hn)

abbrev FlagSeamLab :=
  (flagSideLabels G P S).normalizedActualLabel (flagMismatchSeams G P S)
    ((FlagQX G P).support_every_edge _) (flagMismatchSeams_coherent G P S)

def flagLiftFaceTest (f : FlagQFace G P) : Finset (Fin n) :=
  {(flagFaceLift G P f).a,(flagFaceLift G P f).b,(flagFaceLift G P f).c}

theorem flagLiftFaceTest_inj : Function.Injective (flagLiftFaceTest G P) := by
  intro f g h
  apply originalTriangleTest_injective (FlagQK G P)
  have H := congrArg (fun t : Finset (Fin n) => t.image P.classLabel) h
  exact (by
    simp only [flagLiftFaceTest,image_insert,image_singleton] at H
    rw [(flagFaceLift G P f).aclass,(flagFaceLift G P f).bclass,(flagFaceLift G P f).cclass,
      (flagFaceLift G P g).aclass,(flagFaceLift G P g).bclass,(flagFaceLift G P g).cclass] at H
    exact H)

theorem flag_seam_face_test (f : ↑S) :
    (((FlagSupport G P S).seamCut (flagMismatchSeams G P S)).normalize.faceVertexSet f).image
      (FlagSeamLab G P S)=flagLiftFaceTest G P f.val := by
  rw [(FlagSupport G P S).normalizedActualLabel_face_set (flagSideLabels G P S)
    (flagMismatchSeams G P S) ((FlagQX G P).support_every_edge _) (flagMismatchSeams_coherent G P S) f]
  have H (i : Fin 3) : (flagSideLabels G P S).endpoint ((flagSideLabels G P S).representative f i)
      ((FlagSupport G P S).boundary f i).2=flagLiftCorner G P f.val i :=
    flagLiftSide_endpoint G P S f i
  ext v
  simp only [mem_image,mem_univ,true_and,H,flagLiftFaceTest,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem flagRoleEndpoint_pair (t : FlagTestRole G P S) :
    s(flagRoleEndpoint G P S t false,flagRoleEndpoint G P S t true)=t.val := by
  let a := t.val.out.1
  let b := t.val.out.2
  have h : s(a,b)=t.val := t.val.out_eq
  have h0 := flagRoleEndpoint_mem G P S t false
  have h1 := flagRoleEndpoint_mem G P S t true
  rw [← h,Sym2.toFinset_mk_eq] at h0 h1
  have hn : flagRoleEndpoint G P S t false≠flagRoleEndpoint G P S t true := by
    intro he
    have hx := congrArg P.classLabel he
    rw [flagRoleEndpoint_cls,flagRoleEndpoint_cls] at hx
    exact (FlagSupport G P S).endpoint_ne _ (Subtype.ext hx)
  rw [← h]
  apply Sym2.eq_iff.mpr
  simp only [mem_insert,mem_singleton] at h0 h1
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · exact False.elim (hn (h0.trans h1.symm))
  · exact Or.inl ⟨h0,h1⟩
  · exact Or.inr ⟨h0,h1⟩
  · exact False.elim (hn (h0.trans h1.symm))

theorem flagRole_simple (a b : FlagTestRole G P S)
    (h : (flagRoleEndpoint G P S a false=flagRoleEndpoint G P S b false ∧
      flagRoleEndpoint G P S a true=flagRoleEndpoint G P S b true) ∨
      (flagRoleEndpoint G P S a false=flagRoleEndpoint G P S b true ∧
      flagRoleEndpoint G P S a true=flagRoleEndpoint G P S b false)) : a=b := by
  apply Subtype.ext
  rw [← flagRoleEndpoint_pair G P S a,← flagRoleEndpoint_pair G P S b]
  exact Sym2.eq_iff.mpr h

theorem flag_seam_rep_proj (e : (FlagSupport G P S).SeamSplitEdge (flagMismatchSeams G P S)) :
    flagTestProj G P S ((flagSideLabels G P S).seamActualRep (flagMismatchSeams G P S)
      ((FlagQX G P).support_every_edge _) e)=
      (FlagSupport G P S).seamProjection (flagMismatchSeams G P S) e := by
  cases e with
  | inl e =>
    let he := (FlagQX G P).support_every_edge (↑S : Set (FlagQFace G P))
    let f := Classical.choose (he e.val)
    let i := Classical.choose (Classical.choose_spec (he e.val))
    have H : ((FlagSupport G P S).boundary f i).1=e.val :=
      Classical.choose_spec (Classical.choose_spec (he e.val))
    change flagTestProj G P S (flagLiftSide G P S f i)=e.val
    rw [flagLiftSide_proj,H]
  | inr e =>
    change flagTestProj G P S (flagLiftSide G P S e.val.1 e.val.2)=_
    exact flagLiftSide_proj G P S e.val.1 e.val.2

theorem flag_seam_nonboundary_simple
    (a b : (FlagSupport G P S).SeamSplitEdge (flagMismatchSeams G P S))
    (ha : ((FlagSupport G P S).seamCut (flagMismatchSeams G P S)).degree a≠1)
    (hb : ((FlagSupport G P S).seamCut (flagMismatchSeams G P S)).degree b≠1)
    (hpar : ((FlagSupport G P S).seamCut (flagMismatchSeams G P S)).normalize.ParallelEndpoints a b) :
    a=b := by
  have hrep := (flagSideLabels G P S).parallel_actualRep_same (flagMismatchSeams G P S)
    ((FlagQX G P).support_every_edge _) (flagMismatchSeams_coherent G P S)
    (flagRole_simple G P S) a b hpar
  have hproj : (FlagSupport G P S).seamProjection (flagMismatchSeams G P S) a =
      (FlagSupport G P S).seamProjection (flagMismatchSeams G P S) b := by
    rw [← flag_seam_rep_proj G P S a,← flag_seam_rep_proj G P S b,hrep]
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext hproj)
    | inr b => exact (hb ((FlagSupport G P S).seamCut_copy_degree (flagMismatchSeams G P S) b)).elim
  | inr a => exact (ha ((FlagSupport G P S).seamCut_copy_degree (flagMismatchSeams G P S) a)).elim

/-- Every distinct mismatched degree-two seam costs a distinct extra actual
original edge test. The chosen representative is never charged. -/
theorem flag_seam_mismatch_charge :
    Nat.card ((FlagSupport G P S).ExtraSeams (flagMismatchSeams G P S)) ≤
      (flagActualTests G P S).card-Nat.card (FlagSupportEdge G P S) := by
  let E := (FlagSupport G P S).ExtraSeams (flagMismatchSeams G P S)
  have H (e : E) : ∃ t : FlagNonRep G P S,flagTestProj G P S t.val=e.val := by
    obtain ⟨hq,hd⟩ := e.property
    rcases hq with hn|⟨f,g,i,j,hf,hg,hne⟩
    · exact (hn hd).elim
    · have hf' := (flagLiftSide_proj G P S f i).trans hf
      have hg' := (flagLiftSide_proj G P S g j).trans hg
      by_cases h : flagLiftSide G P S f i=flagTestRep G P S (flagTestProj G P S (flagLiftSide G P S f i))
      · have hg'' : flagLiftSide G P S g j≠flagTestRep G P S (flagTestProj G P S (flagLiftSide G P S g j)) := by
          intro hh
          apply hne
          rw [hf'] at h
          rw [hg'] at hh
          exact h.trans hh.symm
        exact ⟨⟨_,hg''⟩,hg'⟩
      · exact ⟨⟨_,h⟩,hf'⟩
  choose t ht using H
  have hinj : Function.Injective t := fun a b h => Subtype.ext
    ((ht a).symm.trans ((congrArg (fun t : FlagNonRep G P S => flagTestProj G P S t.val) h).trans (ht b)))
  have H' := Nat.card_le_card_of_injective t hinj
  rwa [flagNonRep_card] at H'

end RandomThresholds
