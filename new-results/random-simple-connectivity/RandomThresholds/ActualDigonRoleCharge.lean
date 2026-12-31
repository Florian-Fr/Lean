import RandomThresholds.ActualDigonRoleGraph
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds.TriComplex
variable {V E F C : Type} (X : TriComplex V E F) (cls : V → C) [LinearOrder C]
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (S : Set (X.Trigon cls))
abbrev DigonPure := (X.digonQuotient cls).supportComplex S
abbrev DigonPureEdge := (X.digonQuotient cls).SupportEdge S
def foldedSupportEdges : Set (X.FoldedEdge cls) := Set.range (fun e : X.DigonPureEdge cls S => e.val)

variable (D : Finset (X.DigonTest cls))
variable (hD : ∀ g∈D,g∈X.testsAbove cls (X.foldedSupportEdges cls S))

def supportRoleRep (e : X.DigonPureEdge cls S) : X.rolesAbove cls (X.foldedSupportEdges cls S) :=
  let a := Classical.choose (Quotient.exists_rep e.val)
  ⟨a,⟨e,(Classical.choose_spec (Quotient.exists_rep e.val)).symm⟩⟩

theorem supportRoleRep_fold (e : X.DigonPureEdge cls S) :
    X.foldEdge cls (X.supportRoleRep cls S e).val=e.val :=
  Classical.choose_spec (Quotient.exists_rep e.val)

abbrev OriginalRoleGraph := X.digonRoleGraph cls (X.foldedSupportEdges cls S) D hD

def supportRoleValue (d : Dart (X.DigonPureEdge cls S)) :
    (X.OriginalRoleGraph cls S D hD).GraphClass :=
  (X.OriginalRoleGraph cls S D hD).graphClass
    ⟨X.crossEndpoint cls (X.supportRoleRep cls S d.1).val d.2,
      ⟨(X.supportRoleRep cls S d.1,d.2),rfl⟩⟩

variable {κ : Type} (a : κ → X.testsAbove cls (X.foldedSupportEdges cls S))
variable (ha : ∀ k,(a k).val∈D)
variable (hf : ∀ u v : X.rolesAbove cls (X.foldedSupportEdges cls S),
      ((X.relevantDigonTestGraph cls (X.rolesAbove cls (X.foldedSupportEdges cls S))
      (X.testsAbove cls (X.foldedSupportEdges cls S))
      (X.testsAbove_endpoints cls (X.foldedSupportEdges cls S))).graphSelect a).graphSetoid.r u v ↔
      X.foldEdge cls u.val=X.foldEdge cls v.val)

include a ha hf
theorem supportRoleValue_eq (e : X.DigonPureEdge cls S) (b : Bool)
    (u : X.rolesAbove cls (X.foldedSupportEdges cls S))
    (hu : X.foldEdge cls u.val=e.val) :
    X.supportRoleValue cls S D hD (e,b) =
      (X.OriginalRoleGraph cls S D hD).graphClass
        ⟨X.crossEndpoint cls u.val b,⟨(u,b),rfl⟩⟩ := by
  have H := X.digonRoleMap_folded_eq cls (X.foldedSupportEdges cls S) D hD a ha hf
    (X.supportRoleRep cls S e) u ((X.supportRoleRep_fold cls S e).trans hu.symm) b
  have h1 : X.crossEndpoint cls (X.supportRoleRep cls S e).val b∈X.roleLabels cls (X.foldedSupportEdges cls S) :=
    ⟨(X.supportRoleRep cls S e,b),rfl⟩
  have h2 : X.crossEndpoint cls u.val b∈X.roleLabels cls (X.foldedSupportEdges cls S) :=
    ⟨(u,b),rfl⟩
  simp only [digonRoleMap,dite_eq_left h1,dite_eq_left h2,Option.some.injEq] at H
  exact H

theorem supportRoleValue_trigon (f : S) (i : Fin 3) :
    X.supportRoleValue cls S D hD ((X.DigonPure cls S).boundary f i) =
      (X.OriginalRoleGraph cls S D hD).graphClass
        ⟨X.start (X.boundary f.val.val i),by
          let u := X.crossOfDart cls (X.boundary f.val.val i) (X.trigon_cross cls f.val i)
          have h : X.foldEdge cls u∈X.foldedSupportEdges cls S :=
            ⟨((X.DigonPure cls S).boundary f i).1,rfl⟩
          exact ⟨(⟨u,h⟩,(X.DigonPure cls S).boundary f i |>.2),X.crossEndpoint_foldDart cls _ (X.trigon_cross cls f.val i)⟩⟩ := by
  let u := X.crossOfDart cls (X.boundary f.val.val i) (X.trigon_cross cls f.val i)
  let d := (X.DigonPure cls S).boundary f i
  let U : X.rolesAbove cls (X.foldedSupportEdges cls S) := ⟨u,⟨d.1,rfl⟩⟩
  have H := X.supportRoleValue_eq cls S D hD a ha hf d.1 d.2 U rfl
  exact H.trans (congrArg (X.OriginalRoleGraph cls S D hD).graphClass
    (Subtype.ext (X.crossEndpoint_foldDart cls _ (X.trigon_cross cls f.val i))))

theorem supportRoleValue_trigon_rev (f : S) (i : Fin 3) :
    X.supportRoleValue cls S D hD ((X.DigonPure cls S).boundary f i).rev =
      X.supportRoleValue cls S D hD ((X.DigonPure cls S).boundary f (i+1)) := by
  let d := (X.DigonPure cls S).boundary f i
  let u := X.crossOfDart cls (X.boundary f.val.val i) (X.trigon_cross cls f.val i)
  let U : X.rolesAbove cls (X.foldedSupportEdges cls S) := ⟨u,⟨d.1,rfl⟩⟩
  have H := X.supportRoleValue_eq cls S D hD a ha hf d.1 (!d.2) U rfl
  have hr : cls (X.start (X.boundary f.val.val i).rev)≠cls (X.finish (X.boundary f.val.val i).rev) := by
    rw [X.start_rev,X.finish_rev]; exact (X.trigon_cross cls f.val i).symm
  have he := X.crossEndpoint_foldDart cls (X.boundary f.val.val i).rev hr
  have hu : X.crossOfDart cls (X.boundary f.val.val i).rev hr=u := by apply Subtype.ext; rfl
  rw [hu,X.foldDart_rev cls _ (X.trigon_cross cls f.val i) hr] at he
  have H' := X.supportRoleValue_trigon cls S D hD a ha hf f (i+1)
  have he' : X.crossEndpoint cls U.val (!d.2)=X.start (X.boundary f.val.val (i+1)) :=
    he.trans (X.cyclic f.val.val i)
  exact H.trans ((congrArg (X.OriginalRoleGraph cls S D hD).graphClass (Subtype.ext he')).trans H'.symm)

/-- Quotient vertex-link normalization maps onto the actual-label graph
components, because a shared trigon corner has the same original label. -/
def normalizedRoleClass : (X.DigonPure cls S).NormalVertex →
    (X.OriginalRoleGraph cls S D hD).GraphClass :=
  Quotient.lift (X.supportRoleValue cls S D hD) (by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨f,i,rfl,rfl⟩ := h
      exact X.supportRoleValue_trigon_rev cls S D hD a ha hf f i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem normalizedRoleClass_surjective :
    Function.Surjective (X.normalizedRoleClass cls S D hD a ha hf) := by
  intro g
  obtain ⟨v,rfl⟩ := Quotient.exists_rep g
  obtain ⟨⟨u,b⟩,hu⟩ := v.property
  obtain ⟨e,he⟩ := u.property
  refine ⟨(X.DigonPure cls S).normalEndpoint e b,?_⟩
  change X.supportRoleValue cls S D hD (e,b)=_
  exact (X.supportRoleValue_eq cls S D hD a ha hf e b u he.symm).trans
    (congrArg (X.OriginalRoleGraph cls S D hD).graphClass (Subtype.ext hu))

include hD
/-- Exact role incidence charge W ≤ k+h. Each selected genuine digon test
contributes one edge in the actual original-label graph, and each of its
components is represented by a normalized vertex. -/
theorem original_role_charge :
    Nat.card (X.roleLabels cls (X.foldedSupportEdges cls S)) ≤
      Nat.card (X.DigonPure cls S).NormalVertex+D.card := by
  let G := X.OriginalRoleGraph cls S D hD
  letI : Fintype (X.roleLabels cls (X.foldedSupportEdges cls S)) := Fintype.ofFinite _
  letI : Fintype G.GraphClass := Fintype.ofSurjective (Quotient.mk G.graphSetoid) Quotient.mk_surjective
  have H := G.graphRank_nonnegative
  letI : Finite (X.FoldedEdge cls) := by unfold FoldedEdge; infer_instance
  letI : Finite (X.DigonPure cls S).NormalVertex := by unfold NormalVertex; infer_instance
  have hc := Nat.card_le_card_of_surjective _ (X.normalizedRoleClass_surjective cls S D hD a ha hf)
  change Nat.card G.GraphClass ≤ Nat.card (X.DigonPure cls S).NormalVertex at hc
  unfold graphRank at H
  simp only [← Nat.card_eq_fintype_card] at H
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at H
  omega

end RandomThresholds.TriComplex
