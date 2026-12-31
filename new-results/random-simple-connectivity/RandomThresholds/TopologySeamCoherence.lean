import RandomThresholds.TopologyMismatchCount

/-! Once all representative mismatches are cut, every normalized sheet
vertex and edge has a coherent actual original label. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype F]

/-- Every face side has its actual original edge representative, and
these representatives meet at the actual original triangle corners.
Representatives are oriented by the edge direction in the quotient,
not by choices of label order in the normalized sheet. -/
structure ActualSideLabels (A B : Type) where
  representative : F → Fin 3 → A
  endpoint : A → Bool → B
  coherentCorner : ∀ f i,
    endpoint (representative f i) (!(X.boundary f i).2) =
    endpoint (representative f (i+1)) (X.boundary f (i+1)).2

namespace ActualSideLabels
variable {X} {A B : Type} (L : X.ActualSideLabels A B) (Q : Set E)

/-- Every genuine uncut edge has one common actual representative for
all its face incidences; cuts may carry independent representatives. -/
def SeamCoherent : Prop :=
  ∀ (f g : F) (i j : Fin 3), (X.boundary f i).1 = (X.boundary g j).1 →
    (X.boundary f i).1 ∉ Q → L.representative f i = L.representative g j

noncomputable def seamActualRep
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    X.SeamSplitEdge Q → A
  | .inl e =>
    let f := Classical.choose (he e.1)
    let i := Classical.choose (Classical.choose_spec (he e.1))
    L.representative f i
  | .inr s => L.representative s.1.1 s.1.2

/-- The actual representative attached to every split side is exactly
the one from its originating triangular face. -/
theorem seamActualRep_side
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) (hc : L.SeamCoherent Q)
    (f : F) (i : Fin 3) :
    L.seamActualRep Q he (X.seamSide Q f i) = L.representative f i := by
  classical
  unfold seamSide
  split
  · rename_i hi
    unfold seamActualRep
    apply hc
    · exact Classical.choose_spec (Classical.choose_spec (he (X.boundary f i).1))
    · rw [Classical.choose_spec (Classical.choose_spec (he (X.boundary f i).1))]
      exact hi
  · rfl

noncomputable def actualGermLabel
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (d : Dart (X.SeamSplitEdge Q)) : B :=
  L.endpoint (L.seamActualRep Q he d.1) d.2

/-- Actual endpoint labels agree along every genuine normalized link
adjacency after removing all mismatches. -/
theorem actualGermLabel_adj
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) (hc : L.SeamCoherent Q)
    {d e : Dart (X.SeamSplitEdge Q)} (h : (X.seamCut Q).linkAdj d e) :
    L.actualGermLabel Q he d = L.actualGermLabel Q he e := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  change L.endpoint (L.seamActualRep Q he (X.seamSide Q f i)) (!(X.boundary f i).2) =
    L.endpoint (L.seamActualRep Q he (X.seamSide Q f (i+1))) (X.boundary f (i+1)).2
  rw [L.seamActualRep_side Q he hc,L.seamActualRep_side Q he hc]
  exact L.coherentCorner f i

/-- Actual original endpoint labeling of normalized sheet vertices is
well-defined from genuine triangle side representatives. -/
noncomputable def normalizedActualLabel
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) (hc : L.SeamCoherent Q) :
    (X.seamCut Q).NormalVertex → B :=
  Quotient.lift (L.actualGermLabel Q he) (by
    intro a b h
    induction h with
    | rel a b h => exact L.actualGermLabel_adj Q he hc h
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem normalizedActualLabel_endpoint
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) (hc : L.SeamCoherent Q)
    (e : X.SeamSplitEdge Q) (s : Bool) :
    L.normalizedActualLabel Q he hc ((X.seamCut Q).normalEndpoint e s) =
      L.endpoint (L.seamActualRep Q he e) s := rfl

/-- If actual original edges are uniquely determined by their unordered
endpoints, any parallel normalized sheet edges have the same actual
edge representative. This is the key simplicity repair bound. -/
theorem parallel_actualRep_same
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) (hc : L.SeamCoherent Q)
    (hSimple : ∀ a b : A, (L.endpoint a false = L.endpoint b false ∧ L.endpoint a true = L.endpoint b true) ∨
      (L.endpoint a false = L.endpoint b true ∧ L.endpoint a true = L.endpoint b false) → a = b)
    (a b : X.SeamSplitEdge Q)
    (hpar : (((X.seamCut Q).normalEndpoint a false = (X.seamCut Q).normalEndpoint b false) ∧
      ((X.seamCut Q).normalEndpoint a true = (X.seamCut Q).normalEndpoint b true)) ∨
      (((X.seamCut Q).normalEndpoint a false = (X.seamCut Q).normalEndpoint b true) ∧
      ((X.seamCut Q).normalEndpoint a true = (X.seamCut Q).normalEndpoint b false))) :
    L.seamActualRep Q he a = L.seamActualRep Q he b := by
  apply hSimple
  rcases hpar with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨congrArg (L.normalizedActualLabel Q he hc) h1,
      congrArg (L.normalizedActualLabel Q he hc) h2⟩
  · exact Or.inr ⟨congrArg (L.normalizedActualLabel Q he hc) h1,
      congrArg (L.normalizedActualLabel Q he hc) h2⟩

end ActualSideLabels

section FoldedActualLabels
variable {C : Type} (cls : V → C) [LinearOrder C]

/-- Orient each original crossing edge by the same ordered class pair
as the faithful folded-edge direction, retaining its actual endpoints. -/
def crossingActualEndpoint (a : X.CrossEdge cls) (s : Bool) : V :=
  if cls (X.endpoint a.1 false) < cls (X.endpoint a.1 true) then X.endpoint a.1 s
  else X.endpoint a.1 (!s)

theorem crossingActualEndpoint_start (d : Dart E)
    (hd : cls (X.start d) ≠ cls (X.finish d)) :
    X.crossingActualEndpoint cls (X.crossOfDart cls d hd) (X.foldDart cls d hd).2 = X.start d := by
  rcases d with ⟨e,s⟩
  cases s
  · change cls (X.endpoint e false) ≠ cls (X.endpoint e true) at hd
    change X.crossingActualEndpoint cls _ _ = X.endpoint e false
    rcases lt_or_gt_of_ne hd with h|h
    · simp [crossingActualEndpoint,crossOfDart,foldDart,start,finish,Dart.rev,h]
    · have h' : ¬ cls (X.endpoint e false) < cls (X.endpoint e true) := not_lt_of_ge h.le
      simp [crossingActualEndpoint,crossOfDart,foldDart,start,finish,Dart.rev,h']
  · change cls (X.endpoint e true) ≠ cls (X.endpoint e false) at hd
    change X.crossingActualEndpoint cls _ _ = X.endpoint e true
    rcases lt_or_gt_of_ne hd with h|h
    · have h' : ¬ cls (X.endpoint e false) < cls (X.endpoint e true) := not_lt_of_ge h.le
      simp [crossingActualEndpoint,crossOfDart,foldDart,start,finish,Dart.rev,h,h']
    · have h' : ¬ cls (X.endpoint e true) < cls (X.endpoint e false) := not_lt_of_ge h.le
      simp [crossingActualEndpoint,crossOfDart,foldDart,start,finish,Dart.rev,h,h']

theorem crossingActualEndpoint_finish (d : Dart E)
    (hd : cls (X.start d) ≠ cls (X.finish d)) :
    X.crossingActualEndpoint cls (X.crossOfDart cls d hd) (!(X.foldDart cls d hd).2) = X.finish d := by
  have hr : cls (X.start d.rev) ≠ cls (X.finish d.rev) := by
    rw [X.start_rev,X.finish_rev]; exact hd.symm
  have h := X.crossingActualEndpoint_start cls d.rev hr
  rw [X.foldDart_rev cls d hd hr,X.start_rev] at h
  exact h

/-- Genuine side-label data for every three-class face in the actual
digon-folded quotient. It is supplied automatically by the original
face labels, not an abstract compatibility assumption. -/
def faithfulActualSideLabels : (X.digonQuotient cls).ActualSideLabels (X.CrossEdge cls) V where
  representative f i := X.crossOfDart cls (X.boundary f.1 i) (X.trigon_cross cls f i)
  endpoint := X.crossingActualEndpoint cls
  coherentCorner f i := by
    change X.crossingActualEndpoint cls _ (!(X.trigonBoundary cls f i).2) =
      X.crossingActualEndpoint cls _ (X.trigonBoundary cls f (i+1)).2
    unfold trigonBoundary
    rw [X.crossingActualEndpoint_finish,X.crossingActualEndpoint_start]
    exact X.cyclic f.1 i

/-- The folded original edge associated to each original side
representative is literally the edge in its quotient triangular face. -/
theorem faithfulActualSideLabels_projection (f : X.Trigon cls) (i : Fin 3) :
    X.foldEdge cls ((X.faithfulActualSideLabels cls).representative f i) =
      ((X.digonQuotient cls).boundary f i).1 := rfl

/-- Restrict genuine actual side labels to any chosen quotient
sub-support. Its actual edges and faces are preserved. -/
def faithfulSupportActualSideLabels (P : Set (X.Trigon cls)) :
    ((X.digonQuotient cls).supportComplex P).ActualSideLabels (X.CrossEdge cls) V where
  representative f i := (X.faithfulActualSideLabels cls).representative f.1 i
  endpoint := X.crossingActualEndpoint cls
  coherentCorner f i := (X.faithfulActualSideLabels cls).coherentCorner f.1 i

/-- The exact seam set consisting of all original branch/free edges and
every mismatch of actual original representatives. -/
def faithfulMismatchSeams (P : Set (X.Trigon cls)) [Fintype P] :
    Set ((X.digonQuotient cls).SupportEdge P) :=
  {e | ((X.digonQuotient cls).supportComplex P).degree e ≠ 2 ∨
    ∃ (f g : P) (i j : Fin 3),
      (((X.digonQuotient cls).supportComplex P).boundary f i).1 = e ∧
      (((X.digonQuotient cls).supportComplex P).boundary g j).1 = e ∧
      (X.faithfulSupportActualSideLabels cls P).representative f i ≠
        (X.faithfulSupportActualSideLabels cls P).representative g j}

theorem faithfulMismatchSeams_uncut_degree (P : Set (X.Trigon cls)) [Fintype P]
    (e : (X.digonQuotient cls).SupportEdge P) (h : e ∉ X.faithfulMismatchSeams cls P) :
    ((X.digonQuotient cls).supportComplex P).degree e = 2 := by
  by_contra hn
  exact h (Or.inl hn)

theorem faithfulMismatchSeams_coherent (P : Set (X.Trigon cls)) [Fintype P] :
    (X.faithfulSupportActualSideLabels cls P).SeamCoherent (X.faithfulMismatchSeams cls P) := by
  intro f g i j he hQ
  by_contra hn
  exact hQ (Or.inr ⟨f,g,i,j,rfl,he.symm,hn⟩)

/-- The exact actual degree-two mismatches of the selected quotient
support inject into the chosen digon witness tests. Thus the extra
seam count really is charged by h original independent test labels. -/
theorem faithful_support_mismatch_charge [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (P : Set (X.Trigon cls)) [Fintype P]
    (A : Set (X.CrossEdge cls)) (D : Set (X.DigonTest cls))
    (hA : ∀ f ∈ D, X.digonTestFirst cls f ∈ A ∧ X.digonTestSecond cls f ∈ A)
    {κ : Type} [Fintype κ] (a : κ → D)
    (hfaithful : ∀ u v : A, ((X.relevantDigonTestGraph cls A D hA).graphSelect a).graphSetoid.r u v ↔
      X.foldEdge cls u.1 = X.foldEdge cls v.1)
    (hrep : ∀ (f : P) i, (X.faithfulSupportActualSideLabels cls P).representative f i ∈ A) :
    Nat.card (((X.digonQuotient cls).supportComplex P).ExtraSeams (X.faithfulMismatchSeams cls P)) ≤ Nat.card κ := by
  classical
  let Z := (X.digonQuotient cls).supportComplex P
  let Q := X.faithfulMismatchSeams cls P
  let L := X.faithfulSupportActualSideLabels cls P
  let M := Z.ExtraSeams Q
  let G := (X.relevantDigonTestGraph cls A D hA).graphSelect a
  have ht (u v : A) (hn : u ≠ v) (hf : X.foldEdge cls u.1 = X.foldEdge cls v.1) :
      ∃ k : κ, X.foldEdge cls (X.digonTestFirst cls (a k).1) = X.foldEdge cls u.1 := by
    by_contra Hn
    have H {s t : A} (hr : G.graphSetoid.r s t) :
        X.foldEdge cls s.1 = X.foldEdge cls u.1 → s = t := by
      induction hr with
      | rel s t h =>
        intro hs
        obtain ⟨k,hk,hl⟩ := h
        have hk' : X.digonTestFirst cls (a k).1 = s.1 := congrArg Subtype.val hk
        exact (Hn ⟨k,(congrArg (X.foldEdge cls) hk').trans hs⟩).elim
      | refl s => intro _; rfl
      | symm s t h ih =>
        intro hs
        exact (ih (((hfaithful s t).mp h).trans hs)).symm
      | trans s t w h1 h2 ih₁ ih₂ =>
        intro hs
        have H := ih₁ hs
        exact H.trans (ih₂ (H ▸ hs))
    exact hn (H ((hfaithful u v).mpr hf) rfl)
  have hcharge (e : M) : ∃ k : κ, X.foldEdge cls (X.digonTestFirst cls (a k).1) = e.1.1 := by
    rcases e.2.1 with hd | ⟨f,g,i,j,hf,hg,hn⟩
    · exact (hd e.2.2).elim
    · let u : A := ⟨L.representative f i,hrep f i⟩
      let v : A := ⟨L.representative g j,hrep g j⟩
      have hu : X.foldEdge cls u.1 = e.1.1 := by
        have H := congrArg Subtype.val hf
        exact H
      have hv : X.foldEdge cls v.1 = e.1.1 := by
        have H := congrArg Subtype.val hg
        exact H
      obtain ⟨k,hk⟩ := ht u v (fun H => hn (congrArg Subtype.val H)) (hu.trans hv.symm)
      exact ⟨k,hk.trans hu⟩
  choose f hf using hcharge
  exact Nat.card_le_card_of_injective f (fun b c hbc => Subtype.ext (Subtype.ext
    ((hf b).symm.trans ((congrArg (fun k => X.foldEdge cls (X.digonTestFirst cls (a k).1)) hbc).trans (hf c)))))

variable [Fintype C] [Fintype E] [DecidableEq E] [DecidableEq F]
noncomputable local instance : Fintype (X.CrossEdge cls) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.FoldedEdge cls) := by
  classical
  exact Fintype.ofSurjective (X.foldEdge cls) Quotient.mk_surjective
noncomputable local instance : Fintype (X.Trigon cls) := Fintype.ofFinite _
noncomputable local instance : DecidableEq (X.FoldedEdge cls) := Classical.decEq _
/-- The actual representative selected for a cut-sheet edge still
projects to its literal original folded edge, including extra copies. -/
theorem faithful_seam_rep_projection (P : Set (X.Trigon cls)) [Fintype P]
    (Q : Set ((X.digonQuotient cls).SupportEdge P))
    (e : ((X.digonQuotient cls).supportComplex P).SeamSplitEdge Q) :
    X.foldEdge cls ((X.faithfulSupportActualSideLabels cls P).seamActualRep Q
      ((X.digonQuotient cls).support_every_edge P) e) =
      (((X.digonQuotient cls).supportComplex P).seamProjection Q e).1 := by
  classical
  let Z := (X.digonQuotient cls).supportComplex P
  let L := X.faithfulSupportActualSideLabels cls P
  let he := (X.digonQuotient cls).support_every_edge P
  cases e with
  | inl e =>
    let f := Classical.choose (he e.1)
    let i := Classical.choose (Classical.choose_spec (he e.1))
    have H : (Z.boundary f i).1 = e.1 :=
      Classical.choose_spec (Classical.choose_spec (he e.1))
    change X.foldEdge cls (L.representative f i) = e.1.1
    exact congrArg Subtype.val H
  | inr s => rfl

/-- Distinct parallel sheet edges can only be among the cut side
copies, provided original edge labels are simple. No original
unmodified edge needs subdivision. -/
theorem faithful_parallel_edges_are_cut (P : Set (X.Trigon cls)) [Fintype P]
    (Q : Set ((X.digonQuotient cls).SupportEdge P))
    (hc : (X.faithfulSupportActualSideLabels cls P).SeamCoherent Q)
    (hSimple : ∀ a b : X.CrossEdge cls,
      (X.crossingActualEndpoint cls a false = X.crossingActualEndpoint cls b false ∧
       X.crossingActualEndpoint cls a true = X.crossingActualEndpoint cls b true) ∨
      (X.crossingActualEndpoint cls a false = X.crossingActualEndpoint cls b true ∧
       X.crossingActualEndpoint cls a true = X.crossingActualEndpoint cls b false) → a = b)
    (a b : ((X.digonQuotient cls).supportComplex P).SeamSplitEdge Q) (hn : a ≠ b)
    (hpar : (let N := ((X.digonQuotient cls).supportComplex P).seamCut Q
      (N.normalEndpoint a false = N.normalEndpoint b false ∧
        N.normalEndpoint a true = N.normalEndpoint b true) ∨
      (N.normalEndpoint a false = N.normalEndpoint b true ∧
        N.normalEndpoint a true = N.normalEndpoint b false))) :
    ∃ (s t : ((X.digonQuotient cls).supportComplex P).SeamSideCopy Q), a = .inr s ∧ b = .inr t := by
  classical
  let Z := (X.digonQuotient cls).supportComplex P
  let L := X.faithfulSupportActualSideLabels cls P
  let he := (X.digonQuotient cls).support_every_edge P
  have hrep := L.parallel_actualRep_same Q he hc hSimple a b hpar
  have hproj : Z.seamProjection Q a = Z.seamProjection Q b := by
    apply Subtype.ext
    rw [← X.faithful_seam_rep_projection cls P Q a,← X.faithful_seam_rep_projection cls P Q b,hrep]
  cases a with
  | inl a =>
    cases b with
    | inl b => exact (hn (congrArg Sum.inl (Subtype.ext hproj))).elim
    | inr b =>
      have ha : a.1 ∉ Q := a.2
      have hb : Z.seamProjection Q (.inr b) ∈ Q := b.2
      change a.1 = Z.seamProjection Q (.inr b) at hproj
      exact (ha (hproj.symm ▸ hb)).elim
  | inr a =>
    cases b with
    | inl b =>
      have hb : b.1 ∉ Q := b.2
      have ha : Z.seamProjection Q (.inr a) ∈ Q := a.2
      change Z.seamProjection Q (.inr a) = b.1 at hproj
      exact (hb (hproj ▸ ha)).elim
    | inr b => exact ⟨a,b,rfl,rfl⟩

end FoldedActualLabels
end TriComplex
end RandomThresholds
