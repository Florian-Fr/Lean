import RandomThresholds.TopologyBranchCut
import RandomThresholds.TopologyFiberTrees
import RandomThresholds.TopologySignedCell

/-! A genuine triangular mapping-cylinder assembly of the normalized
branch-cut sheets and the original branch graph. Uncut degree-two edges
appear only in their sheet, while each branch incidence is attached by
its own two-triangle cylinder. Original vertices are connected by stars
to their normalized copies. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype F]

abbrev BranchEdge := {e : E // X.degree e ≠ 2}

def CutSide.original (q : X.CutSide) : X.BranchEdge :=
  ⟨(X.boundary q.1.1 q.1.2).1,q.2⟩

abbrev AssemblyVertex := V ⊕ X.branchCut.NormalVertex

inductive AssemblyEdge (N S B Q : Type*) where
  | sheet : S → AssemblyEdge N S B Q
  | connector : N → AssemblyEdge N S B Q
  | branch : B → AssemblyEdge N S B Q
  | diagonal : Q → AssemblyEdge N S B Q
  deriving DecidableEq

abbrev AEdge := AssemblyEdge X.branchCut.NormalVertex X.SplitEdge X.BranchEdge X.CutSide
abbrev AFace := F ⊕ (X.CutSide × Bool)

noncomputable def assemblyVertexProjection : X.AssemblyVertex → V
  | .inl v => v
  | .inr n => X.branchCut.normalProjection n

noncomputable def assemblyEndpoint : X.AEdge → Bool → X.AssemblyVertex
  | .sheet e, b => .inr (X.branchCut.normalize.endpoint e b)
  | .connector n, false => .inl (X.branchCut.normalProjection n)
  | .connector n, true => .inr n
  | .branch e, b => .inl (X.endpoint e.1 b)
  | .diagonal q, false => .inl (X.endpoint (CutSide.original X q).1 false)
  | .diagonal q, true => .inr (X.branchCut.normalize.endpoint (.inr q) true)

theorem assemblyEndpoint_ne (e : X.AEdge) :
    X.assemblyEndpoint e false ≠ X.assemblyEndpoint e true := by
  cases e with
  | sheet e => exact fun h => X.branchCut.normalize.endpoint_ne e (Sum.inr.inj h)
  | connector n => simp [assemblyEndpoint]
  | branch e => exact fun h => X.endpoint_ne e.1 (Sum.inl.inj h)
  | diagonal q => simp [assemblyEndpoint]

/-- The two triangles in a branch attachment cylinder. -/
noncomputable def tubeBoundary (q : X.CutSide) (b : Bool) (i : Fin 3) : Dart X.AEdge :=
  match b with
  | false =>
    Fin.cases (.branch (CutSide.original X q),false) (fun j =>
      Fin.cases (.connector (X.branchCut.normalize.endpoint (.inr q) true),false)
        (fun _ => (.diagonal q,true)) j) i
  | true =>
    Fin.cases (.diagonal q,false) (fun j =>
      Fin.cases (.sheet (.inr q),true)
        (fun _ => (.connector (X.branchCut.normalize.endpoint (.inr q) false),true)) j) i

noncomputable def assemblyBoundary : X.AFace → Fin 3 → Dart X.AEdge
  | .inl f, i => (.sheet (X.branchCut.normalize.boundary f i).1,(X.branchCut.normalize.boundary f i).2)
  | .inr (q,b), i => X.tubeBoundary q b i

theorem assembly_cyclic (f : X.AFace) (i : Fin 3) :
    X.assemblyEndpoint (X.assemblyBoundary f i).1 (!(X.assemblyBoundary f i).2) =
      X.assemblyEndpoint (X.assemblyBoundary f (i+1)).1 (X.assemblyBoundary f (i+1)).2 := by
  rcases f with f | ⟨q,b⟩
  · exact congrArg Sum.inr (X.branchCut.normalize.cyclic f i)
  · cases b <;> fin_cases i <;> rfl

theorem assembly_edge_inj (f : X.AFace) :
    Function.Injective (fun i => (X.assemblyBoundary f i).1) := by
  rcases f with f | ⟨q,b⟩
  · intro i j h
    exact X.branchCut.normalize.edge_inj f (AssemblyEdge.sheet.inj h)
  · intro i j h
    cases b <;> fin_cases i <;> fin_cases j <;>
      first | rfl | cases h

theorem assembly_corner_inj (f : X.AFace) :
    Function.Injective (fun i => X.assemblyEndpoint (X.assemblyBoundary f i).1
      (X.assemblyBoundary f i).2) := by
  rcases f with f | ⟨q,b⟩
  · intro i j h
    exact X.branchCut.normalize.corner_inj f (Sum.inr.inj h)
  · intro i j h
    cases b <;> fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; exact X.endpoint_ne (CutSide.original X q).1 (Sum.inl.inj h)) |
      (exfalso; exact X.endpoint_ne (CutSide.original X q).1 (Sum.inl.inj h.symm)) |
      (exfalso; exact X.branchCut.normalize.endpoint_ne (.inr q) (Sum.inr.inj h)) |
      (exfalso; exact X.branchCut.normalize.endpoint_ne (.inr q) (Sum.inr.inj h.symm)) |
      cases h

/-- Actual graph-of-spaces assembly. Each original branch edge is a graph
edge, with one cylinder per originating actual side of a sheet. -/
noncomputable def assembly : TriComplex X.AssemblyVertex X.AEdge X.AFace where
  endpoint := X.assemblyEndpoint
  endpoint_ne := X.assemblyEndpoint_ne
  boundary := X.assemblyBoundary
  cyclic := X.assembly_cyclic
  edge_inj := X.assembly_edge_inj
  corner_inj := X.assembly_corner_inj

/-- Exactly the connector edges are internal to projected original
vertex fibers. -/
theorem assembly_internal_iff (d : Dart X.AEdge) :
    X.assemblyVertexProjection (X.assembly.start d) =
      X.assemblyVertexProjection (X.assembly.finish d) ↔
      ∃ n, d.1 = .connector n := by
  rcases d with ⟨e,b⟩
  cases e with
  | sheet e =>
    cases b <;> simp [assembly,start,finish,Dart.rev,assemblyEndpoint,assemblyVertexProjection]
    · exact X.branchCut.endpoint_ne e
    · exact (X.branchCut.endpoint_ne e).symm
  | connector n => cases b <;> simp [assembly,start,finish,Dart.rev,assemblyEndpoint,assemblyVertexProjection]
  | branch e =>
    cases b <;> simp [assembly,start,finish,Dart.rev,assemblyEndpoint,assemblyVertexProjection]
    · exact X.endpoint_ne e.1
    · exact (X.endpoint_ne e.1).symm
  | diagonal q =>
    cases b <;> simp [assembly,start,finish,Dart.rev,assemblyEndpoint,assemblyVertexProjection,CutSide.original]
    · exact X.endpoint_ne (X.boundary q.1.1 q.1.2).1
    · exact (X.endpoint_ne (X.boundary q.1.1 q.1.2).1).symm


/-- Every original vertex fiber is a genuine connector star. -/
noncomputable def assemblyLeg (v : X.AssemblyVertex) :
    X.assembly.WordClass (.inl (X.assemblyVertexProjection v)) v :=
  match v with
  | .inl a => WordClass.id (X:=X.assembly) (.inl a)
  | .inr n => WordClass.ofDart (X := X.assembly) (.connector n,false)

variable [LinearOrder V]

noncomputable def assemblyFiberPaths : X.assembly.FiberPathSystem X.assemblyVertexProjection where
  rep := Sum.inl
  rep_cls _ := rfl
  leg := X.assemblyLeg
  coherent d h := by
    obtain ⟨n,hn⟩ := (X.assembly_internal_iff d).mp h
    rcases d with ⟨e,b⟩
    change e = .connector n at hn
    subst e
    cases b
    · apply heq_of_eq
      exact WordClass.id_comp _
    · apply heq_of_eq
      change (WordClass.ofDart (X := X.assembly) (.connector n,false)).comp
        (WordClass.ofDart (X := X.assembly) (.connector n,true)) = _
      exact WordClass.comp_inv _

theorem assembly_legWalk (v : X.AssemblyVertex) :
    ∃ w : List (Dart X.AEdge),
      X.assembly.Walk (.inl (X.assemblyVertexProjection v)) v w ∧
      ∀ d ∈ w, X.assemblyVertexProjection (X.assembly.start d) =
        X.assemblyVertexProjection (X.assembly.finish d) := by
  cases v with
  | inl a => exact ⟨[],.nil _,by simp⟩
  | inr n =>
    refine ⟨[(.connector n,false)],Walk.single (X := X.assembly) (.connector n,false),?_⟩
    intro d hd
    simp only [List.mem_singleton] at hd
    subst d
    exact (X.assembly_internal_iff _).mpr ⟨n,rfl⟩

theorem assembly_connectedFibers :
    X.assembly.ConnectedFibers X.assemblyVertexProjection := by
  intro a b hab
  obtain ⟨u,hu,hiu⟩ := X.assembly_legWalk a
  obtain ⟨v,hv,hiv⟩ := X.assembly_legWalk b
  have hv' : X.assembly.Walk (.inl (X.assemblyVertexProjection a)) b v := by rwa [hab]
  refine ⟨reverseWord u ++ v,(Walk.reverse X.assembly hu).append hv',?_⟩
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact X.assembly.internal_reverse X.assemblyVertexProjection hiu d hd
  · exact hiv d hd

/-- The assembly and its faithful contraction have genuinely isomorphic
based word groups, as the connector stars carry no new loops. -/
noncomputable def assemblyContractedLoopEquiv (a : X.AssemblyVertex) :
    X.assembly.EdgeLoopClass a ≃*
      (X.assembly.digonQuotient X.assemblyVertexProjection).EdgeLoopClass (X.assemblyVertexProjection a) :=
  X.assemblyFiberPaths.digonLoopEquiv X.assembly_connectedFibers a

/-- Each crossing assembly edge projects to its original actual edge
identity, and no connector has a crossing class. -/
def crossingAssemblyProjection (e : X.assembly.CrossEdge X.assemblyVertexProjection) : E := by
  rcases e with ⟨e,he⟩
  cases e with
  | sheet e => exact X.splitProjection e
  | branch e => exact e.1
  | diagonal q => exact (CutSide.original X q).1
  | connector n => exact (he rfl).elim

theorem crossingAssemblyProjection_endpoint (e : X.assembly.CrossEdge X.assemblyVertexProjection)
    (b : Bool) :
    X.endpoint (X.crossingAssemblyProjection e) b =
      X.assemblyVertexProjection (X.assembly.endpoint e.1 b) := by
  rcases e with ⟨e,he⟩
  cases e with
  | sheet e => rfl
  | branch e => rfl
  | diagonal q => cases b <;> rfl
  | connector n => exact (he rfl).elim


def assemblyEdgeLabel : X.AEdge → Option E
  | .sheet e => some (X.splitProjection e)
  | .branch e => some e.1
  | .diagonal q => some (CutSide.original X q).1
  | .connector _ => none

theorem crossingAssemblyProjection_label (e : X.assembly.CrossEdge X.assemblyVertexProjection) :
    X.assemblyEdgeLabel e.1 = some (X.crossingAssemblyProjection e) := by
  rcases e with ⟨e,he⟩
  cases e
  · rfl
  · exact (he rfl).elim
  · rfl
  · rfl

/-- Every genuine digon relation in the assembly identifies two copies
of the same original edge, never distinct parallel original edges. -/
theorem assembly_digonAdj_label {e e' : X.assembly.CrossEdge X.assemblyVertexProjection}
    (h : X.assembly.digonAdj X.assemblyVertexProjection e e') :
    X.crossingAssemblyProjection e = X.crossingAssemblyProjection e' := by
  obtain ⟨_,_,f,i,j,k,_,_,_,hi,hj,hk⟩ := h
  have hki := (X.assembly_internal_iff (X.assembly.boundary f k)).mp hk
  rcases f with f | ⟨q,b⟩
  · obtain ⟨n,hn⟩ := hki
    change AssemblyEdge.sheet _ = AssemblyEdge.connector n at hn
    cases hn
  · have lab (z : Fin 3) :
      X.assemblyEdgeLabel (X.assemblyBoundary (.inr (q,b)) z).1 = none ∨
        X.assemblyEdgeLabel (X.assemblyBoundary (.inr (q,b)) z).1 =
          some (CutSide.original X q).1 := by
        cases b <;> fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hi' := lab i
    have hj' := lab j
    change (X.assemblyBoundary (.inr (q,b)) i).1 = e.1 at hi
    change (X.assemblyBoundary (.inr (q,b)) j).1 = e'.1 at hj
    rw [hi,X.crossingAssemblyProjection_label] at hi'
    rw [hj,X.crossingAssemblyProjection_label] at hj'
    rcases hi' with hh | hh
    · cases hh
    · rcases hj' with hk | hk
      · cases hk
      · exact Option.some.inj (hh.trans hk.symm)

theorem assembly_digonEquiv_label {e e' : X.assembly.CrossEdge X.assemblyVertexProjection}
    (h : (X.assembly.digonSetoid X.assemblyVertexProjection).r e e') :
    X.crossingAssemblyProjection e = X.crossingAssemblyProjection e' := by
  induction h with
  | rel _ _ h => exact X.assembly_digonAdj_label h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The quotient edge record recovers the original actual edge. -/
noncomputable def foldedAssemblyProjection : X.assembly.FoldedEdge X.assemblyVertexProjection → E :=
  Quotient.lift X.crossingAssemblyProjection (fun _ _ h => X.assembly_digonEquiv_label h)

def crossBranch (e : X.BranchEdge) : X.assembly.CrossEdge X.assemblyVertexProjection :=
  ⟨.branch e,X.endpoint_ne e.1⟩

def crossDiagonal (q : X.CutSide) : X.assembly.CrossEdge X.assemblyVertexProjection :=
  ⟨.diagonal q,X.endpoint_ne (CutSide.original X q).1⟩

def crossSheet (e : X.SplitEdge) : X.assembly.CrossEdge X.assemblyVertexProjection :=
  ⟨.sheet e,X.endpoint_ne (X.splitProjection e)⟩

theorem crossLow_label (e : X.assembly.CrossEdge X.assemblyVertexProjection) :
    X.assembly.crossLow X.assemblyVertexProjection e =
      min (X.endpoint (X.crossingAssemblyProjection e) false)
        (X.endpoint (X.crossingAssemblyProjection e) true) := by
  unfold crossLow
  rw [X.crossingAssemblyProjection_endpoint e false,X.crossingAssemblyProjection_endpoint e true]

theorem crossHigh_label (e : X.assembly.CrossEdge X.assemblyVertexProjection) :
    X.assembly.crossHigh X.assemblyVertexProjection e =
      max (X.endpoint (X.crossingAssemblyProjection e) false)
        (X.endpoint (X.crossingAssemblyProjection e) true) := by
  unfold crossHigh
  rw [X.crossingAssemblyProjection_endpoint e false,X.crossingAssemblyProjection_endpoint e true]

theorem branch_diagonal_adj (q : X.CutSide) :
    X.assembly.digonAdj X.assemblyVertexProjection (X.crossBranch (CutSide.original X q)) (X.crossDiagonal q) := by
  refine ⟨?_,?_,.inr (q,false),0,2,1,by decide,by decide,by decide,rfl,rfl,?_⟩
  · rw [X.crossLow_label,X.crossLow_label]
    rfl
  · rw [X.crossHigh_label,X.crossHigh_label]
    rfl
  · rfl

theorem sheet_diagonal_adj (q : X.CutSide) :
    X.assembly.digonAdj X.assemblyVertexProjection (X.crossSheet (.inr q)) (X.crossDiagonal q) := by
  refine ⟨?_,?_,.inr (q,true),1,0,2,by decide,by decide,by decide,rfl,rfl,?_⟩
  · rw [X.crossLow_label,X.crossLow_label]
    rfl
  · rw [X.crossHigh_label,X.crossHigh_label]
    rfl
  · rfl

/-- A chosen crossing representative for every original edge. -/
noncomputable def originalCrossRep (e : E) : X.assembly.CrossEdge X.assemblyVertexProjection :=
  if he : X.degree e = 2 then X.crossSheet (.inl ⟨e,he⟩) else X.crossBranch ⟨e,he⟩

theorem originalCrossRep_projection (e : E) :
    X.crossingAssemblyProjection (X.originalCrossRep e) = e := by
  unfold originalCrossRep
  split <;> rfl

theorem originalCrossRep_equiv (e : X.assembly.CrossEdge X.assemblyVertexProjection) :
    (X.assembly.digonSetoid X.assemblyVertexProjection).r e
      (X.originalCrossRep (X.crossingAssemblyProjection e)) := by
  rcases e with ⟨e,he⟩
  cases e with
  | connector n => exact (he rfl).elim
  | branch e =>
    change (X.assembly.digonSetoid X.assemblyVertexProjection).r (X.crossBranch e)
      (X.originalCrossRep e.1)
    unfold originalCrossRep
    simp only [dite_eq_right e.2]
    exact .refl _
  | diagonal q =>
    change (X.assembly.digonSetoid X.assemblyVertexProjection).r (X.crossDiagonal q)
      (X.originalCrossRep (CutSide.original X q).1)
    unfold originalCrossRep
    simp only [dite_eq_right (CutSide.original X q).2]
    exact .symm _ _ (.rel _ _ (X.branch_diagonal_adj q))
  | sheet e =>
    cases e with
    | inl e =>
      change (X.assembly.digonSetoid X.assemblyVertexProjection).r (X.crossSheet (.inl e))
        (X.originalCrossRep e.1)
      unfold originalCrossRep
      simp only [dite_eq_left e.2]
      exact .refl _
    | inr q =>
      change (X.assembly.digonSetoid X.assemblyVertexProjection).r (X.crossSheet (.inr q))
        (X.originalCrossRep (CutSide.original X q).1)
      unfold originalCrossRep
      simp only [dite_eq_right (CutSide.original X q).2]
      exact .trans _ _ _ (.rel _ _ (X.sheet_diagonal_adj q))
        (.symm _ _ (.rel _ _ (X.branch_diagonal_adj q)))

/-- The surviving folded assembly edges are exactly the original actual
edge identities, with no extra loss of parallel edges. -/
noncomputable def foldedAssemblyEdgeEquiv : X.assembly.FoldedEdge X.assemblyVertexProjection ≃ E where
  toFun := X.foldedAssemblyProjection
  invFun e := X.assembly.foldEdge X.assemblyVertexProjection (X.originalCrossRep e)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ e => exact Quotient.sound (X.originalCrossRep_equiv e).symm
  right_inv e := X.originalCrossRep_projection e


/-- A genuine sheet face remains a trigon after connector-star contraction. -/
def sheetTrigon (f : F) : X.assembly.Trigon X.assemblyVertexProjection := by
  refine ⟨.inl f,?_⟩
  intro i j h
  apply X.corner_inj f
  change X.endpoint (X.splitProjection (X.splitSide f i)) (X.boundary f i).2 =
    X.endpoint (X.splitProjection (X.splitSide f j)) (X.boundary f j).2 at h
  simpa only [X.splitProjection_side] using h

theorem tube_not_trigon (q : X.CutSide) (b : Bool) :
    ¬ Function.Injective (fun i : Fin 3 =>
      X.assemblyVertexProjection (X.assembly.start (X.assembly.boundary (.inr (q,b)) i))) := by
  intro h
  cases b
  · have he : (1 : Fin 3) = 2 := h rfl
    exact (by decide : (1 : Fin 3) ≠ 2) he
  · have he : (0 : Fin 3) = 2 := h rfl
    exact (by decide : (0 : Fin 3) ≠ 2) he

/-- The actual retained trigons of the folded assembly are precisely the
original actual triangular cells. -/
def assemblyTrigonEquiv : X.assembly.Trigon X.assemblyVertexProjection ≃ F where
  toFun g := by
    rcases g with ⟨f,hf⟩
    rcases f with f | ⟨q,b⟩
    · exact f
    · exact (X.tube_not_trigon q b hf).elim
  invFun := X.sheetTrigon
  left_inv g := by
    rcases g with ⟨f,hf⟩
    rcases f with f | ⟨q,b⟩
    · rfl
    · exact (X.tube_not_trigon q b hf).elim
  right_inv _ := rfl


noncomputable abbrev AssemblyQuotient := X.assembly.digonQuotient X.assemblyVertexProjection

theorem foldedAssembly_low (q : X.assembly.FoldedEdge X.assemblyVertexProjection) :
    X.assembly.foldedLow X.assemblyVertexProjection q =
      min (X.endpoint (X.foldedAssemblyProjection q) false)
        (X.endpoint (X.foldedAssemblyProjection q) true) := by
  induction q using Quotient.inductionOn with
  | _ e => exact X.crossLow_label e

theorem foldedAssembly_high (q : X.assembly.FoldedEdge X.assemblyVertexProjection) :
    X.assembly.foldedHigh X.assemblyVertexProjection q =
      max (X.endpoint (X.foldedAssemblyProjection q) false)
        (X.endpoint (X.foldedAssemblyProjection q) true) := by
  induction q using Quotient.inductionOn with
  | _ e => exact X.crossHigh_label e

/-- Recover original oriented edge, reversing the chosen orientation
precisely when the original edge's endpoint labels decrease. -/
noncomputable def foldedDartToOriginal (d : Dart (X.assembly.FoldedEdge X.assemblyVertexProjection)) :
    Dart E :=
  (X.foldedAssemblyProjection d.1,
    if X.endpoint (X.foldedAssemblyProjection d.1) false <
      X.endpoint (X.foldedAssemblyProjection d.1) true then d.2 else !d.2)

theorem foldedDartToOriginal_start (d : Dart (X.assembly.FoldedEdge X.assemblyVertexProjection)) :
    X.start (X.foldedDartToOriginal d) = X.AssemblyQuotient.start d := by
  rcases d with ⟨q,b⟩
  have hne := X.endpoint_ne (X.foldedAssemblyProjection q)
  rcases lt_or_gt_of_ne hne with h | h
  · cases b
    · change X.endpoint _ (if _ < _ then false else !false) = X.assembly.foldedLow _ q
      rw [ite_eq_left h,X.foldedAssembly_low,min_eq_left h.le]
      rfl
    · change X.endpoint _ (if _ < _ then true else !true) = X.assembly.foldedHigh _ q
      rw [ite_eq_left h,X.foldedAssembly_high,max_eq_right h.le]
      rfl
  · cases b
    · change X.endpoint _ (if _ < _ then false else !false) = X.assembly.foldedLow _ q
      rw [ite_eq_right (not_lt_of_ge h.le),X.foldedAssembly_low,min_eq_right h.le]
      rfl
    · change X.endpoint _ (if _ < _ then true else !true) = X.assembly.foldedHigh _ q
      rw [ite_eq_right (not_lt_of_ge h.le),X.foldedAssembly_high,max_eq_left h.le]
      rfl

theorem foldedDartToOriginal_rev (d : Dart (X.assembly.FoldedEdge X.assemblyVertexProjection)) :
    X.foldedDartToOriginal d.rev = (X.foldedDartToOriginal d).rev := by
  rcases d with ⟨q,b⟩
  cases b <;> unfold foldedDartToOriginal Dart.rev <;> simp

theorem foldedDartToOriginal_finish (d : Dart (X.assembly.FoldedEdge X.assemblyVertexProjection)) :
    X.finish (X.foldedDartToOriginal d) = X.AssemblyQuotient.finish d := by
  rw [← X.start_rev, ← X.foldedDartToOriginal_rev, X.foldedDartToOriginal_start, X.AssemblyQuotient.start_rev]

noncomputable def originalDartToFolded (d : Dart E) :
    Dart (X.assembly.FoldedEdge X.assemblyVertexProjection) :=
  (X.foldedAssemblyEdgeEquiv.symm d.1,
    if X.endpoint d.1 false < X.endpoint d.1 true then d.2 else !d.2)

theorem folded_original_dart (d : Dart E) :
    X.foldedDartToOriginal (X.originalDartToFolded d) = d := by
  rcases d with ⟨e,b⟩
  have h : X.foldedAssemblyProjection (X.foldedAssemblyEdgeEquiv.symm e) = e :=
    X.foldedAssemblyEdgeEquiv.apply_symm_apply e
  unfold foldedDartToOriginal originalDartToFolded
  simp only [h]
  split <;> cases b <;> rfl

theorem original_folded_dart (d : Dart (X.assembly.FoldedEdge X.assemblyVertexProjection)) :
    X.originalDartToFolded (X.foldedDartToOriginal d) = d := by
  rcases d with ⟨q,b⟩
  have h : X.foldedAssemblyEdgeEquiv.symm (X.foldedAssemblyProjection q) = q :=
    X.foldedAssemblyEdgeEquiv.symm_apply_apply q
  unfold foldedDartToOriginal originalDartToFolded
  simp only [h]
  split <;> cases b <;> rfl

theorem originalDartToFolded_start (d : Dart E) :
    X.AssemblyQuotient.start (X.originalDartToFolded d) = X.start d := by
  rw [← X.foldedDartToOriginal_start,X.folded_original_dart]

theorem originalDartToFolded_finish (d : Dart E) :
    X.AssemblyQuotient.finish (X.originalDartToFolded d) = X.finish d := by
  rw [← X.foldedDartToOriginal_finish,X.folded_original_dart]

theorem originalDartToFolded_rev (d : Dart E) :
    X.originalDartToFolded d.rev = (X.originalDartToFolded d).rev := by
  have hinj : Function.Injective X.foldedDartToOriginal :=
    Function.LeftInverse.injective X.original_folded_dart
  apply hinj
  rw [X.folded_original_dart,X.foldedDartToOriginal_rev,X.folded_original_dart]

theorem dart_eq_of_edge_start (d e : Dart E)
    (he : d.1 = e.1) (hs : X.start d = X.start e) : d = e := by
  rcases d with ⟨d,b⟩
  rcases e with ⟨e,c⟩
  change d = e at he
  subst e
  exact Prod.ext rfl (X.endpoint_injective d hs)

/-- An actual original face boundary is recovered from the corresponding
retained trigon, including orientation. -/
theorem foldedDartToOriginal_boundary (f : X.assembly.Trigon X.assemblyVertexProjection) (i : Fin 3) :
    X.foldedDartToOriginal (X.AssemblyQuotient.boundary f i) =
      X.boundary (X.assemblyTrigonEquiv f) i := by
  rcases f with ⟨f,hf⟩
  rcases f with f | ⟨q,b⟩
  · apply X.dart_eq_of_edge_start
    · change X.splitProjection (X.splitSide f i) = (X.boundary f i).1
      exact X.splitProjection_side f i
    · rw [X.foldedDartToOriginal_start]
      have h := X.assembly.trigon_start X.assemblyVertexProjection ⟨.inl f,hf⟩ i
      change X.AssemblyQuotient.start (X.AssemblyQuotient.boundary ⟨.inl f,hf⟩ i) =
        X.endpoint (X.splitProjection (X.splitSide f i)) (X.boundary f i).2 at h
      rw [X.splitProjection_side] at h
      exact h
  · exact (X.tube_not_trigon q b hf).elim

theorem originalDartToFolded_boundary (f : F) (i : Fin 3) :
    X.originalDartToFolded (X.boundary f i) = X.AssemblyQuotient.boundary (X.sheetTrigon f) i := by
  have h := X.foldedDartToOriginal_boundary (X.sheetTrigon f) i
  have hinj : Function.Injective X.foldedDartToOriginal :=
    Function.LeftInverse.injective X.original_folded_dart
  exact hinj ((X.folded_original_dart _).trans h.symm)

/-- The actual folded assembly and original triangular-cell complex are
isomorphic through signed cellular maps, respecting every face. -/
noncomputable def assemblyQuotientToOriginal : X.AssemblyQuotient.SignedCellMap X where
  dart := X.foldedDartToOriginal
  face := X.assemblyTrigonEquiv
  start := X.foldedDartToOriginal_start
  finish := X.foldedDartToOriginal_finish
  rev := X.foldedDartToOriginal_rev
  boundary := X.foldedDartToOriginal_boundary

noncomputable def originalToAssemblyQuotient : X.SignedCellMap X.AssemblyQuotient where
  dart := X.originalDartToFolded
  face := X.sheetTrigon
  start := X.originalDartToFolded_start
  finish := X.originalDartToFolded_finish
  rev := X.originalDartToFolded_rev
  boundary := X.originalDartToFolded_boundary

/-- The mapping-cylinder assembly of the actual cut sheets, branch graph
and vertex connectors has the same genuine based word group as the
original triangular-cell complex. -/
noncomputable def assemblyLoopEquiv (a : X.AssemblyVertex) :
    X.assembly.EdgeLoopClass a ≃* X.EdgeLoopClass (X.assemblyVertexProjection a) :=
  (X.assemblyContractedLoopEquiv a).trans
    (X.assemblyQuotientToOriginal.loopEquiv X.originalToAssemblyQuotient
      X.original_folded_dart X.folded_original_dart (X.assemblyVertexProjection a))

/-- The actual topological fundamental-group version of the assembly
equivalence. -/
noncomputable def assemblyRealizationEquiv [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [DecidableEq X.AssemblyVertex] [DecidableEq X.AEdge] [DecidableEq X.AFace]
    (a : X.AssemblyVertex) :
    FundamentalGroup (AbstractSimplicialComplex.Realization X.assembly.barycentric)
      (AbstractSimplicialComplex.vertex X.assembly.barycentric (.vertex a)) ≃*
    FundamentalGroup (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (.vertex (X.assemblyVertexProjection a))) :=
  (X.assembly.realizationLoopEquiv a).symm.trans
    ((X.assemblyLoopEquiv a).trans (X.realizationLoopEquiv (X.assemblyVertexProjection a)))

end TriComplex
end RandomThresholds
