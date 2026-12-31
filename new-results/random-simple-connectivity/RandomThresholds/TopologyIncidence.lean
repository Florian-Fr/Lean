import RandomThresholds.TopologyEulerBound
import RandomThresholds.TopologyAssembly

/-! Actual finite graph whose vertex classes are the normalized sheets
and the branch graph components. Its edges record boundary components
and every interior vertex attachment. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F) [Fintype F]

theorem cutEveryEdge (e : X.SplitEdge) : ∃ f i, (X.branchCut.boundary f i).1 = e := by
  classical
  by_contra h
  have hz : X.branchCut.degree e = 0 := by
    unfold degree
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
    exact h ⟨f,i,hi⟩
  rcases X.branchCut_degree_one_or_two e with h | h <;> omega

noncomputable abbrev Cut := X.branchCut
abbrev CutSheetClass := X.Cut.SheetClass
variable [Fintype E]
noncomputable local instance : Fintype X.SplitEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.Cut.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.Cut.linkSetoid) Quotient.mk_surjective
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetFace c) := Fintype.ofFinite _
noncomputable abbrev cutSheet (c : X.CutSheetClass) := X.Cut.sheet X.cutEveryEdge c

def branchAdj (v w : V) : Prop :=
  ∃ e : X.BranchEdge, X.endpoint e.1 false = v ∧ X.endpoint e.1 true = w

def branchSetoid : Setoid V where
  r := Relation.EqvGen X.branchAdj
  iseqv := ⟨Relation.EqvGen.refl,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

abbrev BranchClass := Quotient X.branchSetoid

def branchClass (v : V) : X.BranchClass := Quotient.mk _ v

theorem branchClass_edge (e : X.BranchEdge) :
    X.branchClass (X.endpoint e.1 false) = X.branchClass (X.endpoint e.1 true) :=
  Quotient.sound (.rel _ _ ⟨e,rfl,rfl⟩)

/-- A degree-one edge of a cut sheet is exactly a branch incidence copy. -/
theorem cutSheet_free_projects_branch {c : X.CutSheetClass}
    (e : (X.cutSheet c).BoundaryEdge) :
    X.degree (X.splitProjection e.1.1) ≠ 2 := by
  have h := (X.Cut.sheet_degree X.cutEveryEdge e.1).symm.trans e.2
  rcases hs : e.1.1 with d | q
  · have hf := X.branchCut_uncut_degree d
    rw [hs] at h
    change X.branchCut.degree (.inl d) = 1 at h
    rw [hf] at h
    omega
  · exact q.2

noncomputable def cutSheetProjection {c : X.CutSheetClass}
    (v : X.Cut.SheetVertex X.cutEveryEdge c) : V := X.Cut.normalProjection v.1

noncomputable def cutBoundaryBranchClass {c : X.CutSheetClass}
    (v : (X.cutSheet c).BoundaryVertex) : X.BranchClass :=
  X.branchClass (X.cutSheetProjection v.1)

theorem cutBoundaryBranchClass_edge {c : X.CutSheetClass}
    (e : (X.cutSheet c).BoundaryEdge) :
    X.cutBoundaryBranchClass ((X.cutSheet c).boundaryEndpoint e false) =
      X.cutBoundaryBranchClass ((X.cutSheet c).boundaryEndpoint e true) :=
  X.branchClass_edge ⟨X.splitProjection e.1.1,X.cutSheet_free_projects_branch e⟩

noncomputable def cutBoundaryComponentBranchClass (c : X.CutSheetClass) :
    (X.cutSheet c).BoundaryComponent → X.BranchClass :=
  Quotient.lift (X.cutBoundaryBranchClass) (by
    intro v w h
    induction h with
    | rel a b h =>
      obtain ⟨e,rfl,rfl⟩ := h
      exact X.cutBoundaryBranchClass_edge e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih')

abbrev cutSheetInterior (c : X.CutSheetClass) :=
  {v : X.Cut.SheetVertex X.cutEveryEdge c // ¬ ∃ e : (X.cutSheet c).BoundaryEdge,
    ∃ b, (X.cutSheet c).endpoint e.1 b = v}

abbrev IncidenceVertex := X.CutSheetClass ⊕ X.BranchClass
abbrev IncidenceEdge := (Σ c : X.CutSheetClass, (X.cutSheet c).BoundaryComponent) ⊕
  (Σ c : X.CutSheetClass, X.cutSheetInterior c)

noncomputable def incidenceEndpoint : X.IncidenceEdge → Bool → X.IncidenceVertex
  | .inl q,false => .inl q.1
  | .inl q,true => .inr (X.cutBoundaryComponentBranchClass q.1 q.2)
  | .inr q,false => .inl q.1
  | .inr q,true => .inr (X.branchClass (X.cutSheetProjection q.2.1))

noncomputable def incidenceGraph : TriComplex X.IncidenceVertex X.IncidenceEdge PEmpty.{1} where
  endpoint := X.incidenceEndpoint
  endpoint_ne e := by cases e <;> simp [incidenceEndpoint]
  boundary := fun f => f.elim
  cyclic := fun f => f.elim
  edge_inj := fun f => f.elim
  corner_inj := fun f => f.elim

theorem cutSheet_vertex_to_branch {c : X.CutSheetClass}
    (v : X.Cut.SheetVertex X.cutEveryEdge c) :
    ∃ p, X.incidenceGraph.Walk (.inl c) (.inr (X.branchClass (X.cutSheetProjection v))) p := by
  classical
  by_cases h : ∃ e : (X.cutSheet c).BoundaryEdge, ∃ b, (X.cutSheet c).endpoint e.1 b = v
  · let q : (X.cutSheet c).BoundaryVertex := ⟨v,h⟩
    exact ⟨_,Walk.single (X:=X.incidenceGraph) (Sum.inl ⟨c,(X.cutSheet c).component q⟩,false)⟩
  · exact ⟨_,Walk.single (X:=X.incidenceGraph) (Sum.inr ⟨c,⟨v,h⟩⟩,false)⟩

theorem original_edge_incidence_walk (e : E)
    (_he : ∃ f i, (X.boundary f i).1 = e) :
    ∃ p, X.incidenceGraph.Walk (.inr (X.branchClass (X.endpoint e false)))
      (.inr (X.branchClass (X.endpoint e true))) p := by
  classical
  by_cases h : X.degree e = 2
  · let a : X.SplitEdge := Sum.inl ⟨e,h⟩
    let c := X.Cut.edgeClass X.cutEveryEdge a
    let q : X.Cut.SheetEdge X.cutEveryEdge c := ⟨a,rfl⟩
    let v := X.Cut.sheetEndpoint X.cutEveryEdge q false
    let w := X.Cut.sheetEndpoint X.cutEveryEdge q true
    obtain ⟨p,hp⟩ := X.cutSheet_vertex_to_branch v
    obtain ⟨r,hr⟩ := X.cutSheet_vertex_to_branch w
    exact ⟨_,(Walk.reverse _ hp).append hr⟩
  · have hh := X.branchClass_edge ⟨e,h⟩
    rw [hh]
    exact ⟨[],.nil _⟩

theorem incidence_walk_original {a b : V} {w : List (Dart E)}
    (h : X.Walk a b w) (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    ∃ p, X.incidenceGraph.Walk (.inr (X.branchClass a)) (.inr (X.branchClass b)) p := by
  induction h with
  | nil => exact ⟨[],.nil _⟩
  | cons d h ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨p,hp⟩ := X.original_edge_incidence_walk d.1 (he d.1)
    rcases d with ⟨e,b⟩
    cases b
    · exact ⟨_,hp.append hq⟩
    · exact ⟨_,(Walk.reverse _ hp).append hq⟩

/-- Actual incidence multigraph connectedness, derived from original
graph connectivity. This allows all original vertices as branch vertices,
including the isolated ones. -/
theorem incidence_connected (hg : X.GraphConnected)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    X.incidenceGraph.GraphConnected := by
  have h (c : X.IncidenceVertex) : ∃ v : V, ∃ p,
      X.incidenceGraph.Walk c (.inr (X.branchClass v)) p := by
    cases c with
    | inr c =>
      obtain ⟨v,rfl⟩ := Quotient.exists_rep c
      exact ⟨v,[],.nil _⟩
    | inl c =>
      obtain ⟨f,hf⟩ := Quotient.exists_rep c
      let u : X.Cut.SheetFace c := ⟨f,hf⟩
      let v := (X.cutSheet c).corner u 0
      obtain ⟨p,hp⟩ := X.cutSheet_vertex_to_branch v
      exact ⟨X.cutSheetProjection v,p,hp⟩
  intro a b
  obtain ⟨u,p,hp⟩ := h a
  obtain ⟨v,q,hq⟩ := h b
  obtain ⟨w,hw⟩ := hg u v
  obtain ⟨r,hr⟩ := X.incidence_walk_original hw he
  exact ⟨_,(hp.append hr).append (Walk.reverse _ hq)⟩

section Counts
variable [Fintype V]
local instance : Finite X.CutSheetClass :=
  Finite.of_surjective (Quotient.mk X.Cut.faceSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype X.CutSheetClass := Fintype.ofFinite _
noncomputable local instance : Fintype X.BranchClass := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.branchSetoid) Quotient.mk_surjective
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetEdge X.cutEveryEdge c) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetVertex X.cutEveryEdge c) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryEdge) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryVertex) := Fintype.ofFinite _
local instance (c : X.CutSheetClass) : Finite ((X.cutSheet c).BoundaryComponent) :=
  Finite.of_surjective (Quotient.mk (X.cutSheet c).boundarySetoid) Quotient.mk_surjective
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryComponent) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.cutSheetInterior c) := Fintype.ofFinite _

noncomputable local instance : Fintype X.BranchEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.UncutEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.CutSide := Fintype.ofFinite _

/-- The actual connected incidence multigraph needs at least one fewer
attachment than its total number of nodes. -/
theorem incidence_attachment_count (hg : X.GraphConnected)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    [Nonempty F] :
    Fintype.card X.CutSheetClass + Fintype.card X.BranchClass ≤
      (∑ c : X.CutSheetClass, Fintype.card ((X.cutSheet c).BoundaryComponent)) +
      (∑ c : X.CutSheetClass, Fintype.card (X.cutSheetInterior c)) + 1 := by
  classical
  have : Nonempty X.IncidenceVertex :=
    ⟨.inl (X.Cut.faceClass (Classical.choice ‹Nonempty F›))⟩
  let Y := X.incidenceGraph
  have h := Y.boundary1_rank_lower (K:=ZMod 2) (X.incidence_connected hg he)
  have hr : Module.finrank (ZMod 2) (Y.boundary1 (K:=ZMod 2)).range ≤ Fintype.card X.IncidenceEdge := by
    have H := LinearMap.finrank_range_add_finrank_ker (Y.boundary1 (K:=ZMod 2))
    rw [Module.finrank_fintype_fun_eq_card] at H
    exact H ▸ Nat.le_add_right _ _
  have H := h.trans (Nat.add_le_add_right hr 1)
  simpa only [IncidenceVertex,IncidenceEdge,Fintype.card_sum,Fintype.card_sigma] using H

open TopComb.TriangulatedSurfaces PreAbstractSimplicialComplex TopComb.Pseudomanifold

/-- Exact sum of the boundary-edge counts, with each branch incidence
counted once in its owning sheet. -/
theorem sum_boundary_edges :
    (∑ c : X.CutSheetClass, Fintype.card ((X.cutSheet c).BoundaryEdge)) =
      Fintype.card X.CutSide := by
  classical
  let P := (Σ c : X.CutSheetClass, (X.cutSheet c).BoundaryEdge)
  let Q := {e : X.SplitEdge // X.Cut.degree e = 1}
  let φ : P ≃ Q := {
    toFun := fun z => ⟨z.2.1.1,(X.Cut.sheet_degree X.cutEveryEdge z.2.1).symm.trans z.2.2⟩
    invFun := fun e => ⟨X.Cut.edgeClass X.cutEveryEdge e.1,
      ⟨⟨e.1,rfl⟩,(X.Cut.sheet_degree X.cutEveryEdge ⟨e.1,rfl⟩).trans e.2⟩⟩
    left_inv := by
      rintro ⟨c,e⟩
      have hc : X.Cut.edgeClass X.cutEveryEdge e.1.1 = c := e.1.2
      apply Sigma.ext hc
      rcases e with ⟨⟨e,hc'⟩,he⟩
      change X.Cut.edgeClass X.cutEveryEdge e = c at hc'
      subst c
      rfl
    right_inv := fun _ => rfl }
  let ψ : Q ≃ X.CutSide := {
    toFun := fun e => match e with
      | ⟨.inl d,h⟩ => False.elim (by rw [show X.Cut.degree (.inl d) = 2 from X.branchCut_uncut_degree d] at h; omega)
      | ⟨.inr q,_⟩ => q
    invFun := fun q => ⟨.inr q,X.branchCut_copy_degree q⟩
    left_inv := by rintro ⟨d,h⟩; cases d with
      | inl d =>
        have H := X.branchCut_uncut_degree d
        change X.branchCut.degree (.inl d) = 1 at h
        rw [H] at h
        omega
      | inr q => rfl
    right_inv := fun _ => rfl }
  exact Fintype.card_sigma.symm.trans (Fintype.card_congr (φ.trans ψ))

/-- Exact interior and boundary vertex budget across all normalized sheets. -/
theorem sum_interior_plus_boundary [DecidableEq V] [DecidableEq E] [DecidableEq F] :
    (∑ c : X.CutSheetClass, Fintype.card (X.cutSheetInterior c)) +
      Fintype.card X.CutSide = Fintype.card X.Cut.NormalVertex := by
  classical
  have h (c : X.CutSheetClass) :
      Fintype.card (X.cutSheetInterior c) + Fintype.card ((X.cutSheet c).BoundaryEdge) =
        Fintype.card (X.Cut.SheetVertex X.cutEveryEdge c) := by
    have hb := (X.cutSheet c).boundary_card_eq (X.Cut.sheet_every_edge X.cutEveryEdge)
      (X.Cut.sheet_every_vertex X.cutEveryEdge)
      (fun e => by rw [X.Cut.sheet_degree X.cutEveryEdge]; exact X.branchCut_degree_one_or_two e.1)
      (X.Cut.sheet_connected_links X.cutEveryEdge)
    have H := Fintype.card_subtype_compl (fun v : X.Cut.SheetVertex X.cutEveryEdge c =>
      ∃ e : (X.cutSheet c).BoundaryEdge, ∃ b, (X.cutSheet c).endpoint e.1 b = v)
    change Fintype.card (X.cutSheetInterior c) =
      Fintype.card (X.Cut.SheetVertex X.cutEveryEdge c) - Fintype.card ((X.cutSheet c).BoundaryVertex) at H
    have hh : Fintype.card ((X.cutSheet c).BoundaryVertex) ≤
        Fintype.card (X.Cut.SheetVertex X.cutEveryEdge c) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [hb]
    exact Nat.sub_add_cancel hh ▸ congrArg (fun t => t + Fintype.card ((X.cutSheet c).BoundaryVertex)) H
  rw [← X.sum_boundary_edges,← Finset.sum_add_distrib]
  simp_rw [h]
  exact TriComplex.card_fibers (X.Cut.vertexClass X.cutEveryEdge)


/-- Euler-rank of the branch graph, allowing isolated original vertices. -/
noncomputable def branchRank : ℤ :=
  (Fintype.card X.BranchEdge : ℤ) - Fintype.card V + Fintype.card X.BranchClass

/-- Exact genus budget: connected incidence forces the Euler-genus total
to leave at least chi(X)+branchRank-1 units of excess over one per sheet. -/
theorem capped_sheet_euler_budget
    (hg : X.GraphConnected) (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    [Nonempty F] [DecidableEq V] [DecidableEq E] [DecidableEq F] :
    X.chi + X.branchRank - 1 ≤
      (∑ c : X.CutSheetClass, ((X.cutSheet c).chi +
        (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) - 1)) := by
  classical
  have hInc := X.incidence_attachment_count hg he
  have hInt := X.sum_interior_plus_boundary
  have hE : Fintype.card E = Fintype.card X.UncutEdge + Fintype.card X.BranchEdge := by
    have h := Fintype.card_subtype_compl (fun e : E => X.degree e = 2)
    have hle : Fintype.card X.UncutEdge ≤ Fintype.card E := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    change Fintype.card X.BranchEdge = Fintype.card E - Fintype.card X.UncutEdge at h
    omega
  have hCut : Fintype.card X.SplitEdge = Fintype.card X.UncutEdge + Fintype.card X.CutSide :=
    (@Fintype.card_congr X.SplitEdge (X.UncutEdge ⊕ X.CutSide) _ (instFintypeSum _ _) (Equiv.refl _)).trans Fintype.card_sum
  have hχ := X.Cut.sheet_chi_sum X.cutEveryEdge
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Nat.cast_sum,hχ,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  simp only [chi,branchRank] at *
  omega

/-- At least chi(X)+branchRank-1 actual capped sheets have Euler genus
zero. This is the exact counting step for the rank-zero/rank-one
redundant face argument. -/
theorem genus_zero_sheet_count
    (hg : X.GraphConnected) (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    [Nonempty F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [DecidablePred (fun c : X.CutSheetClass =>
      (X.cutSheet c).chi + (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) = 2)] :
    X.chi + X.branchRank - 1 ≤
      ((Finset.univ.filter (fun c : X.CutSheetClass =>
       (X.cutSheet c).chi + (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) = 2)).card : ℤ) := by
  classical
  have h := X.capped_sheet_euler_budget hg he
  refine h.trans ?_
  rw [show ((Finset.univ.filter (fun c : X.CutSheetClass =>
      (X.cutSheet c).chi + (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) = 2)).card : ℤ) =
      ∑ c : X.CutSheetClass, if (X.cutSheet c).chi +
        (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) = 2 then 1 else 0 by
    rw [← Finset.sum_filter]
    simp]
  apply Finset.sum_le_sum
  intro c _
  have H := (X.cutSheet c).weak_sheet_genus_nonnegative
    (X.Cut.sheet_every_edge X.cutEveryEdge) (X.Cut.sheet_every_vertex X.cutEveryEdge)
    (fun e => by rw [X.Cut.sheet_degree X.cutEveryEdge]; exact X.branchCut_degree_one_or_two e.1)
    (X.Cut.sheet_connected_links X.cutEveryEdge)
    (X.Cut.sheet_graphConnected X.cutEveryEdge c) (X.Cut.sheet_dualConnected X.cutEveryEdge c)
  split <;> omega

end Counts
end TriComplex
end RandomThresholds
