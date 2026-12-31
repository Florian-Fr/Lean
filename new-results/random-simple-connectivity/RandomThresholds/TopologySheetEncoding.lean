import RandomThresholds.TopologySplitCount

/-! Actual surface decomposition size and Euler-genus budgets, before
planarizing the nonzero-genus capped sheets. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance : Fintype X.SplitEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.CutSide := Fintype.ofFinite _
noncomputable local instance : Fintype X.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype X.Cut.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.Cut.linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype X.CutSheetClass := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.Cut.faceSetoid) Quotient.mk_surjective

/-- Actual cut projection is surjective on original normalized germs
when every original edge has an incident triangle. -/
theorem branchCut_normalMap_surjective
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    Function.Surjective (X.branchCut_projection.normalMap) := by
  intro c
  obtain ⟨⟨e,b⟩,rfl⟩ := Quotient.exists_rep c
  obtain ⟨f,i,hi⟩ := he e
  refine ⟨Quotient.mk _ (X.splitSide f i,b),?_⟩
  change Quotient.mk X.linkSetoid (X.splitProjection (X.splitSide f i),b) = Quotient.mk _ (e,b)
  rw [X.splitProjection_side,hi]

theorem normalized_cut_count_lower (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    Nat.card X.NormalVertex ≤ Nat.card X.Cut.NormalVertex :=
  Nat.card_le_card_of_surjective _ (X.branchCut_normalMap_surjective he)

/-- A cut sheet without any cut side cannot share an original edge
with another sheet. Original dual connectivity then forces every
original face to lie in that sheet. -/
theorem sheet_without_cut_contains_all (hc : X.DualConnected) (c : X.CutSheetClass)
    (h : ∀ q : X.CutSide, X.Cut.faceClass q.1.1 ≠ c) :
    ∀ f : F, X.Cut.faceClass f = c := by
  obtain ⟨f,hf⟩ := Quotient.exists_rep c
  have step {a b : F} (ha : X.Cut.faceClass a = c) (hab : X.FaceAdj a b) :
      X.Cut.faceClass b = c := by
    obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := hab
    have he : X.degree e = 2 := by
      by_contra hn
      exact h ⟨(a,i),by rw [hi]; exact hn⟩ ha
    have HIT := X.Cut.faceClass_adj (Sum.inl ⟨e,he⟩)
      ((X.branchCut_uncut_incident ⟨e,he⟩ a).mpr ⟨i,hi⟩)
      ((X.branchCut_uncut_incident ⟨e,he⟩ b).mpr ⟨j,hj⟩)
    exact HIT.symm.trans ha
  intro g
  have H := faceReach_of_eqv X (hc.2 f g)
  have haux {a b : F} (H : Relation.ReflTransGen X.FaceAdj a b) :
      X.Cut.faceClass a = c → X.Cut.faceClass b = c := by
    induction H with
    | refl => exact id
    | tail _ h' ih => intro ha; exact step (ih ha) h'
  exact haux H hf

/-- A dual-connected original support yields at most one capped sheet
per cut-side copy, except for the possible single closed sheet. -/
theorem cut_sheet_count (hc : X.DualConnected) :
    Nat.card X.CutSheetClass ≤ Nat.card X.CutSide + 1 := by
  classical
  by_cases H : ∀ c : X.CutSheetClass, ∃ q : X.CutSide, X.Cut.faceClass q.1.1 = c
  · choose f hf using H
    have hi : Function.Injective f := fun c d h => (hf c).symm.trans ((congrArg (fun q : X.CutSide => X.Cut.faceClass q.1.1) h).trans (hf d))
    exact (Nat.card_le_card_of_injective f hi).trans (Nat.le_add_right _ _)
  · push Not at H
    obtain ⟨c,hc'⟩ := H
    have hall := X.sheet_without_cut_contains_all hc c hc'
    have hs : Subsingleton X.CutSheetClass := ⟨fun a b => by
      obtain ⟨f,hf⟩ := Quotient.exists_rep a
      obtain ⟨g,hg⟩ := Quotient.exists_rep b
      exact hf.symm.trans ((hall f).trans ((hall g).symm.trans hg))⟩
    have hcard : Nat.card X.CutSheetClass ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hs
    omega

/-- Normalized cut Euler characteristic is bounded from below by the
normalized original Euler characteristic less the edge-copy surplus. -/
theorem cut_normalized_chi_lower (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hp : ∀ e : E, 1 ≤ X.degree e) :
    X.normalizedChi - 2 * (X.branchSurplus : ℤ) ≤ X.Cut.normalizedChi := by
  have hv := X.normalized_cut_count_lower he
  have hE := X.split_edge_count hp
  unfold normalizedChi
  omega

noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetFace c) :=
  Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetVertex X.cutEveryEdge c) :=
  Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetEdge X.cutEveryEdge c) :=
  Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryEdge) :=
  Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryVertex) :=
  Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryComponent) :=
  Fintype.ofFinite _

/-- Euler genus of the genuine capped sheet, including nonorientable
sheets. -/
noncomputable def sheetEulerGenus (c : X.CutSheetClass) : ℤ :=
  2 - (X.cutSheet c).chi - (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ)

theorem sheetEulerGenus_nonnegative (c : X.CutSheetClass) :
    0 ≤ X.sheetEulerGenus c := by
  classical
  have H := (X.cutSheet c).weak_sheet_genus_nonnegative
    (X.Cut.sheet_every_edge X.cutEveryEdge) (X.Cut.sheet_every_vertex X.cutEveryEdge)
    (fun e => by rw [X.Cut.sheet_degree X.cutEveryEdge]; exact X.branchCut_degree_one_or_two e.1)
    (X.Cut.sheet_connected_links X.cutEveryEdge) (X.Cut.sheet_graphConnected X.cutEveryEdge c)
    (X.Cut.sheet_dualConnected X.cutEveryEdge c)
  unfold sheetEulerGenus
  simp only [chi,← Nat.card_eq_fintype_card] at H ⊢
  exact H

/-- The total literal Euler genus of the capped pieces is controlled
by the original normalized Euler characteristic and branch/free surplus.
This is a bound on actual capped sheets, not a numeric stand-in. -/
theorem capped_sheet_total_genus_bound (hc : X.DualConnected)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hp : ∀ e : E, 1 ≤ X.degree e) :
    (∑ c : X.CutSheetClass, X.sheetEulerGenus c) ≤
      2 * (X.freeEdges.card : ℤ) + 8 * (X.branchSurplus : ℤ) + 2 - X.normalizedChi := by
  classical
  have hχ := X.Cut.sheet_chi_sum X.cutEveryEdge
  have hχ' : (∑ c : X.CutSheetClass, (X.cutSheet c).chi) = X.Cut.normalizedChi := by
    simp only [chi,normalizedChi,← Nat.card_eq_fintype_card] at hχ ⊢
    convert hχ using 1
    congr 1
    ext c; simp
  have hcut := X.cut_normalized_chi_lower he hp
  have hsheet := X.cut_sheet_count hc
  have hcopies := X.cut_copy_count hp
  have hnon : 0 ≤ ∑ c : X.CutSheetClass, (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  unfold sheetEulerGenus
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hχ']
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  omega

end TriComplex
end RandomThresholds
