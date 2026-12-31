import RandomThresholds.TopologySeamCut

/-! A mismatched degree-two seam spends at least one distinct original
digon test, and arbitrary extra seam cuts retain quantitative control. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F C : Type} (X : TriComplex V E F) (cls : V → C)
variable [LinearOrder C] [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Every nontrivial folded edge class in an actual selected test
graph has at least one actual selected digon of that class. -/
theorem nontrivial_folded_class_has_test {κ : Type} (a : κ → X.DigonTest cls)
    (hfaithful : ∀ u v, ((X.digonTestGraph cls).graphSelect a).graphSetoid.r u v ↔
      X.foldEdge cls u = X.foldEdge cls v)
    (u v : X.CrossEdge cls) (hne : u ≠ v) (hfold : X.foldEdge cls u = X.foldEdge cls v) :
    ∃ k : κ, X.foldEdge cls (X.digonTestFirst cls (a k)) = X.foldEdge cls u := by
  classical
  by_contra hn
  let G := (X.digonTestGraph cls).graphSelect a
  have H {s t : X.CrossEdge cls} (hr : G.graphSetoid.r s t) :
      X.foldEdge cls s = X.foldEdge cls u → s = t := by
    induction hr with
    | rel s t hr =>
      intro h
      obtain ⟨k,hs,ht⟩ := hr
      change X.digonTestFirst cls (a k) = s at hs
      exact (hn ⟨k,(congrArg (X.foldEdge cls) hs).trans h⟩).elim
    | refl s => intro _; rfl
    | symm s t hr ih =>
      intro h
      have h' := (hfaithful s t).mp hr
      exact (ih (h'.trans h)).symm
    | trans s t w hst htw ih₁ ih₂ =>
      intro h
      have he := ih₁ h
      exact he.trans (ih₂ (he ▸ h))
  exact hne (H ((hfaithful u v).mpr hfold) rfl)

/-- Distinct mismatched folded-edge classes charge distinct original
digon tests, even when their endpoint class pairs agree. -/
theorem mismatch_folded_class_count_le {κ : Type} [Fintype κ]
    (a : κ → X.DigonTest cls)
    (hfaithful : ∀ u v, ((X.digonTestGraph cls).graphSelect a).graphSetoid.r u v ↔
      X.foldEdge cls u = X.foldEdge cls v)
    (M : Set (X.FoldedEdge cls))
    (hm : ∀ e ∈ M, ∃ u v : X.CrossEdge cls, u ≠ v ∧ X.foldEdge cls u = e ∧ X.foldEdge cls v = e) :
    Nat.card M ≤ Nat.card κ := by
  classical
  have h (e : M) : ∃ k : κ, X.foldEdge cls (X.digonTestFirst cls (a k)) = e.1 := by
    obtain ⟨u,v,hn,hu,hv⟩ := hm e.1 e.2
    obtain ⟨k,hk⟩ := X.nontrivial_folded_class_has_test cls a hfaithful u v hn (hu.trans hv.symm)
    exact ⟨k,hk.trans hu⟩
  choose f hf using h
  exact Nat.card_le_card_of_injective f (fun b c hbc => Subtype.ext ((hf b).symm.trans ((congrArg
    (fun k => X.foldEdge cls (X.digonTestFirst cls (a k))) hbc).trans (hf c))))

section SeamCount
variable (Q : Set E)
noncomputable local instance : Fintype (KeptSeamEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.SeamSideCopy Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := instFintypeSum _ _
noncomputable local instance : Fintype X.BranchEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective

abbrev ExtraSeams := {e : E // e ∈ Q ∧ X.degree e = 2}

/-- A general seam cut adds one extra edge per additional degree-two
seam, beyond the controlled original branch excess. -/
theorem seam_cut_count_bounds (hp : ∀ e : E, 1 ≤ X.degree e)
    (hq : ∀ e : E, e ∉ Q → X.degree e = 2) :
    Nat.card (X.SeamSideCopy Q) ≤ X.freeEdges.card + 3*X.branchSurplus + 2*Nat.card (X.ExtraSeams Q) ∧
    Nat.card (X.SeamSplitEdge Q) ≤ Nat.card E + 2*X.branchSurplus + Nat.card (X.ExtraSeams Q) := by
  classical
  let : Fintype (X.ExtraSeams Q) := Fintype.ofFinite _
  let Φ : E ≃ KeptSeamEdge Q ⊕ (X.BranchEdge ⊕ X.ExtraSeams Q) := {
    toFun := fun e => if h : e ∉ Q then Sum.inl ⟨e,h⟩
      else if h' : X.degree e = 2 then Sum.inr (Sum.inr ⟨e,not_not.mp h,h'⟩)
      else Sum.inr (Sum.inl ⟨e,h'⟩)
    invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
    left_inv := by
      intro e
      dsimp only
      split
      · rfl
      · split <;> rfl
    right_inv := by
      intro z
      rcases z with ⟨e,he⟩ | (⟨e,he⟩ | ⟨e,he,h2⟩)
      · simp [he]
      · have hQ : e ∈ Q := by by_contra h; exact he (hq e h)
        simp [hQ,he]
      · simp [he,h2] }
  have hE := Nat.card_congr Φ
  simp only [Nat.card_sum] at hE
  have hs := (X.seamCut Q).sum_degree
  have hsum : (∑ e : X.SeamSplitEdge Q, (X.seamCut Q).degree e) =
      2*Nat.card (KeptSeamEdge Q)+Nat.card (X.SeamSideCopy Q) := by
    rw [Fintype.sum_sum_type]
    simp only [X.seamCut_uncut_degree Q,X.seamCut_copy_degree Q]
    have He (e : KeptSeamEdge Q) : X.degree e.1 = 2 := hq e.1 e.2
    simp [He,Nat.card_eq_fintype_card,Nat.mul_comm]
  rw [hsum] at hs
  have hsplit : Nat.card (X.SeamSplitEdge Q) =
      Nat.card (KeptSeamEdge Q) + Nat.card (X.SeamSideCopy Q) := Nat.card_sum
  have hi := X.pure_branch_surplus_identity hp
  have hb := X.nondegree_two_count_le hp
  simp only [← Nat.card_eq_fintype_card] at hs hi
  omega

/-- The actual normalized corner-link count after arbitrary additional
seam cuts. This also applies to planarizing cuts of degree-two sheets. -/
theorem seam_cut_normalized_vertices :
    Nat.card (X.seamCut Q).NormalVertex + 2 * Nat.card E ≤
      Nat.card X.NormalVertex + 2 * Nat.card (X.SeamSplitEdge Q) := by
  classical
  let G := (X.seamCut Q).germGraph
  let H := X.germGraph
  let p (d : Dart (X.SeamSplitEdge Q)) : Dart E := (X.seamProjection Q d.1,d.2)
  have hp (j : F×Fin 3) (s : Bool) : p (G.endpoint j s) = H.endpoint j s := by
    cases s <;> simp [G,H,p,germGraph,seamCut,seamBoundary,Dart.rev]
  have hmono := Submodule.finrank_mono (graph_kernel_mono G H p hp)
  have hG := G.graphRank_eq_kernel
  have hH := H.graphRank_eq_kernel
  have hineq : G.graphRank ≤ H.graphRank := by rw [hG,hH]; exact_mod_cast hmono
  unfold graphRank at hineq
  simp only [← Nat.card_eq_fintype_card] at hineq
  have hG' : Nat.card G.GraphClass = Nat.card (X.seamCut Q).NormalVertex :=
    Nat.card_congr (X.seamCut Q).germGraphClassEquiv
  have hH' : Nat.card H.GraphClass = Nat.card X.NormalVertex :=
    Nat.card_congr X.germGraphClassEquiv
  rw [hG',hH'] at hineq
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  simp only [Dart,Nat.card_prod,hb] at hineq
  omega

theorem seam_cut_vertex_overhead (hp : ∀ e : E, 1 ≤ X.degree e)
    (hq : ∀ e : E, e ∉ Q → X.degree e = 2) :
    Nat.card (X.seamCut Q).NormalVertex ≤ Nat.card X.NormalVertex + 4*X.branchSurplus+2*Nat.card (X.ExtraSeams Q) := by
  have h := X.seam_cut_normalized_vertices Q
  have he := (X.seam_cut_count_bounds Q hp hq).2
  omega

end SeamCount
end TriComplex
end RandomThresholds
