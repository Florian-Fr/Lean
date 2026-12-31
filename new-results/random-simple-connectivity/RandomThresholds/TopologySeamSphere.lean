import RandomThresholds.TopologyCappedGerms
import RandomThresholds.TopologySeamKernel

/-! A genuine dual-connected cut of normalized Euler characteristic one
has a single actual cap and is spherical. This avoids any topological
boundary surgery during hanging-tree pruning. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical TopComb.TriangulatedSurfaces
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (Q : Set E)
noncomputable local instance : Fintype (KeptSeamEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.SeamSideCopy Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := instFintypeSum _ _

/-- A connected genuine dual spanning tree remains connected after
cutting any seam set disjoint from its actual edge labels. -/
theorem seamCut_dual_connected_of_kept {τ : Type} (hd : ∀ e : E, X.degree e=2)
    (b : τ → E) (hb : ∀ t, b t ∉ Q) (hf : Nonempty F)
    (hc : ∀ f g : F, ((X.dualGraph hd).graphSelect b).graphSetoid.r f g) :
    (X.seamCut Q).DualConnected := by
  refine ⟨hf,fun f g => ?_⟩
  have H := hc f g
  induction H with
  | rel a c h =>
    obtain ⟨t,ha,hc⟩ := h
    change (X.dualGraph hd).endpoint (b t) false = a at ha
    change (X.dualGraph hd).endpoint (b t) true = c at hc
    have hia := (X.dualGraph_incident hd (b t) a).mpr (Or.inl ha.symm)
    have hic := (X.dualGraph_incident hd (b t) c).mpr (Or.inr hc.symm)
    exact .rel _ _ ⟨Sum.inl ⟨b t,hb t⟩,
      (X.seamCut_uncut_incident Q _ _).mpr hia,(X.seamCut_uncut_incident Q _ _).mpr hic⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Any nonempty actual seam set of a closed pure sheet supplies an
actual cut-side boundary edge. -/
theorem closed_seamCut_has_free (hd : ∀ e : E, X.degree e=2)
    (hne : Q.Nonempty) : ∃ e : X.SeamSplitEdge Q, (X.seamCut Q).degree e=1 := by
  classical
  obtain ⟨e,he⟩ := hne
  let : Fintype X.NormalVertex := Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
  obtain ⟨f,j,hj⟩ := X.edges_have_faces_of_degree_two hd e
  let q : X.SeamSideCopy Q := ⟨(f,j),hj ▸ he⟩
  exact ⟨Sum.inr q,X.seamCut_copy_degree Q q⟩

/-- General genuine normalized cut-sheet completion of chi one. -/
theorem normalizedChi_one_cap_sphere
    (hp : ∀ e : E, X.degree e=1 ∨ X.degree e=2)
    (hc : X.DualConnected) (hfree : ∃ e : E, X.degree e=1)
    (hχ : X.normalizedChi=1) :
    Nat.card X.normalize.BoundaryComponent = 1 ∧
    Function.Bijective X.normalize.capped.normalProjection ∧
    Nonempty (TopComb.Nerve.Poly X.normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.orientable 0).word) := by
  classical
  let N := X.normalize
  let C := N.capped
  let : Fintype X.NormalVertex := Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
  let : Fintype N.BoundaryVertex := Fintype.ofFinite _
  let : Fintype N.BoundaryComponent := Fintype.ofFinite _
  let : Fintype N.BoundaryEdge := Fintype.ofFinite _
  have he (e : E) : ∃ f i, (X.boundary f i).1=e := by
    by_contra hn
    have h0 : X.degree e=0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
      exact hn ⟨f,i,hi⟩
    rcases hp e with h|h <;> omega
  have hv := X.normalize_every_vertex_has_edge
  have hl := X.normalized_vertex_link_connected he
  have hg := N.graphConnected_of_dual he hv (X.normalize_dualConnected hc)
  have hgen := N.weak_sheet_genus_nonnegative he hv (fun e => hp e) hl hg (X.normalize_dualConnected hc)
  simp only [chi,← Nat.card_eq_fintype_card] at hgen
  change 0 ≤ (2:ℤ)-X.normalizedChi-Nat.card N.BoundaryComponent at hgen
  rw [hχ] at hgen
  obtain ⟨e,hd⟩ := hfree
  have hpos : 1 ≤ Nat.card N.BoundaryComponent := by
    have : Nonempty N.BoundaryComponent := ⟨N.component (N.boundaryEndpoint ⟨e,hd⟩ false)⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr this
  have hcard : Nat.card N.BoundaryComponent=1 := by omega
  have hcap := N.capped_euler he hv (fun e => hp e) hl
  simp only [chi,← Nat.card_eq_fintype_card] at hcap
  change (Nat.card N.CappedVertex : ℤ)-Nat.card N.CappedEdge+Nat.card N.CappedFace =
    X.normalizedChi+Nat.card N.BoundaryComponent at hcap
  rw [hχ,hcard] at hcap
  have hχ' : C.chi=2 := by
    simp only [chi,← Nat.card_eq_fintype_card]
    omega
  have hCp := N.capped_degree_two he hv (fun e => hp e) hl
  have hCc := N.capped_dualConnected he (X.normalize_dualConnected hc)
  have hCv := N.capped_every_vertex hv
  exact ⟨hcard,C.closed_chi_two_normalProjection_bijective hCp hCc hCv hχ',
    C.closed_chi_two_normalized_sphere hCp hCc hCv hχ'⟩

end TriComplex
end RandomThresholds
