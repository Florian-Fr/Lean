import RandomThresholds.TopologyRootedCotree
import RandomThresholds.PruningCutRank

/-! Spherical caps of actual short seam cuts selected by rooted
tree-cotree. The untouched leaf count is the only remaining numerical
input to the actual planarization theorem. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical TopComb.TriangulatedSurfaces
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- When normalized chi is already two, actual capping has no boundary
components and the genuine closed core is spherical. -/
theorem normalizedChi_two_cap_sphere
    (hp : ∀ e : E, X.degree e=1 ∨ X.degree e=2)
    (hc : X.DualConnected) (hχ : X.normalizedChi=2) :
    Nat.card X.normalize.BoundaryComponent = 0 ∧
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
  have hcard : Nat.card N.BoundaryComponent=0 := by omega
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

/-- A closed normalized actual surface cut along a nonempty seam set
with the cut-graph Euler count g−1, retaining a connected dual graph,
has an actual single-boundary planar completion. -/
theorem seamCut_sphere_of_touched_count (Q : Set E)
    (hd : ∀ e : E, X.degree e=2)
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d=v)
    (hconn : ∀ d e : Dart E, X.start d=X.start e → X.linkSetoid.r d e)
    (hc : (X.seamCut Q).DualConnected) (hne : Q.Nonempty)
    (hcount : (Nat.card Q : ℤ)-Nat.card (X.SeamTouched Q)=1-X.chi) :
    Nat.card (X.seamCut Q).normalize.BoundaryComponent=1 ∧
    Function.Bijective (X.seamCut Q).normalize.capped.normalProjection ∧
    Nonempty (TopComb.Nerve.Poly (X.seamCut Q).normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.orientable 0).word) := by
  classical
  let : Fintype (KeptSeamEdge Q) := Fintype.ofFinite _
  let : Fintype (X.SeamSideCopy Q) := Fintype.ofFinite _
  let : Fintype (X.SeamSplitEdge Q) := instFintypeSum _ _
  let Z := X.seamCut Q
  have hχ := X.closed_seamCut_normalizedChi_exact Q hd he hv hconn
  have hcχ : Z.normalizedChi=1 := by
    change (X.seamCut Q).normalizedChi=1
    rw [hχ]
    omega
  have hp : ∀ e, Z.degree e=1 ∨ Z.degree e=2 := X.seamCut_degree_one_or_two Q (fun e _ => hd e)
  exact Z.normalizedChi_one_cap_sphere hp hc (X.closed_seamCut_has_free Q hd hne) hcχ


/-- Actual rooted short planarizing seam cut. The original graph roots
need not be unique; each extra root contributes one connector. All
selected cut labels are literal original edges, and the actual cut cap
is a topological sphere. This is unconditional on the rooted-distance
hypothesis, with no planarization supplied as a premise. -/
theorem exists_rooted_short_spherical_cut
    (R : Finset V) (L : ℕ) (H : X.RootDistanceHyp R L)
    (hd : ∀ e : E, X.degree e=2)
    (hc : X.GraphConnected) (hf : X.DualConnected)
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d=v)
    (hconn : ∀ d e : Dart E, X.start d=X.start e → X.linkSetoid.r d e) :
    ∃ Q : Finset E,
      Q.card ≤ (2*L+1)*((2-X.chi).toNat+(R.card-1)) ∧
      Nat.card (X.seamCut (Q : Set E)).normalize.BoundaryComponent ≤ 1 ∧
      Function.Bijective (X.seamCut (Q : Set E)).normalize.capped.normalProjection ∧
      Nonempty (TopComb.Nerve.Poly (X.seamCut (Q : Set E)).normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
        WordSpace (SurfaceType.orientable 0).word) := by
  classical
  obtain ⟨T,U,S,hTF,hTc,hTcard,hTr,hTU,hTS,hUS,hUconn,hUcard,hScard⟩ :=
    X.rooted_tree_cotree_finsets R L H hd hc hf
  let P := X.chooseRootForestPaths R L H
  let A := (T \ X.rootForestEdges R L H) ∪ S
  let Q := P.roleEdges A
  have hQ := X.rooted_cut_roles_subset R L H P T U S hTF hTU hUS
  have hQa := P.roleEdges_card A
  have hA := Finset.card_union_le (T \ X.rootForestEdges R L H) S
  have hbudget : Q.card ≤ (2*L+1)*((2-X.chi).toNat+(R.card-1)) := by
    have hSc : S.card=(2-X.chi).toNat := by rw [← hScard,Int.toNat_natCast]
    have hAc : A.card ≤ (2-X.chi).toNat+(R.card-1) := by
      change A.card ≤ _ at hA
      omega
    exact hQa.trans (Nat.mul_le_mul_left _ hAc)
  have hkeep (e : {e : E // e∈U}) : e.1 ∉ (Q : Set E) :=
    fun h => (Finset.disjoint_left.mp hQ.2) e.2 h
  have hcutc := X.seamCut_dual_connected_of_kept (Q : Set E) hd
    (fun e : {e : E // e∈U} => e.1) hkeep hf.1 hUconn
  refine ⟨Q,hbudget,?_⟩
  let Z := X.seamCut (Q : Set E)
  let : Fintype (KeptSeamEdge (Q : Set E)) := Fintype.ofFinite _
  let : Fintype (X.SeamSideCopy (Q : Set E)) := Fintype.ofFinite _
  let : Fintype (X.SeamSplitEdge (Q : Set E)) := instFintypeSum _ _
  have hp : ∀ e, Z.degree e=1 ∨ Z.degree e=2 := X.seamCut_degree_one_or_two _ (fun e _ => hd e)
  by_cases hne : Q.Nonempty
  · have hconnA : T \ X.rootForestEdges R L H ⊆ A := fun e h => Finset.mem_union_left _ h
    have hr := P.roleEdges_spanning_rank T A hTF hconnA hne hTc
    have hTAS : T∪A=T∪S := by
      ext e
      simp only [A,Finset.mem_union,Finset.mem_sdiff]
      tauto
    rw [hTAS,Finset.card_union_of_disjoint hTS] at hr
    have hcardQ : Nat.card (Q : Set E)=Q.card := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe Q
    have hcardV : Nat.card (X.SeamTouched (Q : Set E))=(X.cutTouched Q).card := by
      let : Fintype (X.SeamTouched (Q : Set E)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun v => X.cutTouched_iff Q v)
    have hcount : (Nat.card (Q : Set E) : ℤ)-Nat.card (X.SeamTouched (Q : Set E)) = 1-X.chi := by
      rw [hcardQ,hcardV]
      change (Q.card : ℤ)-(X.cutTouched Q).card = _ at hr
      rw [← Nat.card_eq_fintype_card] at hr
      push_cast at hr
      omega
    have Hs := X.seamCut_sphere_of_touched_count (Q : Set E) hd he hv hconn hcutc hne hcount
    exact ⟨le_of_eq Hs.1,Hs.2⟩
  · have hzero : Q=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hS0 : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e heS
      have hmem := P.roleEdges_contains A (Finset.mem_union_right _ heS)
      exact hne ⟨e,hmem⟩
    have hχ : X.chi=2 := by rw [hS0] at hScard; simp at hScard; omega
    have hQ0 : Nat.card (Q : Set E)=0 := by rw [hzero]; simp
    have hV0 : Nat.card (X.SeamTouched (Q : Set E))=0 := by
      have : IsEmpty (X.SeamTouched (Q : Set E)) := ⟨by
        rintro ⟨v,e,he,b,hb⟩
        exact hne ⟨e,he⟩⟩
      let : Fintype (X.SeamTouched (Q : Set E)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_isEmpty
    have hcutχ := X.closed_seamCut_normalizedChi_exact (Q : Set E) hd he hv hconn
    rw [hQ0,hV0,hχ] at hcutχ
    have Hs := Z.normalizedChi_two_cap_sphere hp hcutc (by simpa using hcutχ)
    exact ⟨by rw [Hs.1]; decide,Hs.2⟩

end TriComplex
end RandomThresholds
