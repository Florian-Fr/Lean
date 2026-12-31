import RandomThresholds.TopologyHalfSlabEuler
import RandomThresholds.PlanarEnumerationCapRepairLabels
import RandomThresholds.PlanarEnumerationCapSimple

/-! Actual selective fan repair of an Euler-two capped seam cut is
a genuine combinatorial sphere. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).normalize.BoundaryComponent := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).normalize.BoundaryVertex := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).normalize.BoundaryEdge := Fintype.ofFinite _
noncomputable abbrev repairedCap := (X.seamCapped Q).fanSubdivision (X.capRepairEdges Q) (X.capRepairFaces Q)

theorem seamCapped_degree_two_of_closed (hd : ∀ e : E,X.degree e=2) :
    ∀ e, (X.seamCapped Q).degree e=2 := by
  classical
  let Z := X.seamCut Q
  let N := Z.normalize
  have hp := X.seamCut_degree_one_or_two Q (fun e _ => hd e)
  have he (e : X.SeamSplitEdge Q) : ∃ f j, (Z.boundary f j).1=e := by
    by_contra hn
    have h0 : Z.degree e=0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hf).2
      exact hn ⟨f,j,hj⟩
    have h := hp e
    change Z.degree e=1 ∨ Z.degree e=2 at h
    omega
  exact N.capped_degree_two he Z.normalize_every_vertex_has_edge hp (Z.normalized_vertex_link_connected he)

theorem repairedCap_sphere
    (hE : X.SimpleEdges) (hF : X.SimpleFaces) (hd : ∀ e : E,X.degree e=2)
    (hDual : (X.seamCut Q).DualConnected)
    (hEuler : (X.seamCut Q).normalizedChi + Nat.card (X.seamCut Q).normalize.BoundaryComponent=2) :
    letI : DecidableEq ((X.seamCapped Q).FanVertex (X.capRepairEdges Q) (X.capRepairFaces Q)) := Classical.decEq _
    (X.repairedCap Q).simplePrecomplex.IsCombinatorialSphere 2 := by
  classical
  let Z := X.seamCut Q
  let N := Z.normalize
  let Y := X.seamCapped Q
  let A := X.capRepairEdges Q
  let B := X.capRepairFaces Q
  let U := X.repairedCap Q
  let : Fintype (Y.AffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : Fintype (Y.UnaffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : ∀ f : Y.AffectedFace A B, Fintype (Y.FanRole A B f) := fun f => Fintype.ofFinite _
  let : Fintype (MidEdge A) := Fintype.ofFinite _
  let : Fintype (Y.FanVertex A B) := Fintype.ofFinite _
  let : Fintype (Y.FanEdge A B) := Fintype.ofFinite _
  let : Fintype (Y.FanFace A B) := Fintype.ofFinite _
  let : Fintype U.NormalVertex := Fintype.ofSurjective (Quotient.mk U.linkSetoid) Quotient.mk_surjective
  have hp := X.seamCut_degree_one_or_two Q (fun e _ => hd e)
  have he (e : X.SeamSplitEdge Q) : ∃ f j, (Z.boundary f j).1=e := by
    by_contra hn
    have h0 : Z.degree e=0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hf).2
      exact hn ⟨f,j,hj⟩
    have h := hp e
    change Z.degree e=1 ∨ Z.degree e=2 at h
    omega
  have hv := Z.normalize_every_vertex_has_edge
  have hlink := Z.normalized_vertex_link_connected he
  have hcd := X.seamCapped_degree_two_of_closed Q hd
  have hve := N.capped_every_vertex hv
  have he' (e : N.CappedEdge) : ∃ f j, (Y.boundary f j).1=e := by
    obtain ⟨a,b,_,hh⟩ := Y.exists_dual_endpoints hcd e
    exact ⟨a,(hh a).mpr (Or.inl rfl)⟩
  have hconn : ∀ d e : Dart (X.SeamSplitEdge Q),N.start d=N.start e → N.linkSetoid.r d e := by
    intro d e h
    exact (Z.normalize_start_eq_iff d e).mp h
  have hconnY := N.capped_connected_germs hconn
  have hDY : Y.DualConnected := N.capped_dualConnected he (Z.normalize_dualConnected hDual)
  have hchi := N.capped_euler he hv hp hlink
  have hYchi : Y.chi=2 := by
    simp only [chi,← Nat.card_eq_fintype_card] at hchi ⊢
    change (Nat.card N.CappedVertex : ℤ)-Nat.card N.CappedEdge+Nat.card N.CappedFace =
      Z.normalizedChi+Nat.card N.BoundaryComponent at hchi
    change Z.normalizedChi+Nat.card N.BoundaryComponent=2 at hEuler
    change (Nat.card N.CappedVertex : ℤ)-Nat.card N.CappedEdge+Nat.card N.CappedFace=2
    exact hchi.trans hEuler
  have hUchi : U.chi=2 := by
    have H := Y.fan_chi_preserved A B
    simp only [chi,← Nat.card_eq_fintype_card] at hYchi ⊢
    change (Nat.card (Y.FanVertex A B) : ℤ)-Nat.card (Y.FanEdge A B)+Nat.card (Y.FanFace A B)=2
    omega
  have hUd (e : Y.FanEdge A B) : U.degree e=2 := by
    rcases e with e|(⟨e,b⟩|⟨f,p⟩)
    · exact (Y.fan_boundary_degree A B _ e.1 rfl).trans (hcd e.1)
    · exact (Y.fan_boundary_degree A B _ e.1 rfl).trans (hcd e.1)
    · exact Y.fan_radial_degree A B f p
  have hsimple := X.cap_repair_simple Q hE hF
  exact U.simple_sphere_of_closed_normalized hsimple.1 hsimple.2 hUd (Y.fan_dual_connected A B hDY)
    hUchi (Y.fan_connected_germs A B hconnY he') (Y.fan_every_vertex A B hve)

theorem repairedCap_role_budget
    (hd : ∀ e : E,X.degree e=2)
    (he : ∀ e : E,∃ f : F,X.incident e f)
    (hv : ∀ v : V,∃ d : Dart E,X.start d=v)
    (hconn : ∀ d e : Dart E,X.start d=X.start e → X.linkSetoid.r d e) :
    Nat.card ((X.seamCapped Q).FanVertex (X.capRepairEdges Q) (X.capRepairFaces Q)) ≤
      Nat.card V+24*Nat.card Q ∧
    Nat.card ((X.seamCapped Q).FanFace (X.capRepairEdges Q) (X.capRepairFaces Q)) ≤
      Nat.card F+86*Nat.card Q ∧
    Nat.card (X.capRepairLost Q) ≤ 2*Nat.card Q := by
  classical
  let Y := X.seamCapped Q
  let A := X.capRepairEdges Q
  let B := X.capRepairFaces Q
  let : Fintype (Y.AffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : Fintype (Y.UnaffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : ∀ f : Y.AffectedFace A B, Fintype (Y.FanRole A B f) := fun _ => Fintype.ofFinite _
  have hC := X.seam_cap_vertex_face_budget Q hd he hv hconn
  have hS := X.seamSideCopy_card Q hd
  have hR := X.cap_repair_overhead Q (fun e _ => hd e)
    (fun e => by
      convert (le_of_eq (X.seamCapped_degree_two_of_closed Q hd e)) using 1
      unfold degree
      congr 1
      ext f
      simp)
  have hL := X.cap_repair_lost_card Q
  have hU : Nat.card (Y.UnaffectedFace A B) ≤ Nat.card ((X.seamCut Q).normalize.CappedFace) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hF : Nat.card (Y.FanFace A B) ≤ Nat.card F+86*Nat.card Q := by
    change Nat.card (Y.UnaffectedFace A B ⊕ (Σ f : Y.AffectedFace A B,Y.FanRole A B f)) ≤ _
    rw [Nat.card_sum]
    change Nat.card (Y.FanVertex A B) ≤ Nat.card ((X.seamCut Q).normalize.CappedVertex)+10*Nat.card (X.SeamSideCopy Q) ∧
      Nat.card (Σ f : Y.AffectedFace A B,Y.FanRole A B f) ≤42*Nat.card (X.SeamSideCopy Q) at hR
    omega
  exact ⟨by omega,hF,by omega⟩

end TriComplex
end RandomThresholds
