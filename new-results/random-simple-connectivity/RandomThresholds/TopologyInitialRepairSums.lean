import RandomThresholds.TopologyInitialSheetRepair

/-! Summed exact initial repair sheet counts and Euler genus budget. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hq : ∀ e : E,e∉Q → X.degree e=2)
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).SheetClass := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetVertex (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetEdge (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryEdge := Fintype.ofFinite _

noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.UnaffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass)
    (f : (X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :
    Fintype ((X.generalSheet Q he c).capped.FanRole
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces f) :=
  Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedF Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedV Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedE Q he c) := Fintype.ofFinite _

include hq in
theorem generalSeam_boundary_sum :
    (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.generalSheet Q he c).BoundaryEdge) =
      Nat.card (X.SeamSideCopy Q) := by
  let Z := X.seamCut Q
  have H := Nat.card_congr (Z.sheetBoundaryEdgeEquiv (X.generalSeam_every_edge Q he))
  rw [Nat.card_sigma] at H
  exact H.trans (Nat.card_congr (X.capBoundaryCopyEquiv Q hq))

include hq in
theorem generalSeam_capped_vertex_budget :
    (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.generalSheet Q he c).CappedVertex) ≤
      Nat.card X.NormalVertex+3*Nat.card (X.SeamSideCopy Q) := by
  let Z := X.seamCut Q
  have H := Z.sheet_capped_vertex_count (X.generalSeam_every_edge Q he)
  have hB : Nat.card Z.normalize.BoundaryComponent ≤ Nat.card Z.normalize.BoundaryEdge := by
    let N := Z.normalize
    let f : N.BoundaryEdge → N.BoundaryComponent := fun e => N.component (N.boundaryEndpoint e false)
    apply Nat.card_le_card_of_surjective f
    intro c
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective c
    obtain ⟨e,b,h⟩ := v.2
    have hh : N.boundaryEndpoint e b=v := Subtype.ext h
    refine ⟨e,?_⟩
    cases b
    · exact congrArg N.component hh
    · exact (N.component_edge e).trans (congrArg N.component hh)
  have hb := Nat.card_congr (X.capBoundaryCopyEquiv Q hq)
  have hv := X.generalSeam_normalized_vertex_budget Q
  change (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.generalSheet Q he c).CappedVertex) =
    Nat.card Z.NormalVertex+Nat.card Z.normalize.BoundaryComponent at H
  change Nat.card Z.normalize.BoundaryEdge=Nat.card (X.SeamSideCopy Q) at hb
  change Nat.card Z.NormalVertex≤_ at hv
  omega

include hq in
theorem generalSeam_capped_face_count :
    (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.generalSheet Q he c).CappedFace) =
      Nat.card F+Nat.card (X.SeamSideCopy Q) := by
  let Z := X.seamCut Q
  have H := Z.sheet_capped_face_count (X.generalSeam_every_edge Q he)
  have hb := Nat.card_congr (X.capBoundaryCopyEquiv Q hq)
  change (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.generalSheet Q he c).CappedFace) =
    Nat.card F+Nat.card Z.normalize.BoundaryEdge at H
  rw [hb] at H
  exact H

include hq in
theorem initialRepairedSheet_role_budget (c : (X.seamCut Q).SheetClass) :
    Nat.card (X.InitialRepairedV Q he c) ≤
      Nat.card (X.generalSheet Q he c).CappedVertex+10*Nat.card (X.generalSheet Q he c).BoundaryEdge ∧
    Nat.card (X.InitialRepairedF Q he c) ≤
      Nat.card (X.generalSheet Q he c).CappedFace+42*Nat.card (X.generalSheet Q he c).BoundaryEdge ∧
    Nat.card (X.generalSheet Q he c).initialRepairLost≤Nat.card (X.generalSheet Q he c).BoundaryEdge := by
  classical
  let S := X.generalSheet Q he c
  have h := S.initialRepair_overhead (fun e => by
    convert (le_of_eq (X.generalSheet_capped_degree Q he hq c e)) using 1
    unfold degree
    congr 1
    ext f
    simp
    rfl)
  let Y := S.capped
  let A := S.initialRepairEdges
  let B := S.initialRepairFaces
  have hU : Nat.card (Y.UnaffectedFace A B)≤Nat.card S.CappedFace :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  refine ⟨h.1,?_,h.2.2⟩
  change Nat.card (Y.UnaffectedFace A B ⊕ (Σ f : Y.AffectedFace A B,Y.FanRole A B f)) ≤ Nat.card S.CappedFace+42*Nat.card S.BoundaryEdge
  rw [Nat.card_sum]
  have hh := h.2.1
  change Nat.card (Σ f : Y.AffectedFace A B,Y.FanRole A B f) ≤42*Nat.card S.BoundaryEdge at hh
  omega

include hq in
theorem initialRepairedSheet_total_roles :
    (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.InitialRepairedV Q he c)) ≤
      Nat.card X.NormalVertex+13*Nat.card (X.SeamSideCopy Q) ∧
    (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.InitialRepairedF Q he c)) ≤
      Nat.card F+43*Nat.card (X.SeamSideCopy Q) ∧
    (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.generalSheet Q he c).initialRepairLost) ≤
      Nat.card (X.SeamSideCopy Q) := by
  have hV := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (X.initialRepairedSheet_role_budget Q he hq c).1)
  have hF := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (X.initialRepairedSheet_role_budget Q he hq c).2.1)
  have hLost := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (X.initialRepairedSheet_role_budget Q he hq c).2.2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hV hF
  have hV' := X.generalSeam_capped_vertex_budget Q he hq
  have hF' := X.generalSeam_capped_face_count Q he hq
  have hB := X.generalSeam_boundary_sum Q he hq
  exact ⟨by omega,by omega,by omega⟩

noncomputable def initialRepairedGenus (c : (X.seamCut Q).SheetClass) : ℤ :=
  2-(Nat.card (X.InitialRepairedV Q he c) : ℤ)+Nat.card (X.InitialRepairedE Q he c)-
    Nat.card (X.InitialRepairedF Q he c)

include hq in
theorem initialRepairedGenus_eq_capped (c : (X.seamCut Q).SheetClass) :
    X.initialRepairedGenus Q he c=2-(X.generalSheet Q he c).capped.chi := by
  let S := X.generalSheet Q he c
  have h := S.capped.fan_chi_preserved S.initialRepairEdges S.initialRepairFaces
  unfold initialRepairedGenus chi
  simp only [← Nat.card_eq_fintype_card]
  change 2-(Nat.card (S.capped.FanVertex S.initialRepairEdges S.initialRepairFaces) : ℤ)+
    Nat.card (S.capped.FanEdge S.initialRepairEdges S.initialRepairFaces) -
    Nat.card (S.capped.FanFace S.initialRepairEdges S.initialRepairFaces) =
    2-(Nat.card S.CappedVertex-Nat.card S.CappedEdge+Nat.card S.CappedFace)
  omega

include hq in
theorem initialRepairedGenus_nonneg (c : (X.seamCut Q).SheetClass) :
    0≤X.initialRepairedGenus Q he c := by
  classical
  let Z := X.seamCut Q
  let hz := X.generalSeam_every_edge Q he
  let S := X.generalSheet Q he c
  have hp (e : Z.SheetEdge hz c) : S.degree e=1 ∨ S.degree e=2 := by
    rw [Z.sheet_degree hz]
    exact X.seamCut_degree_one_or_two Q hq e.1
  have h := S.weak_sheet_genus_nonnegative (Z.sheet_every_edge hz) (Z.sheet_every_vertex hz)
    hp (Z.sheet_connected_links hz) (Z.sheet_graphConnected hz c) (Z.sheet_dualConnected hz c)
  have hχ := S.capped_euler (Z.sheet_every_edge hz) (Z.sheet_every_vertex hz)
    hp (Z.sheet_connected_links hz)
  rw [X.initialRepairedGenus_eq_capped Q he hq c]
  change 0≤2-S.capped.chi
  omega

include hq in
theorem initialRepaired_genus_sum (hc : X.DualConnected) :
    (∑ c : (X.seamCut Q).SheetClass,X.initialRepairedGenus Q he c) ≤
      3*(Nat.card (X.SeamSideCopy Q) : ℤ)+2-X.normalizedChi := by
  classical
  let Z := X.seamCut Q
  let hz := X.generalSeam_every_edge Q he
  have hχ := Z.sheet_chi_sum hz
  have H (c : Z.SheetClass) : X.initialRepairedGenus Q he c ≤ 2-(X.generalSheet Q he c).chi := by
    let S := X.generalSheet Q he c
    have hp (e : Z.SheetEdge hz c) : S.degree e=1 ∨ S.degree e=2 := by
      rw [Z.sheet_degree hz]
      exact X.seamCut_degree_one_or_two Q hq e.1
    have hcap := S.capped_euler (Z.sheet_every_edge hz) (Z.sheet_every_vertex hz)
      hp (Z.sheet_connected_links hz)
    have hnon : 0≤(Fintype.card S.BoundaryComponent : ℤ) := by positivity
    rw [X.initialRepairedGenus_eq_capped Q he hq c]
    change 2-S.capped.chi≤2-S.chi
    omega
  have Hsum := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => H c)
  rw [Finset.sum_sub_distrib] at Hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at Hsum
  have hn := X.generalSeam_sheet_count Q hc
  have hcut := X.generalSeam_normalized_chi_lower Q he
  have hχ' : (∑ c : Z.SheetClass,(X.generalSheet Q he c).chi)=Z.normalizedChi := by
    simpa only [chi,normalizedChi,← Nat.card_eq_fintype_card] using hχ
  change (∑ c : Z.SheetClass,X.initialRepairedGenus Q he c) ≤
    (Nat.card Z.SheetClass : ℤ)*2-(∑ c : Z.SheetClass,(X.generalSheet Q he c).chi) at Hsum
  rw [hχ'] at Hsum
  change Nat.card Z.SheetClass≤Nat.card (X.SeamSideCopy Q)+1 at hn
  change X.normalizedChi-(Nat.card (X.SeamSideCopy Q) : ℤ)≤Z.normalizedChi at hcut
  change (∑ c : Z.SheetClass,X.initialRepairedGenus Q he c)≤_
  omega

include hq in
theorem initialRepaired_edge_budget (c : (X.seamCut Q).SheetClass) :
    Nat.card (X.InitialRepairedE Q he c)≤2*Nat.card (X.InitialRepairedF Q he c) := by
  classical
  let S := X.generalSheet Q he c
  let Y := S.capped
  let A := S.initialRepairEdges
  let B := S.initialRepairFaces
  let U := X.initialRepairedSheet Q he c
  have hcd := X.generalSheet_capped_degree Q he hq c
  have hUd (e : Y.FanEdge A B) : U.degree e=2 := by
    rcases e with e|(⟨e,b⟩|⟨f,p⟩)
    · exact (Y.fan_boundary_degree A B _ e.1 rfl).trans (hcd e.1)
    · exact (Y.fan_boundary_degree A B _ e.1 rfl).trans (hcd e.1)
    · exact Y.fan_radial_degree A B f p
  have h := U.sum_degree
  simp only [hUd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at h
  change (Nat.card (X.InitialRepairedE Q he c))*2=3*Nat.card (X.InitialRepairedF Q he c) at h
  omega

include hq in
theorem initialRepaired_edge_sum :
    (∑ c : (X.seamCut Q).SheetClass,Nat.card (X.InitialRepairedE Q he c)) ≤
      2*(Nat.card F+43*Nat.card (X.SeamSideCopy Q)) := by
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => X.initialRepaired_edge_budget Q he hq c)
  rw [← Finset.mul_sum] at H
  have H' := (X.initialRepairedSheet_total_roles Q he hq).2.1
  omega

theorem initialRepairedGenus_eq_chi (c : (X.seamCut Q).SheetClass) :
    X.initialRepairedGenus Q he c=2-(X.initialRepairedSheet Q he c).chi := by
  unfold initialRepairedGenus chi
  simp only [← Nat.card_eq_fintype_card]
  ring

include hq in
theorem initialRepaired_genus_plus_sheet_sum (hc : X.DualConnected) :
    (∑ c : (X.seamCut Q).SheetClass,((X.initialRepairedGenus Q he c).toNat+1)) ≤
      (4*(Nat.card (X.SeamSideCopy Q) : ℤ)+3-X.normalizedChi).toNat := by
  have hG := X.initialRepaired_genus_sum Q he hq hc
  have hN := X.generalSeam_sheet_count Q hc
  have h : ((∑ c : (X.seamCut Q).SheetClass,((X.initialRepairedGenus Q he c).toNat+1) : ℕ) : ℤ) =
      (∑ c : (X.seamCut Q).SheetClass,X.initialRepairedGenus Q he c) + Nat.card (X.seamCut Q).SheetClass := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg (X.initialRepairedGenus_nonneg Q he hq _),
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
  have H : ((∑ c : (X.seamCut Q).SheetClass,((X.initialRepairedGenus Q he c).toNat+1) : ℕ) : ℤ) ≤
      4*(Nat.card (X.SeamSideCopy Q) : ℤ)+3-X.normalizedChi := by omega
  simpa only [Int.toNat_natCast] using Int.toNat_le_toNat H

end TriComplex
end RandomThresholds
