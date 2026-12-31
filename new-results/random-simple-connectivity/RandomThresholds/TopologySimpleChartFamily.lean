import RandomThresholds.TopologyRootedRepairedChart
import RandomThresholds.PlanarEnumerationCapRepairSurjectivity

/-! Genuine simple spherical chart family with sharp quantitative role
and lost-face budget. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable (hd : ∀ e : E, X.degree e=2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b=v)
variable (hconn : ∀ d e : Dart E, X.start d=X.start e → X.linkSetoid.r d e)

noncomputable local instance : Fintype (X.HalfAffected r k i) :=
  Fintype.ofInjective (fun f : X.HalfAffected r k i => f.1) Subtype.val_injective
noncomputable local instance : Fintype (X.UnaffectedFace (X.halfSlabEdges r k i) ∅) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅ => f.1) Subtype.val_injective
noncomputable local instance (f : X.HalfAffected r k i) :
    Fintype (X.FanRole (X.halfSlabEdges r k i) ∅ f) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfMid r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanV r k i) := instFintypeSum _ _
noncomputable local instance : Fintype (X.HalfFanE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanF r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfCutE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.halfCut r k i).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.halfCut r k i).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.HalfSheetClass r k i) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetVertex (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetEdge (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryEdge := Fintype.ofFinite _

noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedFace := instFintypeSum _ _
noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedVertex := instFintypeSum _ _
noncomputable local instance (priority := 2000) (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).CappedEdge := instFintypeSum _ _

noncomputable abbrev halfRepaired
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)
    (c : X.HalfSheetClass r k i) :=
  (X.halfSheet r k i he c).capped.repairedCap (Q c : Set _)

abbrev HalfRepairedV
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)
    (c : X.HalfSheetClass r k i) :=
  ((X.halfSheet r k i he c).capped.seamCapped (Q c : Set _)).FanVertex
    ((X.halfSheet r k i he c).capped.capRepairEdges (Q c : Set _))
    ((X.halfSheet r k i he c).capped.capRepairFaces (Q c : Set _))

abbrev HalfRepairedF
    (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)
    (c : X.HalfSheetClass r k i) :=
  ((X.halfSheet r k i he c).capped.seamCapped (Q c : Set _)).FanFace
    ((X.halfSheet r k i he c).capped.capRepairEdges (Q c : Set _))
    ((X.halfSheet r k i he c).capped.capRepairFaces (Q c : Set _))

include hc hd he hv hconn in
/-- Actual spherical triangulations, with the sharp role and lost-face
budget and no abstract sphere or chart witnesses assumed. -/
theorem halfSlab_repaired_chart_family (hE : X.SimpleEdges) (hF : X.SimpleFaces) :
    ∃ Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge,
      (∑ c : X.HalfSheetClass r k i,(Q c).card) ≤ (2*k+7)*(2-X.chi).toNat ∧
      (∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedV r k i he Q c)) ≤
        Nat.card V+8*Nat.card (X.HalfMid r k i)+24*((2*k+7)*(2-X.chi).toNat) ∧
      (∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedF r k i he Q c)) ≤
        Nat.card F+10*Nat.card (X.HalfMid r k i)+86*((2*k+7)*(2-X.chi).toNat) ∧
      (∑ c : X.HalfSheetClass r k i,Nat.card ((X.halfSheet r k i he c).capped.capRepairLost (Q c : Set _))) ≤
        2*((2*k+7)*(2-X.chi).toNat) ∧
      ∀ c : X.HalfSheetClass r k i,
        letI : DecidableEq (X.HalfRepairedV r k i he Q c) := Classical.decEq _
        (X.halfRepaired r k i he Q c).SimpleEdges ∧
        (X.halfRepaired r k i he Q c).SimpleFaces ∧
        (X.halfRepaired r k i he Q c).simplePrecomplex.IsCombinatorialSphere 2 := by
  classical
  have hChoose (c : X.HalfSheetClass r k i) :
      ∃ P : Finset (X.halfSheet r k i he c).CappedEdge,
        P.card ≤ (2*k+7)*((X.halfSheetEulerGenus r k i he c).toNat+
          ((X.halfSheetRoots hc r k i hd he hv hconn c).card-1)) ∧
        Nat.card (((X.halfSheet r k i he c).capped.seamCapped (P : Set _)).FanVertex
          ((X.halfSheet r k i he c).capped.capRepairEdges (P : Set _))
          ((X.halfSheet r k i he c).capped.capRepairFaces (P : Set _))) ≤
            Nat.card (X.halfSheet r k i he c).CappedVertex+24*P.card ∧
        Nat.card (((X.halfSheet r k i he c).capped.seamCapped (P : Set _)).FanFace
          ((X.halfSheet r k i he c).capped.capRepairEdges (P : Set _))
          ((X.halfSheet r k i he c).capped.capRepairFaces (P : Set _))) ≤
            Nat.card (X.halfSheet r k i he c).CappedFace+86*P.card ∧
        Nat.card ((X.halfSheet r k i he c).capped.capRepairLost (P : Set _)) ≤ 2*P.card ∧
        (let U := (X.halfSheet r k i he c).capped.repairedCap (P : Set _)
         letI : DecidableEq (((X.halfSheet r k i he c).capped.seamCapped (P : Set _)).FanVertex
          ((X.halfSheet r k i he c).capped.capRepairEdges (P : Set _))
          ((X.halfSheet r k i he c).capped.capRepairFaces (P : Set _))) := Classical.decEq _
         U.SimpleEdges ∧ U.SimpleFaces ∧ U.simplePrecomplex.IsCombinatorialSphere 2) := by
    let Z := X.halfCut r k i
    let hz := X.halfCut_every_edge r k i he
    let S := X.halfSheet r k i he c
    let C := S.capped
    have hp (e : Z.SheetEdge hz c) : S.degree e=1 ∨ S.degree e=2 := by
      rw [Z.sheet_degree hz]
      exact X.halfCut_degrees r k i hd e.1
    have heS := Z.sheet_every_edge hz (c:=c)
    have hvS := Z.sheet_every_vertex hz (c:=c)
    have hl := Z.sheet_connected_links hz (c:=c)
    have hcd := S.capped_degree_two heS hvS hp hl
    have hev (e : S.CappedEdge) : ∃ f : S.CappedFace, C.incident e f := by
      obtain ⟨a,b,_,hh⟩ := C.exists_dual_endpoints hcd e
      exact ⟨a,(hh a).mpr (Or.inl rfl)⟩
    have hvC (v : S.CappedVertex) : ∃ d : Dart S.CappedEdge, C.start d=v := by
      obtain ⟨e,b,h⟩ := S.capped_every_vertex hvS v
      exact ⟨(e,b),h⟩
    have hcC := S.capped_connected_germs (Z.sheet_linkEquiv hz (c:=c))
    have hcg := S.capped_graphConnected (Z.sheet_graphConnected hz c)
    have hcf := S.capped_dualConnected heS (Z.sheet_dualConnected hz c)
    have hsimple := S.capped_simple (X.halfSheet_simple_edges r k i he hE c)
      (X.halfSheet_simple_faces r k i he hE hF c)
    obtain ⟨P,hP,hV,hF,hL,hSphere⟩ := C.exists_rooted_repaired_chart
      (X.halfSheetRoots hc r k i hd he hv hconn c) (k+3)
      (X.halfSheet_rootDistance hc r k i hd he hv hconn c)
      hsimple.1 hsimple.2 hcd hcg hcf hev hvC hcC
    have hgen : 2-C.chi = X.halfSheetEulerGenus r k i he c := by
      unfold chi halfSheetEulerGenus
      simp only [← Nat.card_eq_fintype_card]
      ring
    rw [hgen,show 2*(k+3)+1=2*k+7 by omega] at hP
    exact ⟨P,hP,hV,hF,hL,hSphere⟩
  choose Q hQ hV hF' hL hSphere using hChoose
  let g (c : X.HalfSheetClass r k i) := X.halfSheetEulerGenus r k i he c
  let R (c : X.HalfSheetClass r k i) := (X.halfSheetRoots hc r k i hd he hv hconn c).card
  have hg (c) : 0≤g c := X.halfSheetEulerGenus_nonneg r k i hd he c
  have hR (c) : 1≤R c := Finset.card_pos.mpr (X.halfSheetRoots_nonempty hc r k i hd he hv hconn c)
  have H := X.halfSheet_genus_root_budget hc r k i hd he hv hconn
  have hsum (c : X.HalfSheetClass r k i) : (((g c).toNat+(R c-1) : ℕ) : ℤ) = g c+(R c : ℤ)-1 := by
    push_cast
    rw [Int.toNat_of_nonneg (hg c),Int.ofNat_sub (hR c)]
    ring
  have hS : (∑ c : X.HalfSheetClass r k i,((R c : ℤ)-1)) ≥ 0 :=
    Finset.sum_nonneg (fun c _ => by have := hR c; omega)
  have hS' : (∑ c : X.HalfSheetClass r k i,((g c).toNat+(R c-1))) ≤ (2-X.chi).toNat := by
    have hcast : ((∑ c : X.HalfSheetClass r k i,((g c).toNat+(R c-1)) : ℕ) : ℤ) =
        (∑ c : X.HalfSheetClass r k i,g c)+(∑ c : X.HalfSheetClass r k i,((R c : ℤ)-1)) := by
      rw [Nat.cast_sum]
      have HH : (∑ c : X.HalfSheetClass r k i, (((g c).toNat+(R c-1) : ℕ) : ℤ)) =
          ∑ c : X.HalfSheetClass r k i, (g c+((R c : ℤ)-1)) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hsum]
        ring
      rw [HH,Finset.sum_add_distrib]
    change 2-X.chi = (∑ c : X.HalfSheetClass r k i,g c)+2*(∑ c : X.HalfSheetClass r k i,((R c : ℤ)-1)) at H
    have hI : ((∑ c : X.HalfSheetClass r k i,((g c).toNat+(R c-1)) : ℕ) : ℤ) ≤ 2-X.chi := by omega
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat hI
  have hQA : (∑ c : X.HalfSheetClass r k i,(Q c).card) ≤ (2*k+7)*(2-X.chi).toNat := by
    calc
      _ ≤ ∑ c : X.HalfSheetClass r k i, (2*k+7)*((g c).toNat+(R c-1)) :=
        Finset.sum_le_sum (fun c _ => hQ c)
      _ = (2*k+7)*(∑ c : X.HalfSheetClass r k i, ((g c).toNat+(R c-1))) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hS'
  have hv1 := X.halfSlab_capped_vertex_budget hc r k i hd he hv hconn
  have hf1 := X.halfSlab_capped_face_budget hc r k i hd he
  have hv2 := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hV c)
  have hf2 := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hF' c)
  have hl2 := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hL c)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hv2 hf2
  rw [← Finset.mul_sum] at hl2
  change (∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedV r k i he Q c)) ≤ _ at hv2
  change (∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedF r k i he Q c)) ≤ _ at hf2
  exact ⟨Q,hQA,by omega,by omega,by omega,hSphere⟩

end TriComplex
end RandomThresholds
