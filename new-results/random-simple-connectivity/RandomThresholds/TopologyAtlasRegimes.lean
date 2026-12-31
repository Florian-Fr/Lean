import RandomThresholds.TopologyMarginRounding

/-! Literal strict and rounded margin support parameters for both random models. -/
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

theorem flag_strict_atlas_parameters
    (q j H m : ℕ) (hp : ∀ e : E,1≤X.degree e)
    (hk : q≤Nat.card X.NormalVertex) (hχ : X.normalizedChi≤2)
    (hd : X.freeEdges.card≤j)
    (hStrict : 3*Nat.card X.NormalVertex≤Nat.card E+2)
    (hTests : Nat.card E+Nat.card (X.ExtraSeams Q)≤m)
    (hm : (m : ℤ)=3*(q : ℤ)-3+H) :
    X.AtlasDefectBounds Q q (H+j+8) := by
  rw [show H+j+8=H+2+j+6 by omega]
  exact X.flag_margin_atlas_parameters Q q j H 2 hp hk hχ hd hStrict (by omega)

theorem lm_strict_atlas_parameters
    (q j H m : ℕ) (hp : ∀ e : E,1≤X.degree e)
    (hk : q≤Nat.card X.NormalVertex) (hχ : X.normalizedChi≤2)
    (hd : X.freeEdges.card≤j)
    (hStrict : 2*Nat.card X.NormalVertex≤Nat.card F)
    (hTests : Nat.card F+Nat.card (X.ExtraSeams Q)≤m)
    (hm : (m : ℤ)=2*(q : ℤ)-2+H) :
    X.AtlasDefectBounds Q q (3*H+j+6) := by
  simpa only [Nat.add_zero] using X.lm_margin_atlas_parameters Q q j H 0 hp hk hχ hd
    (by omega) (by omega)

theorem flag_rounded_margin_atlas_parameters
    (q j H m : ℕ) (η : ℝ) (hη0 : 0≤η) (hη1 : η≤1)
    (hp : ∀ e : E,1≤X.degree e) (hk : q≤Nat.card X.NormalVertex)
    (hχ : X.normalizedChi≤2) (hd : X.freeEdges.card≤j)
    (hMargin : (3-η)*(Nat.card X.NormalVertex : ℝ)≤Nat.card E)
    (hTests : Nat.card E+Nat.card (X.ExtraSeams Q)≤m)
    (hm : m=⌈(3-η)*q⌉₊+H) :
    X.AtlasDefectBounds Q q (2*H+⌈η*q⌉₊+j+6) := by
  obtain ⟨_,_,hhi,hlo⟩ := rounded_margin_parameters 3 q (Nat.card X.NormalVertex) (Nat.card E) m
    (Nat.card (X.ExtraSeams Q)) H η (by decide) hη0 hη1 hk hMargin hTests hm
  have h := X.flag_margin_atlas_parameters Q q j H (⌈η*q⌉₊+H) hp hk hχ hd hlo hhi
  have heq : H+(⌈η*q⌉₊+H)+j+6=2*H+⌈η*q⌉₊+j+6 := by omega
  rw [← heq]
  exact h

theorem lm_rounded_margin_atlas_parameters
    (q j H m : ℕ) (η : ℝ) (hη0 : 0≤η) (hη1 : η≤1)
    (hp : ∀ e : E,1≤X.degree e) (hk : q≤Nat.card X.NormalVertex)
    (hχ : X.normalizedChi≤2) (hd : X.freeEdges.card≤j)
    (hMargin : (2-η)*(Nat.card X.NormalVertex : ℝ)≤Nat.card F)
    (hTests : Nat.card F+Nat.card (X.ExtraSeams Q)≤m)
    (hm : m=⌈(2-η)*q⌉₊+H) :
    X.AtlasDefectBounds Q q (6*H+3*⌈η*q⌉₊+j+6) := by
  obtain ⟨_,_,hhi,hlo⟩ := rounded_margin_parameters 2 q (Nat.card X.NormalVertex) (Nat.card F) m
    (Nat.card (X.ExtraSeams Q)) H η (by decide) hη0 hη1 hk hMargin hTests hm
  have h := X.lm_margin_atlas_parameters Q q j H (⌈η*q⌉₊+H) hp hk hχ hd hlo hhi
  have heq : 3*(H+(⌈η*q⌉₊+H))+j+6=6*H+3*⌈η*q⌉₊+j+6 := by omega
  rw [← heq]
  exact h

end TriComplex
end RandomThresholds
