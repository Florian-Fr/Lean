import RandomThresholds.TopologyChartLost

/-! Exact auxiliary face count from the actual original coverage injection. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (r : V) (k : ℕ) (i : Fin k)
variable (hd : ∀ e : E, X.degree e=2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b=v)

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

variable (Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge)

abbrev HalfChartFace := Σ c : X.HalfSheetClass r k i,X.HalfRepairedF r k i he Q c
abbrev HalfChartAux := {u : X.HalfChartFace r k i he Q //
  X.halfRepairedFaceLabel r k i he Q u.1 u.2=none}
abbrev HalfChartGood := {u : X.HalfChartFace r k i he Q //
  X.halfRepairedFaceLabel r k i he Q u.1 u.2≠none}

noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.HalfRepairedF r k i he Q c) := by
  let C := (X.halfSheet r k i he c).capped
  let Y := C.seamCapped (Q c : Set _)
  let A := C.capRepairEdges (Q c : Set _)
  let B := C.capRepairFaces (Q c : Set _)
  let : Fintype (Y.AffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : Fintype (Y.UnaffectedFace A B) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let : ∀ f : Y.AffectedFace A B,Fintype (Y.FanRole A B f) := fun _ => Fintype.ofFinite _
  exact Fintype.ofFinite _

theorem halfChart_aux_count :
    Nat.card (X.HalfChartAux r k i he Q)+Nat.card F ≤
      (∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedF r k i he Q c))+
      Nat.card (X.halfRepairedLost r k i he Q) := by
  classical
  let T := X.HalfChartFace r k i he Q
  let A := X.HalfChartAux r k i he Q
  let G := X.HalfChartGood r k i he Q
  let R := {f : F // f∉X.halfRepairedLost r k i he Q}
  let c (a : R) := Classical.choose (X.halfRepairedFaceLabel_cover r k i he Q a.2)
  let f (a : R) := Classical.choose (Classical.choose_spec (X.halfRepairedFaceLabel_cover r k i he Q a.2))
  have hcf (a : R) : X.halfRepairedFaceLabel r k i he Q (c a) (f a)=some a.1 :=
    Classical.choose_spec (Classical.choose_spec (X.halfRepairedFaceLabel_cover r k i he Q a.2))
  let inj (a : R) : G := ⟨⟨c a,f a⟩,by simp [hcf]⟩
  have hinj (a : R) : X.halfRepairedFaceLabel r k i he Q (inj a).1.1 (inj a).1.2=some a.1 := hcf a
  have hR := Nat.card_le_card_of_injective inj (fun a b h =>
    Subtype.ext (Option.some.inj ((hinj a).symm.trans ((congrArg
      (fun u : G => X.halfRepairedFaceLabel r k i he Q u.1.1 u.1.2) h).trans (hinj b)))))
  have hF : Nat.card F = Nat.card R+Nat.card (X.halfRepairedLost r k i he Q) := by
    have h := (Nat.card_congr (Equiv.sumCompl (fun a : F => a∉X.halfRepairedLost r k i he Q))).symm
    rw [Nat.card_sum] at h
    simpa only [not_not] using h
  have hT : Nat.card T = Nat.card A+Nat.card G := by
    exact (Nat.card_congr (Equiv.sumCompl (fun u : T =>
      X.halfRepairedFaceLabel r k i he Q u.1 u.2=none))).symm.trans Nat.card_sum
  have hSum : Nat.card T = ∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedF r k i he Q c) :=
    Nat.card_sigma
  change Nat.card A + Nat.card F ≤ _ + Nat.card (X.halfRepairedLost r k i he Q)
  omega

end TriComplex
end RandomThresholds
