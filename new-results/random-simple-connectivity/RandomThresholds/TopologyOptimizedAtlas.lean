import RandomThresholds.TopologyAuxCount
import RandomThresholds.TopologySlabOptimization

/-! Actual labeled spherical charts with optimized square-root overhead. -/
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

noncomputable def planarRoleCost : ℕ :=
    3*Nat.sqrt (((2-X.chi).toNat+1)*Nat.card E)+10*((2-X.chi).toNat+1)

include hc hd he hv hconn in
/-- Actual spherical atlas from a genuine normalized closed simple
triangulated surface. The square-root role budget is derived from
literal crossings and rooted tree-cotree cuts. All labels, lost faces
and auxiliary triangles are actual, not supplied as chart premises. -/
theorem optimized_labeled_spherical_atlas (hE : X.SimpleEdges) (hF : X.SimpleFaces) :
    ∃ k : ℕ, ∃ i : Fin k,
      ∃ Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge,
      (∑ c : X.HalfSheetClass r k i,Nat.card (X.HalfRepairedV r k i he Q c)) ≤ Nat.card V+24*X.planarRoleCost ∧
      Nat.card (X.halfRepairedLost r k i he Q) ≤ 2*X.planarRoleCost ∧
      Nat.card (X.HalfChartAux r k i he Q) ≤ 88*X.planarRoleCost ∧
      Function.Surjective (fun u : Σ c : X.HalfSheetClass r k i,X.HalfRepairedV r k i he Q c =>
        X.halfRepairedLabel r k i he Q u.1 u.2) ∧
      (∀ a : F, a∉X.halfRepairedLost r k i he Q → ∃ c f,
        X.halfRepairedFaceLabel r k i he Q c f=some a) ∧
      (∀ c f a, X.halfRepairedFaceLabel r k i he Q c f=some a →
        ((X.halfRepaired r k i he Q c).faceVertexSet f).image (X.halfRepairedLabel r k i he Q c) =
          X.faceVertexSet a) ∧
      ∀ c : X.HalfSheetClass r k i,
        letI : DecidableEq (X.HalfRepairedV r k i he Q c) := Classical.decEq _
        (X.halfRepaired r k i he Q c).SimpleEdges ∧
        (X.halfRepaired r k i he Q c).SimpleFaces ∧
        (X.halfRepaired r k i he Q c).simplePrecomplex.IsCombinatorialSphere 2 := by
  classical
  obtain ⟨k,hk,hBudget⟩ := optimalSlabWidth (Nat.card E) (2-X.chi).toNat
  obtain ⟨i,hi⟩ := X.exists_small_halfSlabEdges hc r k hk
  have hi' : k*Nat.card (X.HalfMid r k i)≤Nat.card E := by
    have h : Nat.card (X.HalfMid r k i) = (Finset.univ.filter (fun e : E => e∈X.halfSlabEdges r k i)).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun e => by simp)
    rw [h,Nat.card_eq_fintype_card]
    exact hi
  have hcost := hBudget (Nat.card (X.HalfMid r k i)) hi'
  change Nat.card (X.HalfMid r k i)+(2*k+7)*(2-X.chi).toNat≤X.planarRoleCost at hcost
  obtain ⟨Q,hQ,hV,hF',hL,hS⟩ := X.halfSlab_repaired_chart_family hc r k i hd he hv hconn hE hF
  have hLost := X.halfRepairedLost_card r k i he Q
  rw [X.halfAffected_card hc r k i hd] at hLost
  have hAux := X.halfChart_aux_count r k i he Q
  refine ⟨k,i,Q,?_,?_,?_,X.halfRepairedLabel_surjective r k i hd he hv Q,?_,?_,hS⟩
  · omega
  · omega
  · omega
  · intro a ha
    exact X.halfRepairedFaceLabel_cover r k i he Q ha
  · intro c f a h
    exact X.halfRepairedFaceLabel_some r k i he Q c f a h

end TriComplex
end RandomThresholds
