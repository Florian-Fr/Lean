import RandomThresholds.PruningChartWordSupplier
import RandomThresholds.PruningGeometricCover
import RandomThresholds.PruningLocalMargin

/-! The actual uniform induced-chart metric supplier follows from
the selective density, local geometry alternatives, and exact
numeric cap radius budget. This connects the actual phase proof
to the local-global witnessed-cap disk construction. -/
namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)
variable (Mfreeze Mchart L R k n : ℕ)

def UniformChartGeometry (flag : Bool) : Prop :=
  ∀ (U : Finset V), U.card≤Mchart → (X.vertexChart U).GraphConnected →
    Nonempty (ChartV U) → Nonempty (X.ChartE U) →
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    (X.vertexChart U).SelectiveDensity flag ∧
    (∀ A : ActiveConfig (X.vertexChart U) Mfreeze, 0<A.active (X.vertexChart U) →
      Nonempty (GeometricComponentMargin (X.vertexChart U) A L R)) ∧
    (36*R : ℝ)*Real.log (Fintype.card (X.ChartF U):ℝ)<(n:ℝ)

theorem connectedChartMetricSupplier_of_geometry
    (flag : Bool) (hL : 1≤L) (hR : 1≤R)
    (hk : capRadius (2*max 2 (3*Mfreeze)+L*n)≤k)
    (H : UniformChartGeometry X Mfreeze Mchart L R n flag) :
    ConnectedChartMetricSupplier X k Mchart := by
  classical
  intro U hU hc hv he
  let Y := X.vertexChart U
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  letI : Fintype (X.ChartF U) := Fintype.ofFinite _
  letI : Nonempty (ChartV U) := hv
  letI : Nonempty (X.ChartE U) := he
  letI : LinearOrder (ChartV U) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨hd,hgeo,hn⟩ := H U hU hc hv he
  obtain ⟨m,hm,⟨Q⟩⟩ := full_chart_geometric_cover Y (M:=Mfreeze) L R hL hR flag hd hc hgeo n hn
  refine ⟨m,?_,⟨Q⟩⟩
  unfold capRadius at hk ⊢
  omega

#print axioms connectedChartMetricSupplier_of_geometry
end
end RandomThresholds.Pruning
