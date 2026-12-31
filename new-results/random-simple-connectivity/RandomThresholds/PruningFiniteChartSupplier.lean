import RandomThresholds.PruningFiniteFlagChart

/-! Use a faithful metric certificate on the actual finite reindexed
induced simplicial chart without needing to transport its voltage.
The original typed null word is relabelled, drawn, and mapped back
with the exact original barycentric boundary. -/
namespace RandomThresholds.Pruning
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (r M : ℕ)
noncomputable local instance : Fintype (OriginalEdge K) := Fintype.ofFinite _
noncomputable local instance : Fintype (OriginalTriangle K) := Fintype.ofFinite _

def FiniteChartMetricSupplier : Prop :=
  ∀ (U : Finset (Fin n)), U.card≤M →
    ((originalTriComplex K).vertexChart U).GraphConnected →
    Nonempty (ChartV U) → Nonempty ((originalTriComplex K).ChartE U) →
    letI : Fintype (OriginalEdge (chartFinComplex K U)) := Fintype.ofFinite _
    letI : Fintype (OriginalTriangle (chartFinComplex K U)) := Fintype.ofFinite _
    ∃ m, capRadius m≤r ∧ Nonempty (ThinVoltageCertificate (originalTriComplex (chartFinComplex K U))
      (fullState (originalTriComplex (chartFinComplex K U))) m)

theorem chartWordDrawingSupplier_of_finite_metric (metric : FiniteChartMetricSupplier K r M) :
    ChartWordDrawingSupplier (originalTriComplex K) r M := by
  classical
  let X := originalTriComplex K
  intro U hU a w hw hl
  let Y := X.vertexChart U
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  letI : Fintype (X.ChartF U) := Fintype.ofFinite _
  let W := Y.componentSet (Y.graphClass a)
  let A := flattenChartSet U W
  let Z := X.vertexChart A
  let g := X.flattenChartRelabel U W
  let b := X.flattenChartBack U W
  have hA : A.card ≤ M := (card_le_card (flattenChartSet_subset U W)).trans hU
  have hconn : Z.GraphConnected :=
    X.flattenChart_connected U W (Y.componentChart_connected (Y.graphClass a))
  obtain ⟨q,hq,hqmap⟩ := Y.component_null_lift hw
  let q' := q.map g.dart
  have hq' := g.mapPathRel hq
  let a' := g.vertex ⟨a,(Y.mem_componentSet _ _).mpr rfl⟩
  have hq'' : Z.PathRel a' a' q' [] := hq'
  have hmap : q'.map b.dart=w := by
    change (q.map g.dart).map b.dart=w
    rw [List.map_map]
    exact hqmap
  have hlen : q'.length=w.length := by
    have h := congrArg List.length hmap
    simpa using h
  letI : Fintype (ChartV A) := Fintype.ofFinite _
  letI : Fintype (X.ChartE A) := Fintype.ofFinite _
  letI : Fintype (X.ChartF A) := Fintype.ofFinite _
  letI : Nonempty (ChartV A) := ⟨a'⟩
  letI : Nonempty (X.ChartE A) := by
    have hn : q' ≠ [] := by intro H; rw [H] at hlen; simp at hlen; omega
    obtain ⟨e,_,he⟩ := List.exists_cons_of_ne_nil hn
    exact ⟨e.1⟩
  let P := chartFinComplex K A
  let Z' := originalTriComplex P
  let e := chartFinRelabel K A
  let p := q'.map e.symm.dart
  let a'' := e.vertex.symm a'
  have hp : Z'.PathRel a'' a'' p [] := e.symm.mapPathRel hq''
  have plen : p.length=w.length := by simpa [p] using hlen
  letI : Fintype (OriginalEdge P) := Fintype.ofFinite _
  letI : Fintype (OriginalTriangle P) := Fintype.ofFinite _
  letI : Nonempty (Fin A.card) := ⟨a''⟩
  letI : Nonempty (OriginalEdge P) := by
    obtain ⟨f⟩ := (inferInstance : Nonempty (X.ChartE A))
    exact ⟨e.edge.symm f⟩
  obtain ⟨m,hm,⟨Q⟩⟩ := metric A hA hconn inferInstance inferInstance
  have H := originalNull_promoted Z' Q r hm (shortNullCap r) (fun _ => Iff.rfl) a'' p hp (by omega)
  let emf := e.toCellMap
  have H' := WordDrawing.map (multiCap_map_simplicial_functor emf.baryCell_simplicial (emf.cap_map_permitted r)) H
  have hem : p.map emf.dart=q' := by
    change (q'.map e.symm.dart).map e.dart=q'
    rw [List.map_map]
    have hh : e.dart ∘ e.symm.dart=id := by
      funext d
      exact Prod.ext (e.edge.apply_symm_apply d.1) rfl
    rw [hh,List.map_id]
  rw [capFunctor_boundary,emf.baryWord_map,hem,plen] at H'
  have H'' := WordDrawing.map (multiCap_map_simplicial_functor b.baryCell_simplicial (b.cap_map_permitted r)) H'
  rw [capFunctor_boundary,b.baryWord_map,hmap] at H''
  exact H''

variable (Mfreeze L R j : ℕ)

def UniformFiniteChartGeometry (flag : Bool) : Prop :=
  ∀ (U : Finset (Fin n)), U.card≤M →
    ((originalTriComplex K).vertexChart U).GraphConnected →
    Nonempty (ChartV U) → Nonempty ((originalTriComplex K).ChartE U) →
    letI : Fintype (OriginalEdge (chartFinComplex K U)) := Fintype.ofFinite _
    letI : Fintype (OriginalTriangle (chartFinComplex K U)) := Fintype.ofFinite _
    (originalTriComplex (chartFinComplex K U)).SelectiveDensity flag ∧
    (∀ A : ActiveConfig (originalTriComplex (chartFinComplex K U)) Mfreeze,
      0<A.active _ → Nonempty (GeometricComponentMargin (originalTriComplex (chartFinComplex K U)) A L R)) ∧
    (36*R : ℝ)*Real.log (Fintype.card (OriginalTriangle (chartFinComplex K U)):ℝ)<(j:ℝ)

theorem finiteChartMetricSupplier_of_geometry (flag : Bool) (hL : 1≤L) (hR : 1≤R)
    (hk : capRadius (2*max 2 (3*Mfreeze)+L*j)≤r)
    (H : UniformFiniteChartGeometry K M Mfreeze L R j flag) :
    FiniteChartMetricSupplier K r M := by
  classical
  intro U hU hc hv he
  let Y := originalTriComplex (chartFinComplex K U)
  let e := chartFinRelabel K U
  letI : Fintype (OriginalEdge (chartFinComplex K U)) := Fintype.ofFinite _
  letI : Fintype (OriginalTriangle (chartFinComplex K U)) := Fintype.ofFinite _
  letI : Nonempty (Fin U.card) := ⟨e.vertex.symm (Classical.choice hv)⟩
  letI : Nonempty (OriginalEdge (chartFinComplex K U)) := ⟨e.edge.symm (Classical.choice he)⟩
  have hc' : Y.GraphConnected := by
    intro a b
    obtain ⟨w,hw⟩ := hc (e.vertex a) (e.vertex b)
    exact ⟨_,by simpa only [CellRelabel.symm,Equiv.symm_apply_apply] using e.symm.mapWalk hw⟩
  obtain ⟨hd,hgeo,hn⟩ := H U hU hc hv he
  obtain ⟨m,hm,⟨Q⟩⟩ := full_chart_geometric_cover Y (M:=Mfreeze) L R hL hR flag hd hc' hgeo j hn
  refine ⟨m,?_,⟨Q⟩⟩
  unfold capRadius at hk ⊢
  omega

#print axioms finiteChartMetricSupplier_of_geometry
#print axioms chartWordDrawingSupplier_of_finite_metric
end
end RandomThresholds.Pruning
