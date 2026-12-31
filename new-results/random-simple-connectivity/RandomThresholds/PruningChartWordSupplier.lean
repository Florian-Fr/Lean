import RandomThresholds.PruningNestedChart
import RandomThresholds.LocalGlobalChartRange

/-! Actual connected-chart metric certificates suffice for the local
coarse word supplier on every small ambient induced chart, including
disconnected charts. The nested connected component is flattened
into its actual ambient vertex subset before applying the metric. -/
namespace RandomThresholds
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TriComplex.CellRelabel
variable {V E F W D H : Type}
variable {X : TriComplex V E F} {Y : TriComplex W D H}
def toCellMap (g : X.CellRelabel Y) : X.CellMap Y where
  vertex := g.vertex
  edge := g.edge
  face := g.face
  endpoint_comm e b := (g.endpoints e b).symm
  boundary_comm f i := (g.boundaries f i).symm
end TriComplex.CellRelabel

namespace TriComplex
variable {V E F : Type} [DecidableEq V] (X : TriComplex V E F)
def flattenChartBack (U : Finset V) (W : Finset (ChartV U)) :
    (X.vertexChart (flattenChartSet U W)).CellMap (X.vertexChart U) where
  vertex v := ⟨v.1,flattenChartSet_subset U W v.2⟩
  edge e := ⟨e.1,fun b => flattenChartSet_subset U W (e.2 b)⟩
  face f := ⟨f.1,fun i b => flattenChartSet_subset U W (f.2 i b)⟩
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl
end TriComplex

namespace TriComplex.CellMap
variable {V E F W D H : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [DecidableEq W] [DecidableEq D] [DecidableEq H]
variable {X : TriComplex V E F} {Y : TriComplex W D H} (g : X.CellMap Y)

theorem baryCell_simplicial : IsSimplicialVertexMap X.barycentric Y.barycentric g.baryCell :=
  fun s hs => ⟨s.image g.baryCell,g.baryCell_face s hs,fun _ h => mem_image_of_mem _ h⟩

theorem baryWord_map (w : List (Dart E)) :
    (baryWord X w).map g.baryCell = baryWord Y (w.map g.dart) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change g.baryCell (.vertex (X.start d)) :: g.baryCell (.edge d.1) :: (baryWord X w).map g.baryCell =
      .vertex (Y.start (g.dart d)) :: .edge (g.dart d).1 :: baryWord Y (w.map g.dart)
    rw [ih,g.start_comm]
    rfl

theorem cap_map_permitted (r : ℕ) (c : CapIndex X.barycentric) (hc : shortNullCap r c) :
    shortNullCap r (c.map g.baryCell_simplicial) := by
  have hn := (X.liftClass_null_iff c.circle.edgeLoop).mpr hc.2
  have H := g.baryCircle_class c.circle
  rw [hn,VertexWordMorphism.mapClass_id] at H
  have ha := g.baryCell_anchor (c.circle.vertex 0)
  have hi {a b : W} (h : a=b) : HEq (WordClass.id (X:=Y) a) (WordClass.id (X:=Y) b) := by subst b; rfl
  have hnull := Y.null_of_liftClass _ (eq_of_heq (H.symm.trans (hi ha)))
  exact ⟨hc.1,hnull⟩

end TriComplex.CellMap

namespace Pruning
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F) (r M : ℕ)

/-- The precise metric input for all connected ambient induced charts.
Finite instances are canonical and explicit; the hypotheses only
apply when genuine vertices and edges exist. -/
def ConnectedChartMetricSupplier : Prop :=
  ∀ (U : Finset V), U.card≤M → (X.vertexChart U).GraphConnected →
    Nonempty (ChartV U) → Nonempty (X.ChartE U) →
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    ∃ m, capRadius m ≤ r ∧ Nonempty (ThinVoltageCertificate (X.vertexChart U)
      (fullState (X.vertexChart U)) m)

theorem chartWordDrawingSupplier_of_metric (metric : ConnectedChartMetricSupplier X r M) :
    ChartWordDrawingSupplier X r M := by
  classical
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
  have hA : A.card ≤ M :=
    (card_le_card (flattenChartSet_subset U W)).trans hU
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
  letI : LinearOrder (ChartV A) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨m,hm,⟨Q⟩⟩ := metric A hA hconn inferInstance inferInstance
  have H := originalNull_promoted Z Q r hm (shortNullCap r) (fun _ => Iff.rfl) a' q' hq'' (by omega)
  have H' := WordDrawing.map (multiCap_map_simplicial_functor b.baryCell_simplicial (b.cap_map_permitted r)) H
  rw [capFunctor_boundary,b.baryWord_map,hmap,hlen] at H'
  exact H'

#print axioms chartWordDrawingSupplier_of_metric
end Pruning
end
end RandomThresholds
