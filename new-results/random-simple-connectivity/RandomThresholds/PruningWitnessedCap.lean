import RandomThresholds.PruningCapNullWitness
import RandomThresholds.PruningNestedChart
import RandomThresholds.PruningLocalCapNull

/-! The local-to-global construction must attach only short loops
with *local* null witnesses. A globally null short loop need not have
a small support, and attaching it would make the argument circular.
This module deliberately separates these two predicates. -/
namespace RandomThresholds.Pruning
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

/-- Exact ambient cap predicate with an actual bounded witness. -/
def WitnessedCap (r C : ℕ) (c : CapIndex X.barycentric) : Prop :=
  c.b+3 ≤ r ∧ ∃ A : Finset V, ∃ hA : capRim X c ⊆ A,
    A.card ≤ (C+3)*(r+1) ∧
    (X.vertexChart A).liftClass (chartCircle X c A hA).edgeLoop =
      WordClass.id ((X.vertexChart A).anchor ((chartCircle X c A hA).vertex 0))

/-- Compression is assumed only for null actual words in already
bounded ambient induced charts. Its output is an actual original
label-preserving witness, whose support can be smaller than the
starting chart. This is noncircular even for globally null roots. -/
def LocalShortWordCompression (r M C : ℕ) : Prop :=
  ∀ (U : Finset V), U.card ≤ M →
    ∀ (a : ChartV U) (w : List (Dart (X.ChartE U))),
      w.length ≤ r → (X.vertexChart U).PathRel a a w [] →
        ∃ A : Finset V, A.card ≤ C*(w.length+1) ∧
          Nonempty (CompressedWord (X:=X) a.1 (w.map (X.vertexChartMap U).dart) A)

variable {X} {c : CapIndex X.barycentric}

/-- A chosen short rim word can be lifted into any larger actual
chart in which the cap circle is null. -/
theorem RimWord.inChartNull (R : RimWord X c) (U : Finset V) (hR : capRim X c ⊆ U)
    (hn : (X.vertexChart U).liftClass (chartCircle X c U hR).edgeLoop =
      WordClass.id ((X.vertexChart U).anchor ((chartCircle X c U hR).vertex 0))) :
    (X.vertexChart U).PathRel
      ((X.vertexChartInclusion hR).vertex (rimBase X c))
      ((X.vertexChartInclusion hR).vertex (rimBase X c))
      (R.word.map (X.vertexChartInclusion hR).dart) [] := by
  let Y := X.vertexChart (capRim X c)
  let Z := X.vertexChart U
  let g := X.vertexChartInclusion hR
  have he := g.baryCircle_class (rimCircle X c)
  rw [chartCircle_inclusion X c (Finset.Subset.refl _) hR] at he
  rw [hn] at he
  change HEq (g.toVertexWordMorphism.mapClass (Y.liftClass (rimCircle X c).edgeLoop)) _ at he
  rw [← R.class_eq,VertexWordMorphism.mapClass_mk] at he
  change HEq (Y.evalMappedWord Z g.vertex g.dartClass _ R.walk) _ at he
  rw [g.evalMapped_eq] at he
  have hc : g.vertex (rimBase X c) = Z.anchor ((chartCircle X c U hR).vertex 0) := by
    have h := g.baryCell_anchor ((rimCircle X c).vertex 0)
    change _ = Z.anchor ((g.baryCircle (rimCircle X c)).vertex 0) at h
    rwa [chartCircle_inclusion X c (Finset.Subset.refl _) hR] at h
  have haux {a b : ChartV U} (hab : a=b) {w : List (Dart (X.ChartE U))}
      (h : Z.Walk a a w) (hcl : HEq (WordClass.mk h) (WordClass.id (X:=Z) b)) :
      Z.PathRel a a w [] := by
    subst b
    exact WordClass.eq_of_mk h (.nil _) (eq_of_heq hcl)
  exact haux hc (g.mapWalk R.walk) he

/-- Every witnessed cap is genuinely null in the full original
complex, but the reverse implication is intentionally not asserted. -/
theorem witnessedCap_null {r C : ℕ} (h : WitnessedCap X r C c) :
    EdgePathGroup.mk c.circle.edgeLoop = 1 := by
  obtain ⟨_,A,hA,_,hn⟩ := h
  have he := original_capClass X c A hA
  rw [hn,VertexWordMorphism.mapClass_id] at he
  let g := X.vertexChartMap A
  have hc := g.baryCell_anchor ((chartCircle X c A hA).vertex 0)
  change g.vertex ((X.vertexChart A).anchor ((chartCircle X c A hA).vertex 0)) =
    X.anchor ((g.baryCircle (chartCircle X c A hA)).vertex 0) at hc
  rw [chartCircle_eq_original X c A hA] at hc
  have hi {a b : V} (h : a=b) : HEq (WordClass.id (X:=X) a) (WordClass.id (X:=X) b) := by subst b; rfl
  exact X.null_of_liftClass _ (eq_of_heq (he.symm.trans (hi hc)))

/-- A witnessed cap remains null in any larger induced chart
containing its entire chosen witness, by actual circle naturality. -/
theorem witnessedCap_chartNull {r C : ℕ} (h : WitnessedCap X r C c) :
    ∃ A : Finset V, A.card ≤ (C+3)*(r+1) ∧
      ∀ U, A ⊆ U → ∃ hR : capRim X c ⊆ U,
        (X.vertexChart U).liftClass (chartCircle X c U hR).edgeLoop =
          WordClass.id ((X.vertexChart U).anchor ((chartCircle X c U hR).vertex 0)) := by
  obtain ⟨_,A,hA,hcard,hn⟩ := h
  refine ⟨A,hcard,?_⟩
  intro U hAU
  let hR := hA.trans hAU
  let g := X.vertexChartInclusion hAU
  have he := g.baryCircle_class (chartCircle X c A hA)
  rw [chartCircle_inclusion X c hA hAU,hn,VertexWordMorphism.mapClass_id] at he
  have hc := g.baryCell_anchor ((chartCircle X c A hA).vertex 0)
  change g.vertex ((X.vertexChart A).anchor ((chartCircle X c A hA).vertex 0)) =
    (X.vertexChart U).anchor ((g.baryCircle (chartCircle X c A hA)).vertex 0) at hc
  rw [chartCircle_inclusion X c hA hAU] at hc
  have hi {a b : ChartV U} (h : a=b) :
      HEq (WordClass.id (X:=X.vertexChart U) a) (WordClass.id (X:=X.vertexChart U) b) := by subst b; rfl
  exact ⟨hR,eq_of_heq (he.symm.trans (hi hc))⟩

variable (X) {r M C : ℕ}

/-- Local chart's literal cell map sends every bounded null cap into
the corrected ambient witnessed cap predicate. Actual support
compression is applied only to the null word inside that chart. -/
theorem localCap_to_witnessed (compress : LocalShortWordCompression X r M C)
    (U : Finset V) (hU : U.card ≤ M)
    (c : CapIndex (X.vertexChart U).barycentric) (hc : shortNullCap r c) :
    WitnessedCap X r C
      ⟨c.b,(X.vertexChartMap U).baryCircle c.circle⟩ := by
  let g := X.vertexChartMap U
  let D : CapIndex X.barycentric := ⟨c.b,g.baryCircle c.circle⟩
  have hR : capRim X D ⊆ U := by
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    change v ∈ X.cellVertices (g.baryCell (c.circle.vertex i)) at hi
    cases h : c.circle.vertex i with
    | vertex x =>
      rw [h] at hi
      simp [CellMap.baryCell,cellVertices] at hi
      exact hi ▸ x.2
    | edge e =>
      rw [h] at hi
      exact (X.chartEdge_iff U e.1).mp e.2 hi
    | face f =>
      rw [h] at hi
      exact (X.chartFace_iff U f.1).mp f.2 hi
  have hcircle : chartCircle X D U hR = c.circle := by
    apply circle_ext
    funext i
    apply X.chartCellLabel_inj U
    rw [chartCircle_label]
    change g.baryCell (c.circle.vertex i) = X.chartCellLabel U (c.circle.vertex i)
    cases c.circle.vertex i <;> rfl
  have hnull : (X.vertexChart U).liftClass (chartCircle X D U hR).edgeLoop =
      WordClass.id ((X.vertexChart U).anchor ((chartCircle X D U hR).vertex 0)) := by
    rw [hcircle]
    exact ((X.vertexChart U).liftClass_null_iff c.circle.edgeLoop).mpr hc.2
  let R := chosenRimWord X D
  let a := (X.vertexChartInclusion hR).vertex (rimBase X D)
  let w := R.word.map (X.vertexChartInclusion hR).dart
  have hw : (X.vertexChart U).PathRel a a w [] := R.inChartNull U hR hnull
  have hlen : w.length ≤ r := by simpa [w] using R.short.trans hc.1
  obtain ⟨A,hA,⟨B⟩⟩ := compress U hU a w hlen hw
  have B' : CompressedWord (X:=X) R.ambientBase R.ambientWord A := by
    change CompressedWord (X:=X) R.ambientBase ((R.word.map (X.vertexChartInclusion hR).dart).map (X.vertexChartMap U).dart) A at B
    rw [List.map_map] at B
    exact B
  let W := A ∪ capRim X D
  have hcard : W.card ≤ (C+3)*(r+1) := by
    calc
      _ ≤ A.card+(capRim X D).card := card_union_le _ _
      _ ≤ C*(r+1)+3*(r+1) := Nat.add_le_add
        (hA.trans (Nat.mul_le_mul_left C (by omega)))
        ((capRim_card X D).trans (Nat.mul_le_mul_left 3 (by have := hc.1; change D.b+3 ≤ r at this; omega)))
      _ = _ := by ring
  exact ⟨hc.1,W,subset_union_right,hcard,R.chartNull B' subset_union_left subset_union_right⟩

#print axioms RimWord.inChartNull
#print axioms witnessedCap_null
#print axioms localCap_to_witnessed
end
end RandomThresholds.Pruning
