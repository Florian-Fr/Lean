import RandomThresholds.PruningChartCircleNaturality
import RandomThresholds.TopologyNormalizationEquiv

/-! Actual short rim words and their compressed null witnesses.
Nullity in a larger support chart follows from the *actual* short
word, not by assuming the chart's fundamental group embeds globally. -/
namespace RandomThresholds.Pruning
open TriComplex AbstractSimplicialComplex LocalGlobal TopComb
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

abbrev rimCircle (c : CapIndex X.barycentric) :=
  chartCircle X c (capRim X c) (Finset.Subset.refl _)

abbrev rimBase (c : CapIndex X.barycentric) :=
  (X.vertexChart (capRim X c)).anchor ((rimCircle X c).vertex 0)

structure RimWord (c : CapIndex X.barycentric) where
  word : List (Dart (X.ChartE (capRim X c)))
  walk : (X.vertexChart (capRim X c)).Walk (rimBase X c) (rimBase X c) word
  class_eq : WordClass.mk walk = (X.vertexChart (capRim X c)).liftClass (rimCircle X c).edgeLoop
  short : word.length ≤ c.b+3

noncomputable def chosenRimWord (c : CapIndex X.barycentric) : RimWord X c := by
  obtain ⟨w,hw,hcl,hshort⟩ := Classical.choice (show Nonempty (Σ w : List (Dart (X.ChartE (capRim X c))),
      {hw : (X.vertexChart (capRim X c)).Walk (rimBase X c) (rimBase X c) w //
        WordClass.mk hw = (X.vertexChart (capRim X c)).liftClass (rimCircle X c).edgeLoop ∧
        w.length ≤ edgePathLength (rimCircle X c).edgeLoop}) from by
      obtain ⟨w,hw,hcl,hs⟩ := (X.vertexChart (capRim X c)).exists_short_lift_path (rimCircle X c).edgeLoop
      exact ⟨⟨w,⟨hw,hcl,hs⟩⟩⟩)
  exact ⟨w,hw,hcl,by rwa [(rimCircle X c).edgeLoop_length] at hshort⟩

variable {X} {c : CapIndex X.barycentric}

def RimWord.ambientWord (R : RimWord X c) : List (Dart E) :=
  R.word.map (X.vertexChartMap (capRim X c)).dart

def RimWord.ambientBase (_ : RimWord X c) : V := (rimBase X c).1

theorem RimWord.ambientLength (R : RimWord X c) : R.ambientWord.length ≤ c.b+3 := by
  simpa [RimWord.ambientWord] using R.short

theorem RimWord.ambientNull (R : RimWord X c) (hn : EdgePathGroup.mk c.circle.edgeLoop=1) :
    X.PathRel R.ambientBase R.ambientBase R.ambientWord [] := by
  let Y := X.vertexChart (capRim X c)
  let g := X.vertexChartMap (capRim X c)
  have hw := g.mapWalk R.walk
  have he := original_capClass X c (capRim X c) (Finset.Subset.refl _)
  change HEq (g.toVertexWordMorphism.mapClass (Y.liftClass (rimCircle X c).edgeLoop)) _ at he
  rw [← R.class_eq,VertexWordMorphism.mapClass_mk] at he
  change HEq (Y.evalMappedWord X g.vertex g.dartClass _ R.walk) _ at he
  rw [g.evalMapped_eq] at he
  have hb : R.ambientBase = X.anchor (c.circle.vertex 0) := by
    have h := g.baryCell_anchor ((rimCircle X c).vertex 0)
    change R.ambientBase = X.anchor ((g.baryCircle (rimCircle X c)).vertex 0) at h
    rwa [chartCircle_eq_original X c (capRim X c) (Finset.Subset.refl _)] at h
  have hh : X.barycentric.EdgePathHomotopic c.circle.edgeLoop (.nil : X.barycentric.EdgePath (c.circle.vertex 0) (c.circle.vertex 0)) :=
    EdgePathClass.exact (by rw [← EdgePathGroup.mk_def,← EdgePathGroup.mk_def,EdgePathGroup.mk_nil,hn])
  have hid := X.liftClass_homotopic hh
  rw [X.liftClass_nil] at hid
  rw [hid] at he
  have haux {a b : V} (hab : a=b) {w : List (Dart E)} (h : X.Walk a a w)
      (hcl : HEq (WordClass.mk h) (WordClass.id (X:=X) b)) : X.PathRel a a w [] := by
    subst b
    exact WordClass.eq_of_mk h (.nil _) (eq_of_heq hcl)
  exact haux hb hw he

/-- A genuine compressed support of an original null word. Its
certificate is an actual typed word nullity in the induced chart,
and its projection agrees with every original dart label. -/
structure CompressedWord (a : V) (w : List (Dart E)) (U : Finset V) where
  base : ChartV U
  base_eq : base.1 = a
  word : List (Dart (X.ChartE U))
  null : (X.vertexChart U).PathRel base base word []
  word_eq : word.map (X.vertexChartMap U).dart = w

/-- Actual compressed null-word witnesses extend to larger charts,
with unchanged projected labels. -/
def CompressedWord.extend {a : V} {w : List (Dart E)} {A U : Finset V}
    (B : CompressedWord (X:=X) a w A) (h : A ⊆ U) :
    CompressedWord (X:=X) a w U where
  base := ⟨B.base.1,h B.base.2⟩
  base_eq := B.base_eq
  word := B.word.map (X.vertexChartInclusion h).dart
  null := (X.vertexChartInclusion h).mapPathRel B.null
  word_eq := by
    rw [List.map_map]
    exact B.word_eq

theorem chart_dart_injective (U : Finset V) :
    Function.Injective (X.vertexChartMap U).dart := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (show a.2 = b.2 from congrArg (fun d : Dart E => d.2) h)

/-- If the actual ambient word chosen from the rim has a compressed
chart witness, the lifted entire cap circle is null in any chart
containing that witness and the rim, without any group injection. -/
theorem RimWord.chartNull (R : RimWord X c) {A U : Finset V}
    (B : CompressedWord (X:=X) R.ambientBase R.ambientWord A)
    (hA : A ⊆ U) (hR : capRim X c ⊆ U) :
    (X.vertexChart U).liftClass (chartCircle X c U hR).edgeLoop =
      WordClass.id ((X.vertexChart U).anchor ((chartCircle X c U hR).vertex 0)) := by
  let Y := X.vertexChart (capRim X c)
  let Z := X.vertexChart U
  let g := X.vertexChartInclusion hR
  let T := B.extend hA
  have hw := g.mapWalk R.walk
  have hproj : (R.word.map g.dart).map (X.vertexChartMap U).dart = R.ambientWord := by
    rw [RimWord.ambientWord,List.map_map]
    rfl
  have hword : R.word.map g.dart = T.word :=
    (List.map_injective_iff.mpr (chart_dart_injective (X:=X) U)) (hproj.trans T.word_eq.symm)
  have hb : g.vertex (rimBase X c) = T.base := Subtype.ext T.base_eq.symm
  have hn : Z.PathRel (g.vertex (rimBase X c)) (g.vertex (rimBase X c)) (R.word.map g.dart) [] := by
    rw [hword,hb]
    exact T.null
  have hclass := WordClass.sound hn
  have he := g.baryCircle_class (rimCircle X c)
  rw [chartCircle_inclusion X c (Finset.Subset.refl _) hR] at he
  change HEq (g.toVertexWordMorphism.mapClass (Y.liftClass (rimCircle X c).edgeLoop)) _ at he
  rw [← R.class_eq,VertexWordMorphism.mapClass_mk] at he
  change HEq (Y.evalMappedWord Z g.vertex g.dartClass _ R.walk) _ at he
  rw [g.evalMapped_eq] at he
  have hid : WordClass.mk hw = WordClass.id (g.vertex (rimBase X c)) := hclass
  rw [hid] at he
  have hc : g.vertex (rimBase X c) = Z.anchor ((chartCircle X c U hR).vertex 0) := by
    have hh := g.baryCell_anchor ((rimCircle X c).vertex 0)
    change g.vertex (rimBase X c) = Z.anchor ((g.baryCircle (rimCircle X c)).vertex 0) at hh
    rwa [chartCircle_inclusion X c (Finset.Subset.refl _) hR] at hh
  have hi {a b : ChartV U} (h : a=b) :
      HEq (WordClass.id (X:=Z) a) (WordClass.id (X:=Z) b) := by subst b; rfl
  exact eq_of_heq (he.symm.trans (hi hc))

#print axioms RimWord.ambientNull
#print axioms CompressedWord.extend
#print axioms RimWord.chartNull
end
end RandomThresholds.Pruning
