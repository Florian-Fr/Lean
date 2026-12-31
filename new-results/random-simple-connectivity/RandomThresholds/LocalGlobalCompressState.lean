import RandomThresholds.LocalGlobalMinimumComponents
import RandomThresholds.PruningWitnessedCap

/-! Genuine chart compression of a finite actual null-support state.
All unused isolated vertices are mapped to the basepoint. Every retained
edge and face maps to its unchanged cell label in the induced chart. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (S : FaceState X.incident) (a : V)

def nullSupportVertices : Finset V :=
  insert a (S.edges.biUnion (fun e => {X.endpoint e false,X.endpoint e true}))

theorem nullSupportVertices_base : a ∈ nullSupportVertices X S a := by
  simp [nullSupportVertices]

theorem nullSupportVertices_endpoint (e : StateEdge X S) (b : Bool) :
    X.endpoint e.1 b ∈ nullSupportVertices X S a := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨e.1,e.2,by cases b <;> simp⟩

theorem nullSupportVertices_card : (nullSupportVertices X S a).card ≤ 2*S.edges.card+1 := by
  unfold nullSupportVertices
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right _ _
  calc
    _ ≤ ∑ e ∈ S.edges, ({X.endpoint e false,X.endpoint e true} : Finset V).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S.edges, 2 := Finset.sum_le_sum (fun e _ => by
      exact (Finset.card_insert_le _ _).trans (by simp))
    _ = 2*S.edges.card := by simp [Nat.mul_comm]

def nullSupportVertexMap (v : V) : ChartV (nullSupportVertices X S a) :=
  if hv : v ∈ nullSupportVertices X S a then ⟨v,hv⟩
  else ⟨a,nullSupportVertices_base X S a⟩

theorem nullSupportVertexMap_of_mem {v : V} (hv : v ∈ nullSupportVertices X S a) :
    nullSupportVertexMap X S a v = ⟨v,hv⟩ := by
  simp [nullSupportVertexMap,hv]

def nullSupportMap : (stateComplex X S).CellMap (X.vertexChart (nullSupportVertices X S a)) where
  vertex := nullSupportVertexMap X S a
  edge e := ⟨e.1,nullSupportVertices_endpoint X S a e⟩
  face f := ⟨f.1,fun i b => nullSupportVertices_endpoint X S a ((stateComplex X S).boundary f i).1 b⟩
  endpoint_comm e b := (nullSupportVertexMap_of_mem X S a (nullSupportVertices_endpoint X S a e b)).symm
  boundary_comm _ _ := rfl

theorem NullSupportingState.compress {w : List (Dart E)}
    (h : NullSupportingState X a w S) :
    Nonempty (CompressedWord (X:=X) a w (nullSupportVertices X S a)) := by
  obtain ⟨q,hq,heq⟩ := h
  let g := nullSupportMap X S a
  refine ⟨⟨g.vertex a,?_,q.map g.dart,g.mapPathRel hq,?_⟩⟩
  · exact congrArg Subtype.val (nullSupportVertexMap_of_mem X S a (nullSupportVertices_base X S a))
  · rw [List.map_map,← heq]
    rfl

theorem NullSupportingState.compress_card {w : List (Dart E)}
    (h : NullSupportingState X a w S) :
    ∃ U : Finset V, U.card ≤ 2*S.edges.card+1 ∧ Nonempty (CompressedWord (X:=X) a w U) :=
  ⟨_,nullSupportVertices_card X S a,h.compress X S a⟩

/-- Flatten an actual compressed null-word witness in a chart to the
ambient original chart, with exactly the same number of vertices. -/
theorem flattenCompressedWord (U : Finset V) (a' : ChartV U)
    (w : List (Dart (X.ChartE U))) (A : Finset (ChartV U))
    (B : CompressedWord (X:=X.vertexChart U) a' w A) :
    Nonempty (CompressedWord (X:=X) a'.1 (w.map (X.vertexChartMap U).dart)
      (flattenChartSet U A)) := by
  let g := X.flattenChartRelabel U A
  refine ⟨⟨g.vertex B.base,?_,B.word.map g.dart,g.mapPathRel B.null,?_⟩⟩
  · exact congrArg Subtype.val B.base_eq
  · exact (by
      simp only [List.map_map]
      rfl : (B.word.map g.dart).map (X.vertexChartMap (flattenChartSet U A)).dart =
        (B.word.map ((X.vertexChart U).vertexChartMap A).dart).map (X.vertexChartMap U).dart).trans
      (congrArg (List.map (X.vertexChartMap U).dart) B.word_eq)

/-- Exact assembly with a purely quantitative bound on minimum supports.
The hypothesis concerns only actual null words in bounded local charts. -/
theorem localShortWordCompression_of_minimum_edge_bound [Fintype V] [Fintype E] [Fintype F]
    [LinearOrder V] (r M B : ℕ)
    (bound : ∀ U : Finset V, U.card ≤ M →
      letI : Fintype (ChartV U) := Fintype.ofFinite _
      letI : Fintype (X.ChartE U) := Fintype.ofFinite _
      letI : Fintype (X.ChartF U) := Fintype.ofFinite _
      ∀ (a' : ChartV U) (w : List (Dart (X.ChartE U))), w.length ≤ r →
        ∀ T : FaceState (X.vertexChart U).incident,
          MinimalNullState (X.vertexChart U) a' w T → T.edges.card ≤ B*(w.length+1)) :
    LocalShortWordCompression X r M (2*B+1) := by
  classical
  intro U hU a' w hw hn
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  letI : Fintype (X.ChartF U) := Fintype.ofFinite _
  letI : Nonempty (ChartV U) := ⟨a'⟩
  by_cases he : Nonempty (X.ChartE U)
  · letI : Nonempty (X.ChartE U) := he
    obtain ⟨T,hT⟩ := exists_minimalNullState (X.vertexChart U) hn
    obtain ⟨A,hA,⟨C⟩⟩ := hT.null.compress_card (X.vertexChart U) T a'
    refine ⟨flattenChartSet U A,?_,flattenCompressedWord X U a' w A C⟩
    rw [flattenChartSet_card]
    have hB := bound U hU a' w hw T hT
    calc
      _ ≤ 2*T.edges.card+1 := hA
      _ ≤ 2*(B*(w.length+1))+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) _
      _ ≤ (2*B+1)*(w.length+1) := by rw [Nat.add_mul, one_mul, Nat.mul_assoc]; omega
  · have hw0 : w = [] := by
      cases w with
      | nil => rfl
      | cons d w => exact (he ⟨d.1⟩).elim
    subst w
    refine ⟨{a'.1},by simp,⟨⟨⟨a'.1,by simp⟩,rfl,[],.refl (.nil _),rfl⟩⟩⟩

#print axioms NullSupportingState.compress_card
#print axioms flattenCompressedWord
#print axioms localShortWordCompression_of_minimum_edge_bound
end RandomThresholds.Pruning
