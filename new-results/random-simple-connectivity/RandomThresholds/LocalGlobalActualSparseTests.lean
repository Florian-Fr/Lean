import RandomThresholds.LocalGlobalDependentSparse
import RandomThresholds.ActualFlagTests
import RandomThresholds.ActualLMTests

/-! Actual distinct crossing tests for arbitrary induced quotient
charts, not just pure face supports. In the flag model each quotient
edge has an original edge representative; different quotient edges
give different original tests. In LM a chart trigon is already an
original triangle with distinct projected labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open scoped Classical
namespace RandomThresholds
open Finset SimpleGraph TriComplex AbstractSimplicialComplex TopComb
variable {n : ℕ} (P : MergePartition (Fin n)) (U : Finset (Fin n))

def sparseFlagUniverse (n : ℕ) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => ¬e.IsDiag

def sparseLMUniverse (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard 3

theorem sym2_toFinset_inj {V : Type*} [DecidableEq V] :
    Function.Injective (Sym2.toFinset : Sym2 V→Finset V) := by
  intro e f h
  apply Sym2.ext
  intro v
  rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,h]

theorem sparseFlagUniverse_card (e : Sym2 (Fin n)) (he : e∈sparseFlagUniverse n) :
    e.toFinset.card=2 := by
  exact Sym2.card_toFinset_of_not_isDiag e (mem_filter.mp he).2

theorem sparseLMUniverse_card (f : Finset (Fin n)) (hf : f∈sparseLMUniverse n) :
    f.card=3 := (mem_powersetCard.mp hf).2

theorem label_mem_mergeUnion_blocksUsed {v : Fin n} (hv : P.classLabel v∈U) :
    v∈mergeUnion (P.blocksUsed U) := by
  have hb : P.block (P.classLabel v)=P.block v :=
    (P.classLabel_eq_iff _ _).mp (P.classLabel_idem v)
  exact mem_biUnion.mpr ⟨P.block (P.classLabel v),mem_image.mpr ⟨_,hv,rfl⟩,
    by simpa [id_eq,hb] using P.mem_block v⟩

variable (G : SimpleGraph (Fin n))

structure FlagChartEdgeLift (e : (FlagQX G P).ChartE U) where
  a : Fin n
  b : Fin n
  edge : G.cliqueComplex.IsEdge a b
  aclass : P.classLabel a=e.val.val.1
  bclass : P.classLabel b=e.val.val.2

def flagChartEdgeLift (e : (FlagQX G P).ChartE U) : FlagChartEdgeLift P U G e := by
  apply Classical.choice
  obtain ⟨a,b,he,ha,hb⟩ := actualFlagQuotient_edge_lift G.cliqueComplex P.classLabel
    e.val.property.1.ne e.val.property.2
  exact ⟨⟨a,b,he,ha,hb⟩⟩

def flagChartEdgeTest (e : (FlagQX G P).ChartE U) : Sym2 (Fin n) :=
  s((flagChartEdgeLift P U G e).a,(flagChartEdgeLift P U G e).b)

theorem flagChartEdgeTest_map (e : (FlagQX G P).ChartE U) :
    Sym2.map P.classLabel (flagChartEdgeTest P U G e)=originalEdgeTest (FlagQK G P) e.val := by
  simp only [flagChartEdgeTest,Sym2.map_mk,(flagChartEdgeLift P U G e).aclass,
    (flagChartEdgeLift P U G e).bclass]
  rfl

theorem flagChartEdgeTest_injective : Function.Injective (flagChartEdgeTest P U G) := by
  intro e f h
  apply Subtype.ext
  apply originalEdgeTest_injective (FlagQK G P)
  rw [← flagChartEdgeTest_map P U G,← flagChartEdgeTest_map P U G,h]

theorem flagChartEdgeTest_present (e : (FlagQX G P).ChartE U) :
    flagChartEdgeTest P U G e∈G.edgeSet := by
  let L := flagChartEdgeLift P U G e
  have hne : L.a≠L.b := fun he => e.val.property.1.ne
    (L.aclass.symm.trans ((congrArg P.classLabel he).trans L.bclass))
  exact (mem_edgeSet G).mpr (((clique_isEdge_iff G).mp L.edge).resolve_left hne)

theorem flagChartEdgeTest_crossing (e : (FlagQX G P).ChartE U) :
    (flagChartEdgeTest P U G e).toFinset⊆mergeUnion (P.blocksUsed U) ∧
      ∀ b∈P.blocksUsed U, ¬(flagChartEdgeTest P U G e).toFinset⊆b := by
  let L := flagChartEdgeLift P U G e
  unfold flagChartEdgeTest
  rw [Sym2.toFinset_mk_eq]
  change ({L.a,L.b} : Finset (Fin n))⊆mergeUnion (P.blocksUsed U) ∧
    ∀ b∈P.blocksUsed U, ¬({L.a,L.b} : Finset (Fin n))⊆b
  have ha : P.classLabel L.a∈U := L.aclass.symm ▸ e.2 false
  have hb : P.classLabel L.b∈U := L.bclass.symm ▸ e.2 true
  refine ⟨?_,?_⟩
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact label_mem_mergeUnion_blocksUsed P U ha
    · exact label_mem_mergeUnion_blocksUsed P U hb
  · intro b hb' h
    have hA := P.blocksUsed_subset U hb'
    have he := (P.classLabel_eq_iff L.a L.b).mpr
      ((P.block_unique hA (h (by simp))).trans (P.block_unique hA (h (by simp))).symm)
    exact e.val.property.1.ne (L.aclass.symm.trans (he.trans L.bclass))

/-- Finite set of distinct genuine graph tests for all actual chart edges. -/
def flagChartTests : Finset (Sym2 (Fin n)) :=
  univ.image (flagChartEdgeTest P U G)

theorem flagChartTests_card :
    (flagChartTests P U G).card=Nat.card ((FlagQX G P).ChartE U) := by
  rw [flagChartTests,card_image_of_injective _ (flagChartEdgeTest_injective P U G),
    Finset.card_univ,Nat.card_eq_fintype_card]

theorem flagChartTests_present (e : Sym2 (Fin n)) (he : e∈flagChartTests P U G) :
    e∈G.edgeSet := by
  obtain ⟨d,_,rfl⟩ := mem_image.mp he
  exact flagChartEdgeTest_present P U G d

theorem flagChartTests_valid (e : Sym2 (Fin n)) (he : e∈flagChartTests P U G) :
    e∈sparseFlagUniverse n :=
  mem_filter.mpr ⟨mem_univ _,SimpleGraph.not_isDiag_of_mem_edgeSet G (flagChartTests_present P U G e he)⟩

theorem flagChartTests_crossing (e : Sym2 (Fin n)) (he : e∈flagChartTests P U G) :
    e.toFinset⊆mergeUnion (P.blocksUsed U) ∧ ∀ b∈P.blocksUsed U,¬e.toFinset⊆b := by
  obtain ⟨d,_,rfl⟩ := mem_image.mp he
  exact flagChartEdgeTest_crossing P U G d

variable (Y : Set (Finset (Fin n)))

def lmChartFaceTest (f : (LMQ Y P).ChartF U) : Finset (Fin n) := lmTrigonTest Y P f.val

theorem lmChartFaceTest_injective : Function.Injective (lmChartFaceTest P U Y) :=
  fun _ _ h => Subtype.ext (lmTrigonTest_injective Y P h)

theorem lmChartFaceTest_present (f : (LMQ Y P).ChartF U) :
    lmChartFaceTest P U Y f∈Y := lmTrigonTest_mem Y P f.val

theorem lmChartFaceTest_crossing (f : (LMQ Y P).ChartF U) :
    lmChartFaceTest P U Y f⊆mergeUnion (P.blocksUsed U) ∧
      ∀ b∈P.blocksUsed U, ¬lmChartFaceTest P U Y f⊆b := by
  refine ⟨?_,?_⟩
  · intro v hv
    have H : ∃ i : Fin 3, (LMX Y).start ((LMX Y).boundary f.val.val i)=v := by
      simp only [lmChartFaceTest,lmTrigonTest,originalTriangleTest,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    obtain ⟨i,rfl⟩ := H
    apply label_mem_mergeUnion_blocksUsed P U
    have h := (LMX Y).trigon_start P.classLabel f.val i
    exact h ▸ f.2 i ((LMQ Y P).boundary f.val i).2
  · intro b hb
    exact lmTrigonTest_crosses Y P Set.univ ⟨f.val,Set.mem_univ _⟩ b (P.blocksUsed_subset U hb)

noncomputable def lmChartTests : Finset (Finset (Fin n)) := by
  letI : Finite (LMTrigon Y P) := by unfold LMTrigon; infer_instance
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  letI : Fintype ((LMQ Y P).ChartF U) := Fintype.ofFinite _
  exact univ.image (lmChartFaceTest P U Y)

theorem lmChartTests_card :
    (lmChartTests P U Y).card=Nat.card ((LMQ Y P).ChartF U) := by
  letI : Finite (LMTrigon Y P) := by unfold LMTrigon; infer_instance
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  letI : Fintype ((LMQ Y P).ChartF U) := Fintype.ofFinite _
  rw [lmChartTests,card_image_of_injective _ (lmChartFaceTest_injective P U Y),
    Finset.card_univ,Nat.card_eq_fintype_card]

theorem lmChartTests_present (t : Finset (Fin n)) (ht : t∈lmChartTests P U Y) : t∈Y := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  exact lmChartFaceTest_present P U Y f

theorem lmChartTests_valid (t : Finset (Fin n)) (ht : t∈lmChartTests P U Y) :
    t∈sparseLMUniverse n := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  exact mem_powersetCard.mpr ⟨subset_univ _,lmTrigonTest_card Y P f.val⟩

theorem lmChartTests_crossing (t : Finset (Fin n)) (ht : t∈lmChartTests P U Y) :
    t⊆mergeUnion (P.blocksUsed U) ∧ ∀ b∈P.blocksUsed U,¬t⊆b := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  exact lmChartFaceTest_crossing P U Y f

#print axioms flagChartTests_card
#print axioms flagChartTests_crossing
#print axioms lmChartTests_card
#print axioms lmChartTests_crossing
end RandomThresholds
