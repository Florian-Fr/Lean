import RandomThresholds.ActualMergerProbability
import RandomThresholds.TopologyTestForest
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
abbrev LMX := actualLMTriComplex Y
abbrev LMQ := (LMX Y).digonQuotient P.classLabel
abbrev LMTrigon := (LMX Y).Trigon P.classLabel
abbrev LMDigon := (LMX Y).DigonTest P.classLabel
abbrev LMEdge := (LMX Y).FoldedEdge P.classLabel

noncomputable local instance : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance : Fintype (LMDigon Y P) := Fintype.ofFinite _

def lmTrigonTest (f : LMTrigon Y P) : Finset (Fin n) :=
  originalTriangleTest _ f.val

def lmDigonTest (f : LMDigon Y P) : Finset (Fin n) :=
  originalTriangleTest _ f.val

theorem lmTrigonTest_injective : Function.Injective (lmTrigonTest Y P) :=
  fun _ _ h => Subtype.ext (originalTriangleTest_injective _ h)

theorem lmDigonTest_injective : Function.Injective (lmDigonTest Y P) :=
  fun _ _ h => Subtype.ext (originalTriangleTest_injective _ h)

theorem lmTrigonTest_mem (f : LMTrigon Y P) : lmTrigonTest Y P f ∈ Y :=
  lm_originalTriangleTest_present Y f.val

theorem lmDigonTest_mem (f : LMDigon Y P) : lmDigonTest Y P f ∈ Y :=
  lm_originalTriangleTest_present Y f.val

theorem lmTrigonTest_card (f : LMTrigon Y P) : (lmTrigonTest Y P f).card=3 :=
  originalTriangleTest_card _ f.val

theorem lmDigonTest_card (f : LMDigon Y P) : (lmDigonTest Y P f).card=3 :=
  originalTriangleTest_card _ f.val

theorem lmTrigonTest_ne_lmDigonTest (f : LMTrigon Y P) (g : LMDigon Y P) :
    lmTrigonTest Y P f ≠ lmDigonTest Y P g := by
  intro H
  have h : f.val=g.val := originalTriangleTest_injective _ H
  obtain ⟨a,b,hg⟩ := g.property
  exact ((LMX Y).digonWitness_not_trigon P.classLabel hg) (h ▸ f.property)

/-- A genuine set of trigon and digon representatives contributes exactly
one distinct sampled original triangle for every retained representative. -/
def lmActualTests (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P)) : Finset (Finset (Fin n)) :=
  (S.image (lmTrigonTest Y P)) ∪ (D.image (lmDigonTest Y P))

theorem lmActualTests_disjoint (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P)) :
    Disjoint (S.image (lmTrigonTest Y P)) (D.image (lmDigonTest Y P)) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  obtain ⟨g,_,hg⟩ := mem_image.mp ht'
  exact lmTrigonTest_ne_lmDigonTest Y P f g hg.symm

theorem lmActualTests_card (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P)) :
    (lmActualTests Y P S D).card=S.card+D.card := by
  rw [lmActualTests,card_union_of_disjoint (lmActualTests_disjoint Y P S D),
    card_image_of_injective _ (lmTrigonTest_injective Y P),
    card_image_of_injective _ (lmDigonTest_injective Y P)]

theorem lmActualTests_realized (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P)) :
    Y ∈ testEvent (lmActualTests Y P S D) := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact lmTrigonTest_mem Y P f
  · obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact lmDigonTest_mem Y P f

theorem lmActualTests_valid (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P)) :
    ∀ t ∈ lmActualTests Y P S D,t.card=3 := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact lmTrigonTest_card Y P f
  · obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact lmDigonTest_card Y P f

/-- All original vertices in a retained trigon test project to a genuine
support label of the faithful LM quotient. -/
theorem lmTrigonTest_labeled_inside (S : Set (LMTrigon Y P)) (f : S)
    {v : Fin n} (hv : v ∈ lmTrigonTest Y P f.val) :
    P.classLabel v ∈ (LMQ Y P).supportLabels S := by
  have H : ∃ i : Fin 3, (LMX Y).start ((LMX Y).boundary f.val.val i)=v := by
    simp only [lmTrigonTest,originalTriangleTest,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨i,rfl⟩ := H
  apply ((LMQ Y P).supportLabels_mem_iff S _).mpr
  let e : (LMQ Y P).SupportEdge S := ⟨((LMQ Y P).boundary f.val i).1,f.val,f.property,i,rfl⟩
  exact ⟨e,((LMQ Y P).boundary f.val i).2,(LMX Y).trigon_start P.classLabel f.val i⟩

/-- A trigon crosses three distinct selected classes and cannot be an
internal test in any one child of a merger. -/
theorem lmTrigonTest_crosses (S : Set (LMTrigon Y P)) (f : S)
    (A : Finset (Fin n)) (hA : A∈P.blocks) :
    ¬ lmTrigonTest Y P f.val ⊆ A := by
  intro h
  have ha : f.val.val.val.1 ∈ A := h (by simp [lmTrigonTest,originalTriangleTest])
  have hb : f.val.val.val.2.1 ∈ A := h (by simp [lmTrigonTest,originalTriangleTest])
  have H : P.classLabel f.val.val.val.1 = P.classLabel f.val.val.val.2.1 :=
    (P.classLabel_eq_iff _ _).mpr ((P.block_unique hA ha).trans (P.block_unique hA hb).symm)
  have he : (0:Fin 3)=1 := f.val.property H
  exact (by decide : (0:Fin 3)≠1) he

end RandomThresholds
