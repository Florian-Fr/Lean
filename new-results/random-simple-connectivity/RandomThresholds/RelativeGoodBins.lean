import RandomThresholds.LocalGlobalSharpBinConnectors
import RandomThresholds.LocalGlobalRootedOverhead
import RandomThresholds.LocalGlobalRelativeAtlas
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds

variable {V ι κ η : Type} [DecidableEq V] [DecidableEq ι]

/-- Every valid actual pair (atlas, child tuple) is enumerated independently
of the graph sample. No probability is charged to invalid tuples. -/
def RelativeValid (q r : ℕ) (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) (x : η×(Fin q→κ)) : Prop :=
  x.1∈A ∧ (∀ i,x.2 i∈F) ∧
  (∀ i,(C (x.2 i)).Internal support) ∧
  (Set.univ : Set (Fin q)).PairwiseDisjoint (fun i=>(C (x.2 i)).labels) ∧
  (∀ t∈top x.1 x.2,∀ i,¬support t⊆(C (x.2 i)).labels) ∧
  (∀ i,(↑(C (x.2 i)).tests : Set ι)⊆u) ∧
  (↑(top x.1 x.2):Set ι)⊆u ∧
  r≤(top x.1 x.2).card

def relativeGoodBin (q r : ℕ) (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) : Finset (η×(Fin q→κ)) :=
  (A.product (Fintype.piFinset (fun _ : Fin q=>F))).filter (fun x=>RelativeValid q r support u F A C top x)

theorem mem_relativeGoodBin_iff {q r : ℕ} (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) (x : η×(Fin q→κ)) :
    x∈relativeGoodBin q r support u F A C top ↔ RelativeValid q r support u F A C top x := by
  unfold relativeGoodBin
  constructor
  · exact fun hx=>(mem_filter.mp hx).2
  · intro hx
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hx.1,?_⟩,hx⟩
    -- Membership of the finite pi family is all-coordinate membership.
    exact Fintype.mem_piFinset.mpr fun i=>hx.2.1 i

def relativeGoodTests {q : ℕ} (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) (x : η×(Fin q→κ)) : Finset ι :=
  (mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests

theorem relativeGoodTests_subset {q r : ℕ} (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) {x : η×(Fin q→κ)}
    (hx : x∈relativeGoodBin q r support u F A C top) :
    (↑(relativeGoodTests C top x):Set ι)⊆u := by
  have h := (mem_relativeGoodBin_iff support u F A C top x).mp hx
  intro e he
  change e∈(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests at he
  unfold mergeCandidate at he
  simp only at he
  rcases mem_union.mp he with ht|ht
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact h.2.2.2.2.2.1 i hi
  · exact h.2.2.2.2.2.2.1 ht

end RandomThresholds

namespace RandomThresholds
variable {V ι κ : Type} [DecidableEq V] [DecidableEq ι]

/-- Tag the actual variable-degree atlas alphabet by the three scalar
parameters, before counting or taking the union of events. -/
abbrev RelativeGridIndex (η : ℕ→ℕ→ℕ→Type) (κ : Type) :=
  Σ q : ℕ, Σ j : ℕ, Σ H : ℕ, η q j H × (Fin q→κ)

def relativeGridInjection {η : ℕ→ℕ→ℕ→Type} (q j H : ℕ) :
    (η q j H × (Fin q→κ))↪RelativeGridIndex η κ :=
  ⟨fun x=>⟨q,j,H,x⟩,fun _ _ h=>by cases h; rfl⟩

def relativeGridFamily (η : ℕ→ℕ→ℕ→Type) (r : ℕ→ℕ→ℕ→ℕ)
    (active : ℕ→ℕ→ℕ→Prop) (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : ∀ q j H,Finset (η q j H)) (C : κ→TestedCandidate V ι)
    (top : ∀ q j H,η q j H→(Fin q→κ)→Finset ι) (q j H : ℕ) :
    Finset (RelativeGridIndex η κ) :=
  if active q j H then
    (relativeGoodBin q (r q j H) support u F (A q j H) C (top q j H)).map (relativeGridInjection q j H)
  else ∅

def relativeGridTests {η : ℕ→ℕ→ℕ→Type}
    (C : κ→TestedCandidate V ι)
    (top : ∀ q j H,η q j H→(Fin q→κ)→Finset ι) (x : RelativeGridIndex η κ) :
    Finset ι := relativeGoodTests C (top x.1 x.2.1 x.2.2.1) x.2.2.2

def relativeGridTag {η : ℕ→ℕ→ℕ→Type} {W : Type}
    (tag : ∀ q j H,η q j H→(Fin q→κ)→Finset W) (x : RelativeGridIndex η κ) :
    Finset W := tag x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem relativeGridFamily_mem {η : ℕ→ℕ→ℕ→Type} (r : ℕ→ℕ→ℕ→ℕ)
    (active : ℕ→ℕ→ℕ→Prop) (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : ∀ q j H,Finset (η q j H)) (C : κ→TestedCandidate V ι)
    (top : ∀ q j H,η q j H→(Fin q→κ)→Finset ι)
    {q j H : ℕ} (ha : active q j H) (x : η q j H × (Fin q→κ))
    (hx : RelativeValid q (r q j H) support u F (A q j H) C (top q j H) x) :
    relativeGridInjection q j H x∈relativeGridFamily η r active support u F A C top q j H := by
  rw [relativeGridFamily,ite_eq_left ha]
  exact mem_map.mpr ⟨x,(mem_relativeGoodBin_iff support u F _ C _ x).mpr hx,rfl⟩

theorem relativeGridFamily_tests_subset {η : ℕ→ℕ→ℕ→Type} (r : ℕ→ℕ→ℕ→ℕ)
    (active : ℕ→ℕ→ℕ→Prop) (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : ∀ q j H,Finset (η q j H)) (C : κ→TestedCandidate V ι)
    (top : ∀ q j H,η q j H→(Fin q→κ)→Finset ι)
    {q j H : ℕ} {x : RelativeGridIndex η κ}
    (hx : x∈relativeGridFamily η r active support u F A C top q j H) :
    (↑(relativeGridTests C top x):Set ι)⊆u := by
  unfold relativeGridFamily at hx
  split_ifs at hx with ha
  · obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    exact relativeGoodTests_subset support u F _ C _ hw
  · simp at hx

theorem relativeGridFamily_weight {η : ℕ→ℕ→ℕ→Type} (p : ℝ) (r : ℕ→ℕ→ℕ→ℕ)
    (active : ℕ→ℕ→ℕ→Prop) (support : ι→Finset V) (u : Set ι)
    (F : Finset κ) (A : ∀ q j H,Finset (η q j H)) (C : κ→TestedCandidate V ι)
    (top : ∀ q j H,η q j H→(Fin q→κ)→Finset ι) (q j H : ℕ) :
    ∑ x∈relativeGridFamily η r active support u F A C top q j H,
      p^(relativeGridTests C top x).card =
    if active q j H then ∑ x∈relativeGoodBin q (r q j H) support u F (A q j H) C (top q j H),
      p^(relativeGoodTests C (top q j H) x).card else 0 := by
  unfold relativeGridFamily
  split_ifs with ha
  · exact sum_map _ _ _
  · exact sum_empty

end RandomThresholds
