import RandomThresholds.PruningActualLeafFamily

/-! Exact finite sets of unmarked leaves, with one genuine noncap
face mark per leaf. Adding these marks realizes the marked entropy
predicate; a large-leaf budget follows by disjoint original disks. -/
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type} [LinearOrder V]

local instance : DecidableEq (IrredBlock V) := Classical.decEq _

mutual
noncomputable def leaves : BlockTree V → Finset (IrredBlock V)
  | .node b _ .nil => {b}
  | .node _ _ (.cons _ t ch) => leaves t ∪ forestLeaves ch
noncomputable def forestLeaves : BlockForest V → Finset (IrredBlock V)
  | .nil => ∅
  | .cons _ t ch => leaves t ∪ forestLeaves ch
end

mutual
theorem mem_leaves (b : IrredBlock V) (t : BlockTree V) : b∈leaves t ↔ LeafIn b t := by
  cases t with
  | node c m ch =>
    cases ch with
    | nil => simp [leaves,LeafIn]
    | cons x t ch => simp [leaves,LeafIn,mem_leaves,mem_forestLeaves]
theorem mem_forestLeaves (b : IrredBlock V) (ch : BlockForest V) :
    b∈forestLeaves ch ↔ ForestLeafIn b ch := by
  cases ch with
  | nil => simp [forestLeaves,ForestLeafIn]
  | cons x t ch => simp [forestLeaves,ForestLeafIn,mem_leaves,mem_forestLeaves]
end

variable {I : Type} [Fintype I] [DecidableEq I]
variable (T : I→BlockTree V) (M : Finset (I×Finset V))

def allCleanLeaves : Finset (I × IrredBlock V) := by
  classical
  exact (univ.biUnion fun i => (leaves (T i)).image fun b => (i,b)).filter
    (fun p => ∀ f∈p.2.sphere, f.card=3→f∉sheetMarks M p.1)

theorem mem_allCleanLeaves (p : I×IrredBlock V) :
    p∈allCleanLeaves T M ↔ LeafIn p.2 (T p.1) ∧
      ∀ f∈p.2.sphere, f.card=3→f∉sheetMarks M p.1 := by
  classical
  simp only [allCleanLeaves,mem_filter,mem_biUnion,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨⟨i,b,hb,rfl⟩,hm⟩
    exact ⟨(mem_leaves _ _).mp hb,hm⟩
  · rintro ⟨hb,hm⟩
    exact ⟨⟨p.1,p.2,(mem_leaves _ _).mpr hb,rfl⟩,hm⟩

variable [Fintype V]

def oneLeafFacet (b : IrredBlock V) : PatchF b.sphere :=
  Classical.choose (Classical.choose_spec (internal_adjacent_pair_exists b))

theorem oneLeafFacet_noncap (b : IrredBlock V) : (oneLeafFacet b).val≠b.root := by
  unfold oneLeafFacet
  obtain ⟨q,hei,hpq,hp,hq,hadj⟩ := Classical.choose_spec
    (Classical.choose_spec (internal_adjacent_pair_exists b))
  exact hp

def allMarkedLeaves : Finset (I×Finset V) :=
  M ∪ (allCleanLeaves T M).image (fun p => (p.1,(oneLeafFacet p.2).val))

theorem allMarkedLeaves_budget : (allMarkedLeaves T M).card≤M.card+(allCleanLeaves T M).card :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem allMarkedLeaves_hit (i : I) : LeavesHit (sheetMarks (allMarkedLeaves T M) i) (T i) := by
  classical
  apply leaves_hit_of_every_leaf
  intro b hb
  by_cases h : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i
  · let f := oneLeafFacet b
    have hm : (i,b)∈allCleanLeaves T M := (mem_allCleanLeaves T M _).mpr ⟨hb,h⟩
    refine ⟨f.val,(mem_sheetMarks _ _ _).mpr (mem_union_right _ (mem_image_of_mem
      (fun p=>(p.1,(oneLeafFacet p.2).val)) hm)),f.2.1,f.2.2⟩
  · push Not at h
    obtain ⟨f,hf,hc,hm⟩ := h
    exact ⟨f,(mem_sheetMarks _ _ _).mpr (mem_union_left _ ((mem_sheetMarks _ _ _).mp hm)),hf,hc⟩

theorem allMarkedLeaves_actual (S : I→PC V) (r : I→Finset V)
    (h : ∀ i, Represents (S i) (r i) (T i))
    (hm : ∀ p∈M,p.2∈S p.1 ∧ p.2.card=3) :
    ∀ p∈allMarkedLeaves T M,p.2∈S p.1 ∧ p.2.card=3 := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact hm p hp
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have hl := (mem_allCleanLeaves T M q).mp hq |>.1
    exact ⟨represented_leaf_facet (h q.1) hl (oneLeafFacet q.2).2.1 (oneLeafFacet q.2).2.2
      (oneLeafFacet_noncap q.2),(oneLeafFacet q.2).2.2⟩

#print axioms allMarkedLeaves_hit
#print axioms allMarkedLeaves_actual
end
end RandomThresholds.PlanarEnumeration
