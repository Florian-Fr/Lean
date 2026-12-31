import RandomThresholds.PruningLeafMarkBudget
import RandomThresholds.PruningQuotientComponentLeafAssembly

/-! From a genuine marked sheet family, the number of large clean
leaves is bounded by the actual old face mass divided by the size
cutoff. Hence if the augmented all-leaves-hit marked certificate is
excluded, there must be sufficiently many small actual clean disks. -/
namespace RandomThresholds.PlanarEnumeration.QuotientClean
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
local instance : DecidableEq (IrredBlock V) := Classical.decEq _
variable (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
variable (lab : I×V→Fin n) (M : Finset (I×Finset V))
variable (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
variable (r : I→Finset V) (T : I→BlockTree V)
variable (h : ∀ i, Represents (S i) (r i) (T i))
variable (roles : ∀ i, CleanLeafRoles K (S i) (sheetMarks M i) (fun v=>lab (i,v)))
variable (hcap : ∀ i b, LeafIn b (T i) →
  (∀ f∈b.sphere,f.card=3→f∉sheetMarks M i) →
  b.root.image (fun v=>lab (i,v))∈K)
variable (A : FaceState (originalTriComplex K).incident)
variable (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M →
      ∃ F∈A.faces, originalTriangleTest K F=f.image (fun v => lab (j,v)))

def leafDiskSize (b : IrredBlock V) : ℕ := 2*b.sphere.vertices.ncard-5

def smallCleanLeaves (L : ℕ) : Finset (I×IrredBlock V) :=
  (allCleanLeaves T M).filter fun p => leafDiskSize p.2≤L

def largeCleanLeaves (L : ℕ) : Finset (I×IrredBlock V) :=
  (allCleanLeaves T M).filter fun p => L<leafDiskSize p.2

abbrev allCleanIndex := {p : I×IrredBlock V // p∈allCleanLeaves T M}

noncomputable local instance : Fintype (allCleanIndex M T) := inferInstanceAs (Fintype {p : I×IrredBlock V // p∈allCleanLeaves T M})

def allCleanPatch (p : allCleanIndex M T) :
    CleanLabelledPatchK K p.1.2.sphere (fun v=>lab (p.1.1,v)) :=
  recoveredCleanLabelledPatchK (hS p.1.1) (h p.1.1)
    ((mem_allCleanLeaves T M _).mp p.2).1 (roles p.1.1)
    ((mem_allCleanLeaves T M _).mp p.2).2
    (hcap p.1.1 p.1.2 ((mem_allCleanLeaves T M _).mp p.2).1 ((mem_allCleanLeaves T M _).mp p.2).2)

include hS h roles hcap in
theorem allCleanDiskCard (p : allCleanIndex M T) :
    (leafletDiskFaces p.1.1 lab (allCleanPatch S hS lab M r T h roles hcap p)).card=leafDiskSize p.1.2 := by
  have hc := leafletDiskFaces_card lab p.1.1 p.1.2 (allCleanPatch S hS lab M r T h roles hcap p)
  unfold leafDiskSize
  omega

include hS h roles hcap haux in
theorem allCleanDiskOld (p : allCleanIndex M T) :
    leafletDiskFaces p.1.1 lab (allCleanPatch S hS lab M r T h roles hcap p)⊆A.faces :=
  leafletDiskFaces_old S p.1.1 lab M (h p.1.1) ((mem_allCleanLeaves T M _).mp p.2).1
    ((mem_allCleanLeaves T M _).mp p.2).2 (allCleanPatch S hS lab M r T h roles hcap p) A haux

include hS h roles hcap hdup haux in
theorem largeCleanLeaves_count (L : ℕ) :
    (L+1)*(largeCleanLeaves M T L).card≤A.faces.card := by
  classical
  let J := (univ : Finset (allCleanIndex M T)).filter fun p => L<leafDiskSize p.1.2
  let D := fun p : allCleanIndex M T => leafletDiskFaces p.1.1 lab (allCleanPatch S hS lab M r T h roles hcap p)
  have hj : J.card=(largeCleanLeaves M T L).card := by
    have heq : J.image Subtype.val=largeCleanLeaves M T L := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨q.2,(mem_filter.mp hq).2⟩
      · intro hp
        obtain ⟨hp,hsize⟩ := mem_filter.mp hp
        exact mem_image.mpr ⟨⟨p,hp⟩,mem_filter.mpr ⟨mem_univ _,hsize⟩,rfl⟩
    rw [← heq,card_image_of_injective _ Subtype.val_injective]
  have hd : (J : Set (allCleanIndex M T)).PairwiseDisjoint D := by
    intro i hi j hj hne
    exact leafletDiskFaces_disjoint S hS lab M hdup r T h i.1.1 j.1.1 i.1.2 j.1.2
      ((mem_allCleanLeaves T M _).mp i.2).1 ((mem_allCleanLeaves T M _).mp j.2).1
      ((mem_allCleanLeaves T M _).mp i.2).2 _ _ (fun he=>hne (Subtype.ext he))
  have hsub : J.biUnion D⊆A.faces := by
    intro f hf
    obtain ⟨p,hp,hf⟩ := mem_biUnion.mp hf
    exact allCleanDiskOld S hS lab M r T h roles hcap A haux p hf
  rw [← hj]
  calc
    (L+1)*J.card = ∑ _i∈J,(L+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i∈J,(D i).card := sum_le_sum (fun i hi=>by
      rw [show (D i).card=leafDiskSize i.1.2 from allCleanDiskCard S hS lab M r T h roles hcap i]
      exact Nat.succ_le_of_lt (mem_filter.mp hi).2)
    _ = (J.biUnion D).card := (card_biUnion hd).symm
    _ ≤ A.faces.card := card_le_card hsub

theorem cleanLeaves_partition (L : ℕ) :
    (allCleanLeaves T M).card=(smallCleanLeaves M T L).card+(largeCleanLeaves M T L).card := by
  classical
  exact (card_filter_add_card_filter_not (s:=allCleanLeaves T M) (fun p=>leafDiskSize p.2≤L)).symm.trans
    (by simp [smallCleanLeaves,largeCleanLeaves,not_le])

include hS h roles hcap hdup haux in
theorem amendedMark_budget (L : ℕ) :
    (allMarkedLeaves T M).card ≤ M.card+(smallCleanLeaves M T L).card+A.faces.card/(L+1) := by
  have ha := allMarkedLeaves_budget T M
  have hb := cleanLeaves_partition M T L
  have hc := largeCleanLeaves_count S hS lab M hdup r T h roles hcap A haux L
  have hd : (largeCleanLeaves M T L).card≤A.faces.card/(L+1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm] using hc)
  omega

include hS h roles hcap hdup haux in
theorem enough_small_clean_leaves (L q R : ℕ) (hR : 0<R)
    (hbase : ∀ p∈M,p.2∈S p.1 ∧ p.2.card=3)
    (hexclude : ∀ M' : Finset (I×Finset V), M⊆M' →
      (∀ p∈M',p.2∈S p.1 ∧ p.2.card=3) →
      (∀ i,LeavesHit (sheetMarks M' i) (T i)) →
      M.card+A.faces.card/(L+1)+q/R < M'.card) :
    q≤R*(smallCleanLeaves M T L).card := by
  have hmark := allMarkedLeaves_actual T M S r h hbase
  have hhit := allMarkedLeaves_hit T M
  have hx := hexclude (allMarkedLeaves T M) (subset_union_left) hmark hhit
  have hb := amendedMark_budget S hS lab M hdup r T h roles hcap A haux L
  have hlt : q/R < (smallCleanLeaves M T L).card := by omega
  have hh := (Nat.div_lt_iff_lt_mul hR).mp hlt
  rw [Nat.mul_comm] at hh
  omega

#print axioms enough_small_clean_leaves
#print axioms largeCleanLeaves_count
#print axioms amendedMark_budget
end
end RandomThresholds.PlanarEnumeration.QuotientClean
