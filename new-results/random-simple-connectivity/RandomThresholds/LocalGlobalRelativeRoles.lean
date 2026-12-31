import RandomThresholds.LocalAtlasCode
import RandomThresholds.LocalGlobalSharpChildWeights

/-! Exact first-role-relative atlas labels. A top code chooses only
one actual role per quotient block, with each subsequent original
role in the same block encoded by an index below its bounded size. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Finset
open scoped Classical
noncomputable section

def LabelPattern.nonfixed {W q : ℕ} (p : LabelPattern W q) := {i : Fin W // p.val i≠i}

instance {W q : ℕ} (p : LabelPattern W q) : Fintype p.nonfixed := by
  unfold LabelPattern.nonfixed
  infer_instance

theorem LabelPattern.nonfixed_card {W q : ℕ} (p : LabelPattern W q) :
    Fintype.card p.nonfixed=W-q := by
  unfold LabelPattern.nonfixed
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  exact congrArg (W-·) p.fixed_card

abbrev RelativeRoleCode (W q L : ℕ) :=
  Σ p : LabelPattern W q, p.nonfixed→Fin L

theorem relativeRoleCode_card (W q L : ℕ) :
    Nat.card (RelativeRoleCode W q L)≤(W*W+1)^(W-q)*L^(W-q) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [Fintype.card_fun,Fintype.card_fin,LabelPattern.nonfixed_card]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (labelPattern_card_le W q)

def LabelPattern.childIndex {W q : ℕ} (p : LabelPattern W q) (i : Fin W) : Fin q :=
  p.fixedIndex ⟨p.val i,p.property.1 i⟩

def LabelPattern.representative {W q : ℕ} (p : LabelPattern W q) (j : Fin q) : Fin W :=
  (p.fixedIndex.symm j).val

theorem LabelPattern.representative_childIndex {W q : ℕ} (p : LabelPattern W q) (i : Fin W) :
    p.representative (p.childIndex i)=p.val i :=
  congrArg Subtype.val (p.fixedIndex.symm_apply_apply ⟨p.val i,p.property.1 i⟩)

theorem LabelPattern.childIndex_representative {W q : ℕ} (p : LabelPattern W q) (j : Fin q) :
    p.childIndex (p.representative j)=j := by
  unfold LabelPattern.childIndex LabelPattern.representative
  have h := (p.fixedIndex.symm j).property
  have he : (⟨p.val (p.fixedIndex.symm j).val,p.property.1 _⟩:p.fixed)=p.fixedIndex.symm j :=
    Subtype.ext h
  rw [he,Equiv.apply_symm_apply]

/-- Canonical bounded index lookup of actual child labels. Outside
the genuine label count use the already paid first role. -/
def childLabelLookup {V : Type*} (A : Finset V) (first : V) (L : ℕ) (i : Fin L) : V :=
  if h : i.val<Fintype.card ↥A then
    ((Fintype.equivFin ↥A).symm ⟨i.val,h⟩).val
  else first

theorem childLabelLookup_mem {V : Type*} (A : Finset V) (first : V) (L : ℕ)
    (hfirst : first∈A) (i : Fin L) : childLabelLookup A first L i∈A := by
  unfold childLabelLookup
  split
  · exact (Fintype.equivFin ↥A).symm ⟨i.val,by assumption⟩ |>.property
  · exact hfirst

theorem childLabelLookup_covers {V : Type*} (A : Finset V) (first : V) (L : ℕ)
    (hL : A.card≤L) {v : V} (hv : v∈A) : ∃ i,childLabelLookup A first L i=v := by
  let j := Fintype.equivFin ↥A ⟨v,hv⟩
  have hj : j.val<L := j.isLt.trans_le (by simpa using hL)
  refine ⟨⟨j.val,hj⟩,?_⟩
  unfold childLabelLookup
  simp only [dite_eq_left j.isLt]
  exact congrArg Subtype.val ((Fintype.equivFin ↥A).symm_apply_apply ⟨v,hv⟩)

def relativeRoleDecode {V : Type*} {W q L : ℕ} (A : RelativeRoleCode W q L)
    (first : Fin q→V) (lookup : Fin q→Fin L→V) (i : Fin W) : V :=
  if hi : A.1.val i=i then first (A.1.childIndex i)
  else lookup (A.1.childIndex i) (A.2 ⟨i,hi⟩)

def childRoleDecode {V ι κ : Type*} {W q L : ℕ} (A : RelativeRoleCode W q L)
    (C : κ→TestedCandidate V ι) (x : Fin q→κ×V) : Fin W→V :=
  relativeRoleDecode A (fun j=>(x j).2)
    (fun j=>childLabelLookup (C (x j).1).labels (x j).2 L)

theorem childRoleDecode_mem {V ι κ : Type*} {W q L : ℕ} (A : RelativeRoleCode W q L)
    (C : κ→TestedCandidate V ι) (x : Fin q→κ×V)
    (hx : ∀ j,(x j).2∈(C (x j).1).labels) (i : Fin W) :
    childRoleDecode A C x i∈(C (x (A.1.childIndex i)).1).labels := by
  unfold childRoleDecode relativeRoleDecode
  split
  · exact hx _
  · exact childLabelLookup_mem _ _ _ (hx _) _

/-- Actual complete reconstruction: the top original role list l
is grouped by its genuine quotient classes. For each distinct class
choose a covered candidate, decorate it with the first actual role
in l, and encode every other role using a bounded child lookup.
No independent original-vertex choices are charged for those roles. -/
theorem exists_childRoleCode {n W q L : ℕ} {ι κ : Type*}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) ι)
    (cls : Fin n→Fin n) (blocks : Fin n→Finset (Fin n))
    (l : Fin W→Fin n) (hq : (univ.image (cls ∘ l)).card=q)
    (hmem : ∀ i,l i∈blocks (cls (l i)))
    (hcover : ∀ i,∃ k∈F,(C k).labels=blocks (cls (l i)))
    (hL : ∀ i,(blocks (cls (l i))).card≤L)
    (hdisj : ∀ a b : Fin n,a≠b→Disjoint (blocks a) (blocks b)) :
    ∃ (A : RelativeRoleCode W q L) (x : Fin q→κ×Fin n),
      (∀ j,x j∈firstRoleCandidates F C) ∧
      (∀ j,(C (x j).1).labels=blocks (cls (l (A.1.representative j)))) ∧
      (Set.univ : Set (Fin q)).PairwiseDisjoint (fun j=>(C (x j).1).labels) ∧
      (∀ i,cls (l (A.1.representative (A.1.childIndex i)))=cls (l i)) ∧
      childRoleDecode A C x=l := by
  let f : ExactLabeling W q n := ⟨cls ∘ l,hq⟩
  let p := f.pattern
  have hrep (i : Fin W) : cls (l (p.representative (p.childIndex i)))=cls (l i) := by
    rw [p.representative_childIndex]
    exact f.first_value i
  have hchoose (j : Fin q) := hcover (p.representative j)
  choose k hkF hk using hchoose
  let x : Fin q→κ×Fin n := fun j=>(k j,l (p.representative j))
  have hx (j : Fin q) : (x j).2∈(C (x j).1).labels := by dsimp [x]; rw [hk]; exact hmem _
  have hind (i : p.nonfixed) :
      ∃ z : Fin L, childLabelLookup (C (x (p.childIndex i.val)).1).labels
        (x (p.childIndex i.val)).2 L z=l i.val := by
    apply childLabelLookup_covers
    · dsimp [x]; rw [hk]; exact hL _
    · dsimp [x]; rw [hk,hrep]; exact hmem _
  choose r hr using hind
  let A : RelativeRoleCode W q L := ⟨p,r⟩
  refine ⟨A,x,?_,?_,?_,?_,?_⟩
  · intro j
    exact firstRoleCandidates_mem.mpr ⟨hkF j,hx j⟩
  · exact hk
  · intro a _ b _ hab
    change Disjoint (C (k a)).labels (C (k b)).labels
    rw [hk,hk]
    apply hdisj
    intro he
    have hEq : f.first (p.representative a)=f.first (p.representative b) :=
      f.first_eq_of_value he
    have ha : p.val (p.representative a)=p.representative a := (p.fixedIndex.symm a).property
    have hb : p.val (p.representative b)=p.representative b := (p.fixedIndex.symm b).property
    change p.val (p.representative a)=p.val (p.representative b) at hEq
    rw [ha,hb] at hEq
    exact hab ((p.childIndex_representative a).symm.trans
      ((congrArg p.childIndex hEq).trans (p.childIndex_representative b)))
  · exact hrep
  · funext i
    unfold childRoleDecode relativeRoleDecode
    change (if hi : p.val i=i then (x (p.childIndex i)).2 else
      childLabelLookup (C (x (p.childIndex i)).1).labels (x (p.childIndex i)).2 L (r ⟨i,hi⟩))=l i
    split
    · rename_i hi
      dsimp [x]
      rw [p.representative_childIndex,hi]
    · rename_i hi
      exact hr ⟨i,hi⟩

#print axioms relativeRoleCode_card
#print axioms childRoleDecode_mem
#print axioms exists_childRoleCode
end
end RandomThresholds
