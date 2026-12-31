import RandomThresholds.HierarchyGlobalCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds

/-- An idempotent first-occurrence map on q ordered label slots, with
exactly W distinct representatives. -/
def LabelPattern (q W : ℕ) :=
  {p : Fin q → Fin q // (∀ i,p (p i)=p i) ∧ (univ.filter fun i => p i=i).card=W}

instance (q W : ℕ) : Fintype (LabelPattern q W) := by unfold LabelPattern; infer_instance

def LabelPattern.fixed {q W : ℕ} (p : LabelPattern q W) :=
  {i : Fin q // p.val i=i}

instance {q W : ℕ} (p : LabelPattern q W) : Fintype p.fixed := by unfold LabelPattern.fixed; infer_instance

theorem LabelPattern.fixed_card {q W : ℕ} (p : LabelPattern q W) :
    Fintype.card p.fixed=W := by
  unfold LabelPattern.fixed
  rw [Fintype.card_of_subtype (univ.filter fun i => p.val i=i) (fun i => by simp)]
  exact p.property.2

def LabelPattern.repeatData {q W : ℕ} (p : LabelPattern q W) :
    Finset (Fin q × Fin q) :=
  (univ.filter fun i => p.val i ≠ i).image (fun i => (i,p.val i))

theorem LabelPattern.repeatData_card {q W : ℕ} (p : LabelPattern q W) :
    p.repeatData.card=q-W := by
  rw [LabelPattern.repeatData,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  have h := card_filter_add_card_filter_not (s:=(univ : Finset (Fin q))) (p:=fun i => p.val i=i)
  rw [p.property.2,card_univ,Fintype.card_fin] at h
  change W + (univ.filter fun i => p.val i≠i).card=q at h
  exact Nat.eq_sub_of_add_eq (by omega : (univ.filter fun i => p.val i≠i).card+W=q)

theorem LabelPattern.repeatData_injective (q W : ℕ) :
    Function.Injective (LabelPattern.repeatData : LabelPattern q W → Finset (Fin q × Fin q)) := by
  intro p r h
  apply Subtype.ext
  funext i
  by_cases hp : p.val i=i
  · by_cases hr : r.val i=i
    · exact hp.trans hr.symm
    · have hm : (i,r.val i)∈r.repeatData :=
        mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩
      rw [← h] at hm
      obtain ⟨j,hj,he⟩ := mem_image.mp hm
      have he' : j=i := congrArg Prod.fst he
      subst j
      exact False.elim ((mem_filter.mp hj).2 hp)
  · have hm : (i,p.val i)∈p.repeatData :=
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
    rw [h] at hm
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    have he' : j=i := congrArg Prod.fst he
    subst j
    exact (congrArg Prod.snd he).symm

def LabelPattern.repeatCode {q W : ℕ} (p : LabelPattern q W) :
    BoundedRecord (Fin q × Fin q) (q-W) :=
  ⟨((univ.filter fun i => p.val i≠i).sort (·≤·)).map (fun i => (i,p.val i)),by
    rw [List.length_map,Finset.length_sort]
    have H := p.repeatData_card
    rw [LabelPattern.repeatData,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at H
    exact H.le⟩

theorem LabelPattern.repeatCode_injective (q W : ℕ) :
    Function.Injective (LabelPattern.repeatCode : LabelPattern q W → BoundedRecord _ (q-W)) := by
  intro p r h
  apply LabelPattern.repeatData_injective q W
  have H := congrArg (fun x : BoundedRecord (Fin q × Fin q) (q-W) => x.val.toFinset) h
  have he (t : LabelPattern q W) : t.repeatCode.val.toFinset=t.repeatData := by
    ext x
    simp [LabelPattern.repeatCode,LabelPattern.repeatData,List.mem_map]
  rwa [he p,he r] at H

theorem labelPattern_card_le (q W : ℕ) :
    Fintype.card (LabelPattern q W) ≤ (q*q+1)^(q-W) := by
  have H := Fintype.card_le_of_injective LabelPattern.repeatCode (LabelPattern.repeatCode_injective q W)
  exact H.trans (by simpa using boundedRecord_card_le (Fin q × Fin q) (q-W))

/-- A labelling of q actual slots with exactly W distinct labels. -/
def ExactLabeling (q W n : ℕ) :=
  {f : Fin q → Fin n // (univ.image f).card=W}

instance (q W n : ℕ) : Fintype (ExactLabeling q W n) := by unfold ExactLabeling; infer_instance

def ExactLabeling.first {q W n : ℕ} (f : ExactLabeling q W n) (i : Fin q) : Fin q :=
  (univ.filter fun j => f.val j=f.val i).min' ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem ExactLabeling.first_value {q W n : ℕ} (f : ExactLabeling q W n) (i : Fin q) :
    f.val (f.first i)=f.val i :=
  (mem_filter.mp (min'_mem (univ.filter (fun j => f.val j=f.val i)) _)).2

theorem ExactLabeling.first_eq_of_value {q W n : ℕ} (f : ExactLabeling q W n)
    {i j : Fin q} (h : f.val i=f.val j) : f.first i=f.first j := by
  simp [ExactLabeling.first,h]

theorem ExactLabeling.first_idem {q W n : ℕ} (f : ExactLabeling q W n) (i : Fin q) :
    f.first (f.first i)=f.first i := f.first_eq_of_value (f.first_value i)

theorem ExactLabeling.first_card {q W n : ℕ} (f : ExactLabeling q W n) :
    (univ.filter fun i => f.first i=i).card=W := by
  have him : ((univ.filter fun i => f.first i=i).image f.val)=univ.image f.val := by
    ext x
    constructor
    · exact fun hx => mem_image.mpr (by obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact ⟨i,mem_univ _,rfl⟩)
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨f.first i,mem_filter.mpr ⟨mem_univ _,f.first_idem i⟩,f.first_value i⟩
  have hi : Set.InjOn f.val (↑(univ.filter fun i => f.first i=i) : Set (Fin q)) := by
    intro i hi j hj h
    exact ((mem_filter.mp hi).2).symm.trans ((f.first_eq_of_value h).trans ((mem_filter.mp hj).2))
  calc
    _ = ((univ.filter fun i => f.first i=i).image f.val).card :=
      (card_image_of_injOn hi).symm
    _ = _ := by rw [him]; exact f.property

def ExactLabeling.pattern {q W n : ℕ} (f : ExactLabeling q W n) : LabelPattern q W :=
  ⟨f.first,f.first_idem,f.first_card⟩

def ExactLabeling.code {q W n : ℕ} (f : ExactLabeling q W n) :
    Σ p : LabelPattern q W, p.fixed → Fin n :=
  ⟨f.pattern,fun i => f.val i.val⟩

def decodeLabeling {q W n : ℕ} (c : Σ p : LabelPattern q W, p.fixed → Fin n) :
    Fin q → Fin n :=
  fun i => c.2 ⟨c.1.val i,c.1.property.1 i⟩

theorem ExactLabeling.code_injective (q W n : ℕ) :
    Function.Injective (ExactLabeling.code : ExactLabeling q W n →
      Σ p : LabelPattern q W, p.fixed → Fin n) := by
  intro f g h
  apply Subtype.ext
  have H := congrArg decodeLabeling h
  funext i
  exact (f.first_value i).symm.trans ((congrFun H i).trans (g.first_value i))

/-- Exact finite label assignment entropy: n^W times a polynomial
factor for each repeated slot, never n^q. The leading coefficient is
unchanged by arbitrary repeated original representatives. -/
theorem exactLabeling_card_bound (q W n : ℕ) :
    Fintype.card (ExactLabeling q W n) ≤ n^W*(q*q+1)^(q-W) := by
  have H := Fintype.card_le_of_injective ExactLabeling.code (ExactLabeling.code_injective q W n)
  rw [Fintype.card_sigma] at H
  simp_rw [Fintype.card_fun,Fintype.card_fin,LabelPattern.fixed_card] at H
  simp only [sum_const,card_univ,nsmul_eq_mul] at H
  exact H.trans (by rw [mul_comm (n^W)]; exact Nat.mul_le_mul_right _ (labelPattern_card_le q W))

end RandomThresholds
