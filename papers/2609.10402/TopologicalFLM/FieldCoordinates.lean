module

public import TopologicalFLM.FieldKernel

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
variable {F : Type} [Field F]

def column (d : ℕ) (s : Columns F) (j : Fin s.length) := read d (s.get j)
def combine (d : ℕ) (s : Columns F) (c : Vec F s.length) : Vec F d := ∑ j, c j • column d s j

theorem space_range (d : ℕ) (s : Columns F) :
    space d s = Submodule.span F (Set.range (column d s)) := by
  unfold space spanList
  congr 1
  ext x
  change x ∈ s.map (read d) ↔ ∃ j : Fin s.length, column d s j = x
  rw [List.mem_map]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
    exact ⟨j,congrArg (read d) hj⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,List.get_mem _ _,rfl⟩

theorem mem_space (d : ℕ) (s : Columns F) (x : Vec F d) :
    x ∈ space d s ↔ ∃ c, combine d s c = x := by
  rw [space_range];exact Submodule.mem_span_range_iff_exists_fun F

def augmentedRow (s : Columns F) (z : List F) (i : ℕ) :=
  (-entry 0 z i) :: s.map (fun v => entry 0 v i)
def augmented (d : ℕ) (s : Columns F) (z : List F) := enum d (augmentedRow s z)

theorem first_entry (v : List F) : entry 0 v 0 = v.headD 0 := rfl
omit [Field F] in
theorem entry_get (a : F) (s : List F) (j : Fin s.length) : entry a s j = s.get j := by
  simp [entry,List.headD_eq_head?_getD,List.head?_drop,j.isLt]
theorem aug_tail (s : Columns F) (z : List F) (i : ℕ) (j : Fin s.length) :
    read (s.length+1) (augmentedRow s z i) j.succ = entry 0 (s.get j) i := by
  simp [read,augmentedRow,entry,List.headD_eq_head?_getD,List.head?_drop,j.isLt]

theorem aug_form (d : ℕ) (s : Columns F) (z : List F) (y : Vec F (s.length+1)) (i : Fin d) :
    form (augmentedRow s z i) y =
      -(y 0 * read d z i) + combine d s (fun j => y j.succ) i := by
  unfold form combine
  rw [LinearMap.coe_mk,AddHom.coe_mk,Fin.sum_univ_succ]
  simp only [aug_tail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,column]
  change y 0 * (-entry 0 z i) + _ = _
  rw [mul_neg];rfl

theorem augmented_kernel [DecidableEq F] (d : ℕ) (s : Columns F) (z : List F)
    (y : Vec F (s.length+1)) :
    y ∈ space _ (kernel (s.length+1) (augmented d s z)) ↔
      combine d s (fun j => y j.succ) = y 0 • read d z := by
  rw [kernel_spec]
  constructor
  · intro h;funext i
    have hr := h (augmentedRow s z i) (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    rw [aug_form d s z y i] at hr
    change _ = y 0 * read d z i
    exact (neg_add_eq_zero.mp hr).symm
  intro h r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  let j : Fin d := ⟨i,List.mem_range.mp hi⟩
  rw [show form (augmentedRow s z i) y = _ from aug_form d s z y j,h]
  simp

def witness [DecidableEq F] (d : ℕ) (s : Columns F) (z : List F) :=
  ((kernel (s.length+1) (augmented d s z)).filter (fun p => decide (p.headD 0 ≠ 0))).headD []
def member [DecidableEq F] (d : ℕ) (s : Columns F) (z : List F) :=
  decide ((witness d s z).headD 0 ≠ 0)
def coords [DecidableEq F] (d : ℕ) (s : Columns F) (z : List F) :=
  let p := witness d s z
  enum s.length (fun j => entry 0 p (j+1) / p.headD 0)

theorem witness_spec [DecidableEq F] (d : ℕ) (s : Columns F) (z : List F) :
    let gs := kernel (s.length+1) (augmented d s z)
    let p := witness d s z
    (p ∈ gs ∧ p.headD 0 ≠ 0) ∨ (p=[] ∧ ∀ v ∈ gs, v.headD 0 = 0) := by
  dsimp only
  unfold witness
  generalize kernel (s.length+1) (augmented d s z) = gs
  cases h : gs.filter (fun p => decide (p.headD 0 ≠ 0)) with
  | nil => right;exact ⟨rfl,by simpa using List.filter_eq_nil_iff.mp h⟩
  | cons p ps =>
    left
    have hp : p ∈ gs.filter (fun p => decide (p.headD 0 ≠ 0)) := by rw [h];simp
    simpa using List.mem_filter.mp hp

theorem in_space_of_mem (d : ℕ) {s : Columns F} {v : List F} (h : v ∈ s) : read d v ∈ space d s :=
  Submodule.subset_span (List.mem_map_of_mem h)

theorem coords_correct [DecidableEq F] (d : ℕ) (s : Columns F) (z : List F)
    (h : member d s z = true) :
    combine d s (read s.length (coords d s z)) = read d z := by
  let p := witness d s z
  have hn : p.headD 0 ≠ 0 := of_decide_eq_true h
  have hm := (witness_spec d s z).resolve_right (fun a => hn (by simp [p,a.1]))
  have e := (augmented_kernel d s z (read _ p)).mp (in_space_of_mem _ hm.1)
  funext i
  have he := congrFun e i
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read,Fin.val_zero,first_entry] at he
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [read,coords,entry_enum]
  simp only [← mul_div_right_comm,← Finset.sum_div]
  change (∑ j : Fin s.length, entry 0 p (j.val+1) * column d s j i) / p.headD 0 = _
  apply (div_eq_iff hn).mpr
  exact he.trans (mul_comm ..)

theorem member_iff [DecidableEq F] (d : ℕ) (s : Columns F) (z : List F) :
    member d s z = true ↔ read d z ∈ space d s := by
  refine ⟨fun h => (mem_space ..).mpr ⟨_,coords_correct d s z h⟩,?_⟩
  intro h
  obtain ⟨c,hc⟩ := (mem_space ..).mp h
  let y : Vec F (s.length+1) := Fin.cons (1 : F) c
  have hy : y ∈ space _ (kernel (s.length+1) (augmented d s z)) :=
    (augmented_kernel ..).mpr (by simpa [y] using hc)
  apply decide_eq_true
  rcases witness_spec d s z with hw|⟨_,hz⟩
  · exact hw.2
  have le : space _ (kernel (s.length+1) (augmented d s z)) ≤
      LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin (s.length+1) => F) 0) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact hz v hv
  have bad : y 0 = 0 := le hy
  simp [y] at bad

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
