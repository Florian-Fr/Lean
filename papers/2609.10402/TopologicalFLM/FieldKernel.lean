module

public import TopologicalFLM.FiniteFieldTape

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
open Function

variable {F : Type} [Field F]
abbrev Vec (F : Type) (d : ℕ) := Fin d → F
def read (d : ℕ) (v : List F) : Vec F d := fun i => entry 0 v i
def pad (d : ℕ) (v : List F) := enum d (entry 0 v)
theorem read_pad (d : ℕ) (v : List F) : read d (pad d v) = read d v :=
  funext (entry_enum 0 d (entry 0 v))

def dot (v r : List F) := (enum v.length (fun i => entry 0 v i * entry 0 r i)).sum
def form {d : ℕ} (r : List F) : Vec F d →ₗ[F] F where
  toFun x := ∑ i, x i * read d r i
  map_add' _ _ := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum,mul_assoc]

theorem enum_eq_ofFn {A : Type} (d : ℕ) (f : ℕ → A) :
    enum d f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp [enum]);intro i h₁ h₂;simp [enum]

theorem dot_eq (d : ℕ) (v r : List F) (h : v.length = d) : dot v r = form r (read d v) := by
  rw [dot,h,enum_eq_ofFn,List.sum_ofFn];rfl

def units (F : Type) [Zero F] [One F] (d : ℕ) :=
  enum d (fun j => enum d (fun i => if i=j then (1:F) else 0))

def dotPivot [DecidableEq F] (r : List F) (s : Columns F) :=
  (s.filter (fun v => decide (dot v r ≠ 0))).headD []

def projectRow (r p v : List F) :=
  let a := dot v r / dot p r
  enum v.length (fun i => entry 0 v i - a * entry 0 p i)

def kill [DecidableEq F] (s : Columns F) (r : List F) := s.map (projectRow r (dotPivot r s))
def kernel [DecidableEq F] (d : ℕ) (rows : Columns F) := rows.foldl kill (units F d)

def spanList {M : Type} [AddCommGroup M] [Module F M] (s : List M) : Submodule F M :=
  Submodule.span F {x | x ∈ s}

def space (d : ℕ) (s : Columns F) := spanList (F := F) (s.map (read d))
def Rect (d : ℕ) (s : Columns F) := ∀ v ∈ s, v.length = d

theorem units_rect (d : ℕ) : Rect d (units F d) := by simp [Rect,units,enum]
theorem units_space (d : ℕ) : space d (units F d) = ⊤ := by
  apply top_unique
  intro x _
  have mem (j : Fin d) : Pi.single j (1 : F) ∈ space d (units F d) := by
    apply Submodule.subset_span
    apply List.mem_map.mpr
    let v := enum d (fun i => if i=j.val then (1:F) else 0)
    refine ⟨v,List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩,?_⟩
    funext i
    rw [read,entry_enum,Pi.single_apply]
    simp [Fin.ext_iff,eq_comm]
  have decomp : x = ∑ i : Fin d, x i • Pi.single i (1:F) := by
    funext j;simp [Finset.sum_apply,Pi.single_apply]
  rw [decomp]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i) (mem i))

theorem dotPivot_spec [DecidableEq F] (r : List F) (s : Columns F) :
    (dotPivot r s ∈ s ∧ dot (dotPivot r s) r ≠ 0) ∨
      (dotPivot r s = [] ∧ ∀ v ∈ s, dot v r = 0) := by
  unfold dotPivot
  cases h : s.filter (fun v => decide (dot v r ≠ 0)) with
  | nil => right;exact ⟨rfl,by simpa using List.filter_eq_nil_iff.mp h⟩
  | cons p ps =>
    left
    have hp : p ∈ s.filter (fun v => decide (dot v r ≠ 0)) := by rw [h];simp
    simpa using List.mem_filter.mp hp

theorem kill_rect [DecidableEq F] {d : ℕ} {s : Columns F} (hs : Rect d s) (r : List F) :
    Rect d (kill s r) := by simpa [Rect,kill,projectRow] using hs

def projection {d : ℕ} (L : Vec F d →ₗ[F] F) (p : Vec F d) : Vec F d →ₗ[F] Vec F d :=
  LinearMap.id - (L.smulRight ((L p)⁻¹ • p))

theorem projection_apply {d : ℕ} (L : Vec F d →ₗ[F] F) (p x : Vec F d) :
    projection L p x = x - (L x / L p) • p := by simp [projection,div_eq_mul_inv,smul_smul]

theorem read_projectRow (d : ℕ) (r p v : List F) (hv : v.length=d) (hp : p.length=d ∨ p=[]) :
    read d (projectRow r p v) = projection (form r) (read d p) (read d v) := by
  have den : dot p r = form r (read d p) := by
    rcases hp with h|rfl
    · exact dot_eq _ _ _ h
    simp [dot,enum,read,entry,form]
  funext i
  simp only [projectRow,hv,read,entry_enum,projection_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [dot_eq _ _ _ hv,den]

theorem kill_space [DecidableEq F] (d : ℕ) (r : List F) (s : Columns F) (hr : Rect d s) :
    space d (kill s r) = space d s ⊓ LinearMap.ker (form r) := by
  let L := form (d := d) r
  let p := dotPivot r s
  let P := projection L (read d p)
  have spec := dotPivot_spec r s
  have shape : p.length=d ∨ p=[] := spec.elim (fun h => Or.inl (hr _ h.1)) (fun h => Or.inr h.1)
  have pm : read d p ∈ space d s := by
    rcases spec with ⟨hm,_⟩|⟨he,_⟩
    · exact Submodule.subset_span (List.mem_map_of_mem hm)
    change read d (dotPivot r s) ∈ _
    rw [he,show read d ([] : List F) = 0 by funext i;simp [read,entry]]
    exact (space d s).zero_mem
  have image : space d (kill s r) = (space d s).map P := by
    unfold space spanList kill
    rw [Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_map,Set.mem_image,exists_exists_and_eq_and]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,(read_projectRow d r p u (hr _ hu) shape).symm⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,read_projectRow d r p u (hr _ hu) shape⟩
  rw [image]
  refine le_antisymm ?_ ?_
  · rintro x ⟨v,hv,rfl⟩
    change projection L (read d p) v ∈ space d s ⊓ LinearMap.ker L
    rw [projection_apply]
    refine ⟨Submodule.sub_mem _ hv (Submodule.smul_mem _ _ pm),?_⟩
    change L (v - _ • _) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    by_cases h : L (read d p) = 0
    · have hn : ∀ u ∈ s, dot u r = 0 := by
        rcases spec with ⟨hm,hn⟩|⟨_,hh⟩
        · exact (hn ((dot_eq d _ _ (hr _ hm)).trans h)).elim
        exact hh
      have H : space d s ≤ LinearMap.ker L := by
        apply Submodule.span_le.mpr
        intro x hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact (dot_eq d _ _ (hr _ hu)).symm.trans (hn u hu)
      have : L v = 0 := H hv
      simp [this,h]
    field_simp;ring
  intro x hx
  have h : L x = 0 := hx.2
  exact ⟨x,hx.1,by simp [P,projection_apply,h]⟩


theorem fold_shape [DecidableEq F] (d : ℕ) (rows s : Columns F) (h : Rect d s) :
    (rows.foldl kill s).length = s.length ∧ Rect d (rows.foldl kill s) := by
  induction rows generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons r rs ih =>
    obtain ⟨hc,hr⟩ := ih (kill s r) (kill_rect h r)
    exact ⟨hc.trans (List.length_map ..),hr⟩

theorem kernel_shape [DecidableEq F] (d : ℕ) (rs : Columns F) :
    (kernel d rs).length = d ∧ Rect d (kernel d rs) := by
  simpa [kernel,units] using fold_shape d rs (units F d) (units_rect d)

theorem fold_space [DecidableEq F] (d : ℕ) (rows s : Columns F) (hs : Rect d s) (x : Vec F d) :
    x ∈ space d (rows.foldl kill s) ↔ x ∈ space d s ∧ ∀ r ∈ rows, form r x = 0 := by
  induction rows generalizing s with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons,ih _ (kill_rect hs r),kill_space d r s hs]
    change (_ ∧ form r x = 0) ∧ _ ↔ _
    simp [and_assoc]

/-- The returned columns span exactly the simultaneous nullspace of all input rows. -/
theorem kernel_spec [DecidableEq F] (d : ℕ) (rs : Columns F) (x : Vec F d) :
    x ∈ space d (kernel d rs) ↔ ∀ r ∈ rs, form r x = 0 := by
  simp [kernel,fold_space d rs _ (units_rect d),units_space]

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
