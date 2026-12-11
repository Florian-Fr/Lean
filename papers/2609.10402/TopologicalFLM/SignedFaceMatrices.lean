module

public import TopologicalFLM.OrderedFaceDifferential
public import TopologicalFLM.FiniteCohomology

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {A F : Type} [DecidableEq A] [Field F]

def level (fs : List (List A)) (n : ℕ) := fs.filter (fun w => decide (w.length=n+1))
def lower (fs : List (List A)) : ℕ → List (List A)
  | 0 => []
  | n+1 => level fs n

def ind (u w : List A) : F := if u=w then 1 else 0
def eval (s : List (List A)) (x : Vec F s.length) (w : List A) := ∑ i, x i * ind (s.get i) w
def value (s : List (List A)) (v : List F) (w : List A) := dot (pad s.length v) (s.map (fun u => ind u w))
def rows (s t : List (List A)) : Columns F := t.map (fun w => s.map (fun u => delta (ind u) w))
def incoming (s t : List (List A)) : Columns F := s.map (fun u => t.map (delta (ind u)))
def basisFaces [DecidableEq F] (fs : List (List A)) (d : ℕ) : Columns F :=
  let s := level fs d
  reps s.length (incoming (lower fs d) s) (rows s (level fs (d+1)))

omit [DecidableEq A] in
theorem read_map {t : List (List A)} (f : List A → F) (i : Fin t.length) :
    read t.length (t.map f) i = f (t.get i) := by
  simp [FieldMatrix.read,entry,List.headD_eq_head?_getD,List.head?_drop,i.isLt]

theorem value_eq (s : List (List A)) (v : List F) (w : List A) : value s v w = eval s (read _ v) w := by
  rw [value,dot_eq s.length _ _ (by simp [pad]),read_pad]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,read_map,eval]

theorem eval_get (s : List (List A)) (hs : s.Nodup) (x : Vec F s.length) (j : Fin s.length) :
    eval s x (s.get j) = x j := by
  simp only [eval,ind,hs.get_inj_iff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem eval_write (s : List (List A)) (hs : s.Nodup) (f : List A → F) {w : List A} (hw : w∈s) :
    eval s (read _ (s.map f)) w = f w := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  rw [eval_get _ hs,read_map]

theorem row_form (s : List (List A)) (w : List A) (x : Vec F s.length) :
    form (s.map (fun u => delta (ind u) w)) x = delta (eval s x) w := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,read_map,delta,eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

theorem cycles_iff (s t : List (List A)) (x : Vec F s.length) :
    x ∈ cycles s.length (rows s t) ↔ ∀ w ∈ t, delta (eval s x) w = 0 := by
  simp only [mem_cycles,rows,List.forall_mem_map,row_form]

theorem boundaries_iff (s t : List (List A)) (x : Vec F t.length) :
    x ∈ space t.length (incoming (F := F) s t) ↔
      ∃ c : Vec F s.length, ∀ j : Fin t.length, delta (eval s c) (t.get j) = x j := by
  let col : Fin s.length → Vec F t.length := fun i : Fin s.length => read t.length (t.map (delta (ind (s.get i))))
  have sp : space t.length (incoming (F := F) s t) = Submodule.span F (Set.range col) := by
    unfold space spanList incoming
    congr 1;ext y
    simp only [Set.mem_ofPred_eq,List.mem_map,exists_exists_and_eq_and,Set.mem_range]
    constructor
    · rintro ⟨u,hu,rfl⟩;obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu;exact ⟨j,rfl⟩
    rintro ⟨j,rfl⟩;exact ⟨_,List.get_mem _ j,rfl⟩
  rw [sp,Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr;intro c
  rw [funext_iff]
  apply forall_congr';intro j
  simp only [col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read_map]
  exact (congrArg (· = x j) (by simpa only [form,LinearMap.coe_mk,AddHom.coe_mk,read_map] using row_form s (t.get j) c)).to_iff

theorem basisFaces_spec [DecidableEq F] (fs : List (List A)) (d : ℕ) :
    let s := level fs d
    let b : Columns F := incoming (lower fs d) s
    let z := cycles (F := F) s.length (rows s (level fs (d+1)))
    qspan s.length b (basisFaces fs d) = z.map (space s.length b).mkQ ∧
    LinearIndependent F (qcol s.length b (basisFaces fs d)) :=
  reps_basis ..

/-- Every listed nonempty subface inherits its order from the given face. -/
structure Presentation (fs : List (List A)) : Prop where
  unique : fs.Nodup
  closed : ∀ w ∈ fs, ∀ v : List A, v.Sublist w → v ≠ [] → v ∈ fs

omit [DecidableEq A] in
theorem mem_level {fs : List (List A)} {n : ℕ} {w : List A} : w ∈ level fs n ↔ w∈fs ∧ w.length=n+1 := by
  simp [level]

omit [DecidableEq A] in
theorem level_nodup {fs : List (List A)} (h : Presentation fs) (d : ℕ) : (level fs d).Nodup :=
  h.unique.filter _

omit [DecidableEq A] in
theorem deleted_face {fs : List (List A)} (h : Presentation fs) {d : ℕ} {w : List A}
    (hw : w ∈ level fs (d+1)) (i : Fin w.length) : w.eraseIdx i.val ∈ level fs d := by
  obtain ⟨hm,hl⟩ := mem_level.mp hw
  have e : (w.eraseIdx i.val).length = d+1 := by have hi := i.isLt;simp [List.length_eraseIdx,hl];omega
  exact mem_level.mpr ⟨h.closed w hm _ (List.eraseIdx_sublist ..) (by intro k;simp [k] at e),e⟩

omit [DecidableEq A] in
theorem delta_congr {f g : List A → F} (w : List A) (h : ∀ i : Fin w.length, f (w.eraseIdx i.val) = g (w.eraseIdx i.val)) :
    delta f w = delta g w := Finset.sum_congr rfl (fun i _ => congrArg _ (h i))

theorem boundaries_cycles {fs : List (List A)} (h : Presentation fs) (d : ℕ) :
    space (level fs d).length (incoming (F := F) (lower fs d) (level fs d)) ≤
      cycles (level fs d).length (rows (level fs d) (level fs (d+1))) := by
  intro x hx
  obtain ⟨c,hc⟩ := (boundaries_iff ..).mp hx
  apply (cycles_iff ..).mpr
  intro w hw
  calc
    _ = delta (delta (eval (lower fs d) c)) w := by
      apply delta_congr
      intro i
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp (deleted_face h hw i)
      rw [← hj,eval_get _ (level_nodup h _),hc]
    _ = 0 := delta_squared ..

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
