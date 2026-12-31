import RandomThresholds.LocalGlobalPrimitiveMoves

/-! Actual weak drawn disk existence from the edge-path group.
Each primitive homotopy move uses at most five domain triangles;
cyclic rotations are free, and the first length-three word arising
from a path of length two is itself fan-fillable. -/

namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

def edgeWord : ∀ {u v : ι}, K.EdgePath u v → List ι
  | _,_,.nil => []
  | u,_,.cons _ p => u::edgeWord p

@[simp] theorem edgeWord_nil (u : ι) : edgeWord (.nil : K.EdgePath u u)=[] := rfl
@[simp] theorem edgeWord_cons {u v w : ι} (h : K.IsEdge u v) (p : K.EdgePath v w) :
    edgeWord (.cons h p)=u::edgeWord p := rfl
@[simp] theorem edgeWord_append {u v w : ι} (p : K.EdgePath u v) (q : K.EdgePath v w) :
    edgeWord (p.append q)=edgeWord p++edgeWord q := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

@[simp] theorem edgeWord_length {u v : ι} (p : K.EdgePath u v) :
    (edgeWord p).length=edgePathLength p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

theorem edgeWord_head {u v : ι} (p : K.EdgePath u v) (h : 1≤(edgeWord p).length) :
    ∃ l, edgeWord p=u::l := by
  cases p with
  | nil => simp at h
  | cons h p => exact ⟨edgeWord p,rfl⟩

theorem edgeWord_head_two {u v : ι} (p : K.EdgePath u v) (hp : 2≤(edgeWord p).length) :
    ∃ a l, edgeWord p=u::a::l ∧ K.IsEdge u a := by
  cases p with
  | nil => simp at hp
  | @cons u a v h r =>
    obtain ⟨l,hl⟩ := edgeWord_head r (by simp only [edgeWord_cons, List.length_cons] at hp; omega)
    exact ⟨a,l,by rw [edgeWord_cons,hl],h⟩

theorem edgeWord_head_three {u v : ι} (p : K.EdgePath u v) (hp : 3≤(edgeWord p).length) :
    ∃ a z l, edgeWord p=u::a::z::l ∧ K.IsEdge u a ∧ K.IsEdge a z := by
  cases p with
  | nil => simp at hp
  | @cons u a v h r =>
    obtain ⟨z,l,hl,hz⟩ := edgeWord_head_two r (by simp only [edgeWord_cons,List.length_cons] at hp; omega)
    exact ⟨a,z,l,by rw [edgeWord_cons,hl],h,hz⟩

namespace WordDrawing

/-- One elementary edge-path homotopy step, with actual drawing
area increase at most five. The starting path may have length <3;
if the ending path first reaches length 3 it lies in one target face. -/
theorem edgePathStep_drawing {u : ι} {p q : K.EdgePath u u} (A : ℕ)
    (hstep : K.EdgePathStep p q)
    (hp : (edgeWord p).length<3 ∨ WordDrawing K (edgeWord p) A)
    (hq : 3≤(edgeWord q).length) : WordDrawing K (edgeWord q) (A+5) := by
  cases hstep with
  | loop_del p ha q =>
    rename_i a₀
    let r := q.append p
    have hr : edgeWord r=edgeWord q++edgeWord p := edgeWord_append _ _
    have hq' : 3≤(edgeWord r).length := by
      simp only [r,edgeWord_append,List.length_append] at hq ⊢
      omega
    obtain ⟨a,z,l,hl,ha',hz⟩ := edgeWord_head_three r hq'
    have hw : WordDrawing K (edgeWord p++(a₀ :: edgeWord q)) A := by
      rcases hp with hp|hp
      · simp only [edgeWord_append,edgeWord_cons,List.length_append,List.length_cons] at hp
        rw [hr,List.length_append] at hq'
        omega
      · simpa only [edgeWord_append,edgeWord_cons] using hp
    have hw' := hw.append_swap
    have he : (a₀ :: edgeWord q)++edgeWord p = a₀ :: edgeWord r := by simp [hr]
    rw [he,hl] at hw'
    have hv := primitive_delete_loop a₀ a z l ha' hz hw'
    rw [← hl,hr] at hv
    simpa only [edgeWord_append] using hv.append_swap
  | loop_ins p ha q =>
    rename_i a₀
    let r := q.append p
    have hr : edgeWord r=edgeWord q++edgeWord p := edgeWord_append _ _
    have hq' : 2≤(edgeWord r).length := by
      simp only [r,edgeWord_append,edgeWord_cons,List.length_append,List.length_cons] at hq ⊢
      omega
    obtain ⟨a,l,hl,ha'⟩ := edgeWord_head_two r hq'
    have hv : WordDrawing K (a₀ :: edgeWord r) (A+5) := by
      rcases hp with hp|hp
      · have hr' : (edgeWord r).length<3 := by
          simp only [r,edgeWord_append,List.length_append] at hp ⊢
          omega
        rw [hl] at hr'
        have hn : l=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hr'; omega)
        rw [hl, hn]
        exact (triangle_word a₀ a₀ a ha'.isTriangle_left).mono (by omega)
      · have hv := hp
        rw [edgeWord_append] at hv
        have hv' := hv.append_swap
        rw [← hr,hl] at hv'
        simpa only [hl] using (primitive_insert_loop a₀ a l ha' hv').mono (by omega : A+3≤A+5)
    rw [hr] at hv
    have hv' : WordDrawing K ((a₀ :: edgeWord q)++edgeWord p) (A+5) := hv
    simpa only [edgeWord_append,edgeWord_cons] using hv'.append_swap
  | triangle_contract p hab hbc hac ht q =>
    rename_i a₀ b₀ c₀
    let r := q.append p
    have hr : edgeWord r=edgeWord q++edgeWord p := edgeWord_append _ _
    have hq' : 2≤(edgeWord r).length := by
      simp only [r,edgeWord_append,edgeWord_cons,List.length_append,List.length_cons] at hq ⊢
      omega
    obtain ⟨z,l,hl,hz⟩ := edgeWord_head_two r hq'
    have hw : WordDrawing K (edgeWord p++(a₀ :: b₀ :: edgeWord q)) A := by
      rcases hp with hp|hp
      · simp only [edgeWord_append,edgeWord_cons,List.length_append,List.length_cons] at hp
        rw [hr,List.length_append] at hq'
        omega
      · simpa only [edgeWord_append,edgeWord_cons] using hp
    have hw' := hw.append_swap
    have he : (a₀ :: b₀ :: edgeWord q)++edgeWord p = a₀ :: b₀ :: edgeWord r := by simp [hr]
    rw [he,hl] at hw'
    have hv := primitive_contract a₀ b₀ c₀ z l ht hz hw'
    have hv' : WordDrawing K (a₀ :: edgeWord r) (A+5) := by rwa [hl]
    rw [hr] at hv'
    have hv'' : WordDrawing K ((a₀ ::edgeWord q)++edgeWord p) (A+5) := hv'
    simpa only [edgeWord_append,edgeWord_cons] using hv''.append_swap
  | triangle_expand p hab hbc hac ht q =>
    rename_i a₀ b₀ c₀
    let r := q.append p
    have hr : edgeWord r=edgeWord q++edgeWord p := edgeWord_append _ _
    have hq' : 1≤(edgeWord r).length := by
      simp only [r,edgeWord_append,edgeWord_cons,List.length_append,List.length_cons] at hq ⊢
      omega
    obtain ⟨l,hl⟩ := edgeWord_head r hq'
    have hv : WordDrawing K (a₀ :: b₀ :: edgeWord r) (A+5) := by
      rcases hp with hp|hp
      · have hr' : (edgeWord r).length<2 := by
          simp only [r,edgeWord_append,edgeWord_cons,List.length_append,List.length_cons] at hp ⊢
          omega
        rw [hl] at hr'
        have hn : l=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hr'; omega)
        rw [hl,hn]
        exact (triangle_word a₀ b₀ c₀ ht).mono (by omega)
      · have hw : WordDrawing K (edgeWord p++(a₀ ::edgeWord q)) A := by
          simpa only [edgeWord_append,edgeWord_cons] using hp
        have hw' := hw.append_swap
        have he : (a₀ ::edgeWord q)++edgeWord p = a₀ ::edgeWord r := by simp [hr]
        rw [he,hl] at hw'
        exact (primitive_expand a₀ b₀ c₀ l ht hw').mono (by omega : A+3≤A+5) |> fun h => by simpa only [hl] using h
    rw [hr] at hv
    have hv' : WordDrawing K ((a₀ :: b₀ ::edgeWord q)++edgeWord p) (A+5) := hv
    simpa only [edgeWord_append,edgeWord_cons] using hv'.append_swap

end WordDrawing

/-- Finite number of elementary moves, explicitly counted. -/
inductive EdgePathSteps {u v : ι} : ℕ → K.EdgePath u v → K.EdgePath u v → Prop
  | zero (p : K.EdgePath u v) : EdgePathSteps 0 p p
  | succ {n : ℕ} {p q r : K.EdgePath u v} :
      EdgePathSteps n p q → K.EdgePathStep q r → EdgePathSteps (n+1) p r

theorem edgePathSteps_of_homotopic {u v : ι} {p q : K.EdgePath u v}
    (h : K.EdgePathHomotopic p q) : ∃ n, EdgePathSteps n p q := by
  induction h with
  | refl => exact ⟨0,.zero _⟩
  | tail _ h ih => obtain ⟨n,hn⟩ := ih; exact ⟨n+1,.succ hn h⟩

/-- Genuine drawn disk bounded linearly by the number of elementary
moves from the trivial path. -/
theorem wordDrawing_of_steps_gen {u : ι} {p₀ p : K.EdgePath u u} {n : ℕ}
    (h : EdgePathSteps n p₀ p) (A : ℕ)
    (h₀ : (edgeWord p₀).length<3 ∨ WordDrawing K (edgeWord p₀) A) :
    (edgeWord p).length<3 ∨ WordDrawing K (edgeWord p) (A+5*n) := by
  induction h with
  | zero => simpa using h₀
  | @succ n p q r hs hqr ih =>
    by_cases hr : (edgeWord r).length<3
    · exact Or.inl hr
    · exact Or.inr (by
        have h := WordDrawing.edgePathStep_drawing (A+5*n) hqr (ih h₀) (by omega)
        convert h using 1)

theorem wordDrawing_of_steps {u : ι} {p : K.EdgePath u u} {n : ℕ}
    (h : EdgePathSteps n (.nil : K.EdgePath u u) p) :
    (edgeWord p).length<3 ∨ WordDrawing K (edgeWord p) (5*n) := by
  simpa only [zero_add] using wordDrawing_of_steps_gen h 0 (Or.inl (by simp))

/-- Every actual null edge loop of length at least three has a
genuine simplicial weak drawn disk. -/
theorem wordDrawing_of_null_edgeLoop {u : ι} (p : K.EdgePath u u)
    (hp : EdgePathGroup.mk p=1) (hlen : 3≤edgePathLength p) :
    ∃ A, WordDrawing K (edgeWord p) A := by
  have h : K.EdgePathHomotopic (.nil : K.EdgePath u u) p :=
    EdgePathClass.exact (by rw [← EdgePathGroup.mk_def,← EdgePathGroup.mk_def,EdgePathGroup.mk_nil,hp])
  obtain ⟨n,hn⟩ := edgePathSteps_of_homotopic h
  rcases wordDrawing_of_steps hn with hn|hn
  · rw [edgeWord_length] at hn
    omega
  · exact ⟨5*n,hn⟩

/-- Actual fundamental group nullity implies fillability of the
corresponding cyclic edge word, by the checked realization
edge-path-group equivalence. -/
theorem wordDrawing_of_null_pi1 {u : ι} (p : K.EdgePath u u)
    (hp : K.edgePathGroupMulEquivFundamentalGroup u (EdgePathGroup.mk p)=1)
    (hlen : 3≤edgePathLength p) : ∃ A, WordDrawing K (edgeWord p) A := by
  apply wordDrawing_of_null_edgeLoop p _ hlen
  exact (K.edgePathGroupMulEquivFundamentalGroup u).injective (hp.trans (map_one _).symm)

end
end RandomThresholds.LocalGlobal
