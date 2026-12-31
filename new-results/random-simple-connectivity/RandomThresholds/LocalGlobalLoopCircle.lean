import RandomThresholds.LocalGlobalOrderedCaps

/-! A genuine cyclic boundary word for any closed edge path of
length at least three, including constant steps. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex
noncomputable section
variable {ι : Type*} {K : AbstractSimplicialComplex ι}

def fullEdgeWord {a b : ι} (p : K.EdgePath a b) : List ι := edgeWord p++[b]

@[simp] theorem fullEdgeWord_length {a b : ι} (p : K.EdgePath a b) :
    (fullEdgeWord p).length=edgePathLength p+1 := by simp [fullEdgeWord]

@[simp] theorem fullEdgeWord_cons {a b c : ι} (h : K.IsEdge a b) (p : K.EdgePath b c) :
    fullEdgeWord (.cons h p)=a::fullEdgeWord p := rfl

@[simp] theorem fullEdgeWord_head {a b : ι} (p : K.EdgePath a b) :
    (fullEdgeWord p)[0]'(by simp)=a := by
  cases p <;> rfl

theorem fullEdgeWord_adjacent {a b : ι} (p : K.EdgePath a b) (i : ℕ)
    (hi : i+1<(fullEdgeWord p).length) :
    K.IsEdge ((fullEdgeWord p)[i]'(by omega)) ((fullEdgeWord p)[i+1]) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons a c b h p ih =>
    cases i with
    | zero =>
      simpa only [fullEdgeWord_cons,List.getElem_cons_zero,List.getElem_cons_succ,fullEdgeWord_head] using h
    | succ i =>
      simp only [fullEdgeWord_cons,List.length_cons] at hi
      simpa only [fullEdgeWord_cons,List.getElem_cons_succ] using ih i (by omega)

private theorem getElem_same_index (l : List ι) {i j : ℕ} (hi : i<l.length) (hj : j<l.length)
    (h : i=j) : l[i]=l[j] := by subst j; rfl

def circleOfLoop {a : ι} (p : K.EdgePath a a) (h : 3≤edgePathLength p) :
    WeakDrawnCircle K (edgePathLength p-3) where
  vertex i := (edgeWord p)[i.val]'(by rw [edgeWord_length]; omega)
  edge i := by
    have hi : i.val<edgePathLength p := by omega
    have ht : edgePathLength p-3+3=edgePathLength p := by omega
    have hnext : (i+1).val=(i.val+1)%edgePathLength p := by
      rw [Fin.val_add]
      have hone : (1:Fin (edgePathLength p-3+3)).val=1 := Fin.val_one _
      rw [hone]
      exact congrArg (fun n => (i.val+1)%n) ht
    have hp := fullEdgeWord_adjacent p i.val (by simp; omega)
    have hin := (i+1).isLt
    change K.IsEdge ((edgeWord p)[i.val]'(by rw [edgeWord_length]; omega)) ((edgeWord p)[(i+1).val]'(by rw [edgeWord_length]; omega))
    change K.IsEdge ((edgeWord p++[a])[i.val]'(by simp; omega)) ((edgeWord p++[a])[i.val+1]'(by simp; omega)) at hp
    rw [List.getElem_append_left (by rw [edgeWord_length]; exact hi)] at hp
    by_cases hn : i.val+1<edgePathLength p
    · have hidx : (i+1).val=i.val+1 := hnext.trans (Nat.mod_eq_of_lt hn)
      rw [getElem_same_index (edgeWord p) _ (by rw [edgeWord_length]; exact hn) hidx]
      rw [List.getElem_append_left (by rw [edgeWord_length]; exact hn)] at hp
      exact hp
    · have heq : i.val+1=edgePathLength p := by omega
      have hidx : (i+1).val=0 := hnext.trans (by rw [heq,Nat.mod_self])
      rw [getElem_same_index (edgeWord p) _ (by simp; omega) hidx]
      have hz : (edgeWord p)[0]'(by simp; omega)=a := by
        have hz := fullEdgeWord_head p
        change (edgeWord p++[a])[0]'(by simp) = a at hz
        rwa [List.getElem_append_left (by simp; omega)] at hz
      rw [hz]
      rw [List.getElem_append_right (by simp; omega)] at hp
      have hv : i.val+1-(edgeWord p).length=0 := by simp; omega
      simpa only [hv,List.getElem_cons_zero] using hp

theorem circleOfLoop_word {a : ι} (p : K.EdgePath a a) (h : 3≤edgePathLength p) :
    (circleOfLoop p h).word=edgeWord p := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h₁ h₂
    rw [(circleOfLoop p h).word_get ⟨i,by simpa using h₁⟩]
    rfl

theorem edgePath_eq_of_fullEdgeWord {a b : ι} (p q : K.EdgePath a b)
    (h : fullEdgeWord p=fullEdgeWord q) : p=q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons e q =>
      have hlen := congrArg List.length h
      simp at hlen
  | @cons a c b hp p ih =>
    cases q with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
    | @cons a d b hq q =>
      rw [fullEdgeWord_cons,fullEdgeWord_cons,List.cons.injEq] at h
      have hhead : ∀ {a b : ι} (p : K.EdgePath a b), (fullEdgeWord p).head?=some a := by
        intro a b p
        cases p <;> rfl
      have he := congrArg List.head? h.2
      rw [hhead,hhead,Option.some.injEq] at he
      subst d
      have h' := ih q h.2
      subst q
      rfl

theorem circleOfLoop_vertex_zero {a : ι} (p : K.EdgePath a a) (h : 3≤edgePathLength p) :
    (circleOfLoop p h).vertex 0=a := by
  change (edgeWord p)[0]'(by simp; omega)=a
  have hz := fullEdgeWord_head p
  change (edgeWord p++[a])[0]'(by simp)=a at hz
  rwa [List.getElem_append_left (by simp; omega)] at hz

theorem circleOfLoop_null {a : ι} (p : K.EdgePath a a) (h : 3≤edgePathLength p)
    (hp : EdgePathGroup.mk p=1) : EdgePathGroup.mk (circleOfLoop p h).edgeLoop=1 := by
  let γ := circleOfLoop p h
  have hz : γ.vertex 0=a := circleOfLoop_vertex_zero p h
  have he : cast (congrArg (fun a => K.EdgePath a a) hz) γ.edgeLoop=p := by
    apply edgePath_eq_of_fullEdgeWord
    have hword : ∀ (u v : ι) (h : u=v) (q : K.EdgePath u u),
        edgeWord (cast (congrArg (fun a => K.EdgePath a a) h) q)=edgeWord q := by
      intro u v h q
      subst v
      rfl
    rw [fullEdgeWord,hword,γ.edgeLoop_word,circleOfLoop_word]
    all_goals first | rfl | exact hz
  have hc : ∀ (u v : ι) (h : u=v) (q : K.EdgePath u u),
      EdgePathGroup.mk (cast (congrArg (fun a => K.EdgePath a a) h) q)=1 ↔ EdgePathGroup.mk q=1 := by
    intro u v h q
    subst v
    rfl
  apply (hc _ _ hz γ.edgeLoop).mp
  rw [he,hp]

variable (r : ℕ)
def shortNullCap (c : CapIndex K) : Prop :=
  c.b+3≤r ∧ EdgePathGroup.mk c.circle.edgeLoop=1

/-- Short actual null loops have actual drawings in the cap target.
No claim about the area of a filling in the original base is used. -/
theorem shortNull_wordDrawing {a : ι} (p : K.EdgePath a a) (hn : EdgePathGroup.mk p=1)
    (hl : 3≤edgePathLength p) (hr : edgePathLength p≤r) :
    WordDrawing (multiCapComplex (shortNullCap (K:=K) r)) ((edgeWord p).map Sum.inl) (3*edgePathLength p) := by
  let c : {c : CapIndex K // shortNullCap r c} :=
    ⟨⟨edgePathLength p-3,circleOfLoop p hl⟩,⟨by change edgePathLength p-3+3≤r; omega,circleOfLoop_null p hl hn⟩⟩
  have h := multiCap_wordDrawing (shortNullCap r) c
  change WordDrawing _ (((circleOfLoop p hl).word).map Sum.inl) (3*(edgePathLength p-3+3)) at h
  rw [circleOfLoop_word] at h
  exact h.mono (by omega)

end
end RandomThresholds.LocalGlobal
