import RandomThresholds.LocalGlobalLoopCircle
import RandomThresholds.LocalGlobalDiskProjection

/-! Actual rimPrefix paths of a cyclic boundary word. The final
step wraps to the initial vertex; if that circle projects
null, the rimPrefix classes then satisfy every cyclic edge identity. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex
noncomputable section

namespace WeakDrawnCircle
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ} (γ : WeakDrawnCircle K b)

theorem advance_zero_val (i : Fin (b+3)) : advance 0 i.val=i := by
  rw [advance_eq,zero_add,Fin.ofNat_eq_cast,Fin.cast_val_eq_self]

def rimPrefix (i : Fin (b+3)) : K.EdgePath (γ.vertex 0) (γ.vertex i) :=
  cast (congrArg (fun i => K.EdgePath (γ.vertex 0) (γ.vertex i)) (advance_zero_val i)) (γ.walk 0 i.val)

private theorem edgeWord_cast {a u v : ι} (h : u=v) (p : K.EdgePath a u) :
    edgeWord (cast (congrArg (K.EdgePath a) h) p)=edgeWord p := by cases h; rfl

theorem prefix_length (i : Fin (b+3)) : edgePathLength (γ.rimPrefix i)=i.val := by
  rw [← edgeWord_length,rimPrefix]
  change (edgeWord (cast (congrArg (K.EdgePath (γ.vertex 0)) (congrArg γ.vertex (advance_zero_val i))) (γ.walk 0 i.val))).length=_
  rw [edgeWord_cast (congrArg γ.vertex (advance_zero_val i)),edgeWord_length,γ.walk_length]

theorem prefix_word (i : Fin (b+3)) :
    edgeWord (γ.rimPrefix i)=γ.word.take i.val := by
  unfold rimPrefix
  change edgeWord (cast (congrArg (K.EdgePath (γ.vertex 0)) (congrArg γ.vertex (advance_zero_val i))) (γ.walk 0 i.val))=_
  rw [edgeWord_cast (congrArg γ.vertex (advance_zero_val i)),γ.walk_word]
  apply List.ext_getElem
  · simp [γ.word_length]
  · intro j h₁ h₂
    have hj : j<b+3 := by simp only [List.length_ofFn] at h₁; omega
    rw [List.getElem_ofFn,List.getElem_take,γ.word_get ⟨j,hj⟩]
    apply congrArg γ.vertex
    rw [advance_eq,zero_add,Fin.ofNat_eq_cast]
    apply Fin.ext
    simp [Fin.val_natCast,Nat.mod_eq_of_lt hj]

theorem prefix_zero : γ.rimPrefix 0=(.nil : K.EdgePath (γ.vertex 0) (γ.vertex 0)) := by
  apply edgePath_eq_of_fullEdgeWord
  rw [fullEdgeWord,γ.prefix_word]
  rfl

theorem take_succ_word (i : Fin (b+3)) :
    γ.word.take i.val++[γ.vertex i]=γ.word.take (i.val+1) := by
  apply List.ext_getElem
  · simp only [List.length_append,List.length_take,List.length_singleton,γ.word_length]
    rw [Nat.min_eq_left i.isLt.le,Nat.min_eq_left (by omega)]
  · intro j hj hj'
    by_cases hjj : j < i.val
    · rw [List.getElem_append_left (by simp [γ.word_length,hjj]),List.getElem_take,List.getElem_take]
    · have heq : j=i.val := by
        simp only [List.length_append,List.length_take,List.length_singleton,γ.word_length] at hj
        omega
      rw [List.getElem_append_right (by simp [γ.word_length]; omega)]
      have hsub : j-(γ.word.take i.val).length=0 := by simp [γ.word_length,heq]
      simp only [hsub,List.getElem_cons_zero,List.getElem_take]
      have hget := γ.word_get i
      exact hget.symm.trans (by congr 1; exact heq.symm)

theorem prefix_next (i : Fin (b+3)) (hi : i.val+1<b+3) :
    (γ.rimPrefix i).append (.cons (γ.edge i) .nil)=γ.rimPrefix (i+1) := by
  apply edgePath_eq_of_fullEdgeWord
  rw [fullEdgeWord,edgeWord_append,edgeWord_cons,edgeWord_nil,γ.prefix_word,γ.take_succ_word]
  have hj : (i+1).val=i.val+1 := by
    rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt hi]
  change γ.word.take (i.val+1)++[γ.vertex (i+1)]=edgeWord (γ.rimPrefix (i+1))++[γ.vertex (i+1)]
  rw [γ.prefix_word,hj]

theorem prefix_last_word (i : Fin (b+3)) (hi : i.val+1=b+3) :
    edgeWord ((γ.rimPrefix i).append (.cons (γ.edge i) .nil))=γ.word := by
  rw [edgeWord_append,edgeWord_cons,edgeWord_nil,γ.prefix_word,γ.take_succ_word,hi,← γ.word_length,List.take_length]

end WeakDrawnCircle

namespace WordProjection
variable {ι V E F : Type*} {K : AbstractSimplicialComplex ι} {X : TriComplex V E F}
  (P : WordProjection K X) {b : ℕ} (γ : WeakDrawnCircle K b)

theorem path_prefix_step (hn : P.path γ.edgeLoop=WordClass.id (P.vertex (γ.vertex 0))) (i : Fin (b+3)) :
    (P.path (γ.rimPrefix i)).comp (P.edge (γ.edge i))=P.path (γ.rimPrefix (i+1)) := by
  by_cases hi : i.val+1<b+3
  · have h := congrArg P.path (γ.prefix_next i hi)
    simpa only [P.path_append,P.path_cons,P.path_nil,WordClass.comp_id] using h
  · have hil : i.val+1=b+3 := by omega
    have he : i+1=0 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one,hil,Nat.mod_self,Fin.val_zero]
    have hc : ∀ (j k : Fin (b+3)) (h : j=k) (p : K.EdgePath (γ.vertex 0) (γ.vertex j)),
        edgeWord (cast (congrArg (fun j => K.EdgePath (γ.vertex 0) (γ.vertex j)) h) p)=edgeWord p := by
      intro j k h p; subst k; rfl
    have hpath : cast (congrArg (fun j => K.EdgePath (γ.vertex 0) (γ.vertex j)) he)
        ((γ.rimPrefix i).append (.cons (γ.edge i) .nil))=γ.edgeLoop := by
      apply edgePath_eq_of_fullEdgeWord
      rw [fullEdgeWord,hc _ _ he,γ.prefix_last_word i hil]
      change γ.word++[γ.vertex 0]=edgeWord γ.edgeLoop++[γ.vertex 0]
      rw [γ.edgeLoop_word]
    have hcast : ∀ (j k : Fin (b+3)) (h : j=k) (p : K.EdgePath (γ.vertex 0) (γ.vertex j)),
        P.path (cast (congrArg (fun j => K.EdgePath (γ.vertex 0) (γ.vertex j)) h) p)=
          cast (congrArg (fun j => X.WordClass (P.vertex (γ.vertex 0)) (P.vertex (γ.vertex j))) h) (P.path p) := by
      intro j k h p; subst k; rfl
    have hpre : cast (congrArg (fun j => X.WordClass (P.vertex (γ.vertex 0)) (P.vertex (γ.vertex j))) he)
        (P.path (γ.rimPrefix (i+1)))=WordClass.id (P.vertex (γ.vertex 0)) := by
      have hgen : ∀ (j : Fin (b+3)) (h : j=0), cast (congrArg (fun j => X.WordClass (P.vertex (γ.vertex 0)) (P.vertex (γ.vertex j))) h)
          (P.path (γ.rimPrefix j))=WordClass.id (P.vertex (γ.vertex 0)) := by
        intro j h; subst j; simp [γ.prefix_zero]
      exact hgen _ he
    have h := congrArg P.path hpath
    rw [hcast _ _ he,hn] at h
    have hinj : Function.Injective (cast (congrArg (fun j => X.WordClass (P.vertex (γ.vertex 0)) (P.vertex (γ.vertex j))) he)) := (Equiv.cast _).injective
    have heq := hinj (h.trans hpre.symm)
    simpa only [P.path_append,P.path_cons,P.path_nil,WordClass.comp_id] using heq

end WordProjection
end
end RandomThresholds.LocalGlobal
