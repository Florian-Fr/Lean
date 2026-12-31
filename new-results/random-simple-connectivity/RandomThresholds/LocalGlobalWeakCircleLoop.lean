import RandomThresholds.LocalGlobalNullLoopDrawing

/-! Exact bridge between a weak cyclic word, its actual edge loop,
and genuine disk fillability, including the fundamental-group
realization map. -/

namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex Fin.NatCast
noncomputable section

namespace WeakDrawnCircle
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ} (γ : WeakDrawnCircle K b)

def walk (i : Fin (b+3)) : (n : ℕ) → K.EdgePath (γ.vertex i) (γ.vertex (advance i n))
  | 0 => .nil
  | n+1 => .cons (γ.edge i) (walk (i+1) n)

theorem walk_length (i : Fin (b+3)) (n : ℕ) : edgePathLength (γ.walk i n)=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change edgePathLength (γ.walk (i+1) n)+1=n+1
    rw [ih]

theorem walk_word (i : Fin (b+3)) (n : ℕ) :
    edgeWord (γ.walk i n)=List.ofFn (fun j : Fin n => γ.vertex (advance i j.val)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change γ.vertex i :: edgeWord (γ.walk (i+1) n) = _
    rw [ih,List.ofFn_succ]
    rfl

def edgeLoop : K.EdgePath (γ.vertex 0) (γ.vertex 0) :=
  cast (congrArg (fun i : Fin (b+3) => K.EdgePath (γ.vertex 0) (γ.vertex i)) (advance_cycle 0))
    (γ.walk 0 (b+3))

private theorem length_cast {u v w : ι} (h : v=w) (p : K.EdgePath u v) :
    edgePathLength (cast (congrArg (K.EdgePath u) h) p)=edgePathLength p := by cases h; rfl

private theorem word_cast {u v w : ι} (h : v=w) (p : K.EdgePath u v) :
    edgeWord (cast (congrArg (K.EdgePath u) h) p)=edgeWord p := by cases h; rfl

theorem edgeLoop_length : edgePathLength γ.edgeLoop=b+3 := by
  have h := length_cast (congrArg γ.vertex (advance_cycle (0:Fin (b+3)))) (γ.walk 0 (b+3))
  rw [γ.walk_length] at h
  exact h

theorem edgeLoop_word : edgeWord γ.edgeLoop=γ.word := by
  have h := word_cast (congrArg γ.vertex (advance_cycle (0:Fin (b+3)))) (γ.walk 0 (b+3))
  rw [γ.walk_word] at h
  change edgeWord γ.edgeLoop=γ.word at *
  unfold word
  rw [show edgeWord γ.edgeLoop = List.ofFn (fun j : Fin (b+3) => γ.vertex (advance 0 j.val)) from h]
  congr 1
  funext i
  rw [advance_eq,zero_add,Fin.ofNat_eq_cast,Fin.cast_val_eq_self]

/-- Equality of the actual cyclic word identifies the circle and its
fixed indexed perimeter. -/
theorem wordDrawing_iff (A : ℕ) :
    WordDrawing K γ.word A ↔ ∃ d : WeakDrawnDisk γ, d.domain.area≤A := by
  constructor
  · rintro ⟨c,η,d,hword,harea⟩
    have h := congrArg List.length hword
    rw [η.word_length,γ.word_length] at h
    have hbc : c=b := by omega
    subst c
    have hv : η.vertex=γ.vertex := by
      funext i
      have hget := congrArg (fun l : List ι => l[i.val]?) hword
      rw [List.getElem?_eq_getElem (by rw [η.word_length]; exact i.isLt),
        List.getElem?_eq_getElem (by rw [γ.word_length]; exact i.isLt),
        Option.some.injEq,η.word_get i,γ.word_get i] at hget
      exact hget
    have he : η=γ := by
      cases η
      cases γ
      congr
    subst η
    exact ⟨d,harea⟩
  · rintro ⟨d,harea⟩
    exact ⟨b,γ,d,rfl,harea⟩

/-- Actual nullity of the cyclic edge loop is enough to obtain a
genuine drawing with exactly the original indexed perimeter. -/
theorem fillable_of_null (h : EdgePathGroup.mk γ.edgeLoop=1) :
    Nonempty (WeakDrawnDisk γ) := by
  obtain ⟨A,hA⟩ := wordDrawing_of_null_edgeLoop γ.edgeLoop h (by rw [γ.edgeLoop_length]; omega)
  rw [γ.edgeLoop_word] at hA
  obtain ⟨d,_⟩ := (γ.wordDrawing_iff A).mp hA
  exact ⟨d⟩

theorem fillable_of_null_pi1 (h : K.edgePathGroupMulEquivFundamentalGroup (γ.vertex 0)
    (EdgePathGroup.mk γ.edgeLoop)=1) : Nonempty (WeakDrawnDisk γ) :=
  γ.fillable_of_null ((K.edgePathGroupMulEquivFundamentalGroup _).injective (h.trans (map_one _).symm))

end WeakDrawnCircle
end
end RandomThresholds.LocalGlobal
