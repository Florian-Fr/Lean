import RandomThresholds.LocalGlobalProtectedPatch

/-! Restore a longer path in a filled cyclic word, using a small
protected patch along the shorter path rather than spending area
on the whole old rim. The replacement may consist of one edge,
or even zero edges (in which case a constant step is inserted). -/

namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

namespace WordDrawing

/-- A genuine short patch is attached with at most its own area
plus twice its perimeter. The two lists contain the internal
vertices of the short and long paths, respectively; a and z are
their common endpoints, and rem is the rest of the original loop. -/
theorem restore_arc (a z : ι) (short long rem : List ι) (A B : ℕ)
    (hlong : 1≤long.length)
    (hw : WordDrawing K ((a::short)++z::rem) A)
    (hp : WordDrawing K ((a::short)++z::long.reverse) B) :
    WordDrawing K ((a::long)++z::rem)
      (A+B+2*((a::short)++z::long.reverse).length) := by
  obtain ⟨c,η,e,hη,he⟩ := hp
  let k := (a::short).length
  have hk : 0<k := by simp [k]
  have hD : k<((a::short)++z::rem).length := by simp [k]
  have hlen : c+3 = k+1+long.length := by
    have h := congrArg List.length hη
    simp only [η.word_length,List.length_append,List.length_cons,List.length_reverse] at h
    simp only [k,List.length_cons]
    omega
  have hE : k<c+3 := by omega
  have hc : k+2≤c+3 := by omega
  have hpref : (((a::short)++z::rem).take (k+1))=η.word.take (k+1) := by
    rw [hη]
    simp [k,List.take_append]
  have h := attach_patch hw η e.protectedDrawing hk hD hE hc e.protectedDomain_inducedRim hpref
  rw [hη] at h
  have hdrop₁ : ((a::short)++z::rem).drop k=z::rem := by simp [k]
  have htake : (((a::short)++z::long.reverse).take 1)=[a] := by simp
  have hdrop₂ : (((a::short)++z::long.reverse).drop (k+1))=long.reverse := by
    rw [List.drop_append]
    simp [k]
  rw [hdrop₁,htake,hdrop₂,List.reverse_reverse] at h
  have h' : WordDrawing K ((z::rem)++(a::long)) (A+e.protectedDrawing.domain.area) := by
    simpa only [List.append_assoc,List.singleton_append] using h
  apply h'.append_swap.mono
  change A+e.protectedDomain.area ≤ _
  rw [e.protectedDomain_area,show ((a::short)++z::long.reverse).length=c+3 from by rw [← hη,η.word_length]]
  omega

/-- If the replacement is a path of length zero, insert a single
constant image step first. This costs three triangles and makes
the common arc proper with exactly the same desired output word. -/
theorem restore_closed_arc (a : ι) (long rem : List ι) (A B : ℕ)
    (hlong : 1≤long.length) (hw : WordDrawing K (a::rem) A)
    (hp : WordDrawing K (a::a::long.reverse) B)
    (hedge : ∃ z l, rem=z::l ∧ K.IsEdge a z) :
    WordDrawing K ((a::long)++a::rem) (A+B+3+2*(a::a::long.reverse).length) := by
  obtain ⟨z,l,rfl,hz⟩ := hedge
  have h' := primitive_insert_loop a z l hz hw
  have hr := restore_arc a a [] long (z::l) (A+3) B hlong (by simpa using h') (by simpa using hp)
  exact hr.mono (by simp; omega)

end WordDrawing

/-- The word of the reversed path followed by its final vertex is
exactly the reverse of the original vertex list with both endpoints. -/
theorem edgeWord_reverse_full {a b : ι} (p : K.EdgePath a b) :
    edgeWord p.reverse++[a]=(edgeWord p++[b]).reverse := by
  induction p with
  | nil => simp
  | @cons a c b h p ih =>
    change edgeWord (p.reverse.append (.cons h.symm .nil))++[a]=((a::edgeWord p)++[b]).reverse
    rw [edgeWord_append]
    simp only [edgeWord_cons,edgeWord_nil,List.reverse_cons,List.cons_append,List.append_assoc]
    rw [← ih]
    simp

theorem edgeWord_reverse_of_cons {a b : ι} (p : K.EdgePath a b)
    (l : List ι) (hp : edgeWord p=a::l) :
    edgeWord p.reverse=b::l.reverse := by
  have h := edgeWord_reverse_full p
  rw [hp] at h
  have h' : edgeWord p.reverse++[a]=(b::l.reverse)++[a] := by
    simpa only [List.cons_append,List.reverse_cons,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.append_assoc,List.reverse_nil,List.nil_append] using h
  exact List.append_cancel_right h'

end
end RandomThresholds.LocalGlobal
