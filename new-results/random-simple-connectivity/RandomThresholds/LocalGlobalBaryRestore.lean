import RandomThresholds.LocalGlobalBaryWord

/-! Exact additive cost for reversing a shortening of a typed dart
loop in the actual multicap target. A zero-length replacement uses a
single constant step in the small patch and the existing short loop. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex
noncomputable section

variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (r : ℕ)
local notation "Kp" => multiCapComplex (shortNullCap (K:=X.barycentric) r)
local notation "inK" => (Sum.inl : Cell V E F → MultiCapVertex (shortNullCap (K:=X.barycentric) r))

def capBaryWord (w : List (Dart E)) : List (MultiCapVertex (shortNullCap (K:=X.barycentric) r)) :=
  (baryWord X w).map inK

@[simp] theorem capBaryWord_length (w : List (Dart E)) : (capBaryWord X r w).length=2*w.length := by
  simp [capBaryWord]

@[simp] theorem capBaryWord_append (u v : List (Dart E)) :
    capBaryWord X r (u++v)=capBaryWord X r u++capBaryWord X r v := by
  simp [capBaryWord]

theorem capBaryWord_first_edge {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (hn : 0<w.length) : ∃ z l, capBaryWord X r w=inK (Cell.vertex a)::z::l ∧
        (Kp).IsEdge (inK (Cell.vertex a)) z := by
  obtain ⟨z,l,hw',h⟩ := edgeWord_head_two (X.baryPath hw) (by rw [edgeWord_length,baryPath_length]; omega)
  refine ⟨inK z,l.map inK,?_,?_⟩
  · rw [baryWord_eq_edgeWord] at hw'
    simp [capBaryWord,hw']
  · obtain ⟨s,hs,h₁,h₂⟩ := X.barycentric.isEdge_iff.mp h
    obtain ⟨t,ht,hm⟩ := multiCap_base_simplicial (shortNullCap (K:=X.barycentric) r) s hs
    exact (Kp).isEdge_iff.mpr ⟨t,ht,hm _ h₁,hm _ h₂⟩

theorem capBaryWord_head {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) (hn : 0<w.length) :
    ∃ l, capBaryWord X r w=inK (Cell.vertex a)::l := by
  obtain ⟨l,hl⟩ := baryWord_head X hw hn
  exact ⟨l.map inK,by simp [capBaryWord,hl]⟩

theorem capBaryWord_reverse {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (l : List (MultiCapVertex (shortNullCap (K:=X.barycentric) r)))
    (h : capBaryWord X r w=inK (Cell.vertex a)::l) :
    capBaryWord X r (reverseWord w)=inK (Cell.vertex b)::l.reverse := by
  have hw' := congrArg (List.map inK) (baryWord_reverse_full X hw)
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_reverse] at hw'
  change capBaryWord X r (reverseWord w)++[inK (Cell.vertex a)] =
    (capBaryWord X r w++[inK (Cell.vertex b)]).reverse at hw'
  rw [h] at hw'
  have H : capBaryWord X r (reverseWord w)++[inK (Cell.vertex a)]=(inK (Cell.vertex b)::l.reverse)++[inK (Cell.vertex a)] := by
    simpa only [List.cons_append,List.reverse_cons,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.append_assoc,List.reverse_nil,List.nil_append] using hw'
  exact List.append_cancel_right H

theorem capBary_shortDrawing {a : V} {w : List (Dart E)} (h : X.PathRel a a w [])
    (hl : 3≤2*w.length) (hr : 2*w.length≤r) :
    WordDrawing Kp (capBaryWord X r w) (6*w.length) :=
  bary_shortDrawing X r h hl hr

theorem bary_restore {a z : V} {p q t : List (Dart E)}
    (hp : X.Walk a z p) (hq : X.Walk a z q) (ht : X.Walk z a t)
    (hp_len : 2≤p.length) (ht_len : 0<t.length)
    (hpatch : X.PathRel a a (q++reverseWord p) []) (hshort : 2*(p.length+q.length)≤r)
    (A : ℕ) (hw : WordDrawing Kp (capBaryWord X r (q++t)) A) :
    WordDrawing Kp (capBaryWord X r (p++t)) (A+10*(p.length+q.length)+8) := by
  obtain ⟨long,hlong⟩ := capBaryWord_head X r hp (by omega)
  obtain ⟨rem,hrem⟩ := capBaryWord_head X r ht ht_len
  have hlen := congrArg List.length hlong
  rw [capBaryWord_length,List.length_cons] at hlen
  have hrev := capBaryWord_reverse X r hp long hlong
  have hlen_patch : 3≤2*(q++reverseWord p).length := by
    simp [reverseWord]; omega
  have hshort' : 2*(q++reverseWord p).length≤r := by simp [reverseWord]; omega
  have hpd := capBary_shortDrawing X r hpatch hlen_patch hshort'
  by_cases hq' : q=[]
  · subst q
    have haz : a=z := by cases hq; rfl
    subst z
    have hr : WordDrawing Kp (inK (Cell.vertex a)::long.reverse) (6*p.length) := by
      simp only [List.nil_append,reverseWord,List.length_map,List.length_reverse] at hpd
      change WordDrawing Kp (capBaryWord X r (reverseWord p)) (6*p.length) at hpd
      rwa [hrev] at hpd
    obtain ⟨z,l,hl,hz⟩ := capBaryWord_first_edge X r hp.reverse (by simp [reverseWord]; omega)
    have hl' : inK (Cell.vertex a)::long.reverse=inK (Cell.vertex a)::z::l := hrev.symm.trans hl
    have hv := WordDrawing.primitive_insert_loop (inK (Cell.vertex a)) z l hz (hl' ▸ hr)
    have hp' : WordDrawing Kp (inK (Cell.vertex a)::inK (Cell.vertex a)::long.reverse) (6*p.length+3) := by
      rw [List.cons.inj hl' |>.2]
      exact hv
    have hrw : WordDrawing Kp (inK (Cell.vertex a)::rem) A := by
      rw [List.nil_append,hrem] at hw
      exact hw
    obtain ⟨z',l',hrem',hz'⟩ := capBaryWord_first_edge X r ht ht_len
    have hr' := WordDrawing.restore_closed_arc (inK (Cell.vertex a)) long rem A (6*p.length+3)
      (by omega) hrw hp' ⟨z',l', (List.cons.inj (hrem.symm.trans hrem')).2,hz'⟩
    rw [capBaryWord_append,hlong,hrem]
    apply hr'.mono
    simp only [List.length_cons,List.length_reverse,List.length_nil]
    omega
  · have hpos : 0<q.length := List.length_pos_iff.mpr hq'
    obtain ⟨short,hsh⟩ := capBaryWord_head X r hq hpos
    have hsw := hw
    rw [capBaryWord_append,hsh,hrem] at hsw
    rw [capBaryWord_append,hsh,hrev] at hpd
    have hpd' : WordDrawing Kp ((inK (Cell.vertex a)::short)++inK (Cell.vertex z)::long.reverse) (6*(p.length+q.length)) := by
      simpa [reverseWord,Nat.add_comm] using hpd
    have hg := WordDrawing.restore_arc (inK (Cell.vertex a)) (inK (Cell.vertex z)) short long rem A (6*(p.length+q.length))
      (by omega) hsw hpd'
    have hsl := congrArg List.length hsh
    rw [capBaryWord_length,List.length_cons] at hsl
    rw [capBaryWord_append,hlong,hrem]
    apply hg.mono
    simp only [List.length_append,List.length_cons,List.length_reverse]
    omega

end
end RandomThresholds.LocalGlobal
