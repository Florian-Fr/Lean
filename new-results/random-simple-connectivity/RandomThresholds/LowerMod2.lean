import RandomThresholds.OriginalWordGroup
import RandomThresholds.TopologyMod2Fill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _

def mod2WordChain (w : List (Dart E)) : E → ZMod 2 :=
  (w.map (X.dartChain (K:=ZMod 2))).sum

@[simp] theorem mod2WordChain_nil : X.mod2WordChain [] = 0 := rfl
@[simp] theorem mod2WordChain_cons (d : Dart E) (w : List (Dart E)) :
    X.mod2WordChain (d::w) = X.dartChain d + X.mod2WordChain w := rfl
@[simp] theorem mod2WordChain_append (w z : List (Dart E)) :
    X.mod2WordChain (w++z) = X.mod2WordChain w + X.mod2WordChain z := by
  simp [mod2WordChain, List.sum_append]

theorem mod2WordChain_face (f : F) :
    X.mod2WordChain (X.faceWord f) = X.faceChain f := by
  simp [faceWord,faceChain,Fin.sum_univ_succ]

theorem mod2WordChain_spur (d : Dart E) :
    X.mod2WordChain [d,d.rev] = 0 := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [Dart.rev,dartChain]

theorem boundary1_mod2WordChain {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    X.boundary1 (X.mod2WordChain w) = Pi.single b 1 - Pi.single a 1 := by
  induction hw with
  | nil => simp
  | cons d hw ih =>
    rw [mod2WordChain_cons, map_add, X.boundary1_dart, ih]
    abel

theorem faceChain_mem_boundary_range (f : F) :
    X.faceChain (K:=ZMod 2) f ∈ (X.boundary2 (K:=ZMod 2)).range := by
  refine ⟨Pi.single f 1,?_⟩
  change ∑ g : F, (Pi.single f (1:ZMod 2) : F → ZMod 2) g • X.faceChain g = _
  simp [Pi.single_apply,Finset.sum_ite_eq']

/-- Every actual elementary nullhomotopy gives its cellular mod-two
boundary relation in the actual triangular multigraph. -/
theorem PathRel.mod2WordChain_sub_mem {a b : V} {u v : List (Dart E)}
    (h : X.PathRel a b u v) :
    X.mod2WordChain u - X.mod2WordChain v ∈ (X.boundary2 (K:=ZMod 2)).range := by
  induction h with
  | refl h => simp
  | spur d => simp [X.mod2WordChain_spur]
  | triangle f => simpa [X.mod2WordChain_face] using X.faceChain_mem_boundary_range f
  | symm h ih =>
    rw [← neg_sub]
    exact (X.boundary2 (K:=ZMod 2)).range.neg_mem ih
  | trans h₁ h₂ ih₁ ih₂ =>
    have H := (X.boundary2 (K:=ZMod 2)).range.add_mem ih₁ ih₂
    simpa only [sub_add_sub_cancel] using H
  | append h₁ h₂ ih₁ ih₂ =>
    simp only [mod2WordChain_append]
    rw [add_sub_add_comm]
    exact (X.boundary2 (K:=ZMod 2)).range.add_mem ih₁ ih₂

theorem mod2WordChain_mem_of_null {a : V} {w : List (Dart E)} (hw : X.Walk a a w)
    (h : WordClass.mk hw = WordClass.id a) :
    X.mod2WordChain w ∈ (X.boundary2 (K:=ZMod 2)).range := by
  have hr := WordClass.eq_of_mk hw (Walk.nil a) h
  simpa using hr.mod2WordChain_sub_mem

theorem mod2WordChain_apply_of_not_mem {w : List (Dart E)} {e : E}
    (h : e ∉ w.map Prod.fst) : X.mod2WordChain w e = 0 := by
  induction w with
  | nil => simp
  | cons d w ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [mod2WordChain_cons,Pi.add_apply,X.dartChain_apply_ne d (Ne.symm h.1),ih h.2,add_zero]

theorem mod2WordChain_apply_nonzero_iff {w : List (Dart E)} {e : E}
    (h : (w.map Prod.fst).Nodup) : X.mod2WordChain w e ≠ 0 ↔ e ∈ w.map Prod.fst := by
  induction w with
  | nil => simp
  | cons d w ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rw [mod2WordChain_cons,Pi.add_apply]
    by_cases hd : d.1=e
    · subst e
      rw [X.mod2WordChain_apply_of_not_mem h.1,add_zero,X.dartChain_apply_same]
      cases d.2 <;> simp
    · rw [X.dartChain_apply_ne d hd,zero_add,ih h.2,List.map_cons,List.mem_cons]
      simp [Ne.symm hd]

/-- A genuine simple closed dart walk gives the exact minimum-mod-two
certificate, without assuming its filling is an embedded disk. -/
theorem minimum_certificate_of_null_cycle {m : ℕ} (hm : 2 ≤ m)
    (vs : Fin m → V) (ds : Fin m → Dart E)
    (hv : Function.Injective vs) (he : Function.Injective fun i => (ds i).1)
    (hs : ∀ i, X.start (ds i) = vs i)
    (ht : ∀ i : Fin m, X.finish (ds i) = vs ⟨(i.1+1)%m, Nat.mod_lt _ (by omega)⟩)
    (a : V) (hw : X.Walk a a (List.ofFn ds))
    (hnull : WordClass.mk hw = WordClass.id a) :
    ∃ x : F → ZMod 2, X.IsMinimumMod2Fill (X.mod2WordChain (List.ofFn ds)) x ∧
      ((X.supportComplex {f | x f ≠ 0}).boundary2 (K:=ZMod 2)).ker = ⊥ ∧
      (X.supportComplex {f | x f ≠ 0}).DualConnected ∧
      (X.supportComplex {f | x f ≠ 0}).normalizedChi ≤ 1 ∧
      (X.supportComplex {f | x f ≠ 0}).freeEdges.card ≤
        (Finset.univ.filter (fun e => X.mod2WordChain (List.ofFn ds) e ≠ 0)).card := by
  classical
  apply X.exists_minimum_mod2_certificate _ (X.mod2WordChain_mem_of_null hw hnull)
  apply X.simple_boundary_of_actual_cycle _ m hm vs (fun i => (ds i).1) hv he
  · intro e
    rw [X.mod2WordChain_apply_nonzero_iff]
    · simp
    · rw [List.map_ofFn]
      exact List.nodup_ofFn.mpr he
  · intro i
    rcases h : ds i with ⟨e,b⟩
    have hs' := hs i
    have ht' := ht i
    rw [h] at hs' ht'
    cases b
    · exact Or.inl ⟨hs',ht'⟩
    · exact Or.inr ⟨hs',ht'⟩
  · rw [X.boundary1_mod2WordChain hw,sub_self]

end TriComplex
end RandomThresholds
