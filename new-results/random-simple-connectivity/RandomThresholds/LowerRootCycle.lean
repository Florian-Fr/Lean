import RandomThresholds.PartitionClass
import RandomThresholds.TopologyFiberTrees
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)

/-- A cycle specified by actual distinct vertices and actual oriented darts. -/
structure ActualCycle (m : ℕ) where
  hm : 3 ≤ m
  vertices : Fin m → V
  vertices_inj : Function.Injective vertices
  darts : Fin m → Dart E
  starts : ∀ i, X.start (darts i) = vertices i
  finishes : ∀ i : Fin m, X.finish (darts i) =
    vertices ⟨(i.1+1)%m,Nat.mod_lt _ (by omega)⟩
  base : V
  walk : X.Walk base base (List.ofFn darts)

variable {X}
theorem ActualCycle.edges_injective {m : ℕ} (C : X.ActualCycle m) :
    Function.Injective fun i => (C.darts i).1 := by
  intro i j he
  have hm := C.hm
  let si : Fin m := ⟨(i.1+1)%m,Nat.mod_lt _ (by omega)⟩
  let sj : Fin m := ⟨(j.1+1)%m,Nat.mod_lt _ (by omega)⟩
  have hsame : (X.start (C.darts i) = X.start (C.darts j) ∧
      X.finish (C.darts i) = X.finish (C.darts j)) ∨
      (X.start (C.darts i) = X.finish (C.darts j) ∧
      X.finish (C.darts i) = X.start (C.darts j)) := by
    rcases hdi : C.darts i with ⟨e,b⟩
    rcases hdj : C.darts j with ⟨f,b'⟩
    change (C.darts i).1 = (C.darts j).1 at he
    rw [hdi,hdj] at he
    change e=f at he
    subst f
    cases b <;> cases b' <;> simp [start,finish,Dart.rev]
  rcases hsame with h | h
  · exact C.vertices_inj ((C.starts i).symm.trans (h.1.trans (C.starts j)))
  · have hij : i=sj := C.vertices_inj ((C.starts i).symm.trans (h.1.trans (C.finishes j)))
    have hji : si=j := C.vertices_inj ((C.finishes i).symm.trans (h.2.trans (C.starts j)))
    have hi := congrArg Fin.val hij
    have hj := congrArg Fin.val hji
    change i.1=(j.1+1)%m at hi
    change (i.1+1)%m=j.1 at hj
    have hib := i.isLt
    have hjb := j.isLt
    by_cases hi' : i.1+1<m
    · rw [Nat.mod_eq_of_lt hi'] at hj
      by_cases hj' : j.1+1<m
      · rw [Nat.mod_eq_of_lt hj'] at hi
        omega
      · have h : j.1+1=m := by omega
        rw [h,Nat.mod_self] at hi
        omega
    · have h : i.1+1=m := by omega
      rw [h,Nat.mod_self] at hj
      have hj' : j.1+1<m := by omega
      rw [Nat.mod_eq_of_lt hj'] at hi
      omega

variable {C : Type} [LinearOrder C] (cls : V → C)
theorem projectWord_ofFn_crossing {m : ℕ} (ds : Fin m → Dart E)
    (h : ∀ i, cls (X.start (ds i)) ≠ cls (X.finish (ds i))) :
    X.projectWord cls (List.ofFn ds) = List.ofFn (fun i => X.foldDart cls (ds i) (h i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, projectWord_cons, X.projectDart_of_crossing cls _ (h 0),
      List.singleton_append]
    congr 1
    exact ih (fun i => ds i.succ) (fun i => h i.succ)

def ActualCycle.project {m : ℕ} (A : X.ActualCycle m)
    (hc : Function.Injective (cls ∘ A.vertices)) : (X.digonQuotient cls).ActualCycle m := by
  let h (i : Fin m) : cls (X.start (A.darts i)) ≠ cls (X.finish (A.darts i)) := by
    rw [A.starts i,A.finishes i]
    intro H
    have H' := congrArg Fin.val (hc H)
    change i.1=(i.1+1)%m at H'
    by_cases hi : i.1+1<m
    · rw [Nat.mod_eq_of_lt hi] at H'
      omega
    · have he : i.1+1=m := by have := i.isLt; omega
      rw [he,Nat.mod_self] at H'
      have := A.hm
      have := i.isLt
      omega
  refine ⟨A.hm,cls ∘ A.vertices,hc,fun i => X.foldDart cls (A.darts i) (h i),?_,?_,cls A.base,?_⟩
  · intro i
    rw [X.quotient_start_fold, A.starts]
    rfl
  · intro i
    rw [X.quotient_finish_fold, A.finishes]
    rfl
  · have hw := X.project_walk cls A.walk
    rw [projectWord_ofFn_crossing cls A.darts h] at hw
    exact hw

/-- If the actual original loop is null, the projected root cycle is null.
This uses only the real digon quotient map, not an assumption that all
parallel edges are identified. -/
theorem ActualCycle.project_null {m : ℕ} (A : X.ActualCycle m)
    (hc : Function.Injective (cls ∘ A.vertices))
    (hn : WordClass.mk A.walk = WordClass.id A.base) :
    WordClass.mk (A.project cls hc).walk = WordClass.id (A.project cls hc).base := by
  have H := congrArg (X.projectClass cls) hn
  change WordClass.mk (X.project_walk cls A.walk) = WordClass.id (cls A.base) at H
  have hw : X.projectWord cls (List.ofFn A.darts) = List.ofFn (A.project cls hc).darts := by
    unfold ActualCycle.project
    exact projectWord_ofFn_crossing cls _ _
  have heq : WordClass.mk (A.project cls hc).walk = WordClass.mk (X.project_walk cls A.walk) := by
    unfold WordClass.mk
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact hw.symm
  exact heq.trans H

theorem ActualCycle.boundary_card [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {m : ℕ} (A : X.ActualCycle m) :
    (univ.filter (fun e => X.mod2WordChain (List.ofFn A.darts) e ≠ 0)).card = m := by
  classical
  have hn : ((List.ofFn A.darts).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr A.edges_injective
  have heq : (univ.filter fun e => X.mod2WordChain (List.ofFn A.darts) e ≠ 0) =
      univ.image (fun i : Fin m => (A.darts i).1) := by
    ext e
    rw [mem_filter,mem_image,X.mod2WordChain_apply_nonzero_iff hn]
    simp
  rw [heq,Finset.card_image_of_injective _ A.edges_injective]
  simp

end TriComplex
end RandomThresholds
