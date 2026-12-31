import RandomThresholds.TopologyPresentation
import RandomThresholds.PruningTreeCrossing

/-! A deterministic tree-of-spaces nullhomotopy theorem for actual
regular triangular multigraphs. Proof uses actual unique connector
darts and cancels a tree bridge excursion, not a group presentation
assumption. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph

variable {V E F C : Type*} (X : TriComplex V E F) (π : V → C) (T : SimpleGraph C)

def Internal (d : Dart E) : Prop := π (X.start d) = π (X.finish d)

theorem internal_walk_label {x y : V} {w : List (Dart E)}
    (hw : X.Walk x y w) (hi : ∀ d ∈ w, X.Internal π d) : π x = π y := by
  induction hw with
  | nil => rfl
  | cons d h ih => exact (hi d (by simp)).trans (ih (fun e he => hi e (List.mem_cons_of_mem _ he)))

/-- Locate the first noninternal dart, retaining actual prefix/suffix
walks. -/
theorem walk_first_external {x y : V} {w : List (Dart E)}
    (hw : X.Walk x y w) (hn : ¬ ∀ d ∈ w, X.Internal π d) :
    ∃ u d v, w = u ++ d :: v ∧ X.Walk x (X.start d) u ∧
      X.Walk (X.finish d) y v ∧ (∀ e ∈ u, X.Internal π e) ∧ ¬ X.Internal π d := by
  classical
  induction hw with
  | nil => exact False.elim (hn (by simp))
  | @cons d b w h ih =>
    by_cases hd : X.Internal π d
    · have htail : ¬ ∀ e ∈ w, X.Internal π e := by
        intro ht
        apply hn
        intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact hd
        · exact ht e he
      obtain ⟨u,e,v,hw,hu,hv,hi,he⟩ := ih htail
      refine ⟨d::u,e,v,?_,.cons d hu,hv,?_,he⟩
      · simp only [List.cons_append,List.cons.injEq,true_and]
        exact hw
      · intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact hd
        · exact hi e he
    · exact ⟨[],d,_,rfl,.nil _,h,by simp,hd⟩

/-- Any actual walk leaving a subset contains a first directed crossing
of its boundary. -/
theorem walk_leaves {x y : V} {w : List (Dart E)} (hw : X.Walk x y w)
    (S : V → Prop) (hx : S x) (hy : ¬ S y) :
    ∃ u d v, w = u ++ d :: v ∧ X.Walk x (X.start d) u ∧
      X.Walk (X.finish d) y v ∧ S (X.start d) ∧ ¬ S (X.finish d) := by
  classical
  induction hw with
  | nil => exact False.elim (hy hx)
  | @cons d b w h ih =>
    by_cases hd : S (X.finish d)
    · obtain ⟨u,e,v,hw,hu,hv,hs,ht⟩ := ih hd hy
      refine ⟨d::u,e,v,?_,.cons d hu,hv,hs,ht⟩
      simpa only [List.cons_append,List.cons.injEq,true_and] using hw
    · exact ⟨[],d,_,rfl,.nil _,h,hx,hd⟩

/-- Given a bridge and a dart crossing out of the side of its endpoint,
the dart projects exactly to the reverse bridge orientation. -/
theorem bridge_exit {u v a b : C} (_hT : T.IsTree) (huv : T.Adj u v)
    (hab : T.Adj a b) (ha : (T.deleteEdges {s(u,v)}).Reachable v a)
    (hb : ¬ (T.deleteEdges {s(u,v)}).Reachable v b) : a = v ∧ b = u := by
  have he : s(a,b) = s(u,v) := by
    by_contra h
    exact hb (ha.trans (deleteEdges_adj.mpr ⟨hab,fun hh => h (Set.mem_singleton_iff.mp hh)⟩).reachable)
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (hb Reachable.rfl)
  · exact ⟨rfl,rfl⟩

variable (hT : T.IsTree)
variable (edgeProj : ∀ d : Dart E, ¬ X.Internal π d → T.Adj (π (X.start d)) (π (X.finish d)))
variable (edgeUnique : ∀ d e : Dart E, ¬ X.Internal π d →
  π (X.start d) = π (X.start e) → π (X.finish d) = π (X.finish e) → d = e)
variable (internalNull : ∀ {x : V} {w : List (Dart E)}, X.Walk x x w →
  (∀ d ∈ w, X.Internal π d) → X.PathRel x x w [])

include hT edgeProj edgeUnique internalNull in
/-- A genuine tree of spaces joined by single connector edges is
simply connected in the actual edge-word model if its fibers are.
The proof contracts arbitrary *finite* actual loops, allowing an
infinite incidence tree and infinite vertex spaces. -/
theorem treeOfSpaces_null {x : V} {w : List (Dart E)} (hw : X.Walk x x w) :
    X.PathRel x x w [] := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing x w with
  | ind n ih =>
    by_cases hi : ∀ d ∈ w, X.Internal π d
    · exact internalNull hw hi
    obtain ⟨u,d,v,he,hu,hv,hiu,hd⟩ := X.walk_first_external π hw hi
    have hu' := X.internal_walk_label π hu hiu
    let S : V → Prop := fun z => (T.deleteEdges {s(π (X.start d),π (X.finish d))}).Reachable
      (π (X.finish d)) (π z)
    have hfinish : S (X.finish d) := Reachable.rfl
    have hstart : ¬ S x := by
      intro h
      have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (edgeProj d hd)
      apply (isBridge_iff.mp hb)
      dsimp [S] at h
      rw [hu'] at h
      exact h.symm
    obtain ⟨v₁,e,v₂,hve,hv₁,hv₂,hs,ht⟩ := X.walk_leaves hv S hfinish hstart
    have hne : ¬ X.Internal π e := by
      intro heq
      apply ht
      unfold Internal at heq
      dsimp [S] at hs ⊢
      rw [← heq]
      exact hs
    obtain ⟨hes,hef⟩ := bridge_exit T hT (edgeProj d hd) (edgeProj e hne) hs ht
    have hrev : e = d.rev := edgeUnique e d.rev hne
      (by rw [X.start_rev]; exact hes) (by rw [X.finish_rev]; exact hef)
    subst e
    rw [X.start_rev] at hv₁
    rw [X.finish_rev] at hv₂
    have hl₁ : v₁.length < n := by
      rw [← hn,he,hve]
      simp
      omega
    have hl₂ : (u ++ v₂).length < n := by
      rw [← hn,he,hve]
      simp
      omega
    have hr₁ := ih v₁.length hl₁ hv₁ rfl
    have hr₂ := ih (u++v₂).length hl₂ (hu.append hv₂) rfl
    have hmid := PathRel.append (.refl (Walk.single (X := X) d))
      (PathRel.append hr₁ (.refl (Walk.single (X := X) d.rev)))
    rw [X.finish_rev] at hmid
    have hspur : X.PathRel (X.start d) (X.start d) ([d] ++ v₁ ++ [d.rev]) [] := by
      apply PathRel.trans
      · simpa only [List.append_assoc,List.nil_append] using hmid
      · exact .spur d
    have htot := PathRel.append (.refl hu) (PathRel.append hspur (.refl hv₂))
    rw [he,hve]
    apply PathRel.trans
    · simpa only [List.append_assoc,List.singleton_append,List.nil_append,List.cons_append] using htot
    · exact hr₂

#print axioms treeOfSpaces_null

end RandomThresholds.TriComplex
