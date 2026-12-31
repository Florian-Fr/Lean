import RandomThresholds.TopologyPresentation
import RandomThresholds.TopologyCollapse
import Mathlib.Data.Fintype.EquivFin

/-! Actual breadth-first tree paths in a triangular multigraph, and
their associated tree presentation. Parallel edges are kept distinct. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

/-- Graph connectivity in the actual edge-word model. -/
def GraphConnected : Prop := ∀ u v : V, ∃ w : List (Dart E), X.Walk u v w

theorem walk_exists_last {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) (hne : w ≠ []) :
    ∃ d : Dart E, ∃ u : List (Dart E),
      X.Walk a (X.start d) u ∧ X.finish d = b ∧ w = u ++ [d] := by
  induction hw with
  | nil => exact (hne rfl).elim
  | @cons d b w hp ih =>
    by_cases h0 : w = []
    · subst w
      exact ⟨d,[],.nil _,Walk.nil_eq X hp,rfl⟩
    · obtain ⟨e,u,hu,heb,hwu⟩ := ih h0
      exact ⟨e,d::u,.cons d hu,heb,by simp [hwu]⟩

noncomputable def walkDistance (a b : V) : ℕ :=
  sInf {n : ℕ | ∃ w : List (Dart E), X.Walk a b w ∧ w.length = n}

theorem walkDistance_le {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    X.walkDistance a b ≤ w.length := Nat.sInf_le ⟨w,hw,rfl⟩

theorem exists_shortest_walk (hc : X.GraphConnected) (a b : V) :
    ∃ w : List (Dart E), X.Walk a b w ∧ w.length = X.walkDistance a b := by
  obtain ⟨w,hw⟩ := hc a b
  exact Nat.sInf_mem (s := {n : ℕ | ∃ w : List (Dart E), X.Walk a b w ∧ w.length = n}) ⟨w.length,w,hw,rfl⟩

theorem walkDistance_self (a : V) : X.walkDistance a a = 0 :=
  Nat.le_zero.mp (X.walkDistance_le (Walk.nil a))

theorem eq_of_walkDistance_zero (hc : X.GraphConnected) {a b : V}
    (h : X.walkDistance a b = 0) : a = b := by
  obtain ⟨w,hw,hl⟩ := X.exists_shortest_walk hc a b
  rw [h] at hl
  have hnil := List.length_eq_zero_iff.mp hl
  subst w
  exact Walk.nil_eq X hw

theorem walkDistance_step (hc : X.GraphConnected) (a : V) (d : Dart E) :
    X.walkDistance a (X.finish d) ≤ X.walkDistance a (X.start d) + 1 := by
  obtain ⟨w,hw,hl⟩ := X.exists_shortest_walk hc a (X.start d)
  have h := X.walkDistance_le (hw.append (Walk.single d))
  simpa [List.length_append,hl] using h

/-- Every nonroot vertex has an actual parent dart reducing distance by
exactly one. -/
theorem exists_treeParent (hc : X.GraphConnected) (a v : V) (hv : v ≠ a) :
    ∃ d : Dart E, X.finish d = v ∧ X.walkDistance a (X.start d) + 1 = X.walkDistance a v := by
  obtain ⟨w,hw,hl⟩ := X.exists_shortest_walk hc a v
  have hne : w ≠ [] := fun h => hv ((Walk.nil_eq X (h ▸ hw)).symm)
  obtain ⟨d,u,hu,hd,he⟩ := X.walk_exists_last hw hne
  have h₁ := X.walkDistance_le hu
  have h₂ := X.walkDistance_step hc a d
  rw [hd] at h₂
  refine ⟨d,hd,?_⟩
  rw [he,List.length_append] at hl
  simp at hl
  omega

noncomputable def treeParent (hc : X.GraphConnected) (a v : V) (hv : v ≠ a) : Dart E :=
  Classical.choose (X.exists_treeParent hc a v hv)

theorem treeParent_finish (hc : X.GraphConnected) (a v : V) (hv : v ≠ a) :
    X.finish (X.treeParent hc a v hv) = v :=
  (Classical.choose_spec (X.exists_treeParent hc a v hv)).1

theorem treeParent_dist (hc : X.GraphConnected) (a v : V) (hv : v ≠ a) :
    X.walkDistance a (X.start (X.treeParent hc a v hv)) + 1 = X.walkDistance a v :=
  (Classical.choose_spec (X.exists_treeParent hc a v hv)).2

/-- Root paths built by recursion on distance. -/
noncomputable def treePathAux (hc : X.GraphConnected) (a : V) :
    (n : ℕ) → (v : V) → X.walkDistance a v = n → X.EdgeWord a v
  | 0,v,h => X.eq_of_walkDistance_zero hc h ▸ ⟨[],.nil a⟩
  | n+1,v,h => by
    have hv : v ≠ a := by
      intro he
      subst v
      rw [X.walkDistance_self] at h
      omega
    let d := X.treeParent hc a v hv
    have hdist : X.walkDistance a (X.start d) = n := by
      have hh := X.treeParent_dist hc a v hv
      change X.walkDistance a (X.start d) + 1 = X.walkDistance a v at hh
      omega
    let u := treePathAux hc a n (X.start d) hdist
    exact ⟨u.1 ++ [d], X.treeParent_finish hc a v hv ▸ u.2.append (Walk.single d)⟩

noncomputable def treePath (hc : X.GraphConnected) (a v : V) : X.EdgeWord a v :=
  X.treePathAux hc a (X.walkDistance a v) v rfl

theorem treePath_base (hc : X.GraphConnected) (a : V) :
    (X.treePath hc a a).1 = [] := by
  unfold treePath
  generalize_proofs h
  have haux (n : ℕ) (h : X.walkDistance a a = n) :
      (X.treePathAux hc a n a h).1 = [] := by
    cases n
    · rfl
    · rw [X.walkDistance_self] at h
      omega
  exact haux _ h

theorem treePath_step (hc : X.GraphConnected) (a v : V) (hv : v ≠ a) :
    (X.treePath hc a v).1 =
      (X.treePath hc a (X.start (X.treeParent hc a v hv))).1 ++ [X.treeParent hc a v hv] := by
  have haux (n : ℕ) (h : X.walkDistance a v = n) :
      (X.treePathAux hc a n v h).1 =
        (X.treePath hc a (X.start (X.treeParent hc a v hv))).1 ++ [X.treeParent hc a v hv] := by
    cases n
    · exact (hv (X.eq_of_walkDistance_zero hc h).symm).elim
    · rename_i n
      have he : X.walkDistance a (X.start (X.treeParent hc a v hv)) = n := by
        have hh := X.treeParent_dist hc a v hv
        omega
      unfold treePath
      have hcongr (m k : ℕ) (v : V) (hm : X.walkDistance a v = m)
          (hk : X.walkDistance a v = k) :
          X.treePathAux hc a m v hm = X.treePathAux hc a k v hk := by
        subst m
        subst k
        rfl
      rw [hcongr _ n _ rfl he]
      rfl
  exact haux _ rfl

/-- The actual tree-edge set, retaining the parent dart's identity. -/
def TreeEdge (hc : X.GraphConnected) (a : V) (e : E) : Prop :=
  ∃ (v : V) (hv : v ≠ a), (X.treeParent hc a v hv).1 = e

theorem treePath_supported (hc : X.GraphConnected) (a v : V) :
    ∀ d ∈ (X.treePath hc a v).1, X.TreeEdge hc a d.1 := by
  induction h : X.walkDistance a v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = a
    · subst v
      rw [X.treePath_base]
      simp
    · rw [X.treePath_step hc a v hv]
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · have hlt : X.walkDistance a (X.start (X.treeParent hc a v hv)) < n := by
          have hh := X.treeParent_dist hc a v hv
          omega
        exact ih _ hlt _ rfl d hd
      · simp only [List.mem_singleton] at hd
        subst d
        exact ⟨v,hv,rfl⟩

/-- Distinct nonroot vertices choose distinct actual edge identities:
an edge cannot decrease distance in both orientations. -/
theorem treeParent_edge_injective (hc : X.GraphConnected) (a : V) :
    Function.Injective (fun v : {v : V // v ≠ a} => (X.treeParent hc a v.1 v.2).1) := by
  intro u v h
  let d := X.treeParent hc a u.1 u.2
  let e := X.treeParent hc a v.1 v.2
  have hde : d.1 = e.1 := h
  have hu := X.treeParent_finish hc a u.1 u.2
  have hv := X.treeParent_finish hc a v.1 v.2
  have hdu := X.treeParent_dist hc a u.1 u.2
  have hdv := X.treeParent_dist hc a v.1 v.2
  change X.finish d = u.1 at hu
  change X.finish e = v.1 at hv
  change X.walkDistance a (X.start d)+1 = X.walkDistance a u.1 at hdu
  change X.walkDistance a (X.start e)+1 = X.walkDistance a v.1 at hdv
  have he : d = e ∨ d = e.rev := by
    rcases d with ⟨x,b⟩
    rcases e with ⟨y,c⟩
    change x = y at hde
    subst y
    cases b <;> cases c <;> simp [Dart.rev]
  rcases he with he | he
  · exact Subtype.ext (hu.symm.trans ((congrArg X.finish he).trans hv))
  · rw [he,X.finish_rev] at hu
    rw [he,X.start_rev, hv] at hdu
    rw [hu] at hdv
    omega

noncomputable def treeRootPaths (hc : X.GraphConnected) (a : V) : X.RootPaths a where
  path := X.treePath hc a
  base := X.treePath_base hc a


/-- Every chosen tree-edge generator evaluates to the identity in the
actual based word group. -/
theorem treeEdge_generator_one (hc : X.GraphConnected) (a : V) (e : E)
    (ht : X.TreeEdge hc a e) : (X.treeRootPaths hc a).edgeGenerator e = 1 := by
  obtain ⟨v,hv,he⟩ := ht
  let p := X.treeRootPaths hc a
  let d := X.treeParent hc a v hv
  have hh := p.edgeGenerator_path v
  change wordValue p.edgeGenerator (X.treePath hc a v).1 = 1 at hh
  rw [X.treePath_step hc a v hv,wordValue_append] at hh
  have hpar := p.edgeGenerator_path (X.start d)
  change wordValue p.edgeGenerator (X.treePath hc a (X.start d)).1 = 1 at hpar
  change wordValue p.edgeGenerator (X.treePath hc a (X.start d)).1 *
    wordValue p.edgeGenerator [d] = 1 at hh
  rw [hpar,one_mul] at hh
  have hb : dartValue p.edgeGenerator d = 1 := by simpa using hh
  change d.1 = e at he
  rcases d with ⟨k,b⟩
  change k = e at he
  subst k
  cases b
  · exact hb
  · exact inv_eq_one.mp hb

/-- For a connected finite graph with e=v−1, the BFS parent edges
exhaust all actual edges, even in a multigraph. -/
theorem all_treeEdges [Fintype V] [Fintype E] (hc : X.GraphConnected) (a : V)
    (hcard : Fintype.card E + 1 = Fintype.card V) : ∀ e : E, X.TreeEdge hc a e := by
  classical
  let f : {v : V // v ≠ a} → E := fun v => (X.treeParent hc a v.1 v.2).1
  have hinj : Function.Injective f := X.treeParent_edge_injective hc a
  have hv : Fintype.card {v : V // v ≠ a} = Fintype.card E := by
    have h := Fintype.card_subtype_compl (fun v : V => v = a)
    have hone : Fintype.card {v : V // v = a} = 1 := Fintype.card_unique
    rw [hone] at h
    exact h.trans (by omega)
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hv⟩).2
  intro e
  obtain ⟨v,hv⟩ := hsurj e
  exact ⟨v.1,v.2,hv⟩

/-- A connected finite actual multigraph (no faces) with Euler
characteristic one has trivial based edge-loop group. -/
theorem graph_chi_one_trivial [Fintype V] [Fintype E] [Fintype F] [IsEmpty F]
    (hc : X.GraphConnected) (hχ : X.chi = 1) (a : V) :
    Subsingleton (X.EdgeLoopClass a) := by
  have hcard : Fintype.card E + 1 = Fintype.card V := by
    simp [chi] at hχ
    omega
  let p := X.treeRootPaths hc a
  have hg (e : E) : p.edgeGenerator e = 1 :=
    X.treeEdge_generator_one hc a e (X.all_treeEdges hc a hcard e)
  have hall (w : List (Dart E)) : wordValue p.edgeGenerator w = 1 := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      rw [wordValue_cons,ih,mul_one]
      rcases d with ⟨e,b⟩
      cases b <;> simp [dartValue,hg]
  have hsub : Subsingleton (X.WordClass a a) := by
    apply subsingleton_of_forall_eq (WordClass.id a)
    intro u
    induction u using Quotient.inductionOn with
    | _ u =>
      have he := p.wordValue_edgeGenerator u.2
      rw [p.pathClass_base,WordClass.id_comp,WordClass.inv_id,WordClass.comp_id] at he
      exact he.symm.trans (hall u.1)
  exact (X.loopWordMulEquiv a).injective.subsingleton

end TriComplex
end RandomThresholds
