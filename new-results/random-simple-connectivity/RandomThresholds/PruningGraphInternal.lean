import RandomThresholds.PruningGraphConnectorUnique

/-! Actual inclusion of each entire lifted vertex space into the
triangular graph-of-spaces cover. Walks and elementary relations
are preserved, with edge identities recoverable on internal paths. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

abbrev BCGroup := BlockFreeProduct (J := J) V E F X a

def includeBlockVertex (i : I) (b : BCGroup (J := J) V E F X a × V i) :
    GAVertex (J := J) V E F X a := (b.1,⟨i,b.2⟩)

def includeBlockDart (i : I) (d : Dart (BCGroup (J := J) V E F X a × E i)) :
    Dart (GAEdge (J := J) V E F X a A) := ((d.1.1,.inl ⟨i,d.1.2⟩),d.2)

theorem includeBlock_start (i : I) (d : Dart (BCGroup (J := J) V E F X a × E i)) :
    (graphAssemblyCover V E F X a p A src dst P).start (includeBlockDart V E F X a A i d) =
      includeBlockVertex V E F X a i ((blockCover V E F X a p i).start d) := by
  rcases d with ⟨⟨g,e⟩,b⟩
  cases b <;> rfl

theorem includeBlock_finish (i : I) (d : Dart (BCGroup (J := J) V E F X a × E i)) :
    (graphAssemblyCover V E F X a p A src dst P).finish (includeBlockDart V E F X a A i d) =
      includeBlockVertex V E F X a i ((blockCover V E F X a p i).finish d) := by
  rcases d with ⟨⟨g,e⟩,b⟩
  cases b <;> rfl

theorem includeBlock_walk (i : I) {b c : BCGroup (J := J) V E F X a × V i}
    {w : List (Dart (BCGroup (J := J) V E F X a × E i))}
    (h : (blockCover V E F X a p i).Walk b c w) :
    (graphAssemblyCover V E F X a p A src dst P).Walk
      (includeBlockVertex V E F X a i b) (includeBlockVertex V E F X a i c)
      (w.map (includeBlockDart V E F X a A i)) := by
  induction h with
  | nil => exact .nil _
  | cons d h ih =>
    rw [List.map_cons,← includeBlock_start V E F X a p A src dst P]
    apply Walk.cons
    rw [includeBlock_finish V E F X a p A src dst P]
    exact ih

theorem includeBlock_triangle (i : I) (f : BCGroup (J := J) V E F X a × F i) (j : Fin 3) :
    includeBlockDart V E F X a A i ((blockCover V E F X a p i).boundary f j) =
      (graphAssemblyCover V E F X a p A src dst P).boundary (f.1,⟨i,f.2⟩) j := by
  rcases f with ⟨g,f⟩
  fin_cases j <;> rfl

theorem includeBlock_pathRel (i : I) {b c : BCGroup (J := J) V E F X a × V i}
    {w z : List (Dart (BCGroup (J := J) V E F X a × E i))}
    (h : (blockCover V E F X a p i).PathRel b c w z) :
    (graphAssemblyCover V E F X a p A src dst P).PathRel
      (includeBlockVertex V E F X a i b) (includeBlockVertex V E F X a i c)
      (w.map (includeBlockDart V E F X a A i)) (z.map (includeBlockDart V E F X a A i)) := by
  induction h with
  | refl h => exact .refl (includeBlock_walk V E F X a p A src dst P i h)
  | spur d =>
    rw [← includeBlock_start V E F X a p A src dst P]
    exact .spur _
  | triangle f =>
    have ht := PathRel.triangle (X := graphAssemblyCover V E F X a p A src dst P) (f.1,⟨i,f.2⟩)
    rw [← includeBlock_triangle V E F X a p A src dst P i f 0,
      includeBlock_start V E F X a p A src dst P] at ht
    change _ at ht
    unfold faceWord
    simp only [List.map_cons,List.map_nil,includeBlock_triangle V E F X a p A src dst P] 
    simpa only [faceWord,includeBlock_triangle V E F X a p A src dst P] using ht
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append _ _ ih₁ ih₂ => simpa only [List.map_append] using PathRel.append ih₁ ih₂

/-- Any two actual lifted vertices in one developed coset admit a
genuine assembly-cover walk between them contained in that vertex space. -/
theorem graph_fiber_connected {b c : GAVertex (J := J) V E F X a}
    (h : graphComponent V E F X a b = graphComponent V E F X a c) :
    ∃ w, (graphAssemblyCover V E F X a p A src dst P).Walk b c w := by
  rcases b with ⟨g,i,b⟩
  rcases c with ⟨k,j,c⟩
  have hi : i = j := congrArg Sigma.fst h
  subst j
  obtain ⟨w,hw⟩ := block_component_walk V E F X a p i h
  exact ⟨_, includeBlock_walk V E F X a p A src dst P i hw⟩

def IsInternalDart (d : Dart (GAEdge (J := J) V E F X a A)) : Prop :=
  ∃ e : Sigma E, d.1.2 = .inl e

/-- An actual internal-only walk is the image of a walk in one actual
vertex-space lift. The endpoints and all original dart labels agree. -/
theorem graph_internal_walk {b c : GAVertex (J := J) V E F X a}
    {w : List (Dart (GAEdge (J := J) V E F X a A))}
    (h : (graphAssemblyCover V E F X a p A src dst P).Walk b c w)
    (hi : ∀ d ∈ w, IsInternalDart V E F X a A d) :
    ∃ (i : I) (b' c' : BCGroup (J := J) V E F X a × V i)
      (w' : List (Dart (BCGroup (J := J) V E F X a × E i))),
      b = includeBlockVertex V E F X a i b' ∧
      c = includeBlockVertex V E F X a i c' ∧
      w = w'.map (includeBlockDart V E F X a A i) ∧
      (blockCover V E F X a p i).Walk b' c' w' := by
  induction h with
  | nil b =>
    rcases b with ⟨g,i,b⟩
    exact ⟨i,(g,b),(g,b),[],rfl,rfl,rfl,.nil _⟩
  | cons d h ih =>
    obtain ⟨j,b',c',w',hb,hc,hw,hh⟩ := ih (fun e he => hi e (List.mem_cons_of_mem _ he))
    obtain ⟨e,he⟩ := hi d (by simp)
    rcases d with ⟨⟨g,k⟩,t⟩
    rcases e with ⟨i,e⟩
    change k = .inl ⟨i,e⟩ at he
    subst k
    have hji : i = j := congrArg (fun b : GAVertex (J := J) V E F X a => b.2.1) hb
    subst j
    let q : Dart (BCGroup (J := J) V E F X a × E i) := ((g,e),t)
    have hs : ((g,.inl ⟨i,e⟩),t) = includeBlockDart V E F X a A i q := rfl
    rw [hs,includeBlock_finish V E F X a p A src dst P] at hb
    have hinj : Function.Injective (includeBlockVertex (J := J) V E F X a i) := by
      intro x y heq
      apply Prod.ext
      · exact congrArg (fun z : GAVertex (J := J) V E F X a => z.1) heq
      · exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp (congrArg Prod.snd heq)).2
    have hbf := hinj hb
    refine ⟨i,(blockCover V E F X a p i).start q,c',q::w',?_,hc,?_,?_⟩
    · rw [hs,includeBlock_start V E F X a p A src dst P]
    · rw [hs,hw]
      rfl
    · rw [← hbf] at hh
      exact .cons q hh

/-- Every actual internal-only loop contracts in the actual assembly. -/
theorem graph_internal_null {b : GAVertex (J := J) V E F X a}
    {w : List (Dart (GAEdge (J := J) V E F X a A))}
    (h : (graphAssemblyCover V E F X a p A src dst P).Walk b b w)
    (hi : ∀ d ∈ w, IsInternalDart V E F X a A d) :
    (graphAssemblyCover V E F X a p A src dst P).PathRel b b w [] := by
  obtain ⟨i,b',c',w',hb,hc,hw,hh⟩ := graph_internal_walk V E F X a p A src dst P h hi
  have he := hb.symm.trans hc
  have he' : b' = c' := Prod.ext (congrArg (fun z : GAVertex (J := J) V E F X a => z.1) he)
    (heq_iff_eq.mp (Sigma.mk.inj_iff.mp (congrArg Prod.snd he)).2)
  subst c'
  rw [hb,hw]
  exact includeBlock_pathRel V E F X a p A src dst P i
    (block_cover_null V E F X a p i hh)

#print axioms graph_internal_walk
#print axioms graph_internal_null

#print axioms includeBlock_walk
#print axioms includeBlock_pathRel
#print axioms graph_fiber_connected

end RandomThresholds.Pruning
