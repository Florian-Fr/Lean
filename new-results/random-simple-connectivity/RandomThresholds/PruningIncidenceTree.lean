import RandomThresholds.PruningFactorLine

/-! The graph-theoretic development of a base incidence graph: vertex
groups are indexed by base-tree vertices, and each extra edge supplies
one infinite cyclic factor. Construct actual incidence trees on vertex
cosets by replacing group-word nodes by copies of the base spanning tree
and contracting all vertex-factor connector stars. -/
namespace RandomThresholds.Pruning

open SimpleGraph Monoid.CoprodI

universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [DecidableEq J]
variable (M : I → Type) [∀ i, Group (M i)] [∀ i, DecidableEq (M i)]

/-- The actual free product factor family: vertex groups and one infinite
cyclic group for every non-tree incidence edge. -/
abbrev graphFactors : I ⊕ J → Type :=
  Sum.elim M (fun _ => Multiplicative ℤ)

instance graphFactors_group (i : I ⊕ J) : Group (graphFactors (J := J) M i) := by
  cases i <;> dsimp [graphFactors] <;> infer_instance

instance graphFactors_decEq (i : I ⊕ J) : DecidableEq (graphFactors (J := J) M i) := by
  cases i <;> dsimp [graphFactors] <;> infer_instance

def chordFactors : Set (I ⊕ J) := {i | ∃ j : J, i = .inr j}

instance chordFactors_dec : DecidablePred (· ∈ chordFactors (I := I) (J := J)) := by
  intro i
  cases i with
  | inl i => exact isFalse (fun h => by obtain ⟨j,h⟩ := h; contradiction)
  | inr j => exact isTrue ⟨j,rfl⟩

def chordFactorTree (i : I ⊕ J) : SimpleGraph (graphFactors (J := J) M i) :=
  match i with
  | .inl _ => ⊥
  | .inr _ => cyclicLine

omit [DecidableEq I] [DecidableEq J] [∀ i, Group (M i)] [∀ i, DecidableEq (M i)] in
theorem chordFactorTree_isTree (i : I ⊕ J) (hi : i ∈ chordFactors (I := I) (J := J)) :
    (chordFactorTree M i).IsTree := by
  obtain ⟨j,rfl⟩ := hi
  exact cyclicLine_isTree

abbrev GraphWord := Word (graphFactors (J := J) M)

abbrev VertexCoset := Σ i : I, {w : GraphWord (J := J) M // w.fstIdx ≠ some (.inl i)}

abbrev IncidencePartialVertex :=
  PartialCosetVertex (graphFactors (J := J) M) chordFactors

/-- The partial incidence tree retains all vertex cosets and expands every
extra cyclic factor coset to its actual infinite line. -/
def incidencePartialGraph : SimpleGraph (IncidencePartialVertex (J := J) M) :=
  partialCosetGraph (graphFactors (J := J) M) chordFactors (chordFactorTree M)

theorem incidencePartialGraph_isTree : (incidencePartialGraph (J := J) M).IsTree :=
  partialCosetGraph_isTree _ _ _ (chordFactorTree_isTree M)

abbrev RetainedVertexCoset :=
  {c : CosetWord (graphFactors (J := J) M) //
    c.1 ∉ chordFactors (I := I) (J := J)}

/-- Retained factor cosets are exactly the original vertex group cosets. -/
def retainCoset (c : VertexCoset (J := J) M) : RetainedVertexCoset (J := J) M :=
  ⟨⟨.inl c.1,c.2.1,c.2.2⟩,by rintro ⟨j,h⟩; contradiction⟩

def unretainCoset (c : RetainedVertexCoset (J := J) M) : VertexCoset (J := J) M :=
  match h : c.1.1 with
  | .inl i => ⟨i,c.1.2.1,by rw [← h]; exact c.1.2.2⟩
  | .inr j => False.elim (c.2 ⟨j,h⟩)

omit [DecidableEq I] [DecidableEq J] [∀ i, DecidableEq (M i)] in
theorem unretain_retain (c : VertexCoset (J := J) M) :
    unretainCoset M (retainCoset M c) = c := by
  rcases c with ⟨i,w,hw⟩
  rfl

omit [DecidableEq I] [DecidableEq J] [∀ i, DecidableEq (M i)] in
theorem retain_unretain (c : RetainedVertexCoset (J := J) M) :
    retainCoset M (unretainCoset M c) = c := by
  rcases c with ⟨⟨i,w,hw⟩,hi⟩
  cases i with
  | inl i => rfl
  | inr j => exact False.elim (hi ⟨j,rfl⟩)

/-- The vertex group coset containing the actual group word. -/
def vertexCosetOf (w : GraphWord (J := J) M) (i : I) : VertexCoset (J := J) M :=
  ⟨i,(Word.equivPair (.inl i) w).tail,(Word.equivPair (.inl i) w).fstIdx_ne⟩

theorem word_vertexCoset_adj (w : GraphWord (J := J) M) (i : I) :
    (incidencePartialGraph (J := J) M).Adj (.inl w)
      (.inr (retainCoset M (vertexCosetOf M w i))) := rfl

/-- The concrete witness of a group-to-group edge in the partial tree:
one extra incidence edge factor and two consecutive integer coordinates. -/
def chordWitnessPred (a b : GraphWord (J := J) M) (j : J) : Prop :=
  (Word.equivPair (Sum.inr j : I ⊕ J) a).tail = (Word.equivPair (Sum.inr j : I ⊕ J) b).tail ∧
    cyclicLine.Adj (Word.equivPair (Sum.inr j : I ⊕ J) a).head (Word.equivPair (Sum.inr j : I ⊕ J) b).head

theorem chordWitness_exists {a b : GraphWord (J := J) M}
    (h : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b)) :
    ∃ j, chordWitnessPred M a b j := by
  obtain ⟨i,hi,he,hb⟩ := h
  obtain ⟨j,rfl⟩ := hi
  exact ⟨j,he,hb⟩

theorem chordWitness_unique {a b : GraphWord (J := J) M} (hne : a ≠ b)
    {i j : J} (hi : chordWitnessPred M a b i) (hj : chordWitnessPred M a b j) : i = j :=
  Sum.inr.inj (equal_tail_factor_unique (graphFactors (J := J) M) a b hne hi.1 hj.1)

noncomputable def chordWitness {a b : GraphWord (J := J) M}
    (h : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b)) : J :=
  (chordWitness_exists M h).choose

theorem chordWitness_valid {a b : GraphWord (J := J) M}
    (h : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b)) :
    chordWitnessPred M a b (chordWitness M h) := (chordWitness_exists M h).choose_spec

theorem chordWitness_reverse {a b : GraphWord (J := J) M}
    (h : (incidencePartialGraph (J := J) M).Adj (.inl a) (.inl b)) :
    chordWitness M h.symm = chordWitness M h := by
  have hn : a ≠ b := fun he => h.ne (congrArg Sum.inl he)
  have h₁ := chordWitness_valid M h
  have h₂ := chordWitness_valid M h.symm
  exact chordWitness_unique M hn ⟨h₂.1.symm,h₂.2.symm⟩ h₁

def chordHead (a : GraphWord (J := J) M) (j : J) : ℤ :=
  @Multiplicative.toAdd ℤ ((Word.equivPair (Sum.inr j : I ⊕ J) a).head)

def chordForward (a b : GraphWord (J := J) M) (j : J) : Prop :=
  chordHead M a j + 1 = chordHead M b j

theorem chordForward_or_reverse {a b : GraphWord (J := J) M} {j : J}
    (h : chordWitnessPred M a b j) : chordForward M a b j ∨ chordForward M b a j := h.2

theorem chordForward_not_reverse {a b : GraphWord (J := J) M} {j : J}
    (h : chordForward M a b j) : ¬ chordForward M b a j := by
  unfold chordForward at *
  omega

section BaseExpansion

variable (A : SimpleGraph I) (src dst : J → I)

/-- Fibers over group-word nodes are copies of the entire chosen base
spanning tree; retained coset nodes have singleton fibers. -/
def incidenceFiber (x : IncidencePartialVertex (J := J) M) : Type u :=
  match x with
  | .inl _ => I
  | .inr _ => PUnit

abbrev IncidenceExpandedVertex := Σ x : IncidencePartialVertex (J := J) M,
  incidenceFiber M x

def incidenceFiberGraph (x : IncidencePartialVertex (J := J) M) :
    SimpleGraph (incidenceFiber M x) :=
  match x with
  | .inl _ => A
  | .inr _ => ⊥

omit [DecidableEq I] [DecidableEq J] [∀ i, DecidableEq (M i)] in
theorem incidenceFiberGraph_isTree (hA : A.IsTree)
    (x : IncidencePartialVertex (J := J) M) : (incidenceFiberGraph M A x).IsTree := by
  cases x with
  | inl _ => exact hA
  | inr _ =>
    change (⊥ : SimpleGraph PUnit.{u+1}).IsTree
    exact ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩,isAcyclic_bot⟩

/-- Chord orientation determines its source/target attachment port
inside a base-tree copy. -/
noncomputable def incidencePort (x y : IncidencePartialVertex (J := J) M)
    (h : (incidencePartialGraph (J := J) M).Adj x y) : incidenceFiber M x := by
  classical
  cases x with
  | inl w =>
    cases y with
    | inl z =>
      let j := chordWitness M h
      exact if chordForward M w z j then src j else dst j
    | inr c => exact (unretainCoset M c).1
  | inr _ => exact PUnit.unit

/-- Expand the actual partial tree by the base spanning-tree copies with
the indicated incidence ports. -/
noncomputable def incidenceExpansion : SimpleGraph (IncidenceExpandedVertex (J := J) M) :=
  treeExpansion (incidencePartialGraph (J := J) M) (incidenceFiber M)
    (incidenceFiberGraph M A) (incidencePort M src dst)

theorem incidenceExpansion_isTree (hA : A.IsTree) :
    (incidenceExpansion M A src dst).IsTree :=
  treeExpansion_isTree _ _ _ _ (incidencePartialGraph_isTree M)
    (incidenceFiberGraph_isTree M A hA)

/-- Contract the connector stars to actual vertex group cosets. -/
def incidenceCollapse : IncidenceExpandedVertex (J := J) M → VertexCoset (J := J) M
  | ⟨.inl w,i⟩ => vertexCosetOf M w i
  | ⟨.inr c,_⟩ => unretainCoset M c

def incidenceAnchor (c : VertexCoset (J := J) M) : IncidenceExpandedVertex (J := J) M :=
  ⟨.inr (retainCoset M c),PUnit.unit⟩

theorem incidenceCollapse_anchor (c : VertexCoset (J := J) M) :
    incidenceCollapse M (incidenceAnchor M c) = c := unretain_retain M c

theorem incidence_to_anchor (x : IncidenceExpandedVertex (J := J) M) :
    x = incidenceAnchor M (incidenceCollapse M x) ∨
      (incidenceExpansion M A src dst).Adj x (incidenceAnchor M (incidenceCollapse M x)) := by
  rcases x with ⟨x,z⟩
  cases x with
  | inl w =>
    right
    let c := vertexCosetOf M w z
    have ha := word_vertexCoset_adj M w z
    refine Or.inr ⟨ha,?_⟩
    exact ⟨by change z = (unretainCoset M (retainCoset M c)).1
              rw [unretain_retain]; rfl, rfl⟩
  | inr c =>
    left
    rcases c with ⟨⟨i,w,hw⟩,hi⟩
    cases i with
    | inl i => cases z; rfl
    | inr j => exact False.elim (hi ⟨j,rfl⟩)

/-- Every cluster is a star of actual connectors, so its contraction
satisfies the connected-fiber requirement. -/
theorem incidenceCollapse_fiber (x y : IncidenceExpandedVertex (J := J) M)
    (h : incidenceCollapse M x = incidenceCollapse M y) :
    ∃ p : (incidenceExpansion M A src dst).Walk x y,
      ∀ z ∈ p.support, incidenceCollapse M z = incidenceCollapse M x := by
  have step (v : IncidenceExpandedVertex (J := J) M) :
      ∃ p : (incidenceExpansion M A src dst).Walk v (incidenceAnchor M (incidenceCollapse M v)),
        ∀ z ∈ p.support, incidenceCollapse M z = incidenceCollapse M v := by
    rcases incidence_to_anchor M A src dst v with he|ha
    · refine ⟨Walk.nil.copy rfl he,?_⟩
      intro z hz
      simp [Walk.support_copy] at hz
      rw [hz]
    · refine ⟨Walk.cons ha Walk.nil,?_⟩
      intro z hz
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · rfl
      · exact incidenceCollapse_anchor M _
  obtain ⟨p,hp⟩ := step x
  obtain ⟨q,hq⟩ := step y
  let q' := q.copy rfl (congrArg (incidenceAnchor M) h.symm)
  refine ⟨p.append q'.reverse,?_⟩
  intro z hz
  rcases (Walk.mem_support_append_iff _ _).mp hz with hz|hz
  · exact hp z hz
  · rw [Walk.support_reverse,List.mem_reverse,Walk.support_copy] at hz
    exact (hq z hz).trans h.symm

/-- The actual incidence development graph on vertex cosets is a tree.
This is an algebraic graph-of-groups development, with the connection to
a particular geometric universal cover still separate. -/
noncomputable def incidenceDevelopment : SimpleGraph (VertexCoset (J := J) M) :=
  quotientGraph (incidenceCollapse M) (incidenceExpansion M A src dst)

theorem incidenceDevelopment_isTree (hA : A.IsTree) :
    (incidenceDevelopment M A src dst).IsTree :=
  quotientTree_isTree _ (incidenceExpansion_isTree M A src dst hA)
    (fun c => ⟨incidenceAnchor M c,incidenceCollapse_anchor M c⟩)
    (incidenceCollapse_fiber M A src dst)

end BaseExpansion

#print axioms incidencePartialGraph_isTree
#print axioms chordWitness_unique
#print axioms incidenceExpansion_isTree
#print axioms incidenceCollapse_fiber
#print axioms incidenceDevelopment_isTree

end RandomThresholds.Pruning
