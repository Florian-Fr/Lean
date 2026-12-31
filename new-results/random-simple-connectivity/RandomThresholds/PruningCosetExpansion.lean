import RandomThresholds.PruningCosetTree
import RandomThresholds.PruningTreeExpansion

/-! Replace selected free-product factor cosets by actual trees on their
factor element sets, then contract each connector star to its group-word
vertex. This is the graph-theoretic construction used to represent
infinite cyclic non-tree incidence edges as lines. -/
namespace RandomThresholds.Pruning

open Monoid.CoprodI SimpleGraph

universe u v
variable {ι : Type u} (M : ι → Type v) [∀ i, Group (M i)]
  [DecidableEq ι] [∀ i, DecidableEq (M i)]
variable (K : Set ι) [DecidablePred (· ∈ K)]

/-- Fibers above the original coset-star tree. Group nodes and retained
coset nodes have singleton fibers. Expanded cosets have their genuine
group-word members as fibers. -/
def cosetFiberPred (x : CosetVertex M) (w : Word M) : Prop :=
  match x with
  | .inl z => w = z
  | .inr c => if c.1 ∈ K then (Word.equivPair c.1 w).tail = c.2.1 else w = c.2.1

abbrev CosetFiber (x : CosetVertex M) := {w : Word M // cosetFiberPred M K x w}

abbrev ExpandedCosetVertex := Σ x : CosetVertex M, CosetFiber M K x

abbrev PartialCosetVertex := Word M ⊕ {c : CosetWord M // c.1 ∉ K}

variable (B : ∀ i, SimpleGraph (M i))

/-- Each expanded fiber inherits exactly the chosen factor tree on
its head element. No edges are added in singleton fibers. -/
def cosetFiberGraph (x : CosetVertex M) : SimpleGraph (CosetFiber M K x) where
  Adj y z := ∃ c : CosetWord M, x = .inr c ∧ c.1 ∈ K ∧
    (B c.1).Adj (Word.equivPair c.1 y.1).head (Word.equivPair c.1 z.1).head
  symm := ⟨fun {_y _z} h => by
    obtain ⟨c,hc,hk,hh⟩ := h
    exact ⟨c,hc,hk,hh.symm⟩⟩
  loopless := ⟨fun _ h => by
    obtain ⟨c,_,_,hh⟩ := h
    exact (B c.1).irrefl hh⟩

/-- Canonical parametrization of an expanded coset fiber by its actual
factor element, using Mathlib's reduced-word normal form. -/
def cosetFiberEquiv (c : CosetWord M) (hc : c.1 ∈ K) :
    M c.1 ≃ CosetFiber M K (.inr c) where
  toFun m := ⟨Word.rcons ⟨m,c.2.1,c.2.2⟩,by
    simp only [cosetFiberPred,hc,ite_true]
    rw [← Word.equivPair_symm,Equiv.apply_symm_apply]⟩
  invFun w := (Word.equivPair c.1 w.1).head
  left_inv m := by
    change (Word.equivPair c.1 (Word.rcons ⟨m,c.2.1,c.2.2⟩)).head = m
    rw [← Word.equivPair_symm,Equiv.apply_symm_apply]
  right_inv w := by
    apply Subtype.ext
    have htail : (Word.equivPair c.1 w.1).tail = c.2.1 := by
      simpa [cosetFiberPred,hc] using w.2
    have hp : (⟨(Word.equivPair c.1 w.1).head,c.2.1,c.2.2⟩ : Word.Pair M c.1) =
        Word.equivPair c.1 w.1 := by
      apply Word.Pair.ext
      · rfl
      · exact htail.symm
    change Word.rcons ⟨(Word.equivPair c.1 w.1).head,c.2.1,c.2.2⟩ = w.1
    rw [hp,← Word.equivPair_symm,Equiv.symm_apply_apply]

def cosetFiberIso (c : CosetWord M) (hc : c.1 ∈ K) :
    B c.1 ≃g cosetFiberGraph M K B (.inr c) where
  toEquiv := cosetFiberEquiv M K c hc
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨d,hd,_,h⟩
      have he : c = d := Sum.inr.inj hd
      subst d
      change (B c.1).Adj ((cosetFiberEquiv M K c hc).symm
        (cosetFiberEquiv M K c hc a))
        ((cosetFiberEquiv M K c hc).symm (cosetFiberEquiv M K c hc b)) at h
      simpa using h
    · intro h
      refine ⟨c,rfl,hc,?_⟩
      change (B c.1).Adj ((cosetFiberEquiv M K c hc).symm
        (cosetFiberEquiv M K c hc a))
        ((cosetFiberEquiv M K c hc).symm (cosetFiberEquiv M K c hc b))
      simpa using h

/-- All replacement fibers are genuine trees, either by the factor
isomorphism or because they are singleton graphs. -/
theorem cosetFiberGraph_isTree (hB : ∀ i ∈ K, (B i).IsTree) (x : CosetVertex M) :
    (cosetFiberGraph M K B x).IsTree := by
  cases x with
  | inl w =>
    let _ : Subsingleton (CosetFiber M K (.inl w)) :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    let _ : Nonempty (CosetFiber M K (.inl w)) := ⟨⟨w,rfl⟩⟩
    exact ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩,
      isAcyclic_iff_forall_adj_isBridge.mpr (fun _ _ h => False.elim
        (by obtain ⟨_,h,_,_⟩ := h; contradiction))⟩
  | inr c =>
    by_cases hc : c.1 ∈ K
    · exact (cosetFiberIso M K B c hc).isTree_iff.mp (hB c.1 hc)
    · let _ : Subsingleton (CosetFiber M K (.inr c)) :=
        ⟨fun a b => Subtype.ext ((by simpa [cosetFiberPred,hc] using a.2 :
          a.1 = c.2.1).trans (by simpa [cosetFiberPred,hc] using b.2 : b.1 = c.2.1).symm)⟩
      let _ : Nonempty (CosetFiber M K (.inr c)) :=
        ⟨⟨c.2.1,by simp [cosetFiberPred,hc]⟩⟩
      exact ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩,
        isAcyclic_iff_forall_adj_isBridge.mpr (fun _ _ h => False.elim (by
          obtain ⟨d,hd,hk,_⟩ := h
          have he : c = d := Sum.inr.inj hd
          exact hc (he.symm ▸ hk)))⟩

/-- Each old incidence edge has a port in its endpoint fiber. At an
expanded coset it is exactly the incident group word. -/
def cosetExpansionPort (x y : CosetVertex M) (h : (cosetIncGraph M).Adj x y) :
    CosetFiber M K x := by
  cases x with
  | inl w => exact ⟨w,rfl⟩
  | inr c =>
    cases y with
    | inl w =>
      exact if hc : c.1 ∈ K then ⟨w,by simpa [cosetFiberPred,hc,cosetIncGraph] using h⟩
        else ⟨c.2.1,by simp [cosetFiberPred,hc]⟩
    | inr d => exact False.elim h

/-- Actual expanded graph; all its fibers are kept with explicit
vertex labels and connector ports. -/
def cosetExpansion : SimpleGraph (ExpandedCosetVertex M K) :=
  treeExpansion (cosetIncGraph M) (CosetFiber M K)
    (cosetFiberGraph M K B) (cosetExpansionPort M K)

theorem cosetExpansion_isTree (hB : ∀ i ∈ K, (B i).IsTree) :
    (cosetExpansion M K B).IsTree :=
  treeExpansion_isTree _ _ _ _ (cosetIncGraph_isTree M) (cosetFiberGraph_isTree M K B hB)

/-- Contract every expanded coset word-member vertex to its group-word
node, leaving unexpanded factor coset nodes intact. -/
def collapseExpanded : ExpandedCosetVertex M K → PartialCosetVertex M K
  | ⟨.inl w,_⟩ => .inl w
  | ⟨.inr c,z⟩ =>
    if hc : c.1 ∈ K then .inl z.1 else .inr ⟨c,hc⟩

def collapseAnchor : PartialCosetVertex M K → ExpandedCosetVertex M K
  | .inl w => ⟨.inl w,⟨w,rfl⟩⟩
  | .inr c => ⟨.inr c.1,⟨c.1.2.1,by simp [cosetFiberPred,c.2]⟩⟩

theorem collapse_anchor (x : PartialCosetVertex M K) :
    collapseExpanded M K (collapseAnchor M K x) = x := by
  cases x with
  | inl w => rfl
  | inr c => simp [collapseExpanded,collapseAnchor,c.2]

/-- Every vertex either is the unique anchor of its contracted cluster
or is joined to that anchor by a genuine connector edge. -/
theorem connector_to_anchor (x : ExpandedCosetVertex M K) :
    x = collapseAnchor M K (collapseExpanded M K x) ∨
      (cosetExpansion M K B).Adj x (collapseAnchor M K (collapseExpanded M K x)) := by
  rcases x with ⟨w,z⟩
  cases w with
  | inl w =>
    left
    have hz : z.1 = w := z.2
    exact Sigma.ext rfl (by apply heq_of_eq; apply Subtype.ext; exact hz)
  | inr c =>
    by_cases hc : c.1 ∈ K
    · right
      have htail : (Word.equivPair c.1 z.1).tail = c.2.1 := by
        simpa [cosetFiberPred,hc] using z.2
      change (treeExpansion (cosetIncGraph M) (CosetFiber M K)
        (cosetFiberGraph M K B) (cosetExpansionPort M K)).Adj _ _
      simp only [collapseExpanded,hc,dite_eq_left,collapseAnchor]
      refine Or.inr ⟨htail,?_⟩
      constructor
      · apply Subtype.ext
        simp [cosetExpansionPort,hc]
      · rfl
    · left
      have hz : z.1 = c.2.1 := by simpa [cosetFiberPred,hc] using z.2
      simp only [collapseExpanded,hc,collapseAnchor]
      exact Sigma.ext rfl (by apply heq_of_eq; apply Subtype.ext; exact hz)

/-- Each contracted cluster is connected by actual connector paths that
stay entirely within that cluster. -/
theorem collapse_fiber_walk (x y : ExpandedCosetVertex M K)
    (h : collapseExpanded M K x = collapseExpanded M K y) :
    ∃ p : (cosetExpansion M K B).Walk x y,
      ∀ z ∈ p.support, collapseExpanded M K z = collapseExpanded M K x := by
  have hx : ∃ p : (cosetExpansion M K B).Walk x (collapseAnchor M K (collapseExpanded M K x)),
      ∀ z ∈ p.support, collapseExpanded M K z = collapseExpanded M K x := by
    rcases connector_to_anchor M K B x with heq|ha
    · refine ⟨Walk.nil.copy rfl heq,?_⟩
      intro z hz
      simp [Walk.support_copy] at hz
      rw [hz]
    · refine ⟨Walk.cons ha Walk.nil,?_⟩
      intro z hz
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · rfl
      · exact collapse_anchor M K _
  obtain ⟨p,hp⟩ := hx
  have hy : ∃ p : (cosetExpansion M K B).Walk y (collapseAnchor M K (collapseExpanded M K y)),
      ∀ z ∈ p.support, collapseExpanded M K z = collapseExpanded M K y := by
    rcases connector_to_anchor M K B y with heq|ha
    · refine ⟨Walk.nil.copy rfl heq,?_⟩
      intro z hz
      simp [Walk.support_copy] at hz
      rw [hz]
    · refine ⟨Walk.cons ha Walk.nil,?_⟩
      intro z hz
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · rfl
      · exact collapse_anchor M K _
  obtain ⟨q,hq⟩ := hy
  let q' := q.copy rfl (congrArg (collapseAnchor M K) h.symm)
  refine ⟨p.append q'.reverse,?_⟩
  intro z hz
  rcases (Walk.mem_support_append_iff _ _).mp hz with hz|hz
  · exact hp z hz
  · rw [Walk.support_reverse,List.mem_reverse,Walk.support_copy] at hz
    exact (hq z hz).trans h.symm

/-- Replacing any selected factor coset by a tree and contracting its
member-to-group connectors again gives a genuine incidence tree. -/
theorem partiallyExpandedCosetTree (hB : ∀ i ∈ K, (B i).IsTree) :
    (quotientGraph (collapseExpanded M K) (cosetExpansion M K B)).IsTree :=
  quotientTree_isTree _ (cosetExpansion_isTree M K B hB)
    (fun x => ⟨collapseAnchor M K x,collapse_anchor M K x⟩)
    (collapse_fiber_walk M K B)

/-- The concrete partial coset graph: a retained factor still has coset
stars; an expanded factor contributes its chosen tree edges directly
between its actual group-word members. -/
def partialCosetGraph : SimpleGraph (PartialCosetVertex M K) where
  Adj x y := match x,y with
    | .inl a,.inl b => ∃ i ∈ K, (Word.equivPair i a).tail = (Word.equivPair i b).tail ∧
        (B i).Adj (Word.equivPair i a).head (Word.equivPair i b).head
    | .inl w,.inr c => (Word.equivPair c.1.1 w).tail = c.1.2.1
    | .inr c,.inl w => (Word.equivPair c.1.1 w).tail = c.1.2.1
    | .inr _,.inr _ => False
  symm := ⟨fun {x y} h => by
    cases x <;> cases y <;> try exact h
    obtain ⟨i,hi,he,ha⟩ := h
    exact ⟨i,hi,he.symm,ha.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl w =>
      obtain ⟨i,_,_,hh⟩ := h
      exact (B i).irrefl hh
    | inr c => exact h⟩

/-- Every edge of the expanded graph either contracts to a point or
projects to precisely one of the concrete partial-coset edges. -/
theorem expanded_edge_projects {x y : ExpandedCosetVertex M K}
    (hxy : (cosetExpansion M K B).Adj x y) :
    collapseExpanded M K x = collapseExpanded M K y ∨
      (partialCosetGraph M K B).Adj (collapseExpanded M K x) (collapseExpanded M K y) := by
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  change (∃ h : x = y, (cosetFiberGraph M K B y).Adj (h ▸ u) v) ∨
    (∃ h : (cosetIncGraph M).Adj x y, u = cosetExpansionPort M K x y h ∧
      v = cosetExpansionPort M K y x h.symm) at hxy
  rcases hxy with ⟨rfl,h⟩|⟨h,hu,hv⟩
  · obtain ⟨c,rfl,hc,h⟩ := h
    right
    simp only [collapseExpanded,hc,dite_eq_left]
    have hu : (Word.equivPair c.1 u.1).tail = c.2.1 := by
      simpa [cosetFiberPred,hc] using u.2
    have hv : (Word.equivPair c.1 v.1).tail = c.2.1 := by
      simpa [cosetFiberPred,hc] using v.2
    exact ⟨c.1,hc,hu.trans hv.symm,h⟩
  · cases x with
    | inl w =>
      cases y with
      | inl z => exact False.elim h
      | inr c =>
        by_cases hc : c.1 ∈ K
        · left
          simp only [collapseExpanded,hc,dite_eq_left]
          congr 1
          rw [hv]
          simp [cosetExpansionPort,hc]
        · right
          simp only [collapseExpanded,hc]
          exact h
    | inr c =>
      cases y with
      | inl w =>
        by_cases hc : c.1 ∈ K
        · left
          simp only [collapseExpanded,hc,dite_eq_left]
          congr 1
          rw [hu]
          simp [cosetExpansionPort,hc]
        · right
          simp only [collapseExpanded,hc]
          exact h
      | inr d => exact False.elim h

/-- Conversely every concrete partial-coset edge lifts to an actual
edge in the expanded graph. -/
theorem partial_edge_lifts {x y : PartialCosetVertex M K}
    (hxy : (partialCosetGraph M K B).Adj x y) :
    ∃ u v : ExpandedCosetVertex M K,
      collapseExpanded M K u = x ∧ collapseExpanded M K v = y ∧
      (cosetExpansion M K B).Adj u v := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      obtain ⟨i,hi,he,hh⟩ := hxy
      let c : CosetWord M := ⟨i,(Word.equivPair i a).tail,(Word.equivPair i a).fstIdx_ne⟩
      let u : CosetFiber M K (.inr c) := ⟨a,by simp [cosetFiberPred,c,hi]⟩
      let v : CosetFiber M K (.inr c) := ⟨b,by simpa [cosetFiberPred,c,hi] using he.symm⟩
      refine ⟨⟨.inr c,u⟩,⟨.inr c,v⟩,?_,?_,?_⟩
      · simp [collapseExpanded,c,hi,u]
      · simp [collapseExpanded,c,hi,v]
      · exact Or.inl ⟨rfl,c,rfl,hi,hh⟩
    | inr c =>
      refine ⟨collapseAnchor M K (.inl a),collapseAnchor M K (.inr c),
        collapse_anchor M K _,collapse_anchor M K _,?_⟩
      change (treeExpansion (cosetIncGraph M) (CosetFiber M K)
        (cosetFiberGraph M K B) (cosetExpansionPort M K)).Adj _ _
      refine Or.inr ⟨hxy,?_⟩
      constructor
      · rfl
      · apply Subtype.ext
        simp [cosetExpansionPort,c.2,collapseAnchor]
  | inr c =>
    cases y with
    | inl a =>
      refine ⟨collapseAnchor M K (.inr c),collapseAnchor M K (.inl a),
        collapse_anchor M K _,collapse_anchor M K _,?_⟩
      change (treeExpansion (cosetIncGraph M) (CosetFiber M K)
        (cosetFiberGraph M K B) (cosetExpansionPort M K)).Adj _ _
      refine Or.inr ⟨hxy,?_⟩
      constructor
      · apply Subtype.ext
        simp [cosetExpansionPort,c.2,collapseAnchor]
      · rfl
    | inr d => exact False.elim hxy

/-- The quotient tree is exactly the concrete partial coset graph. -/
theorem partialCosetGraph_eq_quotient :
    partialCosetGraph M K B =
      quotientGraph (collapseExpanded M K) (cosetExpansion M K B) := by
  ext x y
  constructor
  · intro hxy
    obtain ⟨u,v,hu,hv,h⟩ := partial_edge_lifts M K B hxy
    exact ⟨hxy.ne,u,v,hu,hv,h⟩
  · rintro ⟨hne,u,v,hu,hv,h⟩
    rcases expanded_edge_projects M K B h with he|he
    · exact False.elim (hne (hu.symm.trans (he.trans hv)))
    · rwa [hu,hv] at he

theorem partialCosetGraph_isTree (hB : ∀ i ∈ K, (B i).IsTree) :
    (partialCosetGraph M K B).IsTree := by
  rw [partialCosetGraph_eq_quotient]
  exact partiallyExpandedCosetTree M K B hB

#print axioms cosetFiberGraph_isTree
#print axioms cosetExpansion_isTree
#print axioms collapse_fiber_walk
#print axioms partiallyExpandedCosetTree
#print axioms partialCosetGraph_eq_quotient
#print axioms partialCosetGraph_isTree

end RandomThresholds.Pruning
