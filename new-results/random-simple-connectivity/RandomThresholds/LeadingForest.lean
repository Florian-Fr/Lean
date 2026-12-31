import RandomThresholds.IdentificationPatterns

open Set
noncomputable section

namespace RandomThresholds.LeadingForest
open WitnessForest

variable {V : Type*} [Finite V] {S : Set V}

/-- A history records distinct already-introduced witness blocks, with
    disjoint interiors and an acyclic graph on their state endpoints.
    Its label/test unions are defined from those same blocks. -/
def labelUnion {J : Type*} (R : Set V) (B : J → Block S) : Set V :=
  R ∪ ⋃ j, (B j).vertices

def testUnion {J : Type*} (B : J → Block S) : Set (Sym2 V) :=
  ⋃ j, (B j).graph.edgeSet

def StateGraph {J : Type*} (B : J → Block S) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ j, u ∈ (B j).roots ∧ v ∈ (B j).roots
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Finite V] in
/-- Old witness test sets are pairwise disjoint even when two distinct
    witness blocks share a state endpoint. -/
theorem disjoint_tests {J : Type*} (B : J → Block S)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior)) :
    Pairwise (Function.onFun Disjoint fun j => (B j).graph.edgeSet) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ⟨u,v⟩ hu hv
  have hi : (B i).graph.Adj u v := hu
  have hj : (B j).graph.Adj u v := hv
  rcases (B i).no_root_edge hi with h|h
  · have hs : u ∉ S := fun hs => Set.disjoint_left.mp (B i).interior_type h hs
    have hj' := ((B j).edge_support hj).1.resolve_left fun h => hs ((B j).root_type h)
    exact Set.disjoint_left.mp (hd hij) h hj'
  · have hs : v ∉ S := fun hs => Set.disjoint_left.mp (B i).interior_type h hs
    have hj' := ((B j).edge_support hj).2.resolve_left fun h => hs ((B j).root_type h)
    exact Set.disjoint_left.mp (hd hij) h hj'

/-- Equality at one overlap step forces an actual complete repeat of a
    single old witness, or a newly attached block meeting all earlier
    labels precisely at its starting root. Here initial roots may be
    multiple and are fixed before the first path is traversed. -/
theorem exact_leading_step {J : Type*} (R : Set V) (hRS : R ⊆ S)
    (B : J → Block S) (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (wt : V → ℕ) (hb : ∀ j, StrictBalance wt (B j))
    (W : Block S) (hws : StrictBalance wt W) (hwb : Balanced wt W)
    (r : V) (hr : r ∈ W.roots) (hrL : r ∈ labelUnion R B)
    (heq : exponent wt R (labelUnion R B ∪ W.vertices) (testUnion B ∪ W.graph.edgeSet) =
      exponent wt R (labelUnion R B) (testUnion B)) :
    (∃ j, W.vertices = (B j).vertices ∧ W.graph = (B j).graph) ∨
      (W.vertices ∩ labelUnion R B = {r} ∧
        W.graph.edgeSet ∩ testUnion B = ∅) := by
  have hends : ∀ e ∈ testUnion B, ∀ v ∈ e, v ∈ labelUnion R B := by
    rintro ⟨u,v⟩ he x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp he
    have hh := (B j).edge_support (show (B j).graph.Adj u v from hj)
    right
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl|rfl
    · exact hh.1
    · exact hh.2
  have hstep := (leading_overlap_step wt W hws hwb r hr R (labelUnion R B)
    (testUnion B) subset_union_left hrL hends).2 heq
  rcases hstep with ⟨hV,hE⟩ | h
  · left
    apply repeated_witness wt B W hd hb hwb
    · intro x hx
      have hxS : x ∉ S := fun hs => Set.disjoint_left.mp W.interior_type hx hs
      rcases hV (show x ∈ W.vertices from Or.inr hx) with hR|hU
      · exact False.elim (hxS (hRS hR))
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hU
        exact ⟨j,hj.resolve_left fun hn => hxS ((B j).root_type hn)⟩
    · intro u v huv
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hE (show s(u,v) ∈ W.graph.edgeSet from huv))
      exact ⟨j,hj⟩
  · exact Or.inr h

def addBlock {J : Type*} (B : J → Block S) (W : Block S) :
    Option J → Block S
  | none => W
  | some j => B j

omit [Finite V] in
/-- A root-only attachment preserves pairwise interior disjointness. -/
theorem fresh_disjoint {J : Type*} (R : Set V) (B : J → Block S)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (W : Block S) (r : V) (hr : r ∈ W.roots)
    (hf : W.vertices ∩ labelUnion R B = {r}) :
    Pairwise (Function.onFun Disjoint fun j => (addBlock B W j).interior) := by
  have hnew (j : J) : Disjoint W.interior (B j).interior := by
    apply Set.disjoint_left.mpr
    intro x hx hxx
    have hn : x ∈ W.vertices ∩ labelUnion R B :=
      ⟨Or.inr hx,Or.inr (mem_iUnion.mpr ⟨j,Or.inr hxx⟩)⟩
    rw [hf] at hn
    exact Set.disjoint_left.mp W.interior_type (hn ▸ hx) (W.root_type hr)
  rintro (_|i) (_|j) hij
  · exact False.elim (hij rfl)
  · exact hnew j
  · exact (hnew i).symm
  · exact hd (fun h => hij (congrArg some h))

/-- On the state graph a root-only attachment is exactly the addition of
    a fresh forest edge. -/
theorem fresh_stateGraph_eq {J : Type*} (R : Set V) (B : J → Block S)
    (W : Block S) (r : V) (hr : r ∈ W.roots)
    (hrL : r ∈ labelUnion R B) (hf : W.vertices ∩ labelUnion R B = {r}) :
    ∃ w, w ∉ labelUnion R B ∧ StateGraph (addBlock B W) = StateGraph B ⊔ SimpleGraph.edge r w := by
  obtain ⟨w,hw,hn,hwL,he⟩ := root_only_fresh_state W (labelUnion R B) r hr hrL hf
  have hsup : StateGraph (addBlock B W) = StateGraph B ⊔ SimpleGraph.edge r w := by
    ext u v
    change (u ≠ v ∧ ∃ j, u ∈ (addBlock B W j).roots ∧ v ∈ (addBlock B W j).roots) ↔
      (u ≠ v ∧ ∃ j, u ∈ (B j).roots ∧ v ∈ (B j).roots) ∨ (SimpleGraph.edge r w).Adj u v
    constructor
    · rintro ⟨hne, j, hu,hv⟩
      cases j with
      | some j => exact Or.inl ⟨hne,j,hu,hv⟩
      | none =>
        right
        change u ∈ W.roots at hu
        change v ∈ W.roots at hv
        rw [he] at hu hv
        rcases hu with hu|hu <;> rcases hv with hv|hv
        · exact False.elim (hne (hu.trans hv.symm))
        · subst u; subst v; simp [SimpleGraph.edge,hne]
        · subst u; subst v; simp [SimpleGraph.edge,hn]
        · exact False.elim (hne (hu.trans hv.symm))
    · rintro (⟨hne,j,hu,hv⟩|h)
      · exact ⟨hne,some j,hu,hv⟩
      · have hne := (SimpleGraph.edge r w).ne_of_adj h
        refine ⟨hne,none,?_⟩
        change u ∈ W.roots ∧ v ∈ W.roots
        rw [he]
        simp only [SimpleGraph.edge] at h
        aesop
  exact ⟨w,hwL,hsup⟩

theorem fresh_stateGraph {J : Type*} (R : Set V) (B : J → Block S)
    (hF : (StateGraph B).IsAcyclic) (W : Block S) (r : V)
    (hr : r ∈ W.roots) (hrL : r ∈ labelUnion R B)
    (hf : W.vertices ∩ labelUnion R B = {r}) :
    (StateGraph (addBlock B W)).IsAcyclic := by
  obtain ⟨w,hwL,hsup⟩ := fresh_stateGraph_eq R B W r hr hrL hf
  rw [hsup]
  apply fresh_endpoint_forest _ hF (labelUnion R B) _ r w hrL hwL
  intro u v h
  obtain ⟨_,j,hu,hv⟩ := h
  exact ⟨Or.inr (mem_iUnion.mpr ⟨j,Or.inl hu⟩),Or.inr (mem_iUnion.mpr ⟨j,Or.inl hv⟩)⟩



section Separation

omit [Finite V] in
/-- Adding an edge to a vertex outside the old label support cannot
    connect two previously disconnected old vertices. -/
theorem fresh_edge_reachable (F : SimpleGraph V) (L : Set V)
    (hL : ∀ u v, F.Adj u v → u ∈ L ∧ v ∈ L)
    {r w a b : V} (hr : r ∈ L) (hw : w ∉ L) (ha : a ∈ L) (hb : b ∈ L)
    (h : (F ⊔ SimpleGraph.edge r w).Reachable a b) : F.Reachable a b := by
  have hnr : r ≠ w := fun h => hw (h ▸ hr)
  let P : V → Prop := fun x => F.Reachable a x ∨ (x=w ∧ F.Reachable a r)
  have hP : ∀ {u v : V}, (F ⊔ SimpleGraph.edge r w).Adj u v → P u → P v := by
    intro u v huv hu
    rcases huv with huv|huv
    · left
      rcases hu with hu|⟨hu,_⟩
      · exact hu.trans huv.reachable
      · exact False.elim (hw (hu ▸ (hL u v huv).1))
    · have hsv : (u = r ∧ v = w) ∨ (u = w ∧ v = r) := by
        simp only [SimpleGraph.edge] at huv
        aesop
      rcases hsv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · right
        refine ⟨rfl,?_⟩
        exact hu.resolve_right (fun h => hnr h.1)
      · left
        rcases hu with hu|⟨_,hu⟩
        · obtain ⟨p⟩ := hu
          have hreach : ∀ {u v : V}, F.Walk u v → u ∈ L → v ∈ L := by
            intro u v p
            induction p with
            | nil => exact id
            | @cons u v z huv _ ih => exact fun _ => ih (hL _ _ huv).2
          exact False.elim (hw (hreach p ha))
        · exact hu
  obtain ⟨p⟩ := h
  have hp : ∀ {u v : V}, (F ⊔ SimpleGraph.edge r w).Walk u v → P u → P v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u v z h _ ih => exact fun h' => ih (hP h h')
  have h' : P b := hp p (Or.inl SimpleGraph.Reachable.rfl)
  exact h'.resolve_right fun h => hw (h.1 ▸ hb)

end Separation

def RootSeparated (R : Set V) (F : SimpleGraph V) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, F.Reachable a b → a = b

omit [Finite V] in
theorem fresh_preserves_roots {J : Type*} (R : Set V) (B : J → Block S)
    (hsep : RootSeparated R (StateGraph B))
    (W : Block S) (r w : V) (hr : r ∈ labelUnion R B)
    (hw : w ∉ labelUnion R B)
    (hsup : StateGraph (addBlock B W) = StateGraph B ⊔ SimpleGraph.edge r w) :
    RootSeparated R (StateGraph (addBlock B W)) := by
  intro a ha b hb h
  rw [hsup] at h
  apply hsep a ha b hb
  apply fresh_edge_reachable (StateGraph B) (labelUnion R B) _ hr hw
    (Or.inl ha) (Or.inl hb) h
  intro u v huv
  obtain ⟨_,j,hu,hv⟩ := huv
  exact ⟨Or.inr (mem_iUnion.mpr ⟨j,Or.inl hu⟩),Or.inr (mem_iUnion.mpr ⟨j,Or.inl hv⟩)⟩


/-- A new block sharing only its starting root cannot repeat an old
    state edge. Thus distinct forest blocks index the state edges
    without parallel copies. -/
theorem fresh_root_injective {J : Type*} (R : Set V) (B : J → Block S)
    (hi : Function.Injective fun j => (B j).roots)
    (W : Block S) (r : V) (hr : r ∈ W.roots) (hrL : r ∈ labelUnion R B)
    (hf : W.vertices ∩ labelUnion R B = {r}) :
    Function.Injective fun j => (addBlock B W j).roots := by
  obtain ⟨w,hw,_,hwL,_⟩ := root_only_fresh_state W (labelUnion R B) r hr hrL hf
  have hne (j : J) : W.roots ≠ (B j).roots := by
    intro h
    exact hwL (Or.inr (mem_iUnion.mpr ⟨j,Or.inl (h ▸ hw)⟩))
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact False.elim (hne j h)
  | some i =>
    cases j with
    | none => exact False.elim (hne i h.symm)
    | some j => exact congrArg some (hi h)

section Runs

/-- A run of witnesses is ordered by traversal, so the starting endpoint
    of each step belongs to the union of earlier labels. -/
structure Step (wt : V → ℕ) (S : Set V) where
  block : Block S
  root : V
  root_mem : root ∈ block.roots
  strict : StrictBalance wt block
  balanced : Balanced wt block

def runLabels {wt : V → ℕ} (L : Set V) : List (Step wt S) → Set V
  | [] => L
  | a::as => runLabels (L ∪ a.block.vertices) as

def runTests {wt : V → ℕ} (E : Set (Sym2 V)) : List (Step wt S) → Set (Sym2 V)
  | [] => E
  | a::as => runTests (E ∪ a.block.graph.edgeSet) as

def RunAdmissible {wt : V → ℕ} (L : Set V) : List (Step wt S) → Prop
  | [] => True
  | a::as => a.root ∈ L ∧ RunAdmissible (L ∪ a.block.vertices) as

theorem run_nonincreasing {wt : V → ℕ} (R L : Set V) (E : Set (Sym2 V))
    (hR : R ⊆ L) (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ L)
    (as : List (Step wt S)) (ha : RunAdmissible L as) :
    exponent wt R (runLabels L as) (runTests E as) ≤ exponent wt R L E := by
  induction as generalizing L E with
  | nil => exact le_rfl
  | cons a as ih =>
    obtain ⟨hr,ha⟩ := ha
    have hR' := hR.trans (show L ⊆ L ∪ a.block.vertices from subset_union_left)
    have hE' : ∀ e ∈ E ∪ a.block.graph.edgeSet, ∀ v ∈ e, v ∈ L ∪ a.block.vertices := by
      rintro ⟨u,v⟩ (he|he) x hx
      · exact Or.inl (hE _ he x hx)
      · have h := a.block.edge_support (show a.block.graph.Adj u v from he)
        right
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl|rfl
        · exact h.1
        · exact h.2
    exact (ih _ _ hR' hE' ha).trans
      (leading_overlap_step wt a.block a.strict a.balanced a.root a.root_mem R L E hR hr hE).1

omit [Finite V] in theorem add_labelUnion {J : Type*} (R : Set V) (B : J → Block S) (W : Block S) :
    labelUnion R (addBlock B W) = labelUnion R B ∪ W.vertices := by
  ext x
  simp only [labelUnion,mem_union,mem_iUnion]
  constructor
  · rintro (h|⟨j,h⟩)
    · exact Or.inl (Or.inl h)
    · cases j with
      | none => exact Or.inr h
      | some j => exact Or.inl (Or.inr ⟨j,h⟩)
  · rintro ((h|⟨j,h⟩)|h)
    · exact Or.inl h
    · exact Or.inr ⟨some j,h⟩
    · exact Or.inr ⟨none,h⟩

omit [Finite V] in theorem add_testUnion {J : Type*} (B : J → Block S) (W : Block S) :
    testUnion (addBlock B W) = testUnion B ∪ W.graph.edgeSet := by
  ext x
  simp only [testUnion,mem_union,mem_iUnion]
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | none => exact Or.inr h
    | some j => exact Or.inl ⟨j,h⟩
  · rintro (⟨j,h⟩|h)
    · exact ⟨some j,h⟩
    · exact ⟨none,h⟩

/-- The exact zero-deficit condition for the entire run implies a global
    forest decomposition. All tests are the union of distinct blocks
    with pairwise disjoint interiors. Nonleading overlaps cannot be
    compensated by later witness insertions. -/
theorem extend_leading_run {wt : V → ℕ} (R : Set V) (hRS : R ⊆ S)
    (as : List (Step wt S)) {k : ℕ} (B : Fin k → Block S)
    (hb : ∀ j, StrictBalance wt (B j))
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (hF : (StateGraph B).IsAcyclic) (hsep : RootSeparated R (StateGraph B))
    (hi : Function.Injective fun j => (B j).roots)
    (ha : RunAdmissible (labelUnion R B) as)
    (heq : exponent wt R (runLabels (labelUnion R B) as) (runTests (testUnion B) as) =
      exponent wt R (labelUnion R B) (testUnion B)) :
    ∃ l : ℕ, ∃ C : Fin l → Block S,
      (∀ j, StrictBalance wt (C j)) ∧
      Pairwise (Function.onFun Disjoint fun j => (C j).interior) ∧
      (StateGraph C).IsAcyclic ∧ RootSeparated R (StateGraph C) ∧
      (Function.Injective fun j => (C j).roots) ∧
      labelUnion R C = runLabels (labelUnion R B) as ∧
      testUnion C = runTests (testUnion B) as := by
  classical
  induction as generalizing k with
  | nil => exact ⟨k,B,hb,hd,hF,hsep,hi,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨hr,ha⟩ := ha
    have hends : ∀ e ∈ testUnion B, ∀ v ∈ e, v ∈ labelUnion R B := by
      rintro ⟨u,v⟩ he x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp he
      have hh := (B j).edge_support (show (B j).graph.Adj u v from hj)
      right
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl|rfl
      · exact hh.1
      · exact hh.2
    have hends' : ∀ e ∈ testUnion B ∪ a.block.graph.edgeSet, ∀ v ∈ e, v ∈ labelUnion R B ∪ a.block.vertices := by
      rintro ⟨u,v⟩ (he|he) x hx
      · exact Or.inl (hends _ he x hx)
      · have hh := a.block.edge_support (show a.block.graph.Adj u v from he)
        right
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl|rfl
        · exact hh.1
        · exact hh.2
    have hle := run_nonincreasing R _ _ (subset_union_left.trans subset_union_left) hends' as ha
    have hle' := (leading_overlap_step wt a.block a.strict a.balanced a.root a.root_mem
      R (labelUnion R B) (testUnion B) subset_union_left hr hends).1
    change exponent wt R (runLabels (labelUnion R B ∪ a.block.vertices) as)
      (runTests (testUnion B ∪ a.block.graph.edgeSet) as) =
      exponent wt R (labelUnion R B) (testUnion B) at heq
    have heq' : exponent wt R (labelUnion R B ∪ a.block.vertices) (testUnion B ∪ a.block.graph.edgeSet) =
      exponent wt R (labelUnion R B) (testUnion B) := le_antisymm hle' (heq ▸ hle)
    rcases exact_leading_step R hRS B hd wt hb a.block a.strict a.balanced a.root a.root_mem hr heq' with ⟨j,hv,hg⟩|⟨hv,hg⟩
    · have hl : labelUnion R B ∪ a.block.vertices = labelUnion R B := by
        apply union_eq_left.mpr
        rw [hv]
        exact subset_union_right.trans' (subset_iUnion (fun j => (B j).vertices) j)
      have ht : testUnion B ∪ a.block.graph.edgeSet = testUnion B := by
        rw [hg]
        exact union_eq_left.mpr (subset_iUnion (fun j => (B j).graph.edgeSet) j)
      rw [hl] at ha
      rw [hl,ht] at heq
      obtain ⟨l,C,hc,hdc,hfc,hsepc,hic,hlc,htc⟩ := ih B hb hd hF hsep hi ha heq
      exact ⟨l,C,hc,hdc,hfc,hsepc,hic,by simpa only [runLabels,hl] using hlc,by simpa only [runTests,ht] using htc⟩
    · let e : Fin (k+1) ≃ Option (Fin k) := finSuccEquiv k
      let C : Fin (k+1) → Block S := fun i => addBlock B a.block (e i)
      have hc : ∀ j, StrictBalance wt (C j) := by
        intro j
        rcases h : e j with _|i
        · simpa only [C,h,addBlock] using a.strict
        · simpa only [C,h,addBlock] using hb i
      have hdc : Pairwise (Function.onFun Disjoint fun j => (C j).interior) :=
        fun i j hij => fresh_disjoint R B hd a.block a.root a.root_mem hv (fun h => hij (e.injective h))
      have hl : labelUnion R C = labelUnion R B ∪ a.block.vertices := by
        rw [← add_labelUnion]
        unfold labelUnion
        congr 1
        ext x
        simp only [mem_iUnion,C]
        exact ⟨fun ⟨j,h⟩ => ⟨e j,h⟩,fun ⟨j,h⟩ => ⟨e.symm j,by simpa using h⟩⟩
      have ht : testUnion C = testUnion B ∪ a.block.graph.edgeSet := by
        rw [← add_testUnion]
        ext x
        simp only [testUnion,mem_iUnion,C]
        exact ⟨fun ⟨j,h⟩ => ⟨e j,h⟩,fun ⟨j,h⟩ => ⟨e.symm j,by simpa using h⟩⟩
      have hf : StateGraph C = StateGraph (addBlock B a.block) := by
        ext u v
        change (u ≠ v ∧ ∃ j, u ∈ (C j).roots ∧ v ∈ (C j).roots) ↔ _
        change _ ↔ (u ≠ v ∧ ∃ j, u ∈ (addBlock B a.block j).roots ∧ v ∈ (addBlock B a.block j).roots)
        constructor
        · rintro ⟨hne,j,hj⟩
          exact ⟨hne,e j,hj⟩
        · rintro ⟨hne,j,hj⟩
          exact ⟨hne,e.symm j,by simpa [C] using hj⟩
      have hfc : (StateGraph C).IsAcyclic := by
        rw [hf]
        exact fresh_stateGraph R B hF a.block a.root a.root_mem hr hv
      have hsepc : RootSeparated R (StateGraph C) := by
        rw [hf]
        obtain ⟨w,hw,hsup⟩ := fresh_stateGraph_eq R B a.block a.root a.root_mem hr hv
        exact fresh_preserves_roots R B hsep a.block _ w hr hw hsup
      have hic : Function.Injective fun j => (C j).roots :=
        (fresh_root_injective R B hi a.block a.root a.root_mem hr hv).comp e.injective
      rw [← hl] at ha
      have hEqC : exponent wt R (runLabels (labelUnion R C) as) (runTests (testUnion C) as) =
          exponent wt R (labelUnion R C) (testUnion C) := by
        rw [hl,ht,heq,heq']
      obtain ⟨l,D,hD,hDd,hDf,hDsep,hDi,hDl,hDt⟩ := ih C hc hdc hfc hsepc hic ha hEqC
      exact ⟨l,D,hD,hDd,hDf,hDsep,hDi,by simpa only [runLabels,hl] using hDl,by simpa only [runTests,ht] using hDt⟩


/-- Starting at the distinct prescribed state roots, every zero-deficit
    run admits the proved global forest decomposition. -/
theorem leading_run_from_roots {wt : V → ℕ} (R : Set V) (hRS : R ⊆ S)
    (as : List (Step wt S)) (ha : RunAdmissible R as)
    (heq : exponent wt R (runLabels R as) (runTests ∅ as) = 0) :
    ∃ l : ℕ, ∃ C : Fin l → Block S,
      (∀ j, StrictBalance wt (C j)) ∧
      Pairwise (Function.onFun Disjoint fun j => (C j).interior) ∧
      (StateGraph C).IsAcyclic ∧ RootSeparated R (StateGraph C) ∧
      (Function.Injective fun j => (C j).roots) ∧
      labelUnion R C = runLabels R as ∧
      testUnion C = runTests ∅ as := by
  let B : Fin 0 → Block S := Fin.elim0
  have hl : labelUnion R B = R := by simp [labelUnion]
  have ht : testUnion B = ∅ := by simp [testUnion]
  have hF : StateGraph B = ⊥ := by
    ext u v
    simp [StateGraph]
  have hff : (StateGraph B).IsAcyclic := by
    rw [hF]
    exact SimpleGraph.isAcyclic_bot
  have hsep : RootSeparated R (StateGraph B) := by
    rw [hF]
    intro a ha b hb h
    simpa using h
  have haa : RunAdmissible (labelUnion R B) as := by simpa only [hl] using ha
  have heqq : exponent wt R (runLabels (labelUnion R B) as) (runTests (testUnion B) as) =
      exponent wt R (labelUnion R B) (testUnion B) := by
    rw [hl,ht,heq]
    simp [exponent,vertexMass]
  simpa only [hl,ht] using extend_leading_run R hRS as B (fun j => j.elim0) (fun i => i.elim0) hff hsep (fun i => i.elim0) haa heqq


theorem runLabels_subset {wt : V → ℕ} (L : Set V) (as : List (Step wt S)) :
    L ⊆ runLabels L as := by
  induction as generalizing L with
  | nil => exact fun _ h => h
  | cons a as ih => exact subset_union_left.trans (ih _)

theorem runTests_subset {wt : V → ℕ} (E : Set (Sym2 V)) (as : List (Step wt S)) :
    E ⊆ runTests E as := by
  induction as generalizing E with
  | nil => exact fun _ h => h
  | cons a as ih => exact subset_union_left.trans (ih _)

theorem runBlock_subset {wt : V → ℕ} (L : Set V) (E : Set (Sym2 V))
    (as : List (Step wt S)) (a : Step wt S) (ha : a ∈ as) :
    a.block.vertices ⊆ runLabels L as ∧
    a.block.graph.edgeSet ⊆ runTests E as := by
  induction as generalizing L E with
  | nil => simp at ha
  | cons b as ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨subset_union_right.trans (runLabels_subset _ _),
        subset_union_right.trans (runTests_subset _ _)⟩
    · exact ih _ _ h

/-- Every ordered traversed block of the run really is one of the
    distinct forest blocks. Thus the decomposition cannot introduce
    spurious witnesses crossing several old blocks, and all state paths
    embed in the resulting forest. -/
theorem runBlock_matches {wt : V → ℕ} (R : Set V) (hRS : R ⊆ S)
    (as : List (Step wt S)) {J : Type*} (C : J → Block S)
    (hc : ∀ j, StrictBalance wt (C j))
    (hd : Pairwise (Function.onFun Disjoint fun j => (C j).interior))
    (hl : labelUnion R C = runLabels R as) (ht : testUnion C = runTests ∅ as)
    (a : Step wt S) (ha : a ∈ as) :
    ∃ j, a.block.vertices = (C j).vertices ∧ a.block.graph = (C j).graph := by
  obtain ⟨hV,hE⟩ := runBlock_subset R ∅ as a ha
  rw [← hl] at hV
  rw [← ht] at hE
  apply repeated_witness wt C a.block hd hc a.balanced
  · intro x hx
    have hxS : x ∉ S := fun hs => Set.disjoint_left.mp a.block.interior_type hx hs
    rcases hV (show x ∈ a.block.vertices from Or.inr hx) with hR|hU
    · exact False.elim (hxS (hRS hR))
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hU
      exact ⟨j,hj.resolve_left fun h => hxS ((C j).root_type h)⟩
  · intro u v huv
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hE (show s(u,v) ∈ a.block.graph.edgeSet from huv))
    exact ⟨j,hj⟩

/-- In a leading run the distinct forest block matching a traversed
    witness is unique, by disjointness of the nonempty interiors. -/
theorem runBlock_matches_unique {wt : V → ℕ} (R : Set V) (hRS : R ⊆ S)
    (as : List (Step wt S)) {J : Type*} (C : J → Block S)
    (hc : ∀ j, StrictBalance wt (C j))
    (hd : Pairwise (Function.onFun Disjoint fun j => (C j).interior))
    (hl : labelUnion R C = runLabels R as) (ht : testUnion C = runTests ∅ as)
    (a : Step wt S) (ha : a ∈ as) :
    ∃! j, a.block.vertices = (C j).vertices ∧ a.block.graph = (C j).graph := by
  obtain ⟨j,hj⟩ := runBlock_matches R hRS as C hc hd hl ht a ha
  refine ⟨j,hj,?_⟩
  intro k hk
  by_contra hkj
  obtain ⟨⟨x,hx⟩⟩ := a.block.interior_connected.nonempty
  have hxS : x ∉ S := fun hs => Set.disjoint_left.mp a.block.interior_type hx hs
  have hv : x ∈ a.block.vertices := Or.inr hx
  have hvj : x ∈ (C j).vertices := hj.1 ▸ hv
  have hvk : x ∈ (C k).vertices := hk.1 ▸ hv
  exact Set.disjoint_left.mp (hd hkj)
    (hvk.resolve_left fun h => hxS ((C k).root_type h))
    (hvj.resolve_left fun h => hxS ((C j).root_type h))

end Runs

end RandomThresholds.LeadingForest
