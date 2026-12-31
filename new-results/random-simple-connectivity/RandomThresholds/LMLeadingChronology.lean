import RandomThresholds.LMWitnessForest
import RandomThresholds.LeadingPrefixes
open Set
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace RandomThresholds.LMLeadingChronology
open LMWitnessForest
variable {V : Type*} [Finite V] [DecidableEq V] {S : Set V} {p q : V}
def StateGraph {J : Type*} (B : J → Block S p q) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ j, u ∈ (B j).roots ∧ v ∈ (B j).roots
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem root_only_fresh_state (B : Block S p q) (L : Set V)
    (r : V) (hr : r ∈ B.roots) (hrL : r ∈ L) (h : B.vertices ∩ L = {r}) :
    ∃ w ∈ B.roots, w ≠ r ∧ w ∉ L ∧ B.roots = {r,w} := by
  have hcard : 1 < B.roots.ncard := by rw [B.roots_card]; decide
  obtain ⟨w,hw,hn⟩ := Set.exists_ne_of_one_lt_ncard hcard r
  have hsub : ({r,w} : Set V) ⊆ B.roots := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hr
    · exact hw
  have heq : ({r,w} : Set V) = B.roots := Set.eq_of_subset_of_ncard_le hsub
    (by rw [B.roots_card, Set.ncard_pair hn.symm])
  refine ⟨w,hw,hn,?_,heq.symm⟩
  intro hwL
  have hmem : w ∈ B.vertices ∩ L := ⟨Or.inl hw,hwL⟩
  rw [h] at hmem
  exact hn hmem

def addBlock {J : Type*} (B : J → Block S p q) (W : Block S p q) :
    Option J → Block S p q
  | none => W
  | some j => B j

omit [Finite V] in
/-- A root-only attachment preserves pairwise interior disjointness. -/
theorem fresh_disjoint {J : Type*} (R : Set V) (B : J → Block S p q)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (W : Block S p q) (r : V) (hr : r ∈ W.roots)
    (hf : W.vertices ∩ labelUnion R B = {r}) :
    Pairwise (Function.onFun Disjoint fun j => (addBlock B W j).interior) := by
  have hnew (j : J) : Disjoint W.interior (B j).interior := by
    apply Set.disjoint_left.mpr
    intro x hx hxx
    have hn : x ∈ W.vertices ∩ labelUnion R B :=
      ⟨Or.inr hx,Or.inr (mem_iUnion.mpr ⟨j,Or.inr hxx⟩)⟩
    rw [hf] at hn
    exact Set.disjoint_left.mp W.interior_type (hn ▸ hx) (W.roots_type hr)
  rintro (_|i) (_|j) hij
  · exact False.elim (hij rfl)
  · exact hnew j
  · exact (hnew i).symm
  · exact hd (fun h => hij (congrArg some h))

/-- On the state graph a root-only attachment is exactly the addition of
    a fresh forest edge. -/
theorem fresh_stateGraph_eq {J : Type*} (R : Set V) (B : J → Block S p q)
    (W : Block S p q) (r : V) (hr : r ∈ W.roots)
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

theorem fresh_stateGraph {J : Type*} (R : Set V) (B : J → Block S p q)
    (hF : (StateGraph B).IsAcyclic) (W : Block S p q) (r : V)
    (hr : r ∈ W.roots) (hrL : r ∈ labelUnion R B)
    (hf : W.vertices ∩ labelUnion R B = {r}) :
    (StateGraph (addBlock B W)).IsAcyclic := by
  obtain ⟨w,hwL,hsup⟩ := fresh_stateGraph_eq R B W r hr hrL hf
  rw [hsup]
  apply WitnessForest.fresh_endpoint_forest _ hF (labelUnion R B) _ r w hrL hwL
  intro u v h
  obtain ⟨_,j,hu,hv⟩ := h
  exact ⟨Or.inr (mem_iUnion.mpr ⟨j,Or.inl hu⟩),Or.inr (mem_iUnion.mpr ⟨j,Or.inl hv⟩)⟩



theorem fresh_preserves_roots {J : Type*} (R : Set V) (B : J → Block S p q)
    (hsep : LeadingForest.RootSeparated R (StateGraph B))
    (W : Block S p q) (r w : V) (hr : r ∈ labelUnion R B)
    (hw : w ∉ labelUnion R B)
    (hsup : StateGraph (addBlock B W) = StateGraph B ⊔ SimpleGraph.edge r w) :
    LeadingForest.RootSeparated R (StateGraph (addBlock B W)) := by
  intro a ha b hb h
  rw [hsup] at h
  apply hsep a ha b hb
  apply LeadingForest.fresh_edge_reachable (StateGraph B) (labelUnion R B) _ hr hw
    (Or.inl ha) (Or.inl hb) h
  intro u v huv
  obtain ⟨_,j,hu,hv⟩ := huv
  exact ⟨Or.inr (mem_iUnion.mpr ⟨j,Or.inl hu⟩),Or.inr (mem_iUnion.mpr ⟨j,Or.inl hv⟩)⟩


/-- A new block sharing only its starting root cannot repeat an old
    state edge. Thus distinct forest blocks index the state edges
    without parallel copies. -/
theorem fresh_root_injective {J : Type*} (R : Set V) (B : J → Block S p q)
    (hi : Function.Injective fun j => (B j).roots)
    (W : Block S p q) (r : V) (hr : r ∈ W.roots) (hrL : r ∈ labelUnion R B)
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

/-- The exponent is the number of free labels times two minus the
    number of distinct actual sampled triangles. -/
def exponent (R L : Set V) (E : Set (Finset V)) : ℤ :=
  2*((L\R).ncard:ℤ)-(E.ncard:ℤ)

theorem step_exponent (W : Block S p q) (u : V) (hu : u∈W.roots)
    (R L : Set V) (E : Set (Finset V)) (hR : R⊆L) (huL : u∈L)
    (hE : ∀ t∈E,∀ a∈t,a≠p→a≠q→a∈L) :
    exponent R (L∪W.vertices) (E∪W.tests)≤exponent R L E ∧
      (exponent R (L∪W.vertices) (E∪W.tests)=exponent R L E→
        (W.tests\E).ncard=2*(W.vertices\L).ncard) := by
  have hL : L\R⊆(L∪W.vertices)\R := sdiff_subset_sdiff_left subset_union_left
  have he : ((L∪W.vertices)\R)\(L\R)=W.vertices\L := by
    ext a
    simp only [mem_sdiff,mem_union]
    have h := @hR a
    tauto
  have hcount := Set.ncard_sdiff_add_ncard_of_subset hL
  rw [he] at hcount
  have hT : (E∪W.tests)\E=W.tests\E := by ext a; simp
  have htcount := Set.ncard_sdiff_add_ncard_of_subset (show E⊆E∪W.tests from subset_union_left)
  rw [hT] at htcount
  have hstep := (overlap_step W u hu L E huL hE).1
  unfold exponent
  omega

structure Step (S : Set V) (p q : V) where
  block : Block S p q
  root : V
  root_mem : root∈block.roots

def runLabels (L : Set V) : List (Step S p q) → Set V
  | [] => L
  | a::as => runLabels (L∪a.block.vertices) as

def runTests (E : Set (Finset V)) : List (Step S p q) → Set (Finset V)
  | [] => E
  | a::as => runTests (E∪a.block.tests) as

def RunAdmissible (L : Set V) : List (Step S p q) → Prop
  | [] => True
  | a::as => a.root∈L ∧ RunAdmissible (L∪a.block.vertices) as

theorem run_nonincreasing (R L : Set V) (E : Set (Finset V))
    (hR : R⊆L) (hE : ∀ t∈E,∀ a∈t,a≠p→a≠q→a∈L)
    (as : List (Step S p q)) (ha : RunAdmissible L as) :
    exponent R (runLabels L as) (runTests E as)≤exponent R L E := by
  induction as generalizing L E with
  | nil => exact le_rfl
  | cons a as ih =>
    obtain ⟨hr,ha⟩ := ha
    have hR' := hR.trans (show L⊆L∪a.block.vertices from subset_union_left)
    have hE' : ∀ t∈E∪a.block.tests,∀ v∈t,v≠p→v≠q→v∈L∪a.block.vertices := by
      rintro t (ht|ht) v hv hp hq
      · exact Or.inl (hE t ht v hv hp hq)
      · exact Or.inr (a.block.support t ht v hv hp hq)
    exact (ih _ _ hR' hE' ha).trans (step_exponent a.block a.root a.root_mem R L E hR hr hE).1

omit [Finite V] in theorem add_labelUnion {J : Type*} (R : Set V) (B : J → Block S p q) (W : Block S p q) :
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

omit [Finite V] in theorem add_testUnion {J : Type*} (B : J → Block S p q) (W : Block S p q) :
    testUnion (addBlock B W) = testUnion B ∪ W.tests := by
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
theorem extend_leading_run (R : Set V) (hRS : R ⊆ S)
    (as : List (Step S p q)) {k : ℕ} (B : Fin k → Block S p q)
    (hd : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (hF : (StateGraph B).IsAcyclic) (hsep : LeadingForest.RootSeparated R (StateGraph B))
    (hi : Function.Injective fun j => (B j).roots)
    (ha : RunAdmissible (labelUnion R B) as)
    (heq : exponent R (runLabels (labelUnion R B) as) (runTests (testUnion B) as) =
      exponent R (labelUnion R B) (testUnion B)) :
    ∃ l : ℕ, ∃ C : Fin l → Block S p q,
      Pairwise (Function.onFun Disjoint fun j => (C j).interior) ∧
      (StateGraph C).IsAcyclic ∧ LeadingForest.RootSeparated R (StateGraph C) ∧
      (Function.Injective fun j => (C j).roots) ∧
      labelUnion R C = runLabels (labelUnion R B) as ∧
      testUnion C = runTests (testUnion B) as := by
  classical
  induction as generalizing k with
  | nil => exact ⟨k,B,hd,hF,hsep,hi,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨hr,ha⟩ := ha
    have hends := testUnion_support R B
    have hends' : ∀ t∈testUnion B∪a.block.tests,∀ v∈t,v≠p→v≠q→v∈labelUnion R B∪a.block.vertices := by
      rintro t (ht|ht) v hv hp hq
      · exact Or.inl (hends t ht v hv hp hq)
      · exact Or.inr (a.block.support t ht v hv hp hq)
    have hle := run_nonincreasing R _ _ (subset_union_left.trans subset_union_left) hends' as ha
    have H := step_exponent a.block a.root a.root_mem R (labelUnion R B) (testUnion B) subset_union_left hr hends
    have hle' := H.1
    change exponent R (runLabels (labelUnion R B ∪ a.block.vertices) as)
      (runTests (testUnion B ∪ a.block.tests) as) =
      exponent R (labelUnion R B) (testUnion B) at heq
    have heq' : exponent R (labelUnion R B ∪ a.block.vertices) (testUnion B ∪ a.block.tests) =
      exponent R (labelUnion R B) (testUnion B) := le_antisymm hle' (heq ▸ hle)
    have hlead := (leading_step B hd hi R hRS a.block a.root a.root_mem hr).2 (H.2 heq')
    rcases hlead with ⟨hv,hg⟩|⟨j,hv,hg⟩
    · let e : Fin (k+1) ≃ Option (Fin k) := finSuccEquiv k
      let C : Fin (k+1) → Block S p q := fun i => addBlock B a.block (e i)
      have hdc : Pairwise (Function.onFun Disjoint fun j => (C j).interior) :=
        fun i j hij => fresh_disjoint R B hd a.block a.root a.root_mem hv (fun h => hij (e.injective h))
      have hl : labelUnion R C = labelUnion R B ∪ a.block.vertices := by
        rw [← add_labelUnion]
        unfold labelUnion
        congr 1
        ext x
        simp only [mem_iUnion,C]
        exact ⟨fun ⟨j,h⟩ => ⟨e j,h⟩,fun ⟨j,h⟩ => ⟨e.symm j,by simpa using h⟩⟩
      have ht : testUnion C = testUnion B ∪ a.block.tests := by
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
      have hsepc : LeadingForest.RootSeparated R (StateGraph C) := by
        rw [hf]
        obtain ⟨w,hw,hsup⟩ := fresh_stateGraph_eq R B a.block a.root a.root_mem hr hv
        exact fresh_preserves_roots R B hsep a.block _ w hr hw hsup
      have hic : Function.Injective fun j => (C j).roots :=
        (fresh_root_injective R B hi a.block a.root a.root_mem hr hv).comp e.injective
      rw [← hl] at ha
      have hEqC : exponent R (runLabels (labelUnion R C) as) (runTests (testUnion C) as) =
          exponent R (labelUnion R C) (testUnion C) := by
        rw [hl,ht,heq,heq']
      obtain ⟨l,D,hDd,hDf,hDsep,hDi,hDl,hDt⟩ := ih C hdc hfc hsepc hic ha hEqC
      exact ⟨l,D,hDd,hDf,hDsep,hDi,by simpa only [runLabels,hl] using hDl,by simpa only [runTests,ht] using hDt⟩

    · have hl : labelUnion R B ∪ a.block.vertices = labelUnion R B := by
        apply union_eq_left.mpr
        rw [hv]
        exact subset_union_right.trans' (subset_iUnion (fun j => (B j).vertices) j)
      have ht : testUnion B ∪ a.block.tests = testUnion B := by
        rw [hg]
        exact union_eq_left.mpr (subset_iUnion (fun j => (B j).tests) j)
      rw [hl] at ha
      rw [hl,ht] at heq
      obtain ⟨l,C,hdc,hfc,hsepc,hic,hlc,htc⟩ := ih B hd hF hsep hi ha heq
      exact ⟨l,C,hdc,hfc,hsepc,hic,by simpa only [runLabels,hl] using hlc,by simpa only [runTests,ht] using htc⟩


/-- Starting at the distinct prescribed state roots, every zero-deficit
    run admits the proved global forest decomposition. -/
theorem leading_run_from_roots (R : Set V) (hRS : R ⊆ S)
    (as : List (Step S p q)) (ha : RunAdmissible R as)
    (heq : exponent R (runLabels R as) (runTests ∅ as) = 0) :
    ∃ l : ℕ, ∃ C : Fin l → Block S p q,
      Pairwise (Function.onFun Disjoint fun j => (C j).interior) ∧
      (StateGraph C).IsAcyclic ∧ LeadingForest.RootSeparated R (StateGraph C) ∧
      (Function.Injective fun j => (C j).roots) ∧
      labelUnion R C = runLabels R as ∧
      testUnion C = runTests ∅ as := by
  let B : Fin 0 → Block S p q := Fin.elim0
  have hl : labelUnion R B = R := by simp [labelUnion]
  have ht : testUnion B = ∅ := by simp [testUnion]
  have hF : StateGraph B = ⊥ := by
    ext u v
    simp [StateGraph]
  have hff : (StateGraph B).IsAcyclic := by
    rw [hF]
    exact SimpleGraph.isAcyclic_bot
  have hsep : LeadingForest.RootSeparated R (StateGraph B) := by
    rw [hF]
    intro a ha b hb h
    simpa using h
  have haa : RunAdmissible (labelUnion R B) as := by simpa only [hl] using ha
  have heqq : exponent R (runLabels (labelUnion R B) as) (runTests (testUnion B) as) =
      exponent R (labelUnion R B) (testUnion B) := by
    rw [hl,ht,heq]
    simp [exponent]
  simpa only [hl,ht] using extend_leading_run R hRS as B (fun i => i.elim0) hff hsep (fun i => i.elim0) haa heqq


theorem runLabels_subset (L : Set V) (as : List (Step S p q)) :
    L ⊆ runLabels L as := by
  induction as generalizing L with
  | nil => exact fun _ h => h
  | cons a as ih => exact subset_union_left.trans (ih _)

theorem runTests_subset (E : Set (Finset V)) (as : List (Step S p q)) :
    E ⊆ runTests E as := by
  induction as generalizing E with
  | nil => exact fun _ h => h
  | cons a as ih => exact subset_union_left.trans (ih _)

theorem runBlock_subset (L : Set V) (E : Set (Finset V))
    (as : List (Step S p q)) (a : Step S p q) (ha : a ∈ as) :
    a.block.vertices ⊆ runLabels L as ∧
    a.block.tests ⊆ runTests E as := by
  induction as generalizing L E with
  | nil => simp at ha
  | cons b as ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨subset_union_right.trans (runLabels_subset _ _),
        subset_union_right.trans (runTests_subset _ _)⟩
    · exact ih _ _ h

theorem roots_eq_of_vertices_eq (A B : Block S p q) (h : A.vertices=B.vertices) :
    A.roots=B.roots := by
  ext a
  constructor
  · intro ha
    have hb : a∈B.vertices := h ▸ (Or.inl ha : a∈A.vertices)
    exact hb.resolve_right (fun hi => B.interior_not_state hi (A.roots_type ha))
  · intro ha
    have hb : a∈A.vertices := h.symm ▸ (Or.inl ha : a∈B.vertices)
    exact hb.resolve_right (fun hi => A.interior_not_state hi (B.roots_type ha))

theorem runBlock_matches_unique (R : Set V) (hRS : R⊆S)
    (as : List (Step S p q)) {J : Type*} (C : J → Block S p q)
    (hd : Pairwise (Function.onFun Disjoint fun j => (C j).interior))
    (hi : Function.Injective fun j => (C j).roots)
    (hl : labelUnion R C=runLabels R as) (ht : testUnion C=runTests ∅ as)
    (a : Step S p q) (ha : a∈as) :
    ∃! j,a.block.vertices=(C j).vertices ∧ a.block.tests=(C j).tests := by
  obtain ⟨hV,hE⟩ := runBlock_subset R ∅ as a ha
  rw [←hl] at hV
  rw [←ht] at hE
  obtain ⟨j,hj⟩ := full_reuse C hd hi R hRS a.block hV hE
  exact ⟨j,hj,fun k hk => hi ((roots_eq_of_vertices_eq a.block (C k) hk.1).symm.trans
    (roots_eq_of_vertices_eq a.block (C j) hj.1))⟩
end RandomThresholds.LMLeadingChronology
