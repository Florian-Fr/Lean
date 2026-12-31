import RandomThresholds.LMActualPairPatterns
import Mathlib.Data.List.ChainOfFn
open Set Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace RandomThresholds.LMActualLeadingPairs
open LMWitnessForest LMLeadingChronology LMActualPaths LMWitnessCounting
variable {V : Type*} [Finite V] [DecidableEq V] {S : Set V} {p q : V}
theorem runAdmissible_mono (L L' : Set V) (hL : L⊆L') (as : List (Step S p q))
    (h : RunAdmissible L as) : RunAdmissible L' as := by
  induction as generalizing L L' with
  | nil => trivial
  | cons a as ih =>
    exact ⟨hL h.1,ih _ _ (union_subset_union hL Subset.rfl) h.2⟩

theorem runLabels_append (L : Set V) (as bs : List (Step S p q)) :
    runLabels L (as++bs) = runLabels (runLabels L as) bs := by
  induction as generalizing L with
  | nil => rfl
  | cons a as ih => exact ih _

theorem runTests_append (E : Set (Finset V)) (as bs : List (Step S p q)) :
    runTests E (as++bs) = runTests (runTests E as) bs := by
  induction as generalizing E with
  | nil => rfl
  | cons a as ih => exact ih _

theorem runAdmissible_append (L : Set V) (as bs : List (Step S p q))
    (ha : RunAdmissible L as) (hb : RunAdmissible (runLabels L as) bs) :
    RunAdmissible L (as++bs) := by
  induction as generalizing L with
  | nil => exact hb
  | cons a as ih => exact ⟨ha.1,ih _ ha.2 hb⟩

theorem runLabels_members (L : Set V) (as : List (Step S p q)) :
    runLabels L as = L ∪ {x | ∃ a ∈ as, x ∈ a.block.vertices} := by
  induction as generalizing L with
  | nil => simp [runLabels]
  | cons a as ih =>
    change runLabels (L ∪ a.block.vertices) as = _
    rw [ih]
    ext x
    simp only [mem_union,mem_ofPred_eq,List.mem_cons]
    aesop

theorem runTests_members (E : Set (Finset V)) (as : List (Step S p q)) :
    runTests E as = E ∪ {x | ∃ a ∈ as, x ∈ a.block.tests} := by
  induction as generalizing E with
  | nil => simp [runTests]
  | cons a as ih =>
    change runTests (E ∪ a.block.tests) as = _
    rw [ih]
    ext x
    simp only [mem_union,mem_ofPred_eq,List.mem_cons]
    aesop

/-- A sequence of blocks whose endpoints follow an ordered path is
    admissible for the leading overlap induction. -/
theorem ofFn_admissible {k : ℕ} (a : Fin k → Step S p q) (v : Fin (k+1) → V)
    (hv : ∀ i, (a i).root = v i.castSucc)
    (hv' : ∀ i, v i.succ ∈ (a i).block.roots)
    (L : Set V) (hL : v 0 ∈ L) : RunAdmissible L (List.ofFn a) := by
  induction k generalizing L with
  | zero => trivial
  | succ k ih =>
    rw [List.ofFn_succ]
    constructor
    · rw [hv]
      exact hL
    · apply ih (fun i => a i.succ) (fun i => v i.succ)
      · intro i
        exact hv i.succ
      · intro i
        exact hv' i.succ
      · exact Or.inr (Or.inl (hv' 0))


omit [Finite V] in
theorem roots_from_vertices (B C : Block S p q) (h : B.vertices=C.vertices) :
    B.roots=C.roots := by
  have hh (B : Block S p q) : B.roots = B.vertices ∩ S := by
    ext x
    constructor
    · intro h
      exact ⟨Or.inl h,B.roots_type h⟩
    · rintro ⟨(h|h),hs⟩
      · exact h
      · exact False.elim (Set.disjoint_left.mp B.interior_type h hs)
  rw [hh B,hh C,h]

omit [Finite V] in
theorem interiors_from_vertices (B C : Block S p q) (h : B.vertices=C.vertices) :
    B.interior=C.interior := by
  have hh (B : Block S p q) : B.interior = B.vertices \ S := by
    ext x
    constructor
    · intro h
      exact ⟨Or.inr h,fun hs => Set.disjoint_left.mp B.interior_type h hs⟩
    · rintro ⟨(h|h),hs⟩
      · exact False.elim (hs (B.roots_type h))
      · exact h
  rw [hh B,hh C,h]

section Actual

variable {K : Type*} (size : K → ℕ) (T : ∀ h, Template (size h))
variable {k N A : ℕ}

abbrev actualBlock (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) := mappedBlock size T q f i
def actualState (q : Fin k→K) (f : Labellings size q N A 1) : Fin (k+1) ↪ Pool N A :=
  (stateMap f.1).trans ((Function.Embedding.inl).trans Function.Embedding.inr)

theorem actualBlock_roots (q : Fin k→K) (f : Labellings size q N A 1) (i : Fin k) :
    (actualBlock size T q f i).roots={actualState size q f i.castSucc,actualState size q f i.succ} := by
  unfold actualBlock
  rw [mappedBlock_roots]
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

def actualStep (q : Fin k→K) (f : Labellings size q N A 1) (i : Fin k) :
    Step (poolStates N A) (poolPole N A false) (poolPole N A true) :=
  ⟨actualBlock size T q f i,actualState size q f i.castSucc,
    by rw [actualBlock_roots]; exact Or.inl rfl⟩

def actualRun (q : Fin k → K) (f : Labellings size q N A 1) :
    List (Step (poolStates N A) (poolPole N A false) (poolPole N A true)) :=
  List.ofFn (actualStep size T q f)

def fixedRoot (N A : ℕ) : Pool N A := Sum.inr (Sum.inl (Sum.inl ()))

theorem actualRun_admissible (q : Fin k → K) (f : Labellings size q N A 1) :
    RunAdmissible {fixedRoot N A} (actualRun size T q f) := by
  apply ofFn_admissible _ (actualState size q f)
  · intro i
    rfl
  · intro i
    change _ ∈ (actualBlock size T q f i).roots
    rw [actualBlock_roots]
    exact Or.inr rfl
  · rfl

theorem actualRun_tests (q : Fin k → K) (f : Labellings size q N A 1) :
    runTests ∅ (actualRun size T q f) =
      ↑(candidateTests size (T) q f) := by
  rw [runTests_members]
  ext e
  simp only [empty_union,mem_ofPred_eq,actualRun,List.mem_ofFn',Set.mem_range,
    candidateTests,Finset.coe_biUnion,mem_iUnion,Finset.coe_univ,Set.mem_univ]
  constructor
  · rintro ⟨a,⟨i,rfl⟩,he⟩
    exact ⟨i,trivial,by simpa only [actualStep,mappedBlock_tests] using he⟩
  · rintro ⟨i,_,he⟩
    exact ⟨actualStep size T q f i,⟨i,rfl⟩,by simpa only [actualStep,mappedBlock_tests] using he⟩

/-- Appending a second actual path from the same fixed root is still a
    valid run against the entire first-path union. -/
theorem actualPair_admissible (q q' : Fin k → K)
    (f : Labellings size q N A 1) (f' : Labellings size q' N A 1) :
    RunAdmissible {fixedRoot N A} (actualRun size T q f ++ actualRun size T q' f') :=
  runAdmissible_append _ _ _ (actualRun_admissible size T q f)
    (runAdmissible_mono _ _ (runLabels_subset _ _) _ (actualRun_admissible size T q' f'))

/-- Walk constructed from actual state slots inside the decomposed
    forest, with its full ordered support recorded. -/
theorem actualPath_in_forest (q : Fin k → K) (f : Labellings size q N A 1)
    {J : Type*} (C : J → Block (poolStates N A) (poolPole N A false) (poolPole N A true))
    (hm : ∀ i, ∃ j, (actualBlock size T q f i).vertices = (C j).vertices ∧
      (actualBlock size T q f i).tests = (C j).tests) :
    ∃ p : (StateGraph C).Walk (fixedRoot N A) (actualState size q f (Fin.last k)),
      p.IsPath ∧ p.length = k ∧
        ∀ i : Fin (k+1), p.getVert i.val = actualState size q f i := by
  classical
  have hadj (i : Fin k) : (StateGraph C).Adj (actualState size q f i.castSucc)
      (actualState size q f i.succ) := by
    obtain ⟨j,hv,hg⟩ := hm i
    have hR : (actualBlock size T q f i).roots = (C j).roots := by
      ext x
      have h1 : x ∈ (actualBlock size T q f i).roots ↔ x ∈ (actualBlock size T q f i).vertices ∧ x ∈ poolStates N A := by
        constructor
        · intro h
          exact ⟨Or.inl h,(actualBlock size T q f i).roots_type h⟩
        · rintro ⟨(h|h),hs⟩
          · exact h
          · exact False.elim (Set.disjoint_left.mp (actualBlock size T q f i).interior_type h hs)
      have h2 : x ∈ (C j).roots ↔ x ∈ (C j).vertices ∧ x ∈ poolStates N A := by
        constructor
        · intro h
          exact ⟨Or.inl h,(C j).roots_type h⟩
        · rintro ⟨(h|h),hs⟩
          · exact h
          · exact False.elim (Set.disjoint_left.mp (C j).interior_type h hs)
      rw [h1,h2,hv]
    refine ⟨(actualState size q f).injective.ne (by intro h; have hh := congrArg Fin.val h; change i.val=i.val+1 at hh; omega),j,?_⟩
    rw [← hR,actualBlock_roots]
    exact ⟨Or.inl rfl,Or.inr rfl⟩
  let L := List.ofFn (actualState size q f)
  have hne : L ≠ [] := by simp [L]
  have hchain : L.IsChain (StateGraph C).Adj := by
    dsimp [L]
    rw [List.isChain_ofFn]
    intro i hi
    exact hadj ⟨i,by omega⟩
  let p := SimpleGraph.Walk.ofSupport L hne hchain
  have hs : p.support = L := SimpleGraph.Walk.support_ofSupport _ _
  have hstart : L.head hne = fixedRoot N A := by
    change (List.ofFn (actualState size q f)).head hne = _
    rw [List.head_ofFn]
    rfl
  have hend : L.getLast hne = actualState size q f (Fin.last k) := by
    change (List.ofFn (actualState size q f)).getLast hne = _
    rw [List.getLast_ofFn_succ]
  let p' := p.copy hstart hend
  have hs' : p'.support = L := by simpa [p'] using hs
  have hl : p'.length = k := by
    have hh := congrArg List.length hs'
    simp [L] at hh
    omega
  refine ⟨p',?_ ,hl,?_⟩
  · apply (p'.isPath_def).mpr
    rw [hs']
    exact List.nodup_ofFn_ofInjective (actualState size q f).injective
  · intro i
    rw [p'.getVert_eq_support_getElem (by omega)]
    simp only [hs',L,List.getElem_ofFn]


/-- The full zero-deficit pair of actual labelled paths has precisely a
    common ordered prefix of state slots and of whole witness blocks;
    all other witness interiors are disjoint. No higher-overlap
    compensation is assumed. -/
theorem actual_leading_pair (q q' : Fin k → K)
    (f : Labellings size q N A 1) (f' : Labellings size q' N A 1)
    (hzero : exponent {fixedRoot N A}
      (runLabels {fixedRoot N A} (actualRun size T q f ++ actualRun size T q' f'))
      (runTests ∅ (actualRun size T q f ++ actualRun size T q' f')) = 0) :
    ∃ t ≤ k,
      (∀ i j : Fin (k+1),
        actualState size q f i = actualState size q' f' j ↔ i.val=j.val ∧ i.val≤t) ∧
      (∀ i j : Fin k,
        ((actualBlock size T q f i).vertices = (actualBlock size T q' f' j).vertices ∧
         (actualBlock size T q f i).tests = (actualBlock size T q' f' j).tests) ↔ i.val=j.val ∧ i.val<t) ∧
      (∀ i j : Fin k, ¬(i.val=j.val ∧ i.val<t) →
        Disjoint (actualBlock size T q f i).interior (actualBlock size T q' f' j).interior) := by
  classical
  let R := ({fixedRoot N A} : Set (Pool N A))
  let as := actualRun size T q f ++ actualRun size T q' f'
  have hRS : R ⊆ poolStates N A := by
    rintro x rfl
    exact ⟨Sum.inl (),rfl⟩
  obtain ⟨l,C,hd,hF,hs,hi,hl,ht⟩ := leading_run_from_roots R hRS as
    (actualPair_admissible size T q q' f f') hzero
  have hm (i : Fin k) : ∃ j, (actualBlock size T q f i).vertices = (C j).vertices ∧
      (actualBlock size T q f i).tests = (C j).tests :=
    (runBlock_matches_unique R hRS as C hd hi hl ht (actualStep size T q f i)
      (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)))).exists
  have hm' (i : Fin k) : ∃ j, (actualBlock size T q' f' i).vertices = (C j).vertices ∧
      (actualBlock size T q' f' i).tests = (C j).tests :=
    (runBlock_matches_unique R hRS as C hd hi hl ht (actualStep size T q' f' i)
      (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))).exists
  obtain ⟨p,hp,hpl,hpi⟩ := actualPath_in_forest size T q f C hm
  obtain ⟨p',hp',hp'l,hpi'⟩ := actualPath_in_forest size T q' f' C hm'
  obtain ⟨t,ht0,hstate,hedge⟩ := LeadingPrefixes.shared_prefix_edges (StateGraph C) hF p p' hp hp'
  have ht' : t≤k := by simpa [hpl,hp'l] using ht0
  have hstate' (i j : Fin (k+1)) :
      actualState size q f i = actualState size q' f' j ↔ i.val=j.val ∧ i.val≤t := by
    rw [← hpi i,← hpi' j]
    exact hstate i.val j.val (by omega) (by omega)
  have hedge' (i j : Fin k) :
      s(actualState size q f i.castSucc,actualState size q f i.succ) =
        s(actualState size q' f' j.castSucc,actualState size q' f' j.succ) ↔
        i.val=j.val ∧ i.val<t := by
    rw [← hpi i.castSucc,← hpi i.succ,← hpi' j.castSucc,← hpi' j.succ]
    exact hedge i.val j.val (by omega) (by omega)
  have hroots (i j : Fin k) :
      (actualBlock size T q f i).roots = (actualBlock size T q' f' j).roots ↔
        i.val=j.val ∧ i.val<t := by
    rw [actualBlock_roots,actualBlock_roots,← hedge',Sym2.eq_iff]
    -- Both unordered pairs have distinct endpoints by injective state labels.
    constructor
    · intro h
      have h1 : actualState size q f i.castSucc ∈
          ({actualState size q' f' j.castSucc, actualState size q' f' j.succ} : Set (Pool N A)) := by
        rw [← h]
        exact Or.inl rfl
      have h2 : actualState size q f i.succ ∈
          ({actualState size q' f' j.castSucc, actualState size q' f' j.succ} : Set (Pool N A)) := by
        rw [← h]
        exact Or.inr rfl
      have hne : actualState size q f i.castSucc ≠ actualState size q f i.succ :=
        (actualState size q f).injective.ne (by intro h; have hh:=congrArg Fin.val h; change i.val=i.val+1 at hh; omega)
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · exact False.elim (hne (h1.trans h2.symm))
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
      · exact False.elim (hne (h1.trans h2.symm))
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · rw [h1,h2]
      · rw [h1,h2]
        ext x
        exact or_comm
  refine ⟨t,ht',hstate',?_,?_⟩
  · intro i j
    constructor
    · intro h
      exact (hroots i j).mp (roots_from_vertices _ _ h.1)
    · intro h
      obtain ⟨a,ha,hga⟩ := hm i
      obtain ⟨b,hb,hgb⟩ := hm' j
      have he : (C a).roots=(C b).roots := (roots_from_vertices _ _ ha).symm.trans
        (((hroots i j).mpr h).trans (roots_from_vertices _ _ hb))
      have hab := hi he
      subst b
      exact ⟨ha.trans hb.symm,hga.trans hgb.symm⟩
  · intro i j h
    obtain ⟨a,ha,hga⟩ := hm i
    obtain ⟨b,hb,hgb⟩ := hm' j
    have hab : a≠b := by
      intro he
      subst b
      exact h ((hroots i j).mp (roots_from_vertices _ _ (ha.trans hb.symm)))
    rw [interiors_from_vertices _ _ ha,interiors_from_vertices _ _ hb]
    exact hd hab

end Actual

end RandomThresholds.LMActualLeadingPairs
