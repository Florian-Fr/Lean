import RandomThresholds.RootHitMoments

open Finset Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators
noncomputable section

namespace RandomThresholds.RootRelabel
open ActualWitnessPaths WitnessCounting UpperPathMoments RootProductMoments RootHitMoments

variable {K : Type*} [Fintype K] (typ : K → DiskType) (T : ∀ h, Template (typ h))

def stateEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (_|i); rfl; simp
  right_inv := by intro i; induction i using Fin.cases <;> simp [*]

def rootStateEquiv {m : ℕ} (r : Fin (m+1)) : Unit ⊕ Fin m ≃ Fin (m+1) :=
  (stateEquiv m).trans (Equiv.swap 0 r)

@[simp] theorem rootStateEquiv_root {m : ℕ} (r : Fin (m+1)) :
    rootStateEquiv r (Sum.inl ()) = r := by simp [rootStateEquiv,stateEquiv]

abbrev FullPool (m A B D : ℕ) := Fin (m+1) ⊕ (Fin A ⊕ (Fin B ⊕ Fin D))

def rootPoolEquiv {m A B D : ℕ} (r : Fin (m+1)) : Pool (m+1) A B D ≃ FullPool m A B D :=
  Equiv.sumCongr (rootStateEquiv r) (Equiv.refl _)

def rootTests {k m A B D : ℕ} (r : Fin (m+1)) (f : Candidates typ k (m+1) A B D) :
    Finset (Sym2 (FullPool m A B D)) :=
  (pathTests typ T f).image (Sym2.map (rootPoolEquiv r))

def rootCount {k m A B D : ℕ} (r : Fin (m+1)) (ω : Set (Sym2 (FullPool m A B D))) : ℝ :=
  pathCount (rootTests typ T (k:=k) r) ω

theorem cross_moment_image {ι κ X Y : Type*} [DecidableEq ι] [DecidableEq κ]
    [Finite ι] [Finite κ] [Fintype X] [Fintype Y] (e : ι ↪ κ)
    (p : unitInterval) (F : X → Finset ι) (G : Y → Finset ι) :
    (∫ ω, pathCount (fun x => (F x).image e) ω * pathCount (fun y => (G y).image e) ω
      ∂(setBernoulli Set.univ p)) =
    (∫ ω, pathCount F ω * pathCount G ω ∂(setBernoulli Set.univ p)) := by
  rw [cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _),
    cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _)]
  apply sum_congr rfl
  intro fg _
  rw [← Finset.image_union,Finset.card_image_of_injective _ e.injective]

theorem root_second_moment {k m A B D : ℕ} (r : Fin (m+1)) (p : unitInterval) :
    (∫ ω, rootCount typ T (k:=k) (A:=A) (B:=B) (D:=D) r ω ^ 2
      ∂(setBernoulli Set.univ p)) =
    (∫ ω, pathCount (pathTests typ T (k:=k) (N:=m+1) (A:=A) (B:=B) (D:=D)) ω ^ 2
      ∂(setBernoulli Set.univ p)) := by
  simp_rw [pow_two,rootCount]; unfold rootTests
  exact cross_moment_image ⟨Sym2.map (rootPoolEquiv r),Sym2.map.injective (rootPoolEquiv r).injective⟩ p _ _

def otherIndex {m : ℕ} (r s : Fin (m+1)) (h : r ≠ s) : Fin m :=
  match he : (rootStateEquiv r).symm s with
  | Sum.inl u => False.elim (h (by
      have hh := congrArg (rootStateEquiv r) he
      simpa [rootStateEquiv_root,Subsingleton.elim u ()] using hh.symm))
  | Sum.inr i => i

theorem otherIndex_eq {m : ℕ} (r s : Fin (m+1)) (h : r ≠ s) :
    rootStateEquiv r (Sum.inr (otherIndex r s h)) = s := by
  unfold otherIndex
  split
  · rename_i u he
    have hh := congrArg (rootStateEquiv r) he
    exact (h (by simpa [Subsingleton.elim u ()] using hh.symm)).elim
  · rename_i i he
    exact ((rootStateEquiv r).symm_apply_eq.mp he).symm

def freeEmbedding {m : ℕ} (j : Fin (m+1)) : Fin m ↪ Fin (m+1) :=
  ⟨fun i => rootStateEquiv j (Sum.inr i),fun _i _i' h =>
    Sum.inr.inj ((rootStateEquiv j).injective h)⟩

theorem freeEmbedding_ne {m : ℕ} (j : Fin (m+1)) (i : Fin m) :
    freeEmbedding j i ≠ j := by
  intro h
  have hh : rootStateEquiv j (Sum.inr i) = rootStateEquiv j (Sum.inl ()) := by rw [rootStateEquiv_root]; exact h
  have hh' := (rootStateEquiv j).injective hh; cases hh'

def freeEquiv {m : ℕ} (j : Fin (m+1)) : Fin m ≃ {i : Fin (m+1) // i ≠ j} :=
  Equiv.ofBijective (fun i => ⟨freeEmbedding j i,freeEmbedding_ne j i⟩) (by
    constructor
    · intro x y h
      exact (freeEmbedding j).injective (congrArg Subtype.val h)
    · intro i
      cases h : (rootStateEquiv j).symm i.val with
      | inl u =>
        have hh := congrArg (rootStateEquiv j) h
        exact (i.property (by simpa [Subsingleton.elim u ()] using hh)).elim
      | inr x =>
        exact ⟨x,Subtype.ext (((rootStateEquiv j).symm_apply_eq.mp h).symm)⟩)

def pairStateEquiv {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) :
    Bool ⊕ Fin m ≃ Fin (m+2) :=
  (Equiv.sumCongr (show Bool ≃ Unit ⊕ Unit from
    ⟨fun b => if b then Sum.inr () else Sum.inl (),
     Sum.elim (fun _ => false) (fun _ => true),
     by intro b; cases b <;> rfl,by rintro (_|_) <;> rfl⟩) (Equiv.refl _)).trans
    ((Equiv.sumAssoc Unit Unit (Fin m)).trans
      ((Equiv.sumCongr (Equiv.refl _) (rootStateEquiv (otherIndex r s h))).trans
        (rootStateEquiv r)))

@[simp] theorem pairStateEquiv_false {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) :
    pairStateEquiv r s h (Sum.inl false) = r := by
  change rootStateEquiv r (Sum.inl ()) = r
  simp

@[simp] theorem pairStateEquiv_true {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) :
    pairStateEquiv r s h (Sum.inl true) = s := by
  change rootStateEquiv r (Sum.inr (rootStateEquiv (otherIndex r s h) (Sum.inl ()))) = s
  rw [rootStateEquiv_root,otherIndex_eq]

theorem avoid_exists {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool) (i : Fin m) :
    ∃ j : Fin (m+1), rootStateEquiv (if side then s else r) (Sum.inr j) =
      pairStateEquiv r s h (Sum.inr i) := by
  let u := if side then s else r
  let E := pairStateEquiv r s h
  cases he : (rootStateEquiv u).symm (E (Sum.inr i)) with
  | inl x =>
    have hh := congrArg (rootStateEquiv u) he
    have hu : E (Sum.inl side) = u := by cases side <;> simp [E,u]
    have hf : Sum.inr i = Sum.inl side := E.injective (by simp [Subsingleton.elim x (),← hu] at hh)
    cases hf
  | inr j => exact ⟨j,((rootStateEquiv u).symm_apply_eq.mp he).symm⟩

def avoidEmbedding {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool) :
    Fin m ↪ Fin (m+1) :=
  ⟨fun i => (avoid_exists r s h side i).choose,by
    intro i j hij
    apply Sum.inr.inj ((pairStateEquiv r s h).injective _)
    rw [← (avoid_exists r s h side i).choose_spec,← (avoid_exists r s h side j).choose_spec]
    exact congrArg (fun a => rootStateEquiv (if side then s else r) (Sum.inr a)) hij⟩

theorem avoidEmbedding_apply {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (i : Fin m) :
    rootStateEquiv (if side then s else r) (Sum.inr (avoidEmbedding r s h side i)) =
      pairStateEquiv r s h (Sum.inr i) :=
  (avoid_exists r s h side i).choose_spec

theorem avoidEmbedding_ne {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (i : Fin m) :
    avoidEmbedding r s h side i ≠ otherIndex (if side then s else r) (if side then r else s)
      (by cases side <;> simp [h,h.symm]) := by
  intro he
  have hh := avoidEmbedding_apply r s h side i
  rw [he,otherIndex_eq] at hh
  have he' : pairStateEquiv r s h (Sum.inl (!side)) = (if side then r else s) := by
    cases side <;> simp
  have hf := (pairStateEquiv r s h).injective (hh.symm.trans he'.symm)
  cases hf

def excluded {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool) : Fin (m+1) :=
  otherIndex (if side then s else r) (if side then r else s) (by cases side <;> simp [h,h.symm])

def avoidEquiv {m : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool) :
    Fin m ≃ {i : Fin (m+1) // i ≠ excluded r s h side} :=
  Equiv.ofBijective (fun i => ⟨avoidEmbedding r s h side i,avoidEmbedding_ne r s h side i⟩) (by
    have hinj : Function.Injective (fun i => (⟨avoidEmbedding r s h side i,
      avoidEmbedding_ne r s h side i⟩ : {i : Fin (m+1) // i ≠ excluded r s h side})) :=
      fun x y he => (avoidEmbedding r s h side).injective (congrArg Subtype.val he)
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨hinj,?_⟩
    rw [Fintype.card_congr (freeEquiv (excluded r s h side)).symm])

def intoComplement {m : ℕ} {j : Fin (m+1)} (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) :
    Fin m ↪ Fin (m+1) := e.toEmbedding.trans (Function.Embedding.subtype _)

def avoidingCandidates {k m A B D : ℕ} {j : Fin (m+1)} (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) :
    Candidates typ k (m+1) A B D ≃ {f : Candidates typ k (m+2) A B D // j ∉ usedStates typ f} where
  toFun f := ⟨⟨f.1,f.2.1.trans (intoComplement e),f.2.2⟩,by
    intro hj
    rcases Finset.mem_map.mp hj with ⟨i,_,hi⟩
    exact (e (f.2.1 i)).property hi⟩
  invFun f := ⟨f.val.1,
    (⟨fun i => ⟨f.val.2.1 i,by
      intro hi
      exact f.property (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)⟩,
      fun i i' hi => f.val.2.1.injective (congrArg Subtype.val hi)⟩ : Fin k ↪ {i : Fin (m+1) // i ≠ j}).trans e.symm.toEmbedding,
    f.val.2.2⟩
  left_inv f := by
    rcases f with ⟨q,st,a,b,d⟩
    dsimp only
    congr 2
    apply Function.Embedding.ext
    intro i
    exact e.symm_apply_apply (st i)
  right_inv f := by
    rcases f with ⟨⟨q,st,a,b,d⟩,hf⟩
    apply Subtype.ext
    dsimp only
    congr 2
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val (e.apply_symm_apply _)

def poolEmbedding {m A B D : ℕ} (e : Fin m ↪ Fin (m+1)) :
    Pool (m+1) A B D ↪ Pool (m+2) A B D :=
  ((Function.Embedding.refl Unit).sumMap e).sumMap (Function.Embedding.refl _)

omit [Fintype K] in
theorem blockMap_relabel {k m A B D : ℕ} {j : Fin (m+1)}
    (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) (f : Candidates typ k (m+1) A B D)
    (i : Fin k) (x : Role (typ (f.1 i))) :
    blockMap typ f.1 ((avoidingCandidates typ e f).val.2) i x =
      poolEmbedding (intoComplement e) (blockMap typ f.1 f.2 i x) := by
  cases x with
  | inl x =>
    change Sum.inl (stateMap (N:=m+2) (f.2.1.trans (intoComplement e)) ⟨i.val+x.val,by omega⟩) = _
    have hh (l : Fin (k+1)) : stateMap (N:=m+2) (f.2.1.trans (intoComplement e)) l =
        ((Function.Embedding.refl Unit).sumMap (intoComplement e)) (stateMap f.2.1 l) := by
      induction l using Fin.cases <;> rfl
    exact congrArg Sum.inl (hh _)
  | inr x =>
    rcases x with x|x
    · rfl
    · rcases x with x|x <;> rfl

omit [Fintype K] in theorem pathTests_relabel {k m A B D : ℕ} {j : Fin (m+1)}
    (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) (f : Candidates typ k (m+1) A B D) :
    pathTests typ T (avoidingCandidates typ e f).val =
      (pathTests typ T f).image (Sym2.map (poolEmbedding (intoComplement e))) := by
  classical
  unfold pathTests candidateTests
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro i _
  unfold blockTests
  rw [Finset.image_image,← Sym2.map_comp]
  have he : blockMap typ f.1 (avoidingCandidates typ e f).val.2 i =
      poolEmbedding (intoComplement e) ∘ blockMap typ f.1 f.2 i :=
    funext (blockMap_relabel typ e f i)
  change (T (f.1 i)).edges.image (Sym2.map (blockMap typ f.1 (avoidingCandidates typ e f).val.2 i)) = _
  rw [he]

open SplitRootMoments ActualPairPatterns PatternMoments

def pairPoolMap {m A B D : ℕ} (r s : Fin (m+2)) (h : r ≠ s) :
    SplitPool (m+1) A B D → FullPool (m+1) A B D
  | Sum.inl b => Sum.inl (pairStateEquiv r s h (Sum.inl b))
  | Sum.inr ⟨.state,x⟩ => Sum.inl (pairStateEquiv r s h (Sum.inr x))
  | Sum.inr ⟨.a,x⟩ => Sum.inr (Sum.inl x)
  | Sum.inr ⟨.b,x⟩ => Sum.inr (Sum.inr (Sum.inl x))
  | Sum.inr ⟨.d,x⟩ => Sum.inr (Sum.inr (Sum.inr x))

theorem pairPoolMap_injective {m A B D : ℕ} (r s : Fin (m+2)) (h : r ≠ s) :
    Function.Injective (pairPoolMap (A:=A) (B:=B) (D:=D) r s h) := by
  rintro (x|⟨i,x⟩) (y|⟨j,y⟩)
  · intro he
    have hh := (pairStateEquiv r s h).injective (Sum.inl.inj he)
    cases hh; rfl
  · cases j <;> intro he
    · have hh := (pairStateEquiv r s h).injective (Sum.inl.inj he)
      cases hh
    all_goals cases he
  · cases i <;> intro he
    · have hh := (pairStateEquiv r s h).injective (Sum.inl.inj he)
      cases hh
    all_goals cases he
  · cases i <;> cases j <;> intro he
    · have hh := (pairStateEquiv r s h).injective (Sum.inl.inj he)
      cases hh; rfl
    all_goals first | cases he; rfl | cases he

theorem pairPoolMap_agrees {m A B D : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (x : Pool (m+1) A B D) :
    rootPoolEquiv (if side then s else r) (poolEmbedding (intoComplement (avoidEquiv r s h side)) x) =
      pairPoolMap r s h (poolSide (m+1) A B D side x) := by
  rcases x with (x|x)|x
  · have he : rootStateEquiv (if side then s else r) (Sum.inl ()) =
        pairStateEquiv r s h (Sum.inl side) := by cases side <;> simp
    exact congrArg Sum.inl he
  · change Sum.inl (rootStateEquiv (if side then s else r) (Sum.inr (avoidEmbedding r s h side x))) =
        Sum.inl (pairStateEquiv r s h (Sum.inr x))
    exact congrArg Sum.inl (avoidEmbedding_apply r s h side x)
  · rcases x with x|(x|x) <;> rfl

omit [Fintype K] in theorem rootTests_avoid {k m A B D : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (f : Candidates typ k (m+1) A B D) :
    rootTests typ T (if side then s else r) (avoidingCandidates typ (avoidEquiv r s h side) f).val =
      ((pathTests typ T f).image (Sym2.map (poolSide (m+1) A B D side))).image
        (Sym2.map (pairPoolMap r s h)) := by
  unfold rootTests
  rw [pathTests_relabel,Finset.image_image,Finset.image_image,← Sym2.map_comp,← Sym2.map_comp]
  congr 2
  funext x
  exact pairPoolMap_agrees r s h side x

def rootHitCount {k m A B D : ℕ} (r : Fin (m+1)) (j : Fin m)
    (ω : Set (Sym2 (FullPool m A B D))) : ℝ :=
  pathCount (fun f : {f : Candidates typ k (m+1) A B D // j ∈ usedStates typ f} =>
    rootTests typ T r f.val) ω

def rootAvoidCount {k m A B D : ℕ} (r : Fin (m+1)) (j : Fin m)
    (ω : Set (Sym2 (FullPool m A B D))) : ℝ :=
  pathCount (fun f : {f : Candidates typ k (m+1) A B D // j ∉ usedStates typ f} =>
    rootTests typ T r f.val) ω

theorem rootCount_split {k m A B D : ℕ} (r : Fin (m+1)) (j : Fin m)
    (ω : Set (Sym2 (FullPool m A B D))) :
    rootCount typ T (k:=k) r ω =
      rootHitCount typ T (k:=k) r j ω + rootAvoidCount typ T (k:=k) r j ω := by
  classical
  unfold rootCount rootHitCount rootAvoidCount pathCount
  exact (Fintype.sum_subtype_add_sum_subtype (fun f : Candidates typ k (m+1) A B D => j ∈ usedStates typ f)
    (fun f => (testEvent (rootTests typ T r f)).indicator (1 : Set (Sym2 (FullPool m A B D)) → ℝ) ω)).symm

theorem rootHit_second_moment {k m A B D : ℕ} (r : Fin (m+1)) (j : Fin m) (p : unitInterval) :
    (∫ ω, rootHitCount typ T (k:=k) (A:=A) (B:=B) (D:=D) r j ω ^ 2
      ∂(setBernoulli Set.univ p)) =
    (∫ ω, hitPathCount typ T (k:=k) (N:=m+1) (A:=A) (B:=B) (D:=D) j ω ^ 2
      ∂(setBernoulli Set.univ p)) := by
  simp_rw [pow_two,rootHitCount,hitPathCount]
  unfold rootTests
  exact cross_moment_image ⟨Sym2.map (rootPoolEquiv r),Sym2.map.injective (rootPoolEquiv r).injective⟩ p _ _

theorem rootHit_second_moment_le {k m A B D : ℕ} (r : Fin (m+1)) (j : Fin m) (p : unitInterval) :
    (m : ℝ) * (∫ ω, rootHitCount typ T (k:=k) (A:=A) (B:=B) (D:=D) r j ω ^ 2
      ∂(setBernoulli Set.univ p)) ≤
      k * (∫ ω, rootCount typ T (k:=k) (A:=A) (B:=B) (D:=D) r ω ^ 2
        ∂(setBernoulli Set.univ p)) := by
  rw [rootHit_second_moment,root_second_moment]
  exact hit_second_moment_le typ T (N:=m+1) p j

theorem rootAvoidCount_reindex {k m A B D : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (ω : Set (Sym2 (FullPool (m+1) A B D))) :
    rootAvoidCount typ T (k:=k) (if side then s else r) (excluded r s h side) ω =
      pathCount (fun f : Candidates typ k (m+1) A B D =>
        ((pathTests typ T f).image (Sym2.map (poolSide (m+1) A B D side))).image
          (Sym2.map (pairPoolMap r s h))) ω := by
  classical
  unfold rootAvoidCount pathCount
  symm
  apply Fintype.sum_equiv (avoidingCandidates typ (avoidEquiv r s h side))
  intro f
  dsimp only
  rw [rootTests_avoid]

/-- The two avoid-counts in one shared random graph have exactly the
    split-root product moment; all relabellings are actual injection bijections. -/
theorem rootAvoid_cross_moment {k m A B D : ℕ} (r s : Fin (m+2)) (h : r ≠ s)
    (p : unitInterval) (BT : ∀ h, WitnessTransport.BalancedTemplate (typ h)) :
    (∫ ω, rootAvoidCount typ (fun h => (BT h).toTemplate) (k:=k) (A:=A) (B:=B) (D:=D) r
        (excluded r s h false) ω *
      rootAvoidCount typ (fun h => (BT h).toTemplate) (k:=k) (A:=A) (B:=B) (D:=D) s
        (excluded r s h true) ω ∂(setBernoulli Set.univ p)) =
      splitMomentSum typ BT k (m+1) A B D p := by
  have hr := rootAvoidCount_reindex typ (fun h => (BT h).toTemplate) (k:=k) (A:=A) (B:=B) (D:=D) r s h false
  have hs := rootAvoidCount_reindex typ (fun h => (BT h).toTemplate) (k:=k) (A:=A) (B:=B) (D:=D) r s h true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hr hs
  simp_rw [hr,hs]
  calc
    _ = (∫ ω, pathCount (splitPathTests typ BT false (k:=k) (N:=m+1) (A:=A) (B:=B) (D:=D)) ω *
        pathCount (splitPathTests typ BT true (k:=k) (N:=m+1) (A:=A) (B:=B) (D:=D)) ω
        ∂(setBernoulli Set.univ p)) :=
      cross_moment_image ⟨Sym2.map (pairPoolMap r s h),Sym2.map.injective (pairPoolMap_injective r s h)⟩ p _ _
    _ = _ := split_cross_moment typ BT k (m+1) A B D p

section ProductBound
variable {ι X Y : Type*} [DecidableEq ι] [Finite ι] [Fintype X] [Fintype Y]

omit [DecidableEq ι] in theorem young_pathCounts (p : unitInterval) (F : X → Finset ι) (G : Y → Finset ι)
    (t : ℝ) (ht : 0<t) :
    (∫ ω, pathCount F ω * pathCount G ω ∂(setBernoulli Set.univ p)) ≤
      (t * (∫ ω, pathCount F ω ^2 ∂(setBernoulli Set.univ p)) +
       (1/t) * (∫ ω, pathCount G ω ^2 ∂(setBernoulli Set.univ p))) / 2 := by
  let μ := setBernoulli (Set.univ : Set ι) p
  have hF := pathCount_memLp Set.univ p F
  have hG := pathCount_memLp Set.univ p G
  have hmul : Integrable (fun ω => pathCount F ω * pathCount G ω) μ :=
    hF.integrable_mul hG
  have hsF := hF.integrable_sq
  have hsG := hG.integrable_sq
  have hpoint (ω : Set ι) :
      pathCount F ω * pathCount G ω ≤
        (t * pathCount F ω ^ 2 + (1/t) * pathCount G ω ^ 2) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (mul_le_mul_iff_right₀ ht).1
    have he := sq_nonneg (t * pathCount F ω - pathCount G ω)
    field_simp
    nlinarith
  have h := integral_mono hmul ((hsF.const_mul t).add (hsG.const_mul (1/t)) |>.div_const 2) hpoint
  rw [integral_div] at h
  change (∫ ω, pathCount F ω * pathCount G ω ∂(setBernoulli Set.univ p)) ≤ (∫ ω, t * pathCount F ω ^ 2 + (1/t) * pathCount G ω ^ 2 ∂(setBernoulli Set.univ p)) / 2 at h
  rw [integral_add (hsF.const_mul t) (hsG.const_mul (1/t)),
    integral_const_mul,integral_const_mul] at h
  exact h

end ProductBound

/-- Uniform product bound for every pair of distinct roots in the same
    actual graph: exact truncated moment plus the exchangeable hit error. -/
theorem root_cross_moment_le {k m A B D : ℕ} (r s : Fin (m+2)) (h : r ≠ s)
    (p : unitInterval) (BT : ∀ h, WitnessTransport.BalancedTemplate (typ h))
    (t : ℝ) (ht : 0<t) :
    (∫ ω, rootCount typ (fun h => (BT h).toTemplate) (k:=k) (A:=A) (B:=B) (D:=D) r ω *
          rootCount typ (fun h => (BT h).toTemplate) (k:=k) (A:=A) (B:=B) (D:=D) s ω
          ∂(setBernoulli Set.univ p)) ≤
      splitMomentSum typ BT k (m+1) A B D p +
      (t * k / (m+1) + 1/t) *
        (∫ ω, pathCount (pathTests typ (fun h => (BT h).toTemplate) (k:=k)
          (N:=m+2) (A:=A) (B:=B) (D:=D)) ω ^ 2 ∂(setBernoulli Set.univ p)) := by
  classical
  let Tp := fun h => (BT h).toTemplate
  let μ := setBernoulli (Set.univ : Set (Sym2 (FullPool (m+1) A B D))) p
  let R := rootCount typ Tp (k:=k) (A:=A) (B:=B) (D:=D) r
  let S := rootCount typ Tp (k:=k) (A:=A) (B:=B) (D:=D) s
  let Hr := rootHitCount typ Tp (k:=k) (A:=A) (B:=B) (D:=D) r (excluded r s h false)
  let Hs := rootHitCount typ Tp (k:=k) (A:=A) (B:=B) (D:=D) s (excluded r s h true)
  let Ar := rootAvoidCount typ Tp (k:=k) (A:=A) (B:=B) (D:=D) r (excluded r s h false)
  let As := rootAvoidCount typ Tp (k:=k) (A:=A) (B:=B) (D:=D) s (excluded r s h true)
  have hR : MemLp R 2 μ := pathCount_memLp _ _ _
  have hS : MemLp S 2 μ := pathCount_memLp _ _ _
  have hHr : MemLp Hr 2 μ := pathCount_memLp _ _ _
  have hHs : MemLp Hs 2 μ := pathCount_memLp _ _ _
  have hAr : MemLp Ar 2 μ := pathCount_memLp _ _ _
  have hAs : MemLp As 2 μ := pathCount_memLp _ _ _
  have hpoint (ω) : R ω * S ω ≤ Ar ω * As ω + Hr ω * S ω + Hs ω * R ω := by
    have h1 : R ω = Hr ω + Ar ω := rootCount_split typ Tp r _ ω
    have h2 : S ω = Hs ω + As ω := rootCount_split typ Tp s _ ω
    rw [h1,h2]
    have h3 : 0≤Hr ω := pathCount_nonneg _ _
    have h4 : 0≤Hs ω := pathCount_nonneg _ _
    nlinarith [mul_nonneg h3 h4]
  have hIR : Integrable (fun ω => R ω*S ω) μ := hR.integrable_mul hS
  have hIA : Integrable (fun ω => Ar ω*As ω) μ := hAr.integrable_mul hAs
  have hIHr : Integrable (fun ω => Hr ω*S ω) μ := hHr.integrable_mul hS
  have hIHs : Integrable (fun ω => Hs ω*R ω) μ := hHs.integrable_mul hR
  have h0 := integral_mono hIR ((hIA.add hIHr).add hIHs) hpoint
  simp only [Pi.add_apply] at h0
  have hIAA : Integrable (fun ω => Ar ω*As ω+Hr ω*S ω) μ := hIA.add hIHr
  rw [integral_add hIAA hIHs,integral_add hIA hIHr] at h0
  have ha : (∫ ω, Ar ω*As ω ∂μ) = splitMomentSum typ BT k (m+1) A B D p :=
    rootAvoid_cross_moment typ r s h p BT
  have hYr : (∫ ω, Hr ω*S ω ∂μ) ≤
      (t*(∫ ω, Hr ω^2 ∂μ) + (1/t)*(∫ ω, S ω^2 ∂μ))/2 :=
    young_pathCounts p _ _ t ht
  have hYs : (∫ ω, Hs ω*R ω ∂μ) ≤
      (t*(∫ ω, Hs ω^2 ∂μ) + (1/t)*(∫ ω, R ω^2 ∂μ))/2 :=
    young_pathCounts p _ _ t ht
  let M := ∫ ω, pathCount (pathTests typ Tp (k:=k) (N:=m+2) (A:=A) (B:=B) (D:=D)) ω ^2
        ∂(setBernoulli Set.univ p)
  have hrM : (∫ ω, R ω^2 ∂μ)=M := root_second_moment typ Tp r p
  have hsM : (∫ ω, S ω^2 ∂μ)=M := root_second_moment typ Tp s p
  have hhr : (m+1 : ℝ)*(∫ ω, Hr ω^2 ∂μ) ≤ k*M := by
    have hh := rootHit_second_moment_le typ Tp (k:=k) (A:=A) (B:=B) (D:=D) r (excluded r s h false) p
    change ((m+1 : ℕ):ℝ)*(∫ ω, Hr ω^2 ∂μ) ≤ k*(∫ ω, R ω^2 ∂μ) at hh
    simpa [hrM] using hh
  have hhs : (m+1 : ℝ)*(∫ ω, Hs ω^2 ∂μ) ≤ k*M := by
    have hh := rootHit_second_moment_le typ Tp (k:=k) (A:=A) (B:=B) (D:=D) s (excluded r s h true) p
    change ((m+1 : ℕ):ℝ)*(∫ ω, Hs ω^2 ∂μ) ≤ k*(∫ ω, S ω^2 ∂μ) at hh
    simpa [hsM] using hh
  have hm : 0 < (m+1 : ℝ) := by positivity
  have hrr : (∫ ω, Hr ω^2 ∂μ) ≤ k*M/(m+1) := (le_div_iff₀ hm).2 (by rwa [mul_comm])
  have hss : (∫ ω, Hs ω^2 ∂μ) ≤ k*M/(m+1) := (le_div_iff₀ hm).2 (by rwa [mul_comm])
  rw [ha] at h0
  rw [hrM] at hYs
  rw [hsM] at hYr
  change (∫ ω, R ω*S ω ∂μ) ≤ _ + (t * k / (m+1) + 1/t) * M
  have heq : (t * k / (m+1) + 1/t) * M = t * (k*M/(m+1)) + (1/t)*M := by ring
  rw [heq]
  linarith [mul_le_mul_of_nonneg_left hrr ht.le,mul_le_mul_of_nonneg_left hss ht.le]
  
end RandomThresholds.RootRelabel
