import RandomThresholds.LMRootHitMoments
import RandomThresholds.RootRelabel

open Finset Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.LMRootRelabel
open LMActualPaths LMWitnessCounting UpperPathMoments RootProductMoments LMRootHitMoments
open RootRelabel (rootStateEquiv pairStateEquiv avoidEmbedding avoidEquiv avoidEmbedding_apply excluded)

variable {K : Type*} [Fintype K] (size : K → ℕ) (T : ∀ h, Template (size h))

abbrev FullPool (m A : ℕ) := Bool ⊕ (Fin (m+1) ⊕ Fin A)

def rootPoolEquiv {m A : ℕ} (r : Fin (m+1)) : Pool (m+1) A ≃ FullPool m A :=
  Equiv.sumCongr (Equiv.refl Bool) (Equiv.sumCongr (rootStateEquiv r) (Equiv.refl _))

def rootTests {k m A : ℕ} (r : Fin (m+1)) (f : Candidates size k (m+1) A) :
    Finset (Finset (FullPool m A)) :=
  (pathTests size T f).image (Finset.image (rootPoolEquiv r))

def rootCount {k m A : ℕ} (r : Fin (m+1)) (ω : Set (Finset (FullPool m A))) : ℝ :=
  pathCount (rootTests size T (k:=k) r) ω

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

theorem root_second_moment {k m A : ℕ} (r : Fin (m+1)) (p : unitInterval) :
    (∫ ω, rootCount size T (k:=k) (A:=A) r ω ^ 2
      ∂(setBernoulli Set.univ p)) =
    (∫ ω, pathCount (pathTests size T (k:=k) (N:=m+1) (A:=A)) ω ^ 2
      ∂(setBernoulli Set.univ p)) := by
  simp_rw [pow_two,rootCount]; unfold rootTests
  exact cross_moment_image ⟨Finset.image (rootPoolEquiv r),Finset.image_injective (rootPoolEquiv r).injective⟩ p _ _

def intoComplement {m : ℕ} {j : Fin (m+1)} (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) :
    Fin m ↪ Fin (m+1) := e.toEmbedding.trans (Function.Embedding.subtype _)

def avoidingCandidates {k m A : ℕ} {j : Fin (m+1)} (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) :
    Candidates size k (m+1) A ≃ {f : Candidates size k (m+2) A // j ∉ usedStates size f} where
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
    rcases f with ⟨q,st,a⟩
    dsimp only
    congr 2
    apply Function.Embedding.ext
    intro i
    exact e.symm_apply_apply (st i)
  right_inv f := by
    rcases f with ⟨⟨q,st,a⟩,hf⟩
    apply Subtype.ext
    dsimp only
    congr 2
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val (e.apply_symm_apply _)

def poolEmbedding {m A : ℕ} (e : Fin m ↪ Fin (m+1)) :
    Pool (m+1) A ↪ Pool (m+2) A :=
  (Function.Embedding.refl Bool).sumMap (((Function.Embedding.refl Unit).sumMap e).sumMap (Function.Embedding.refl _))

omit [Fintype K] in
theorem blockMap_relabel {k m A : ℕ} {j : Fin (m+1)}
    (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) (f : Candidates size k (m+1) A)
    (i : Fin k) (x : Role (size (f.1 i))) :
    blockMap size f.1 ((avoidingCandidates size e f).val.2) i x =
      poolEmbedding (intoComplement e) (blockMap size f.1 f.2 i x) := by
  rcases x with b|(j|j)
  · rfl
  · have hh (l : Fin (k+1)) : stateMap (N:=m+2) (f.2.1.trans (intoComplement e)) l =
        ((Function.Embedding.refl Unit).sumMap (intoComplement e)) (stateMap f.2.1 l) := by
      induction l using Fin.cases <;> rfl
    change Sum.inr (Sum.inl (stateMap (N:=m+2) (f.2.1.trans (intoComplement e)) ⟨i.val+j.val,by omega⟩))=_
    rw [hh]
    rfl
  · rfl

omit [Fintype K] in theorem pathTests_relabel {k m A : ℕ} {j : Fin (m+1)}
    (e : Fin m ≃ {i : Fin (m+1) // i ≠ j}) (f : Candidates size k (m+1) A) :
    pathTests size T (avoidingCandidates size e f).val =
      (pathTests size T f).image (Finset.image (poolEmbedding (intoComplement e))) := by
  classical
  unfold pathTests candidateTests
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro i _
  unfold blockTests
  simp only [Finset.map_eq_image]
  rw [Finset.image_image,← LMActualPairPatterns.image_map_comp]
  have he : blockMap size f.1 (avoidingCandidates size e f).val.2 i =
      poolEmbedding (intoComplement e) ∘ blockMap size f.1 f.2 i :=
    funext (blockMap_relabel size e f i)
  change (T (f.1 i)).tests.image (Finset.image (blockMap size f.1 (avoidingCandidates size e f).val.2 i)) = _
  rw [he]

open LMSplitMoment LMActualPairPatterns PatternMoments LMSplitPatterns

def pairPoolMap {m A : ℕ} (r s : Fin (m+2)) (h : r ≠ s) :
    SplitPool (m+1) A → FullPool (m+1) A
  | Sum.inl (Sum.inl b) => Sum.inl b
  | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl (pairStateEquiv r s h (Sum.inl b)))
  | Sum.inr ⟨.state,x⟩ => Sum.inr (Sum.inl (pairStateEquiv r s h (Sum.inr x)))
  | Sum.inr ⟨.interior,x⟩ => Sum.inr (Sum.inr x)

set_option linter.unusedTactic false in
theorem pairPoolMap_injective {m A : ℕ} (r s : Fin (m+2)) (h : r ≠ s) :
    Function.Injective (pairPoolMap (A:=A) r s h) := by
  rintro ((a|a)|⟨i,a⟩) ((b|b)|⟨j,b⟩) he
  all_goals try cases i
  all_goals try cases j
  all_goals simp only [pairPoolMap] at he
  all_goals try (cases he; rfl)
  all_goals first
    | have hh := (pairStateEquiv r s h).injective (Sum.inl.inj (Sum.inr.inj he)); cases hh <;> rfl
    | have hh := Sum.inr.inj he; cases hh
    | cases he

theorem pairPoolMap_agrees {m A : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (x : Pool (m+1) A) :
    rootPoolEquiv (if side then s else r) (poolEmbedding (intoComplement (avoidEquiv r s h side)) x) =
      pairPoolMap r s h (poolSide (m+1) A side x) := by
  rcases x with b|((u|j)|j)
  · rfl
  · have he : rootStateEquiv (if side then s else r) (Sum.inl ()) =
        pairStateEquiv r s h (Sum.inl side) := by cases side <;> simp
    exact congrArg (fun z => Sum.inr (Sum.inl z)) he
  · change Sum.inr (Sum.inl (rootStateEquiv (if side then s else r) (Sum.inr (avoidEmbedding r s h side j)))) =
        Sum.inr (Sum.inl (pairStateEquiv r s h (Sum.inr j)))
    exact congrArg (fun z => Sum.inr (Sum.inl z)) (avoidEmbedding_apply r s h side j)
  · rfl

omit [Fintype K] in theorem rootTests_avoid {k m A : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (f : Candidates size k (m+1) A) :
    rootTests size T (if side then s else r) (avoidingCandidates size (avoidEquiv r s h side) f).val =
      ((pathTests size T f).image (Finset.image (poolSide (m+1) A side))).image
        (Finset.image (pairPoolMap r s h)) := by
  unfold rootTests
  rw [pathTests_relabel,Finset.image_image,Finset.image_image,← LMActualPairPatterns.image_map_comp,← LMActualPairPatterns.image_map_comp]
  congr 2
  funext x
  exact pairPoolMap_agrees r s h side x

def rootHitCount {k m A : ℕ} (r : Fin (m+1)) (j : Fin m)
    (ω : Set (Finset (FullPool m A))) : ℝ :=
  pathCount (fun f : {f : Candidates size k (m+1) A // j ∈ usedStates size f} =>
    rootTests size T r f.val) ω

def rootAvoidCount {k m A : ℕ} (r : Fin (m+1)) (j : Fin m)
    (ω : Set (Finset (FullPool m A))) : ℝ :=
  pathCount (fun f : {f : Candidates size k (m+1) A // j ∉ usedStates size f} =>
    rootTests size T r f.val) ω

theorem rootCount_split {k m A : ℕ} (r : Fin (m+1)) (j : Fin m)
    (ω : Set (Finset (FullPool m A))) :
    rootCount size T (k:=k) r ω =
      rootHitCount size T (k:=k) r j ω + rootAvoidCount size T (k:=k) r j ω := by
  classical
  unfold rootCount rootHitCount rootAvoidCount pathCount
  exact (Fintype.sum_subtype_add_sum_subtype (fun f : Candidates size k (m+1) A => j ∈ usedStates size f)
    (fun f => (testEvent (rootTests size T r f)).indicator (1 : Set (Finset (FullPool m A)) → ℝ) ω)).symm

theorem rootHit_second_moment {k m A : ℕ} (r : Fin (m+1)) (j : Fin m) (p : unitInterval) :
    (∫ ω, rootHitCount size T (k:=k) (A:=A) r j ω ^ 2
      ∂(setBernoulli Set.univ p)) =
    (∫ ω, hitPathCount size T (k:=k) (N:=m+1) (A:=A) j ω ^ 2
      ∂(setBernoulli Set.univ p)) := by
  simp_rw [pow_two,rootHitCount,hitPathCount]
  unfold rootTests
  exact cross_moment_image ⟨Finset.image (rootPoolEquiv r),Finset.image_injective (rootPoolEquiv r).injective⟩ p _ _

theorem rootHit_second_moment_le {k m A : ℕ} (r : Fin (m+1)) (j : Fin m) (p : unitInterval) :
    (m : ℝ) * (∫ ω, rootHitCount size T (k:=k) (A:=A) r j ω ^ 2
      ∂(setBernoulli Set.univ p)) ≤
      k * (∫ ω, rootCount size T (k:=k) (A:=A) r ω ^ 2
        ∂(setBernoulli Set.univ p)) := by
  rw [rootHit_second_moment,root_second_moment]
  exact hit_second_moment_le size T (N:=m+1) p j

theorem rootAvoidCount_reindex {k m A : ℕ} (r s : Fin (m+2)) (h : r ≠ s) (side : Bool)
    (ω : Set (Finset (FullPool (m+1) A))) :
    rootAvoidCount size T (k:=k) (if side then s else r) (excluded r s h side) ω =
      pathCount (fun f : Candidates size k (m+1) A =>
        ((pathTests size T f).image (Finset.image (poolSide (m+1) A side))).image
          (Finset.image (pairPoolMap r s h))) ω := by
  classical
  unfold rootAvoidCount pathCount
  symm
  apply Fintype.sum_equiv (avoidingCandidates size (avoidEquiv r s h side))
  intro f
  dsimp only
  rw [rootTests_avoid]

def splitPathTests (side : Bool) {k N A : ℕ} (f : Candidates size k N A) :
    Finset (Finset (SplitPool N A)) :=
  splitCandidateTests size T side f.1 f.2

/-- Exact actual two-root product moment for paths whose free state
    labels avoid both prescribed roots, not a formal surrogate sum. -/
theorem split_cross_moment (k N A : ℕ) (p : unitInterval) :
    (∫ ω, pathCount (splitPathTests size T false (k:=k) (N:=N) (A:=A)) ω *
      pathCount (splitPathTests size T true (k:=k) (N:=N) (A:=A)) ω
      ∂(setBernoulli Set.univ p)) =
      splitMomentSum size T k N A p := by
  classical
  rw [cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _)]
  let C := Candidates size k N A
  let e : C × C ≃ Σ q : Fin k → K, Σ q' : Fin k → K,
      Labellings size q N A 1 × Labellings size q' N A 1 :=
    ⟨fun fg => ⟨fg.1.1,fg.2.1,fg.1.2,fg.2.2⟩,fun fg => ⟨⟨fg.1,fg.2.2.1⟩,⟨fg.2.1,fg.2.2.2⟩⟩,
      by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,by rintro ⟨_,_,_,_⟩; rfl⟩
  unfold splitMomentSum
  calc
    _ = ∑ fg : Σ q : Fin k → K, Σ q' : Fin k → K,
        Labellings size q N A 1 × Labellings size q' N A 1,
          (p : ℝ)^((splitCandidateTests size T false fg.1 fg.2.2.1) ∪
            (splitCandidateTests size T true fg.2.1 fg.2.2.2)).card :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_sigma' (fun q (fg : Σ q' : Fin k → K,
        Labellings size q N A 1 × Labellings size q' N A 1) =>
          (p : ℝ)^((splitCandidateTests size T false q fg.2.1) ∪
            (splitCandidateTests size T true fg.1 fg.2.2)).card)]
      apply sum_congr rfl
      intro q _
      exact Fintype.sum_sigma' (fun q' (fg : Labellings size q N A 1 ×
        Labellings size q' N A 1) =>
          (p : ℝ)^((splitCandidateTests size T false q fg.1) ∪
            (splitCandidateTests size T true q' fg.2)).card)


/-- The two avoid-counts in one shared random graph have exactly the
    split-root product moment; all relabellings are actual injection bijections. -/
theorem rootAvoid_cross_moment {k m A : ℕ} (r s : Fin (m+2)) (h : r ≠ s)
    (p : unitInterval) (BT : ∀ h, Template (size h)) :
    (∫ ω, rootAvoidCount size BT (k:=k) (A:=A) r
        (excluded r s h false) ω *
      rootAvoidCount size BT (k:=k) (A:=A) s
        (excluded r s h true) ω ∂(setBernoulli Set.univ p)) =
      splitMomentSum size BT k (m+1) A p := by
  have hr := rootAvoidCount_reindex size BT (k:=k) (A:=A) r s h false
  have hs := rootAvoidCount_reindex size BT (k:=k) (A:=A) r s h true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hr hs
  simp_rw [hr,hs]
  calc
    _ = (∫ ω, pathCount (splitPathTests size BT false (k:=k) (N:=m+1) (A:=A)) ω *
        pathCount (splitPathTests size BT true (k:=k) (N:=m+1) (A:=A)) ω
        ∂(setBernoulli Set.univ p)) :=
      cross_moment_image ⟨Finset.image (pairPoolMap r s h),Finset.image_injective (pairPoolMap_injective r s h)⟩ p _ _
    _ = _ := split_cross_moment size BT k (m+1) A p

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
theorem root_cross_moment_le {k m A : ℕ} (r s : Fin (m+2)) (h : r ≠ s)
    (p : unitInterval) (BT : ∀ h, Template (size h))
    (t : ℝ) (ht : 0<t) :
    (∫ ω, rootCount size BT (k:=k) (A:=A) r ω *
          rootCount size BT (k:=k) (A:=A) s ω
          ∂(setBernoulli Set.univ p)) ≤
      splitMomentSum size BT k (m+1) A p +
      (t * k / (m+1) + 1/t) *
        (∫ ω, pathCount (pathTests size BT (k:=k)
          (N:=m+2) (A:=A)) ω ^ 2 ∂(setBernoulli Set.univ p)) := by
  classical
  let Tp := BT
  let μ := setBernoulli (Set.univ : Set (Finset (FullPool (m+1) A))) p
  let R := rootCount size Tp (k:=k) (A:=A) r
  let S := rootCount size Tp (k:=k) (A:=A) s
  let Hr := rootHitCount size Tp (k:=k) (A:=A) r (excluded r s h false)
  let Hs := rootHitCount size Tp (k:=k) (A:=A) s (excluded r s h true)
  let Ar := rootAvoidCount size Tp (k:=k) (A:=A) r (excluded r s h false)
  let As := rootAvoidCount size Tp (k:=k) (A:=A) s (excluded r s h true)
  have hR : MemLp R 2 μ := pathCount_memLp _ _ _
  have hS : MemLp S 2 μ := pathCount_memLp _ _ _
  have hHr : MemLp Hr 2 μ := pathCount_memLp _ _ _
  have hHs : MemLp Hs 2 μ := pathCount_memLp _ _ _
  have hAr : MemLp Ar 2 μ := pathCount_memLp _ _ _
  have hAs : MemLp As 2 μ := pathCount_memLp _ _ _
  have hpoint (ω) : R ω * S ω ≤ Ar ω * As ω + Hr ω * S ω + Hs ω * R ω := by
    have h1 : R ω = Hr ω + Ar ω := rootCount_split size Tp r _ ω
    have h2 : S ω = Hs ω + As ω := rootCount_split size Tp s _ ω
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
  have ha : (∫ ω, Ar ω*As ω ∂μ) = splitMomentSum size BT k (m+1) A p :=
    rootAvoid_cross_moment size r s h p BT
  have hYr : (∫ ω, Hr ω*S ω ∂μ) ≤
      (t*(∫ ω, Hr ω^2 ∂μ) + (1/t)*(∫ ω, S ω^2 ∂μ))/2 :=
    young_pathCounts p _ _ t ht
  have hYs : (∫ ω, Hs ω*R ω ∂μ) ≤
      (t*(∫ ω, Hs ω^2 ∂μ) + (1/t)*(∫ ω, R ω^2 ∂μ))/2 :=
    young_pathCounts p _ _ t ht
  let M := ∫ ω, pathCount (pathTests size Tp (k:=k) (N:=m+2) (A:=A)) ω ^2
        ∂(setBernoulli Set.univ p)
  have hrM : (∫ ω, R ω^2 ∂μ)=M := root_second_moment size Tp r p
  have hsM : (∫ ω, S ω^2 ∂μ)=M := root_second_moment size Tp s p
  have hhr : (m+1 : ℝ)*(∫ ω, Hr ω^2 ∂μ) ≤ k*M := by
    have hh := rootHit_second_moment_le size Tp (k:=k) (A:=A) r (excluded r s h false) p
    change ((m+1 : ℕ):ℝ)*(∫ ω, Hr ω^2 ∂μ) ≤ k*(∫ ω, R ω^2 ∂μ) at hh
    simpa [hrM] using hh
  have hhs : (m+1 : ℝ)*(∫ ω, Hs ω^2 ∂μ) ≤ k*M := by
    have hh := rootHit_second_moment_le size Tp (k:=k) (A:=A) s (excluded r s h true) p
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
  
end RandomThresholds.LMRootRelabel
