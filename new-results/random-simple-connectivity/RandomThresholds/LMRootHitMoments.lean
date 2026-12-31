import RandomThresholds.LMSplitMoment
import RandomThresholds.RootProductMoments

open Finset Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.LMRootHitMoments
open LMActualPaths LMWitnessCounting UpperPathMoments RootProductMoments

variable {K : Type*} [Fintype K] (size : K → ℕ) (T : ∀ h, Template (size h))
variable {k N A : ℕ}

def usedStates (f : Candidates size k N A) : Finset (Fin (N-1)) :=
  Finset.univ.map f.2.1

omit [Fintype K] in theorem usedStates_card (f : Candidates size k N A) :
    (usedStates size f).card = k := by simp [usedStates]

def hitPathCount (j : Fin (N-1)) (ω : Set (Finset (Pool N A))) : ℝ :=
  pathCount (fun f : {f : Candidates size k N A // j ∈ usedStates size f} =>
    pathTests size T f.val) ω

def avoidPathCount (j : Fin (N-1)) (ω : Set (Finset (Pool N A))) : ℝ :=
  pathCount (fun f : {f : Candidates size k N A // j ∉ usedStates size f} =>
    pathTests size T f.val) ω

theorem pathCount_split (j : Fin (N-1)) (ω : Set (Finset (Pool N A))) :
    pathCount (pathTests size T (k:=k) (N:=N) (A:=A)) ω =
      hitPathCount size T (k:=k) j ω + avoidPathCount size T (k:=k) j ω := by
  classical
  unfold hitPathCount avoidPathCount pathCount
  exact (Fintype.sum_subtype_add_sum_subtype (fun f : Candidates size k N A => j ∈ usedStates size f)
    (fun f => (testEvent (pathTests size T f)).indicator (1 : Set (Finset (Pool N A)) → ℝ) ω)).symm

def permuteCandidate (e : Equiv.Perm (Fin (N-1))) : Candidates size k N A ≃ Candidates size k N A where
  toFun f := ⟨f.1,f.2.1.trans e.toEmbedding,f.2.2⟩
  invFun f := ⟨f.1,f.2.1.trans e.symm.toEmbedding,f.2.2⟩
  left_inv f := by
    rcases f with ⟨q,s,a⟩
    have hs : (s.trans e.toEmbedding).trans e.symm.toEmbedding = s := by
      apply Function.Embedding.ext
      intro i
      exact e.symm_apply_apply (s i)
    change (⟨q,(s.trans e.toEmbedding).trans e.symm.toEmbedding,a⟩ : Candidates size k N A) =
      ⟨q,s,a⟩
    rw [hs]
  right_inv f := by
    rcases f with ⟨q,s,a⟩
    have hs : (s.trans e.symm.toEmbedding).trans e.toEmbedding = s := by
      apply Function.Embedding.ext
      intro i
      exact e.apply_symm_apply (s i)
    change (⟨q,(s.trans e.symm.toEmbedding).trans e.toEmbedding,a⟩ : Candidates size k N A) =
      ⟨q,s,a⟩
    rw [hs]

def permutePool (e : Equiv.Perm (Fin (N-1))) : Equiv.Perm (Pool N A) :=
  Equiv.sumCongr (Equiv.refl Bool) (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl Unit) e) (Equiv.refl _))

omit [Fintype K] in
/-- Free state-label permutation leaves the underlying witness tests
    unchanged up to the corresponding actual graph-edge permutation. -/
theorem blockMap_permute (e : Equiv.Perm (Fin (N-1))) (f : Candidates size k N A)
    (i : Fin k) (x : Role (size (f.1 i))) :
    blockMap size f.1 ((permuteCandidate size e f).2) i x =
      permutePool (N:=N) (A:=A) e (blockMap size f.1 f.2 i x) := by
  rcases x with b|(j|j)
  · rfl
  · have hh (j : Fin (k+1)) : stateMap (f.2.1.trans e.toEmbedding) j =
        (Equiv.sumCongr (Equiv.refl Unit) e) (stateMap f.2.1 j) := by
      induction j using Fin.cases <;> rfl
    change Sum.inr (Sum.inl (stateMap (f.2.1.trans e.toEmbedding) ⟨i.val+j.val,by omega⟩))=_
    rw [hh]
    rfl
  · rfl

omit [Fintype K] in theorem pathTests_permute (e : Equiv.Perm (Fin (N-1))) (f : Candidates size k N A) :
    pathTests size T (permuteCandidate size e f) =
      (pathTests size T f).image (Finset.image (permutePool (N:=N) (A:=A) e)) := by
  classical
  unfold pathTests candidateTests
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro i _
  unfold blockTests
  simp only [Finset.map_eq_image]
  rw [Finset.image_image,← LMActualPairPatterns.image_map_comp]
  have he : blockMap size f.1 (permuteCandidate size e f).2 i =
      permutePool (N:=N) (A:=A) e ∘ blockMap size f.1 f.2 i :=
    funext (blockMap_permute size e f i)
  change (T (f.1 i)).tests.image (Finset.image (blockMap size f.1 (permuteCandidate size e f).2 i)) = _
  rw [he]

omit [Fintype K] in theorem usedStates_permute (e : Equiv.Perm (Fin (N-1))) (f : Candidates size k N A)
    (j : Fin (N-1)) :
    e j ∈ usedStates size (permuteCandidate size e f) ↔ j ∈ usedStates size f := by
  unfold usedStates
  simp only [Finset.mem_map,Finset.mem_univ,true_and]
  change (∃ i, e (f.2.1 i)=e j) ↔ ∃ i, f.2.1 i=j
  simp only [e.injective.eq_iff]

omit [Fintype K] in
/-- Pair moment weights are invariant under any permutation of the free
    state pool: the sets of distinct tested graph edges have equal cardinality. -/
theorem pair_weight_permute (e : Equiv.Perm (Fin (N-1))) (f g : Candidates size k N A)
    (p : ℝ) :
    p^((pathTests size T (permuteCandidate size e f) ∪ pathTests size T (permuteCandidate size e g)).card) =
      p^((pathTests size T f ∪ pathTests size T g).card) := by
  classical
  simp_rw [pathTests_permute size T e]
  rw [← Finset.image_union,Finset.card_image_of_injective _ (Finset.image_injective (permutePool e).injective)]

def hitPairWeight (p : ℝ) (j : Fin (N-1)) : ℝ :=
  ∑ fg : Candidates size k N A × Candidates size k N A,
    if j ∈ usedStates size fg.1 ∧ j ∈ usedStates size fg.2 then
      p^((pathTests size T fg.1 ∪ pathTests size T fg.2).card) else 0

theorem hitPairWeight_permute (p : ℝ) (e : Equiv.Perm (Fin (N-1))) (j : Fin (N-1)) :
    hitPairWeight size T p (k:=k) (A:=A) (e j) = hitPairWeight size T p (k:=k) (A:=A) j := by
  unfold hitPairWeight
  let E := Equiv.prodCongr (permuteCandidate size e (k:=k) (A:=A))
    (permuteCandidate size e (k:=k) (A:=A))
  symm
  apply Fintype.sum_equiv E
  intro fg
  change (if j ∈ usedStates size fg.1 ∧ j ∈ usedStates size fg.2 then _ else 0) =
    (if e j ∈ usedStates size (permuteCandidate size e fg.1) ∧
      e j ∈ usedStates size (permuteCandidate size e fg.2) then _ else 0)
  by_cases h : j ∈ usedStates size fg.1 ∧ j ∈ usedStates size fg.2
  · have h' : e j ∈ usedStates size (permuteCandidate size e fg.1) ∧ e j ∈ usedStates size (permuteCandidate size e fg.2) := ⟨(usedStates_permute size e fg.1 j).mpr h.1,(usedStates_permute size e fg.2 j).mpr h.2⟩
    rw [ite_eq_left h,ite_eq_left h']
    exact (pair_weight_permute size T e fg.1 fg.2 p).symm
  · have h' : ¬(e j ∈ usedStates size (permuteCandidate size e fg.1) ∧
        e j ∈ usedStates size (permuteCandidate size e fg.2)) := fun hh =>
          h ⟨(usedStates_permute size e fg.1 j).mp hh.1,(usedStates_permute size e fg.2 j).mp hh.2⟩
    rw [ite_eq_right h,ite_eq_right h']

/-- Exchangeability gives the same exact hit-pair weight at every
    free state label. -/
theorem hitPairWeight_constant (p : ℝ) (i j : Fin (N-1)) :
    hitPairWeight size T p (k:=k) (A:=A) i = hitPairWeight size T p (k:=k) (A:=A) j := by
  have h := hitPairWeight_permute size T p (k:=k) (A:=A) (Equiv.swap i j) i
  simpa only [Equiv.swap_apply_left] using h.symm

/-- The total weight of squared path counts hitting one label is at
    most k times the full second-moment sum. -/
theorem hitPairWeight_total_le (p : ℝ) (hp : 0≤p) :
    (∑ j : Fin (N-1), hitPairWeight size T p (k:=k) (A:=A) j) ≤
      (k : ℝ) * ∑ fg : Candidates size k N A × Candidates size k N A,
        p^((pathTests size T fg.1 ∪ pathTests size T fg.2).card) := by
  classical
  unfold hitPairWeight
  rw [Finset.sum_comm,mul_sum]
  apply sum_le_sum
  intro fg _
  rw [← Finset.sum_filter]
  have hsub : (Finset.univ.filter fun j : Fin (N-1) =>
      j ∈ usedStates size fg.1 ∧ j ∈ usedStates size fg.2) ⊆ usedStates size fg.1 :=
    fun j hj => (mem_filter.mp hj).2.1
  have hcard := Finset.card_le_card hsub
  rw [usedStates_card] at hcard
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hp _)

/-- The actual hit-pair weight at any one of N−1 free labels is at most
    k/(N−1) times the full second-moment weight. -/
theorem hitPairWeight_le (p : ℝ) (hp : 0≤p) (j : Fin (N-1)) :
    (N-1 : ℕ) * hitPairWeight size T p (k:=k) (A:=A) j ≤
      (k : ℝ) * ∑ fg : Candidates size k N A × Candidates size k N A,
        p^((pathTests size T fg.1 ∪ pathTests size T fg.2).card) := by
  have h := hitPairWeight_total_le size T p hp (k:=k) (N:=N) (A:=A)
  have he : (∑ i : Fin (N-1), hitPairWeight size T p (k:=k) (A:=A) i) =
      (N-1 : ℕ) * hitPairWeight size T p (k:=k) (A:=A) j := by
    calc
      _ = ∑ _i : Fin (N-1), hitPairWeight size T p (k:=k) (A:=A) j :=
        sum_congr rfl fun i _ => hitPairWeight_constant size T p i j
      _ = _ := by simp [nsmul_eq_mul]
  exact he ▸ h


/-- The finite hit-pair weight is exactly the genuine Bernoulli second
    moment of the path count hitting a specified free label. -/
theorem hit_second_moment (p : unitInterval) (j : Fin (N-1)) :
    (∫ ω, hitPathCount size T (k:=k) (A:=A) j ω ^ 2
      ∂(setBernoulli Set.univ p)) = hitPairWeight size T p (k:=k) (A:=A) j := by
  classical
  simp_rw [pow_two,hitPathCount]
  rw [cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _)]
  let C := Candidates size k N A
  let e : {f : C // j ∈ usedStates size f} × {f : C // j ∈ usedStates size f} ≃
      {fg : C × C // j ∈ usedStates size fg.1 ∧ j ∈ usedStates size fg.2} :=
    ⟨fun fg => ⟨⟨fg.1.val,fg.2.val⟩,fg.1.property,fg.2.property⟩,
      fun fg => ⟨⟨fg.val.1,fg.property.1⟩,⟨fg.val.2,fg.property.2⟩⟩,
      by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,by rintro ⟨⟨_,_⟩,_,_⟩; rfl⟩
  unfold hitPairWeight
  calc
    _ = ∑ fg : {fg : C × C // j ∈ usedStates size fg.1 ∧ j ∈ usedStates size fg.2},
      (p : ℝ)^((pathTests size T fg.val.1 ∪ pathTests size T fg.val.2).card) :=
        Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

theorem hit_second_moment_le (p : unitInterval) (j : Fin (N-1)) :
    (N-1 : ℕ) * (∫ ω, hitPathCount size T (k:=k) (A:=A) j ω ^ 2
      ∂(setBernoulli Set.univ p)) ≤
      (k : ℝ) * (∫ ω, pathCount (pathTests size T (k:=k) (N:=N) (A:=A)) ω ^ 2
      ∂(setBernoulli Set.univ p)) := by
  classical
  rw [hit_second_moment]
  simp_rw [pow_two]
  rw [cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _)]
  exact hitPairWeight_le size T p p.property.1 j

end RandomThresholds.LMRootHitMoments
