import RandomThresholds.RootProductMoments

open Finset Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators
noncomputable section

namespace RandomThresholds.RootHitMoments
open ActualWitnessPaths WitnessCounting UpperPathMoments RootProductMoments

variable {K : Type*} [Fintype K] (typ : K → DiskType) (T : ∀ h, Template (typ h))
variable {k N A B D : ℕ}

def usedStates (f : Candidates typ k N A B D) : Finset (Fin (N-1)) :=
  Finset.univ.map f.2.1

omit [Fintype K] in theorem usedStates_card (f : Candidates typ k N A B D) :
    (usedStates typ f).card = k := by simp [usedStates]

def hitPathCount (j : Fin (N-1)) (ω : Set (Sym2 (Pool N A B D))) : ℝ :=
  pathCount (fun f : {f : Candidates typ k N A B D // j ∈ usedStates typ f} =>
    pathTests typ T f.val) ω

def avoidPathCount (j : Fin (N-1)) (ω : Set (Sym2 (Pool N A B D))) : ℝ :=
  pathCount (fun f : {f : Candidates typ k N A B D // j ∉ usedStates typ f} =>
    pathTests typ T f.val) ω

theorem pathCount_split (j : Fin (N-1)) (ω : Set (Sym2 (Pool N A B D))) :
    pathCount (pathTests typ T (k:=k) (N:=N) (A:=A) (B:=B) (D:=D)) ω =
      hitPathCount typ T (k:=k) j ω + avoidPathCount typ T (k:=k) j ω := by
  classical
  unfold hitPathCount avoidPathCount pathCount
  exact (Fintype.sum_subtype_add_sum_subtype (fun f : Candidates typ k N A B D => j ∈ usedStates typ f)
    (fun f => (testEvent (pathTests typ T f)).indicator (1 : Set (Sym2 (Pool N A B D)) → ℝ) ω)).symm

def permuteCandidate (e : Equiv.Perm (Fin (N-1))) : Candidates typ k N A B D ≃ Candidates typ k N A B D where
  toFun f := ⟨f.1,f.2.1.trans e.toEmbedding,f.2.2⟩
  invFun f := ⟨f.1,f.2.1.trans e.symm.toEmbedding,f.2.2⟩
  left_inv f := by
    rcases f with ⟨q,s,a,b,d⟩
    have hs : (s.trans e.toEmbedding).trans e.symm.toEmbedding = s := by
      apply Function.Embedding.ext
      intro i
      exact e.symm_apply_apply (s i)
    change (⟨q,(s.trans e.toEmbedding).trans e.symm.toEmbedding,a,b,d⟩ : Candidates typ k N A B D) =
      ⟨q,s,a,b,d⟩
    rw [hs]
  right_inv f := by
    rcases f with ⟨q,s,a,b,d⟩
    have hs : (s.trans e.symm.toEmbedding).trans e.toEmbedding = s := by
      apply Function.Embedding.ext
      intro i
      exact e.apply_symm_apply (s i)
    change (⟨q,(s.trans e.symm.toEmbedding).trans e.toEmbedding,a,b,d⟩ : Candidates typ k N A B D) =
      ⟨q,s,a,b,d⟩
    rw [hs]

def permutePool (e : Equiv.Perm (Fin (N-1))) : Equiv.Perm (Pool N A B D) :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.refl Unit) e) (Equiv.refl _)

omit [Fintype K] in
/-- Free state-label permutation leaves the underlying witness tests
    unchanged up to the corresponding actual graph-edge permutation. -/
theorem blockMap_permute (e : Equiv.Perm (Fin (N-1))) (f : Candidates typ k N A B D)
    (i : Fin k) (x : Role (typ (f.1 i))) :
    blockMap typ f.1 ((permuteCandidate typ e f).2) i x =
      permutePool (N:=N) (A:=A) (B:=B) (D:=D) e (blockMap typ f.1 f.2 i x) := by
  cases x with
  | inl x =>
    change Sum.inl (stateMap (f.2.1.trans e.toEmbedding) ⟨i.val+x.val,by omega⟩) =
        Sum.inl ((Equiv.sumCongr (Equiv.refl Unit) e) (stateMap f.2.1 ⟨i.val+x.val,by omega⟩))
    apply congrArg Sum.inl
    have hh (j : Fin (k+1)) : stateMap (f.2.1.trans e.toEmbedding) j =
        (Equiv.sumCongr (Equiv.refl Unit) e) (stateMap f.2.1 j) := by
      induction j using Fin.cases <;> rfl
    exact hh _
  | inr x =>
    rcases x with x|x
    · rfl
    · rcases x with x|x <;> rfl

omit [Fintype K] in theorem pathTests_permute (e : Equiv.Perm (Fin (N-1))) (f : Candidates typ k N A B D) :
    pathTests typ T (permuteCandidate typ e f) =
      (pathTests typ T f).image (Sym2.map (permutePool (N:=N) (A:=A) (B:=B) (D:=D) e)) := by
  classical
  unfold pathTests candidateTests
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro i _
  unfold blockTests
  rw [Finset.image_image,← Sym2.map_comp]
  have he : blockMap typ f.1 (permuteCandidate typ e f).2 i =
      permutePool (N:=N) (A:=A) (B:=B) (D:=D) e ∘ blockMap typ f.1 f.2 i :=
    funext (blockMap_permute typ e f i)
  change (T (f.1 i)).edges.image (Sym2.map (blockMap typ f.1 (permuteCandidate typ e f).2 i)) = _
  rw [he]

omit [Fintype K] in theorem usedStates_permute (e : Equiv.Perm (Fin (N-1))) (f : Candidates typ k N A B D)
    (j : Fin (N-1)) :
    e j ∈ usedStates typ (permuteCandidate typ e f) ↔ j ∈ usedStates typ f := by
  unfold usedStates
  simp only [Finset.mem_map,Finset.mem_univ,true_and]
  change (∃ i, e (f.2.1 i)=e j) ↔ ∃ i, f.2.1 i=j
  simp only [e.injective.eq_iff]

omit [Fintype K] in
/-- Pair moment weights are invariant under any permutation of the free
    state pool: the sets of distinct tested graph edges have equal cardinality. -/
theorem pair_weight_permute (e : Equiv.Perm (Fin (N-1))) (f g : Candidates typ k N A B D)
    (p : ℝ) :
    p^((pathTests typ T (permuteCandidate typ e f) ∪ pathTests typ T (permuteCandidate typ e g)).card) =
      p^((pathTests typ T f ∪ pathTests typ T g).card) := by
  classical
  simp_rw [pathTests_permute typ T e]
  rw [← Finset.image_union,Finset.card_image_of_injective _ (Sym2.map.injective (permutePool e).injective)]

def hitPairWeight (p : ℝ) (j : Fin (N-1)) : ℝ :=
  ∑ fg : Candidates typ k N A B D × Candidates typ k N A B D,
    if j ∈ usedStates typ fg.1 ∧ j ∈ usedStates typ fg.2 then
      p^((pathTests typ T fg.1 ∪ pathTests typ T fg.2).card) else 0

theorem hitPairWeight_permute (p : ℝ) (e : Equiv.Perm (Fin (N-1))) (j : Fin (N-1)) :
    hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) (e j) = hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) j := by
  unfold hitPairWeight
  let E := Equiv.prodCongr (permuteCandidate typ e (k:=k) (A:=A) (B:=B) (D:=D))
    (permuteCandidate typ e (k:=k) (A:=A) (B:=B) (D:=D))
  symm
  apply Fintype.sum_equiv E
  intro fg
  change (if j ∈ usedStates typ fg.1 ∧ j ∈ usedStates typ fg.2 then _ else 0) =
    (if e j ∈ usedStates typ (permuteCandidate typ e fg.1) ∧
      e j ∈ usedStates typ (permuteCandidate typ e fg.2) then _ else 0)
  by_cases h : j ∈ usedStates typ fg.1 ∧ j ∈ usedStates typ fg.2
  · have h' : e j ∈ usedStates typ (permuteCandidate typ e fg.1) ∧ e j ∈ usedStates typ (permuteCandidate typ e fg.2) := ⟨(usedStates_permute typ e fg.1 j).mpr h.1,(usedStates_permute typ e fg.2 j).mpr h.2⟩
    rw [ite_eq_left h,ite_eq_left h']
    exact (pair_weight_permute typ T e fg.1 fg.2 p).symm
  · have h' : ¬(e j ∈ usedStates typ (permuteCandidate typ e fg.1) ∧
        e j ∈ usedStates typ (permuteCandidate typ e fg.2)) := fun hh =>
          h ⟨(usedStates_permute typ e fg.1 j).mp hh.1,(usedStates_permute typ e fg.2 j).mp hh.2⟩
    rw [ite_eq_right h,ite_eq_right h']

/-- Exchangeability gives the same exact hit-pair weight at every
    free state label. -/
theorem hitPairWeight_constant (p : ℝ) (i j : Fin (N-1)) :
    hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) i = hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) j := by
  have h := hitPairWeight_permute typ T p (k:=k) (A:=A) (B:=B) (D:=D) (Equiv.swap i j) i
  simpa only [Equiv.swap_apply_left] using h.symm

/-- The total weight of squared path counts hitting one label is at
    most k times the full second-moment sum. -/
theorem hitPairWeight_total_le (p : ℝ) (hp : 0≤p) :
    (∑ j : Fin (N-1), hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) j) ≤
      (k : ℝ) * ∑ fg : Candidates typ k N A B D × Candidates typ k N A B D,
        p^((pathTests typ T fg.1 ∪ pathTests typ T fg.2).card) := by
  classical
  unfold hitPairWeight
  rw [Finset.sum_comm,mul_sum]
  apply sum_le_sum
  intro fg _
  rw [← Finset.sum_filter]
  have hsub : (Finset.univ.filter fun j : Fin (N-1) =>
      j ∈ usedStates typ fg.1 ∧ j ∈ usedStates typ fg.2) ⊆ usedStates typ fg.1 :=
    fun j hj => (mem_filter.mp hj).2.1
  have hcard := Finset.card_le_card hsub
  rw [usedStates_card] at hcard
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hp _)

/-- The actual hit-pair weight at any one of N−1 free labels is at most
    k/(N−1) times the full second-moment weight. -/
theorem hitPairWeight_le (p : ℝ) (hp : 0≤p) (j : Fin (N-1)) :
    (N-1 : ℕ) * hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) j ≤
      (k : ℝ) * ∑ fg : Candidates typ k N A B D × Candidates typ k N A B D,
        p^((pathTests typ T fg.1 ∪ pathTests typ T fg.2).card) := by
  have h := hitPairWeight_total_le typ T p hp (k:=k) (N:=N) (A:=A) (B:=B) (D:=D)
  have he : (∑ i : Fin (N-1), hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) i) =
      (N-1 : ℕ) * hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) j := by
    calc
      _ = ∑ _i : Fin (N-1), hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) j :=
        sum_congr rfl fun i _ => hitPairWeight_constant typ T p i j
      _ = _ := by simp [nsmul_eq_mul]
  exact he ▸ h


/-- The finite hit-pair weight is exactly the genuine Bernoulli second
    moment of the path count hitting a specified free label. -/
theorem hit_second_moment (p : unitInterval) (j : Fin (N-1)) :
    (∫ ω, hitPathCount typ T (k:=k) (A:=A) (B:=B) (D:=D) j ω ^ 2
      ∂(setBernoulli Set.univ p)) = hitPairWeight typ T p (k:=k) (A:=A) (B:=B) (D:=D) j := by
  classical
  simp_rw [pow_two,hitPathCount]
  rw [cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _)]
  let C := Candidates typ k N A B D
  let e : {f : C // j ∈ usedStates typ f} × {f : C // j ∈ usedStates typ f} ≃
      {fg : C × C // j ∈ usedStates typ fg.1 ∧ j ∈ usedStates typ fg.2} :=
    ⟨fun fg => ⟨⟨fg.1.val,fg.2.val⟩,fg.1.property,fg.2.property⟩,
      fun fg => ⟨⟨fg.val.1,fg.property.1⟩,⟨fg.val.2,fg.property.2⟩⟩,
      by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl,by rintro ⟨⟨_,_⟩,_,_⟩; rfl⟩
  unfold hitPairWeight
  calc
    _ = ∑ fg : {fg : C × C // j ∈ usedStates typ fg.1 ∧ j ∈ usedStates typ fg.2},
      (p : ℝ)^((pathTests typ T fg.val.1 ∪ pathTests typ T fg.val.2).card) :=
        Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

theorem hit_second_moment_le (p : unitInterval) (j : Fin (N-1)) :
    (N-1 : ℕ) * (∫ ω, hitPathCount typ T (k:=k) (A:=A) (B:=B) (D:=D) j ω ^ 2
      ∂(setBernoulli Set.univ p)) ≤
      (k : ℝ) * (∫ ω, pathCount (pathTests typ T (k:=k) (N:=N) (A:=A) (B:=B) (D:=D)) ω ^ 2
      ∂(setBernoulli Set.univ p)) := by
  classical
  rw [hit_second_moment]
  simp_rw [pow_two]
  rw [cross_moment Set.univ p _ _ (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _)]
  exact hitPairWeight_le typ T p p.property.1 j

end RandomThresholds.RootHitMoments
