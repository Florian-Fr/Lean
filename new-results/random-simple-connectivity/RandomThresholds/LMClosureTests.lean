import RandomThresholds.LMDependentChoice
import RandomThresholds.BlockLowerTail
import RandomThresholds.LMRootSupply
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMClosureTests

variable {n : ℕ}

/-- Independent triangle tests through a fixed edge, with distinct apexes. -/
def edgeTriangles (x y : Fin n) (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  C.image (fun z => {x,y,z})

theorem edgeTriangles_card (x y : Fin n) (C : Finset (Fin n))
    (_hxy : x≠y) (hx : x∉C) (hy : y∉C) :
    (edgeTriangles x y C).card=C.card := by
  unfold edgeTriangles
  apply card_image_of_injOn
  intro z hz w hw h
  have H : z ∈ ({x,y,w}:Finset (Fin n)) := by
    change ({x,y,z}:Finset (Fin n))=({x,y,w}:Finset (Fin n)) at h
    rw [← h]
    simp
  simp only [mem_insert,mem_singleton] at H
  exact H.resolve_left (fun e => hx (e ▸ hz)) |>.resolve_left (fun e => hy (e ▸ hz))

theorem edgeTriangles_valid (x y : Fin n) (C : Finset (Fin n))
    (hxy : x≠y) (hx : x∉C) (hy : y∉C) :
    ∀ t ∈ edgeTriangles x y C,t.card=3 := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  have hxz : x≠z := fun h => hx (h.symm ▸ hz)
  have hyz : y≠z := fun h => hy (h.symm ▸ hz)
  simp [hxy,hxz,hyz]

theorem lm_absence_exact (p : unitInterval) (T : Finset (Finset (Fin n)))
    (hT : ∀ t∈T,t.card=3) :
    (lmLaw n p).real {Y | ∀ t∈T,t∉Y} = (1-(p:ℝ))^T.card := by
  have h := real_signedTestEvent {s : Finset (Fin n) | s.card=3} p ∅ T
    (by simp) (fun t ht => hT t ht) (by simp)
  simpa [signedTestEvent,lmLaw,TopComb.Expansion.linialMeshulam] using h

theorem edgeTriangles_absence (p : unitInterval) (x y : Fin n) (C : Finset (Fin n))
    (hxy : x≠y) (hx : x∉C) (hy : y∉C) :
    (lmLaw n p).real {Y | ∀ z∈C,({x,y,z}:Finset (Fin n))∉Y}
      = (1-(p:ℝ))^C.card := by
  have hE : {Y : Set (Finset (Fin n)) | ∀ z∈C,({x,y,z}:Finset (Fin n))∉Y} =
      {Y | ∀ t∈edgeTriangles x y C,t∉Y} := by
    ext Y
    simp [edgeTriangles]
  rw [hE,lm_absence_exact _ _ (edgeTriangles_valid x y C hxy hx hy),
      edgeTriangles_card x y C hxy hx hy]

/-- Simultaneous failure bound for any previous-stage-selected family of
    distinct edges with many available apexes. No independence between
    different edge blocks is needed for this union bound. -/
theorem all_pairs_completion_fail (p : unitInterval) {I : Type*} (A : Finset I)
    (x y : I → Fin n) (C : I → Finset (Fin n)) (B : ℕ)
    (hxy : ∀ i∈A,x i≠y i) (hx : ∀ i∈A,x i∉C i) (hy : ∀ i∈A,y i∉C i)
    (hB : ∀ i∈A,B≤(C i).card) :
    (lmLaw n p).real (⋃ i∈A,{Y | ∀ z∈C i,({x i,y i,z}:Finset (Fin n))∉Y})
      ≤ (A.card:ℝ)*Real.exp (-(p:ℝ)*B) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ = ∑ i∈A,(1-(p:ℝ))^(C i).card := sum_congr rfl fun i hi =>
      edgeTriangles_absence p (x i) (y i) (C i) (hxy i hi) (hx i hi) (hy i hi)
    _ ≤ ∑ _i∈A,Real.exp (-(p:ℝ)*B) := by
      apply sum_le_sum
      intro i hi
      have hpow := pow_le_pow_of_le_one (by linarith [p.2.2] : 0≤1-(p:ℝ))
        (by linarith [p.2.1] : 1-(p:ℝ)≤1) (hB i hi)
      have he := pow_le_pow_left₀ (by linarith [p.2.2] : 0≤1-(p:ℝ))
        (by linarith [Real.add_one_le_exp (-(p:ℝ))] : 1-(p:ℝ)≤Real.exp (-(p:ℝ))) B
      rw [← Real.exp_nat_mul] at he
      rw [mul_comm] at he
      exact hpow.trans he
    _ = _ := by simp
/-- Distinct targets outside S have disjoint test blocks through one fixed
    outsider x and one seed in S. This is the source of independence for the
    stage that grows sqrt(n) known neighbors to a linear number. -/
theorem edgeTriangles_pairwiseDisjoint (x : Fin n) (S A : Finset (Fin n))
    (_hx : x∉S) (hxA : x∉A) (hSA : Disjoint S A) :
    (↑A : Set (Fin n)).PairwiseDisjoint (fun y => edgeTriangles x y S) := by
  intro y hy z hz hne
  apply Finset.disjoint_left.mpr
  intro t ht1 ht2
  obtain ⟨u,hu,htu⟩ := mem_image.mp ht1
  obtain ⟨v,hv,htv⟩ := mem_image.mp ht2
  have H : y∈({x,z,v}:Finset (Fin n)) := by
    rw [htv.trans htu.symm]
    simp
  simp only [mem_insert,mem_singleton] at H
  rcases H with e|e|e
  · exact hxA (e ▸ hy)
  · exact hne e
  · exact (Finset.disjoint_left.mp hSA hv) (e ▸ hy)

/-- Failure of all independent blocks is precisely the product of the
    underlying absence probabilities. -/
theorem lm_absence_blocks (p : unitInterval) {I : Type*} [DecidableEq I]
    (A : Finset I) (T : I → Finset (Finset (Fin n))) (d : ℕ)
    (hT : ∀ i∈A,∀ t∈T i,t.card=3)
    (hc : ∀ i∈A,(T i).card=d) (hd : (↑A : Set I).PairwiseDisjoint T) :
    (lmLaw n p).real {Y | ∀ i∈A,∀ t∈T i,t∉Y} =
      ((1-(p:ℝ))^d)^A.card := by
  have hE : {Y : Set (Finset (Fin n)) | ∀ i∈A,∀ t∈T i,t∉Y} =
      {Y | ∀ t∈A.biUnion T,t∉Y} := by
    ext Y
    simp only [Set.mem_ofPred_eq,mem_biUnion]
    constructor
    · intro H t ht
      obtain ⟨i,hi,h⟩ := ht
      exact H i hi t h
    · intro H i hi t ht
      exact H t ⟨i,hi,ht⟩
  rw [hE,lm_absence_exact _ _ (fun t ht => by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
    exact hT i hi t h),card_biUnion hd]
  have hs : ∑ i∈A,(T i).card=d*A.card := by
    rw [sum_congr rfl (fun i hi => hc i hi),sum_const,nsmul_eq_mul]
    exact Nat.mul_comm _ _
  rw [hs,pow_mul]

theorem triangle_block_success_product (p : unitInterval) {I : Type*} [DecidableEq I]
    (A : Finset I) (T : I → Finset (Finset (Fin n))) (d : ℕ)
    (hT : ∀ i∈A,∀ t∈T i,t.card=3)
    (hc : ∀ i∈A,(T i).card=d) (hd : (↑A : Set I).PairwiseDisjoint T) :
    (lmLaw n p).real {Y | ∀ i∈A,∃ t∈T i,t∈Y} =
      (1-(1-(p:ℝ))^d)^A.card := by
  let q : unitInterval := ⟨(1-(p:ℝ))^d,
    pow_nonneg (by linarith [p.2.2]) _,pow_le_one₀ (by linarith [p.2.2])
      (by linarith [p.2.1])⟩
  let E := fun i : I => {Y : Set (Finset (Fin n)) | ∀ t∈T i,t∉Y}
  have H := signedBlock_probability (lmLaw n p) A E q
    (fun B hB => lm_absence_blocks p B T d
      (fun i hi => hT i (hB hi)) (fun i hi => hc i (hB hi))
      (fun i hi j hj hne => hd (hB hi) (hB hj) hne))
    ∅ A (empty_subset _) Subset.rfl (by simp)
  have hE : signedBlockEvent E ∅ A = {Y : Set (Finset (Fin n)) | ∀ i∈A,∃ t∈T i,t∈Y} := by
    ext Y
    simp [signedBlockEvent,E]
  rw [hE] at H
  simpa [q] using H

theorem triangle_block_success_lower_tail (p : unitInterval) {I : Type*} [DecidableEq I]
    (A : Finset I) (T : I → Finset (Finset (Fin n))) (d : ℕ)
    (hT : ∀ i∈A,∀ t∈T i,t.card=3)
    (hc : ∀ i∈A,(T i).card=d) (hd : (↑A : Set I).PairwiseDisjoint T) :
    (lmLaw n p).real {Y | (blockSuccessCount A
      (fun i => {Y | ∃ t∈T i,t∈Y}) Y : ℝ) ≤ (1-(1-(p:ℝ))^d)*A.card/4} ≤
        Real.exp (-(1-(1-(p:ℝ))^d)*A.card/4) := by
  let q : unitInterval := ⟨1-(1-(p:ℝ))^d,
    sub_nonneg.mpr (pow_le_one₀ (by linarith [p.2.2]) (by linarith [p.2.1] : 1-(p:ℝ)≤1)),
    by linarith [pow_nonneg (by linarith [p.2.2] : 0≤1-(p:ℝ)) d]⟩
  exact block_success_lower_tail (lmLaw n p) A (fun i => {Y | ∃ t∈T i,t∈Y}) q
    (fun B hB => triangle_block_success_product p B T d
      (fun i hi => hT i (hB hi)) (fun i hi => hc i (hB hi))
      (fun i hi j hj hne => hd (hB hi) (hB hj) hne))

end RandomThresholds.LMClosureTests
