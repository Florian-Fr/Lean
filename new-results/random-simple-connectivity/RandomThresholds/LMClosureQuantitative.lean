import RandomThresholds.LMClosureCoupling
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace RandomThresholds.LMClosureQuantitative
open LMRootNull LMClosureStages LMClosureTests LMClosureCoupling
variable {n : ℕ}

/-- Known root-null neighborhood, removing the root and the vertex itself
    to ensure that every tested triangle has three distinct vertices. -/
def neighbors (Y : Set (Finset (Fin n))) (r x : Fin n) : Finset (Fin n) :=
  univ.filter fun z => x≠r ∧ z≠r ∧ z≠x ∧ RootNull Y r x z

theorem neighbors_no_self (Y : Set (Finset (Fin n))) (r x : Fin n) :
    x∉neighbors Y r x := by simp [neighbors]

theorem neighbors_no_root (Y : Set (Finset (Fin n))) (r x : Fin n) :
    r∉neighbors Y r x := by simp [neighbors]

theorem neighbors_root_empty (Y : Set (Finset (Fin n))) (r : Fin n) :
    neighbors Y r r=∅ := by simp [neighbors]

theorem neighbors_sound (Y : Set (Finset (Fin n))) (r x : Fin n) {z : Fin n}
    (hz : z∈neighbors Y r x) : RootNull Y r x z := (mem_filter.mp hz).2.2.2.2

def denseGood (Y : Set (Finset (Fin n))) (r : Fin n) (b : ℕ) : Prop :=
  2*b*n ≤ ∑ x : Fin n,(neighbors Y r x).card

theorem dense_find_clique_candidates (Y : Set (Finset (Fin n))) (r : Fin n)
    (b B m : ℕ) (hm : 2≤m) (hB : 0<B)
    (h : denseGood Y r b)
    (hnum : m*n^5+n^3*B^5<b^6) :
    ∃ C : Finset (Fin n),m≤C.card ∧ r∉C ∧
      ∀ x∈C,∀ y∈C,x≠y→B≤(neighbors Y r x∩neighbors Y r y).card := by
  have hn : 0<Fintype.card (Fin n) := by simp; exact Nat.zero_lt_of_lt r.isLt
  have hmoment := LMDependentChoice.degree_power_lower (neighbors Y r) b 5 hn
    (by simpa [denseGood] using h)
  have hs := LMDependentChoice.exists_common_large_good (neighbors Y r) B 5 m
    (by simpa using hnum.trans_le hmoment)
  obtain ⟨C,hC,hpairs⟩ := hs
  refine ⟨C,hC,?_,hpairs⟩
  intro hr
  have hother : ∃ y∈C,y≠r := by
    by_contra! H
    have hsub : C⊆{r} := fun y hy => mem_singleton.mpr (H y hy)
    have := card_le_card hsub
    simp at this
    omega
  obtain ⟨y,hy,hyne⟩ := hother
  have H := hpairs r hr y hy hyne.symm
  rw [neighbors_root_empty,empty_inter,card_empty] at H
  omega

/-- For fixed earlier Y and complete DRC candidate C, a fresh independent
    triangle sample completes C with exponentially small failure probability. -/
theorem candidate_clique_completion_tail (p : unitInterval)
    (Y : Set (Finset (Fin n))) (r : Fin n) (C : Finset (Fin n)) (B : ℕ)
    (hC : ∀ x∈C,∀ y∈C,x≠y→B≤(neighbors Y r x∩neighbors Y r y).card) :
    (lmLaw n p).real {Z | ¬ CompleteOn (Y∪Z) r C} ≤
      (n:ℝ)^2*Real.exp (-(p:ℝ)*B) := by
  let A := (C.product C).filter fun i => i.1≠i.2
  let T := fun i : Fin n × Fin n => neighbors Y r i.1∩neighbors Y r i.2
  have hxy : ∀ i∈A,i.1≠i.2 := fun i hi => (mem_filter.mp hi).2
  have hx : ∀ i∈A,i.1∉T i := fun i _ hi =>
    neighbors_no_self Y r i.1 (mem_inter.mp hi).1
  have hy : ∀ i∈A,i.2∉T i := fun i _ hi =>
    neighbors_no_self Y r i.2 (mem_inter.mp hi).2
  have hB : ∀ i∈A,B≤(T i).card := fun i hi =>
    hC i.1 (mem_product.mp (mem_filter.mp hi).1).1 i.2
      (mem_product.mp (mem_filter.mp hi).1).2 (hxy i hi)
  have hsub : {Z : Set (Finset (Fin n)) | ¬CompleteOn (Y∪Z) r C} ⊆
      ⋃ i∈A,{Z | ∀ z∈T i,({i.1,i.2,z}:Finset (Fin n))∉Z} := by
    intro Z hZ
    by_contra hn
    apply hZ
    apply complete_of_apexes Set.subset_union_left
    intro x hx' y hy' hne
    have hpair : (x,y)∈A := mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,hne⟩
    have hnot : ¬ (∀ z∈T (x,y),({x,y,z}:Finset (Fin n))∉Z) := fun h =>
      hn (Set.mem_iUnion.mpr ⟨(x,y),Set.mem_iUnion.mpr ⟨hpair,h⟩⟩)
    push Not at hnot
    obtain ⟨z,hz,ht⟩ := hnot
    have ht' : ({x,z,y}:Finset (Fin n))∈Z := by
      convert ht using 1
      ext a
      simp only [mem_insert,mem_singleton]
      tauto
    exact ⟨z,neighbors_sound Y r x (mem_inter.mp hz).1,
      rootNull_symm Y r y z (neighbors_sound Y r y (mem_inter.mp hz).2),
      Or.inr ht'⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (all_pairs_completion_fail p A Prod.fst Prod.snd T B hxy hx hy hB).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hn := Finset.card_le_univ A
  simp [Fintype.card_prod,pow_two] at hn ⊢
  exact_mod_cast hn

def knownIn (Y : Set (Finset (Fin n))) (r x : Fin n) (C : Finset (Fin n)) :=
  C.filter fun y => RootNull Y r x y

def outsiders (r : Fin n) (C : Finset (Fin n)) : Finset (Fin n) :=
  univ \ insert r C

theorem outsiders_ne_root {r : Fin n} {C : Finset (Fin n)} {x : Fin n}
    (hx : x∈outsiders r C) : r≠x := by
  intro he
  exact (mem_sdiff.mp hx).2 (he ▸ mem_insert_self _ _)

theorem outsiders_not_mem {r : Fin n} {C : Finset (Fin n)} {x : Fin n}
    (hx : x∈outsiders r C) : x∉C :=
  fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem h)

theorem root_seed_lower_tail (p : unitInterval) (Y : Set (Finset (Fin n)))
    (r x : Fin n) (C : Finset (Fin n)) (hr : r∉C)
    (hrx : r≠x) (hx : x∉C) :
    (lmLaw n p).real {Z | ((knownIn (Y∪Z) r x C).card:ℝ) ≤ (p:ℝ)*C.card/4}
      ≤ Real.exp (-(p:ℝ)*C.card/4) := by
  let T := fun z : Fin n => ({({r,x,z}:Finset (Fin n))}:Finset (Finset (Fin n)))
  have hT : ∀ z∈C,∀ t∈T z,t.card=3 := by
    intro z hz t ht
    have he : t=({r,x,z}:Finset (Fin n)) := mem_singleton.mp ht
    subst t
    have hrz : r≠z := fun h => hr (h.symm ▸ hz)
    have hxz : x≠z := fun h => hx (h.symm ▸ hz)
    simp [hrx,hrz,hxz]
  have hc : ∀ z∈C,(T z).card=1 := by simp [T]
  have hdis : (↑C : Set (Fin n)).PairwiseDisjoint T := by
    intro z hz w hw hne
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    have h : ({r,x,z}:Finset (Fin n))=({r,x,w}:Finset (Fin n)) :=
      (mem_singleton.mp ht).symm.trans (mem_singleton.mp ht')
    have H : z∈({r,x,w}:Finset (Fin n)) := by rw [←h]; simp
    simp only [mem_insert,mem_singleton] at H
    rcases H with h|h|h
    · exact hr (h ▸ hz)
    · exact hx (h ▸ hz)
    · exact hne h
  have hle (Z : Set (Finset (Fin n))) :
      blockSuccessCount C (fun z => {Z | ∃ t∈T z,t∈Z}) Z ≤ (knownIn (Y∪Z) r x C).card := by
    apply card_le_card
    intro z hz
    simp only [knownIn,mem_filter,Set.mem_ofPred_eq] at hz ⊢
    obtain ⟨t,ht,hz'⟩ := hz.2
    have he : t=({r,x,z}:Finset (Fin n)) := mem_singleton.mp ht
    exact ⟨hz.1,
      rootNull_triangle (Y∪Z) r x z (Or.inr (he ▸ hz'))⟩
  have hsub : {Z : Set (Finset (Fin n)) | ((knownIn (Y∪Z) r x C).card:ℝ)≤(p:ℝ)*C.card/4}
      ⊆ {Z | (blockSuccessCount C (fun z => {Z | ∃ t∈T z,t∈Z}) Z:ℝ)≤
        (1-(1-(p:ℝ))^1)*C.card/4} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq,pow_one,sub_sub_cancel] at hZ ⊢
    exact (show (blockSuccessCount C (fun z => {Z | ∃ t∈T z,t∈Z}) Z:ℝ) ≤
        (knownIn (Y∪Z) r x C).card by exact_mod_cast hle Z).trans hZ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (by
    simpa using triangle_block_success_lower_tail p C T 1 hT hc hdis)

theorem root_seeds_uniform_tail (p : unitInterval) (Y : Set (Finset (Fin n)))
    (r : Fin n) (C : Finset (Fin n)) (d : ℕ) (hr : r∉C)
    (hd : (d:ℝ)≤(p:ℝ)*C.card/4) :
    (lmLaw n p).real {Z | ∃ x∈outsiders r C,(knownIn (Y∪Z) r x C).card<d}
      ≤ (n:ℝ)*Real.exp (-(p:ℝ)*C.card/4) := by
  have hsub : {Z : Set (Finset (Fin n)) | ∃ x∈outsiders r C,(knownIn (Y∪Z) r x C).card<d}
      ⊆ ⋃ x∈outsiders r C,{Z | ((knownIn (Y∪Z) r x C).card:ℝ)≤(p:ℝ)*C.card/4} := by
    rintro Z ⟨x,hx,hbad⟩
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,
      (show ((knownIn (Y∪Z) r x C).card:ℝ)≤d by exact_mod_cast hbad.le).trans hd⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _x∈outsiders r C,Real.exp (-(p:ℝ)*C.card/4) := sum_le_sum fun x hx =>
      root_seed_lower_tail p Y r x C hr (outsiders_ne_root hx) (outsiders_not_mem hx)
    _ = ((outsiders r C).card:ℝ)*Real.exp (-(p:ℝ)*C.card/4) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast (show (outsiders r C).card≤n by simpa using Finset.card_le_univ (outsiders r C))

/-- Given d already known neighbors, independent triangle blocks grow the
    known set towards the entire completed clique. -/
theorem expand_count_tail (p : unitInterval) (Y : Set (Finset (Fin n)))
    (r x : Fin n) (C S : Finset (Fin n)) (hx : x∉C) (hS : S⊆C)
    (hN : ∀ z∈S,RootNull Y r x z) (hC : CompleteOn Y r C) (a : ℕ)
    (ha : (a:ℝ)≤(1-(1-(p:ℝ))^S.card)*(C.card-S.card)/4) :
    (lmLaw n p).real {Z | (knownIn (Y∪Z) r x C).card<a} ≤
      Real.exp (-(1-(1-(p:ℝ))^S.card)*(C.card-S.card)/4) := by
  let A := C\S
  let T := fun y => edgeTriangles x y S
  have hT : ∀ y∈A,∀ t∈T y,t.card=3 := fun y hy =>
    edgeTriangles_valid x y S (fun h => hx (h.symm ▸ (mem_sdiff.mp hy).1))
      (fun h => hx (hS h)) (mem_sdiff.mp hy).2
  have hc : ∀ y∈A,(T y).card=S.card := fun y hy =>
    edgeTriangles_card x y S (fun h => hx (h.symm ▸ (mem_sdiff.mp hy).1))
      (fun h => hx (hS h)) (mem_sdiff.mp hy).2
  have hdis : (↑A : Set (Fin n)).PairwiseDisjoint T :=
    edgeTriangles_pairwiseDisjoint x S A (fun h => hx (hS h))
      (fun h => hx (mem_sdiff.mp h).1)
      (Finset.disjoint_left.mpr fun z hz ha => (mem_sdiff.mp ha).2 hz)
  have hle (Z : Set (Finset (Fin n))) :
      blockSuccessCount A (fun y => {Z | ∃ t∈T y,t∈Z}) Z ≤ (knownIn (Y∪Z) r x C).card := by
    apply card_le_card
    intro y hy
    simp only [knownIn,mem_filter,Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨t,ht,hzt⟩ := hy.2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have hface : ({x,z,y}:Finset (Fin n))∈Z := by
      convert hzt using 1
      ext u; simp only [mem_insert,mem_singleton]; tauto
    exact ⟨(mem_sdiff.mp hy.1).1,
      rootNull_of_triangle (Y∪Z) r x y z
        (rootNull_mono Set.subset_union_left _ _ _ (hN z hz))
        (rootNull_mono Set.subset_union_left _ _ _ (hC z (hS hz) y (mem_sdiff.mp hy.1).1))
        (Or.inr hface)⟩
  have hCard : (A.card:ℝ)=(C.card:ℝ)-S.card := by
    unfold A
    rw [card_sdiff_of_subset hS,Nat.cast_sub (card_le_card hS)]
  have hsub : {Z : Set (Finset (Fin n)) | (knownIn (Y∪Z) r x C).card<a} ⊆
      {Z | (blockSuccessCount A (fun y => {Z | ∃ t∈T y,t∈Z}) Z:ℝ)≤
        (1-(1-(p:ℝ))^S.card)*A.card/4} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    rw [hCard]
    have hZ' : ((knownIn (Y∪Z) r x C).card:ℝ)≤a := by exact_mod_cast hZ.le
    have hle' : (blockSuccessCount A (fun y => {Z | ∃ t∈T y,t∈Z}) Z:ℝ) ≤
      (knownIn (Y∪Z) r x C).card := by exact_mod_cast hle Z
    exact hle'.trans (hZ'.trans ha)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (by
    rw [←hCard]
    exact triangle_block_success_lower_tail p A T S.card hT hc hdis)

/-- Uniform third-stage expansion of all outsider neighborhoods, using only
    their previously certified seeds. -/
theorem expand_uniform_tail (p : unitInterval) (Y : Set (Finset (Fin n)))
    (r : Fin n) (C : Finset (Fin n)) (d a : ℕ)
    (hC : CompleteOn Y r C) (hseed : ∀ x∈outsiders r C,d≤(knownIn Y r x C).card)
    (ha : (a:ℝ)≤(1-(1-(p:ℝ))^d)*((C.card:ℝ)-d)/4) :
    (lmLaw n p).real {Z | ∃ x∈outsiders r C,(knownIn (Y∪Z) r x C).card<a}
      ≤ (n:ℝ)*Real.exp (-(1-(1-(p:ℝ))^d)*((C.card:ℝ)-d)/4) := by
  have htail (x : Fin n) (hx : x∈outsiders r C) :
      (lmLaw n p).real {Z | (knownIn (Y∪Z) r x C).card<a} ≤
        Real.exp (-(1-(1-(p:ℝ))^d)*((C.card:ℝ)-d)/4) := by
    obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (hseed x hx)
    have hSC : S⊆C := hS.trans (filter_subset _ _)
    have hN : ∀ z∈S,RootNull Y r x z := fun z hz => (mem_filter.mp (hS hz)).2
    simpa only [hcard] using expand_count_tail p Y r x C S (outsiders_not_mem hx) hSC hN hC a (by simpa [hcard] using ha)
  have hE : {Z : Set (Finset (Fin n)) | ∃ x∈outsiders r C,(knownIn (Y∪Z) r x C).card<a} =
      ⋃ x∈outsiders r C,{Z | (knownIn (Y∪Z) r x C).card<a} := by
    ext Z; simp
  rw [hE]
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _x∈outsiders r C,Real.exp (-(1-(1-(p:ℝ))^d)*((C.card:ℝ)-d)/4) :=
      sum_le_sum htail
    _ = ((outsiders r C).card:ℝ)*Real.exp (-(1-(1-(p:ℝ))^d)*((C.card:ℝ)-d)/4) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast (show (outsiders r C).card≤n by simpa using Finset.card_le_univ (outsiders r C))

/-- Uniform fresh reserve completes all connections to the clique. -/
theorem all_clique_connection_tail (p : unitInterval) (Y : Set (Finset (Fin n)))
    (r : Fin n) (C : Finset (Fin n)) (a : ℕ) (hC : CompleteOn Y r C)
    (ha : ∀ x∈outsiders r C,a≤(knownIn Y r x C).card) :
    (lmLaw n p).real {Z | ¬(∀ x∈outsiders r C,∀ y∈C,RootNull (Y∪Z) r x y)}
      ≤ (n:ℝ)^2*Real.exp (-(p:ℝ)*a) := by
  let A := ((outsiders r C).product C).filter fun i => i.2∉knownIn Y r i.1 C
  let T := fun i : Fin n × Fin n => knownIn Y r i.1 C
  have hx (i : Fin n × Fin n) (hi : i∈A) : i.1∉C :=
    outsiders_not_mem (mem_product.mp (mem_filter.mp hi).1).1
  have hy (i : Fin n × Fin n) (hi : i∈A) : i.2∈C :=
    (mem_product.mp (mem_filter.mp hi).1).2
  have hxy : ∀ i∈A,i.1≠i.2 := fun i hi h => hx i hi (h.symm ▸ hy i hi)
  have htx : ∀ i∈A,i.1∉T i := fun i hi h => hx i hi (mem_filter.mp h).1
  have hty : ∀ i∈A,i.2∉T i := fun i hi => (mem_filter.mp hi).2
  have hB : ∀ i∈A,a≤(T i).card := fun i hi => ha i.1 (mem_product.mp (mem_filter.mp hi).1).1
  have hsub : {Z : Set (Finset (Fin n)) | ¬(∀ x∈outsiders r C,∀ y∈C,RootNull (Y∪Z) r x y)} ⊆
      ⋃ i∈A,{Z | ∀ z∈T i,({i.1,i.2,z}:Finset (Fin n))∉Z} := by
    intro Z hZ
    by_contra hn
    apply hZ
    refine connect_to_clique Set.subset_union_left r C (outsiders r C)
      (fun x => knownIn Y r x C) hC (fun _ _ => filter_subset _ _)
      (fun x hx z hz => (mem_filter.mp hz).2) ?_
    intro x hx y hy hnot
    have hp : (x,y)∈A := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hnot⟩
    have hbad : ¬(∀ z∈T (x,y),({x,y,z}:Finset (Fin n))∉Z) := fun h =>
      hn (Set.mem_iUnion.mpr ⟨(x,y),Set.mem_iUnion.mpr ⟨hp,h⟩⟩)
    push Not at hbad
    obtain ⟨z,hz,ht⟩ := hbad
    refine ⟨z,hz,Or.inr ?_⟩
    convert ht using 1
    ext u; simp only [mem_insert,mem_singleton]; tauto
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((all_pairs_completion_fail p A Prod.fst Prod.snd T a hxy htx hty hB).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have h := card_le_univ A
  simp [Fintype.card_prod,pow_two] at h ⊢
  exact_mod_cast h

/-- The final reserve achieves actual simple connectivity; atypical failure
    requires one missing all-apex triangle test family. -/
theorem final_outsider_tail (p : unitInterval) (Y : Set (Finset (Fin n)))
    (r : Fin n) (C : Finset (Fin n)) (hC : CompleteOn Y r C)
    (hUC : ∀ x∈outsiders r C,∀ y∈C,RootNull Y r x y) :
    (lmLaw n p).real {Z | ¬ SimplyConnectedSpace (K (Y∪Z)).Realization} ≤
      (n:ℝ)^2*Real.exp (-(p:ℝ)*C.card) := by
  let U := outsiders r C
  let A := (U.product U).filter fun i => i.1≠i.2
  have hxy : ∀ i∈A,i.1≠i.2 := fun i hi => (mem_filter.mp hi).2
  have hx : ∀ i∈A,i.1∉C := fun i hi =>
    outsiders_not_mem (mem_product.mp (mem_filter.mp hi).1).1
  have hy : ∀ i∈A,i.2∉C := fun i hi =>
    outsiders_not_mem (mem_product.mp (mem_filter.mp hi).1).2
  have hsub : {Z : Set (Finset (Fin n)) | ¬ SimplyConnectedSpace (K (Y∪Z)).Realization}
      ⊆ ⋃ i∈A,{Z | ∀ z∈C,({i.1,i.2,z}:Finset (Fin n))∉Z} := by
    intro Z hZ
    by_contra hn
    apply hZ
    apply simplyConnected_of_all_rootNull (Y∪Z) r
    intro x y
    by_cases hxr : x=r
    · exact rootNull_degenerate _ _ _ _ (Or.inl hxr.symm)
    by_cases hyr : y=r
    · exact rootNull_degenerate _ _ _ _ (Or.inr (Or.inl hyr.symm))
    by_cases hxc : x∈C
    · by_cases hyc : y∈C
      · exact rootNull_mono Set.subset_union_left _ _ _ (hC x hxc y hyc)
      · have hyU : y∈U := by simp [U,outsiders,hyr,hyc]
        exact rootNull_symm _ _ _ _ (rootNull_mono Set.subset_union_left _ _ _ (hUC y hyU x hxc))
    · have hxU : x∈U := by simp [U,outsiders,hxr,hxc]
      by_cases hyc : y∈C
      · exact rootNull_mono Set.subset_union_left _ _ _ (hUC x hxU y hyc)
      · have hyU : y∈U := by simp [U,outsiders,hyr,hyc]
        by_cases hne : x=y
        · exact rootNull_degenerate _ _ _ _ (Or.inr (Or.inr hne))
        have hp : (x,y)∈A := mem_filter.mpr ⟨mem_product.mpr ⟨hxU,hyU⟩,hne⟩
        have hN : ¬(∀ z∈C,({x,y,z}:Finset (Fin n))∉Z) := fun h =>
          hn (Set.mem_iUnion.mpr ⟨(x,y),Set.mem_iUnion.mpr ⟨hp,h⟩⟩)
        push Not at hN
        obtain ⟨z,hz,ht⟩ := hN
        apply rootNull_of_triangle _ r x y z
          (rootNull_mono Set.subset_union_left _ _ _ (hUC x hxU z hz))
          (rootNull_symm _ _ _ _ (rootNull_mono Set.subset_union_left _ _ _ (hUC y hyU z hz)))
        apply Or.inr
        convert ht using 1
        ext u; simp only [mem_insert,mem_singleton]; tauto
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((all_pairs_completion_fail p A Prod.fst Prod.snd (fun _ => C) C.card hxy hx hy
      (fun _ _ => le_rfl)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have h := card_le_univ A
  simp [Fintype.card_prod,pow_two] at h ⊢
  exact_mod_cast h

def goodClique (Y : Set (Finset (Fin n))) (r : Fin n) (m : ℕ) : Prop :=
  ∃ C : Finset (Fin n),m≤C.card ∧ r∉C ∧ CompleteOn Y r C

def goodSeeds (Y : Set (Finset (Fin n))) (r : Fin n) (m d : ℕ) : Prop :=
  ∃ C : Finset (Fin n),m≤C.card ∧ r∉C ∧ CompleteOn Y r C ∧
    ∀ x∈outsiders r C,d≤(knownIn Y r x C).card

def goodCross (Y : Set (Finset (Fin n))) (r : Fin n) (m : ℕ) : Prop :=
  ∃ C : Finset (Fin n),m≤C.card ∧ r∉C ∧ CompleteOn Y r C ∧
    ∀ x∈outsiders r C,∀ y∈C,RootNull Y r x y

theorem initial_clique_layer (p q : unitInterval) (r : Fin n) (b B m : ℕ)
    (hm : 2≤m) (hB : 0<B) (hnum : m*n^5+n^3*B^5<b^6) :
    (lmLaw n (unionParam p q)).real {Y | ¬goodClique Y r m} ≤
      (lmLaw n p).real {Y | ¬denseGood Y r b}+(n:ℝ)^2*Real.exp (-(q:ℝ)*B) := by
  refine lm_union_failure_bound n p q _ _ (by positivity) ?_
  intro Y hY
  simp only [Set.mem_ofPred_eq,not_not] at hY
  obtain ⟨C,hC,hr,hpairs⟩ := dense_find_clique_candidates Y r b B m hm hB hY hnum
  exact (measureReal_mono (show {Z : Set (Finset (Fin n)) | ¬goodClique (Y∪Z) r m} ⊆
      {Z | ¬CompleteOn (Y∪Z) r C} from fun Z hZ hK => hZ ⟨C,hC,hr,hK⟩)
      (measure_ne_top _ _)).trans (candidate_clique_completion_tail q Y r C B hpairs)

theorem seed_layer (p q : unitInterval) (r : Fin n) (m d : ℕ)
    (hd : (d:ℝ)≤(q:ℝ)*m/4) :
    (lmLaw n (unionParam p q)).real {Y | ¬goodSeeds Y r m d} ≤
      (lmLaw n p).real {Y | ¬goodClique Y r m}+(n:ℝ)*Real.exp (-(q:ℝ)*m/4) := by
  refine lm_union_failure_bound n p q _ _ (by positivity) ?_
  intro Y hY
  simp only [Set.mem_ofPred_eq,not_not] at hY
  obtain ⟨C,hC,hr,hK⟩ := hY
  have hm' : (m:ℝ)≤C.card := by exact_mod_cast hC
  have hD : (d:ℝ)≤(q:ℝ)*C.card/4 :=
    hd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm' q.2.1) (by norm_num))
  have hsub : {Z : Set (Finset (Fin n)) | ¬goodSeeds (Y∪Z) r m d} ⊆
      {Z | ∃ x∈outsiders r C,(knownIn (Y∪Z) r x C).card<d} := by
    intro Z hZ
    by_contra h
    simp only [Set.mem_ofPred_eq] at h
    push Not at h
    exact hZ ⟨C,hC,hr,completeOn_mono Set.subset_union_left _ _ hK,h⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((root_seeds_uniform_tail q Y r C d hr hD).trans ?_)
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg q.2.1 (sub_nonneg.mpr hm')]

theorem expand_layer (p q : unitInterval) (r : Fin n) (m d a : ℕ)
    (ha : (a:ℝ)≤(1-(1-(q:ℝ))^d)*((m:ℝ)-d)/4) :
    (lmLaw n (unionParam p q)).real {Y | ¬goodSeeds Y r m a} ≤
      (lmLaw n p).real {Y | ¬goodSeeds Y r m d}+
        (n:ℝ)*Real.exp (-(1-(1-(q:ℝ))^d)*((m:ℝ)-d)/4) := by
  refine lm_union_failure_bound n p q _ _ (by positivity) ?_
  intro Y hY
  simp only [Set.mem_ofPred_eq,not_not] at hY
  obtain ⟨C,hC,hr,hK,hseed⟩ := hY
  have hm' : (m:ℝ)≤C.card := by exact_mod_cast hC
  have hQ : 0≤1-(1-(q:ℝ))^d :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.2.2) (by linarith [q.2.1] : 1-(q:ℝ)≤1))
  have hA : (a:ℝ)≤(1-(1-(q:ℝ))^d)*((C.card:ℝ)-d)/4 :=
    ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hm' _) hQ) (by norm_num))
  have hsub : {Z : Set (Finset (Fin n)) | ¬goodSeeds (Y∪Z) r m a} ⊆
      {Z | ∃ x∈outsiders r C,(knownIn (Y∪Z) r x C).card<a} := by
    intro Z hZ
    by_contra h
    simp only [Set.mem_ofPred_eq] at h
    push Not at h
    exact hZ ⟨C,hC,hr,completeOn_mono Set.subset_union_left _ _ hK,h⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((expand_uniform_tail q Y r C d a hK hseed hA).trans ?_)
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg hQ (sub_nonneg.mpr hm')]

theorem cross_layer (p q : unitInterval) (r : Fin n) (m a : ℕ) :
    (lmLaw n (unionParam p q)).real {Y | ¬goodCross Y r m} ≤
      (lmLaw n p).real {Y | ¬goodSeeds Y r m a}+
        (n:ℝ)^2*Real.exp (-(q:ℝ)*a) := by
  refine lm_union_failure_bound n p q _ _ (by positivity) ?_
  intro Y hY
  simp only [Set.mem_ofPred_eq,not_not] at hY
  obtain ⟨C,hC,hr,hK,ha⟩ := hY
  have hsub : {Z : Set (Finset (Fin n)) | ¬goodCross (Y∪Z) r m} ⊆
      {Z | ¬(∀ x∈outsiders r C,∀ y∈C,RootNull (Y∪Z) r x y)} := by
    intro Z hZ h
    exact hZ ⟨C,hC,hr,completeOn_mono Set.subset_union_left _ _ hK,h⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (all_clique_connection_tail q Y r C a hK ha)

theorem final_layer (p q : unitInterval) (r : Fin n) (m : ℕ) :
    (lmLaw n (unionParam p q)).real {Y | ¬SimplyConnectedSpace (K Y).Realization} ≤
      (lmLaw n p).real {Y | ¬goodCross Y r m}+(n:ℝ)^2*Real.exp (-(q:ℝ)*m) := by
  refine lm_union_failure_bound n p q _ _ (by positivity) ?_
  intro Y hY
  simp only [Set.mem_ofPred_eq,not_not] at hY
  obtain ⟨C,hC,hr,hK,hUC⟩ := hY
  refine (final_outsider_tail q Y r C hK hUC).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  have hm' : (m:ℝ)≤C.card := by exact_mod_cast hC
  nlinarith [mul_nonneg q.2.1 (sub_nonneg.mpr hm')]

end RandomThresholds.LMClosureQuantitative
