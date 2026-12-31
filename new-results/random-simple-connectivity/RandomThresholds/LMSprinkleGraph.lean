import RandomThresholds.LMClosureLimit
open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped Classical
noncomputable section
namespace RandomThresholds.LMSprinkleGraph
open LMRootNull LMClosureTests
variable {n s : ℕ}
def pairLabels (ι : Fin s ↪ Fin n) (e : Sym2 (Fin s)) : Finset (Fin n) :=
  e.toFinset.map ι

def pairTests (ι : Fin s ↪ Fin n) (r x : Fin n) (e : Sym2 (Fin s)) :
    Finset (Finset (Fin n)) :=
  {insert r (pairLabels ι e),insert x (pairLabels ι e)}

theorem pairLabels_card (ι : Fin s ↪ Fin n) (e : Sym2 (Fin s)) (he : ¬e.IsDiag) :
    (pairLabels ι e).card=2 := by
  rw [pairLabels,card_map,Sym2.card_toFinset_of_not_isDiag _ he]

theorem pairLabels_injective (ι : Fin s ↪ Fin n) :
    Function.Injective (pairLabels ι) := by
  intro e e' h
  have H : e.toFinset=e'.toFinset := map_injective _ h
  apply Sym2.ext
  intro a
  rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,H]

theorem pairLabels_exclude (ι : Fin s ↪ Fin n) (r : Fin n)
    (hr : ∀ a,r≠ι a) (e : Sym2 (Fin s)) : r∉pairLabels ι e := by
  intro h
  obtain ⟨a,_,he⟩ := mem_map.mp h
  exact hr a he.symm

theorem pairTests_card (ι : Fin s ↪ Fin n) (r x : Fin n) (hrx : r≠x)
    (hr : ∀ a,r≠ι a) (_hx : ∀ a,x≠ι a) (e : Sym2 (Fin s)) :
    (pairTests ι r x e).card=2 := by
  have he : insert r (pairLabels ι e)≠insert x (pairLabels ι e) := by
    intro H
    have H' : r∈insert x (pairLabels ι e) := by rw [←H]; simp
    exact (mem_insert.mp H').elim hrx (pairLabels_exclude ι r hr e)
  simp [pairTests,he]

theorem pairTests_valid (ι : Fin s ↪ Fin n) (r x : Fin n)
    (hr : ∀ a,r≠ι a) (hx : ∀ a,x≠ι a) (e : Sym2 (Fin s)) (he : ¬e.IsDiag) :
    ∀ t∈pairTests ι r x e,t.card=3 := by
  intro t ht
  simp only [pairTests,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · rw [card_insert_of_notMem (pairLabels_exclude ι r hr e),pairLabels_card ι e he]
  · rw [card_insert_of_notMem (pairLabels_exclude ι x hx e),pairLabels_card ι e he]

theorem pairTests_disjoint (ι : Fin s ↪ Fin n) (r x : Fin n) (hrx : r≠x)
    (hr : ∀ a,r≠ι a) (hx : ∀ a,x≠ι a) {e f : Sym2 (Fin s)} (hne : e≠f) :
    Disjoint (pairTests ι r x e) (pairTests ι r x f) := by
  apply Finset.disjoint_left.mpr
  intro t ht hf
  simp only [pairTests,mem_insert,mem_singleton] at ht hf
  rcases ht with h|h <;> rcases hf with h'|h'
  · have H := congrArg (fun U : Finset (Fin n) => U.erase r) (h.symm.trans h')
    rw [erase_insert (pairLabels_exclude ι r hr e),erase_insert (pairLabels_exclude ι r hr f)] at H
    exact hne (pairLabels_injective ι H)
  · have H : r∈ insert x (pairLabels ι f) := by rw [←h',h]; simp
    exact (mem_insert.mp H).elim hrx (pairLabels_exclude ι r hr f)
  · have H : x∈ insert r (pairLabels ι f) := by rw [←h',h]; simp
    exact (mem_insert.mp H).elim hrx.symm (pairLabels_exclude ι x hx f)
  · have H := congrArg (fun U : Finset (Fin n) => U.erase x) (h.symm.trans h')
    rw [erase_insert (pairLabels_exclude ι x hx e),erase_insert (pairLabels_exclude ι x hx f)] at H
    exact hne (pairLabels_injective ι H)

def graph (ι : Fin s ↪ Fin n) (r x : Fin n) (Y : Set (Finset (Fin n))) :
    SimpleGraph (Fin s) where
  Adj z w := z≠w ∧ ∀ t∈pairTests ι r x s(z,w),t∈Y
  symm := ⟨fun z w h => ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_edgeSet (ι : Fin s ↪ Fin n) (r x : Fin n) (Y : Set (Finset (Fin n)))
    (e : Sym2 (Fin s)) :
    e∈(graph ι r x Y).edgeSet ↔ ¬e.IsDiag ∧ ∀ t∈pairTests ι r x e,t∈Y := by
  induction e using Sym2.ind with
  | h z w => simp [graph]

theorem pairTests_all_success (q : unitInterval) (ι : Fin s ↪ Fin n) (r x : Fin n)
    (hrx : r≠x) (hr : ∀ a,r≠ι a) (hx : ∀ a,x≠ι a)
    (A : Finset (Sym2 (Fin s))) (hA : ∀ e∈A,¬e.IsDiag) :
    (lmLaw n q).real {Y | ∀ e∈A,∀ t∈pairTests ι r x e,t∈Y} = ((q:ℝ)^2)^A.card := by
  have H : {Y : Set (Finset (Fin n)) | ∀ e∈A,∀ t∈pairTests ι r x e,t∈Y} =
      testEvent (A.biUnion (pairTests ι r x)) := by
    ext Y
    simp only [Set.mem_ofPred_eq,testEvent,mem_biUnion]
    constructor
    · intro h t ht
      obtain ⟨e,he,ht⟩ := ht
      exact h e he t ht
    · intro h e he t ht
      exact h t ⟨e,he,ht⟩
  rw [H,lmLaw_real_tests _ _ _ (fun t ht => by
    obtain ⟨e,he,ht⟩ := mem_biUnion.mp ht
    exact pairTests_valid ι r x hr hx e (hA e he) t ht),
    card_biUnion (fun e _ f _ hne => pairTests_disjoint ι r x hrx hr hx hne)]
  have hc : ∑ e∈A,(pairTests ι r x e).card=2*A.card := by
    rw [sum_congr rfl (fun e _ => pairTests_card ι r x hrx hr hx e),sum_const,nsmul_eq_mul]
    exact Nat.mul_comm _ _
  rw [hc,pow_mul]

def squaredParam (q : unitInterval) : unitInterval :=
  ⟨(q:ℝ)^2,sq_nonneg _,pow_le_one₀ q.2.1 q.2.2⟩

theorem graph_law (q : unitInterval) (ι : Fin s ↪ Fin n) (r x : Fin n)
    (hrx : r≠x) (hr : ∀ a,r≠ι a) (hx : ∀ a,x≠ι a) :
    (lmLaw n q).map (graph ι r x)=flagGraphLaw s (squaredParam q) := by
  let : IsProbabilityMeasure ((lmLaw n q).map (graph ι r x)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  apply probability_ext_of_Iic
  intro H
  let A := univ.filter fun e : Sym2 (Fin s) => ¬e.IsDiag ∧ e∉H.edgeSet
  let E := fun e : Sym2 (Fin s) => {Y : Set (Finset (Fin n)) | ∀ t∈pairTests ι r x e,t∈Y}
  have hA : ∀ e∈A,¬e.IsDiag := fun e he => (mem_filter.mp he).2.1
  have hE : graph ι r x ⁻¹' Set.Iic H=signedBlockEvent E ∅ A := by
    ext Y
    simp only [Set.mem_preimage,Set.mem_Iic,signedBlockEvent,Set.mem_ofPred_eq,
      notMem_empty,IsEmpty.forall_iff,implies_true,true_and]
    constructor
    · intro h e he hY
      exact (mem_filter.mp he).2.2 (edgeSet_mono h ((graph_edgeSet ι r x Y e).mpr ⟨hA e he,hY⟩))
    · intro h
      apply edgeSet_subset_edgeSet.mp
      intro e he
      by_contra hn
      have he' := (graph_edgeSet ι r x Y e).mp he
      exact h e (mem_filter.mpr ⟨mem_univ _,he'.1,hn⟩) he'.2
  rw [measureReal_def,Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    hE,←measureReal_def,graphLaw_Iic]
  have H' := signedBlock_probability (lmLaw n q) A E (squaredParam q)
    (fun B hB => pairTests_all_success q ι r x hrx hr hx B (fun e he => hA e (hB he)))
    ∅ A (empty_subset _) Subset.rfl (by simp)
  simpa [A] using H'

open AbstractSimplicialComplex AbstractSimplicialComplex.EdgePathClass

def twoEdge (Y : Set (Finset (Fin n))) (r z x : Fin n) : (K Y).EdgePathClass r x :=
  (e Y r z).comp (e Y z x)

theorem twoEdge_mono {Y Z : Set (Finset (Fin n))} (h : Y⊆Z) (r z w x : Fin n)
    (he : twoEdge Y r z x=twoEdge Y r w x) :
    twoEdge Z r z x=twoEdge Z r w x := by
  have H := congrArg (edgePathClassMono (lm_mono h)) he
  simp only [twoEdge,edgePathClassMono_comp] at H
  exact H

theorem twoEdge_triangle_eq (Y : Set (Finset (Fin n))) (r x z w : Fin n)
    (h1 : ({r,z,w}:Finset (Fin n))∈Y)
    (h2 : ({z,w,x}:Finset (Fin n))∈Y) :
    twoEdge Y r z x=twoEdge Y r w x := by
  have E1 : (e Y r z).comp (e Y z w)=e Y r w :=
    ofEdge_comp_ofEdge _ _ _ (triangle_of_present Y r z w h1)
  have E2 : (e Y z w).comp (e Y w x)=e Y z x :=
    ofEdge_comp_ofEdge _ _ _ (triangle_of_present Y z w x h2)
  unfold twoEdge
  rw [←E2,←comp_assoc,E1]

theorem sprinkle_edge_sound (ι : Fin s ↪ Fin n) (r x : Fin n)
    (Y : Set (Finset (Fin n))) {z w : Fin s} (h : (graph ι r x Y).Adj z w) :
    twoEdge Y r (ι z) x=twoEdge Y r (ι w) x := by
  apply twoEdge_triangle_eq
  · apply h.2
    simp [pairTests,pairLabels,Sym2.toFinset_mk_eq]
  · have H : ({x,ι z,ι w}:Finset (Fin n))∈Y := h.2 _ (by
      simp [pairTests,pairLabels,Sym2.toFinset_mk_eq])
    convert H using 1
    ext a; simp only [mem_insert,mem_singleton]; tauto

def SoundGraph (ι : Fin s ↪ Fin n) (r x : Fin n)
    (Y : Set (Finset (Fin n))) (G : SimpleGraph (Fin s)) : Prop :=
  ∀ z w,G.Adj z w→twoEdge Y r (ι z) x=twoEdge Y r (ι w) x

theorem sound_sup_sprinkle (ι : Fin s ↪ Fin n) (r x : Fin n)
    (Y Z : Set (Finset (Fin n))) (G : SimpleGraph (Fin s))
    (hG : SoundGraph ι r x Y G) :
    SoundGraph ι r x (Y∪Z) (G⊔graph ι r x Z) := by
  intro z w h
  rcases h with h|h
  · exact twoEdge_mono Set.subset_union_left _ _ _ _ (hG z w h)
  · exact twoEdge_mono Set.subset_union_right _ _ _ _ (sprinkle_edge_sound ι r x Z h)

theorem sound_reachable (ι : Fin s ↪ Fin n) (r x : Fin n)
    (Y : Set (Finset (Fin n))) (G : SimpleGraph (Fin s))
    (hG : SoundGraph ι r x Y G) {z w : Fin s} (h : G.Reachable z w) :
    twoEdge Y r (ι z) x=twoEdge Y r (ι w) x := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (hG _ _ h).trans ih

theorem lm_sprinkle_giant_failure_bound (q : unitInterval)
    (ι : Fin s ↪ Fin n) (r x : Fin n) (hrx : r≠x)
    (hr : ∀ a,r≠ι a) (hx : ∀ a,x≠ι a)
    (G0 : SimpleGraph (Fin s)) (F : Finset (Finset (Fin s))) (m : ℕ)
    (hm : 0<m) (hF : (↑F : Set (Finset (Fin s))).PairwiseDisjoint id)
    (hS : 3*m≤(mergeUnion F).card)
    (hconn : ∀ A∈F,∀ z∈A,∀ w∈A,G0.Reachable z w) :
    (lmLaw n q).real {Y | ∀ v∈mergeUnion F,
      (reachableLabels (G0⊔graph ι r x Y) (mergeUnion F) v).card<m} ≤
      Real.exp ((F.card:ℝ)*Real.log 2-(q:ℝ)^2*(m:ℝ)^2) := by
  let E : Set (SimpleGraph (Fin s)) := {G | ∀ v∈mergeUnion F,
    (reachableLabels (G0⊔G) (mergeUnion F) v).card<m}
  have hE : (graph ι r x) ⁻¹' E = {Y | ∀ v∈mergeUnion F,
      (reachableLabels (G0⊔graph ι r x Y) (mergeUnion F) v).card<m} := rfl
  rw [←hE,measureReal_def,←Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    ←measureReal_def,graph_law q ι r x hrx hr hx]
  exact sprinkle_giant_failure_bound (squaredParam q) G0 F m hm hF hS hconn

/-- One present triangle containing both poles identifies a whole earlier
    path class with the direct pole-to-pole edge. -/
theorem class_killed_by_root_triangle (Y : Set (Finset (Fin n))) (r x z w : Fin n)
    (h : twoEdge Y r z x=twoEdge Y r w x)
    (ht : ({r,x,w}:Finset (Fin n))∈Y) : RootNull Y r x z := by
  have ht' : ({r,w,x}:Finset (Fin n))∈Y := by
    convert ht using 1
    ext a; simp only [mem_insert,mem_singleton]; tauto
  have h1 : RootNull Y r w x := rootNull_triangle Y r w x ht'
  apply rootNull_symm Y r z x
  exact h.trans h1

theorem class_killed_uniform (q : unitInterval) (Y : Set (Finset (Fin n)))
    (r x : Fin n) (C : Finset (Fin n)) (hrx : r≠x) (hr : r∉C) (hx : x∉C)
    (hC : ∀ z∈C,∀ w∈C,twoEdge Y r z x=twoEdge Y r w x) :
    (lmLaw n q).real {Z | ¬(∀ z∈C,RootNull (Y∪Z) r x z)}
      ≤ (1-(q:ℝ))^C.card := by
  have hsub : {Z : Set (Finset (Fin n)) | ¬(∀ z∈C,RootNull (Y∪Z) r x z)} ⊆
      {Z | ∀ w∈C,({r,x,w}:Finset (Fin n))∉Z} := by
    intro Z hZ w hw hwt
    apply hZ
    intro z hz
    exact class_killed_by_root_triangle (Y∪Z) r x z w
      (twoEdge_mono Set.subset_union_left _ _ _ _ (hC z hz w hw)) (Or.inr hwt)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_eq (edgeTriangles_absence q r x C hrx hr hx)

end RandomThresholds.LMSprinkleGraph
