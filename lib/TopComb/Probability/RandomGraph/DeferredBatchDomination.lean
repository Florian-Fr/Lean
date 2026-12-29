module

public import TopComb.Probability.RandomGraph.DeferredCliqueOracle
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Binomial

@[expose] public section

/-! # Stochastic tail domination for consecutive fresh bundle tests -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set Finset
open scoped Classical NNReal

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Upper tail of n independent Bernoulli(q) trials, by its elementary
recursion. -/
def bernoulliTail (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,j+1 => q * bernoulliTail q n j + (1-q) * bernoulliTail q n (j+1)

theorem bernoulliTail_nonneg (q : I) (n j : ℕ) :
    0 ≤ bernoulliTail q n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [bernoulliTail]
  | succ n ih =>
    cases j with
    | zero => simp [bernoulliTail]
    | succ j =>
      exact add_nonneg (mul_nonneg q.2.1 (ih j)) (mul_nonneg (sub_nonneg.mpr q.2.2) (ih (j+1)))

theorem bernoulliTail_le_one (q : I) (n j : ℕ) :
    bernoulliTail q n j ≤ 1 := by
  induction n generalizing j with
  | zero => cases j <;> simp [bernoulliTail]
  | succ n ih =>
    cases j with
    | zero => simp [bernoulliTail]
    | succ j =>
      change (q:ℝ)*bernoulliTail q n j + (1-(q:ℝ))*bernoulliTail q n (j+1) ≤ 1
      calc
        _ ≤ (q:ℝ)*1 + (1-(q:ℝ))*1 := add_le_add
          (mul_le_mul_of_nonneg_left (ih j) q.2.1)
          (mul_le_mul_of_nonneg_left (ih (j+1)) (sub_nonneg.mpr q.2.2))
        _ = 1 := by ring

theorem bernoulliTail_succ_le (q : I) (n j : ℕ) :
    bernoulliTail q n (j+1) ≤ bernoulliTail q n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [bernoulliTail]
  | succ n ih =>
    cases j with
    | zero => exact bernoulliTail_le_one q _ _
    | succ j =>
      exact add_le_add (mul_le_mul_of_nonneg_left (ih j) q.2.1)
        (mul_le_mul_of_nonneg_left (ih (j+1)) (sub_nonneg.mpr q.2.2))

/-- Actual number of successes among the given consecutive bundle queries. -/
def bundleSuccessCount (G : SimpleGraph V) (l : List (Finset (Sym2 V))) : ℕ :=
  (l.filter fun B => G ∈ bundleSuccess B).length

/-- A genuine conditional binomial-tail upper bound with static deferred
evidence: the bundles are pairwise disjoint and disjoint from previously
forced positive edges. Prior failures may be arbitrary. -/
theorem real_bundleSuccessCount_le (p q : I) (E : DeferredEvidence V)
    (l : List (Finset (Sym2 V))) (j : ℕ)
    (hE : E.loopless)
    (hloop : ∀ B ∈ l, ∀ e ∈ B, ¬ e.IsDiag)
    (hfresh : ∀ B ∈ l, Disjoint E.present B)
    (hdisj : l.Pairwise Disjoint)
    (hq : ∀ B ∈ l, (p:ℝ)^B.card ≤ q) :
    (G(V,p)).real (E.event ∩ {G | j ≤ bundleSuccessCount G l}) ≤
      bernoulliTail q l.length j * (G(V,p)).real E.event := by
  induction l generalizing E j with
  | nil =>
    cases j with
    | zero => simp [bundleSuccessCount,bernoulliTail]
    | succ j => simp [bundleSuccessCount,bernoulliTail]
  | cons B l ih =>
    cases j with
    | zero => simp [bernoulliTail]
    | succ j =>
      have hB := hloop B List.mem_cons_self
      have hf := hfresh B List.mem_cons_self
      have hqB := hq B List.mem_cons_self
      have hl := fun C hC => hloop C (List.mem_cons_of_mem _ hC)
      have hql := fun C hC => hq C (List.mem_cons_of_mem _ hC)
      have hd := List.pairwise_cons.1 hdisj
      have hfr : ∀ b C, C ∈ l → Disjoint (E.record B b).present C := by
        intro b C hC
        cases b
        · exact hfresh C (List.mem_cons_of_mem _ hC)
        · change Disjoint (E.present ∪ B) C
          exact Finset.disjoint_union_left.2 ⟨hfresh C (List.mem_cons_of_mem _ hC),hd.1 C hC⟩
      have hset : E.event ∩ {G | j+1 ≤ bundleSuccessCount G (B::l)} =
          ((E.record B true).event ∩ {G | j ≤ bundleSuccessCount G l}) ∪
          ((E.record B false).event ∩ {G | j+1 ≤ bundleSuccessCount G l}) := by
        ext G
        by_cases hg : G ∈ bundleSuccess B <;>
          simp [bundleSuccessCount, hg, DeferredEvidence.event_record_true,
            DeferredEvidence.event_record_false]
      have hp : (G(V,p)).real (E.record B true).event ≤
          (q:ℝ) * (G(V,p)).real E.event := by
        rw [DeferredEvidence.event_record_true]
        apply (real_deferred_bundle_upper_with_forced p E.present B id E.failed hE hB hf).trans
        exact mul_le_mul_of_nonneg_right hqB measureReal_nonneg
      have hs := E.real_record_add p B
      have hmono := bernoulliTail_succ_le q l.length j
      rw [hset]
      calc
        _ ≤ _ + _ := measureReal_union_le _ _
        _ ≤ _ := add_le_add
          (ih _ _ (E.loopless_record _ _ hE hB) hl (hfr true) hd.2 hql)
          (ih _ _ (E.loopless_record _ _ hE hB) hl (hfr false) hd.2 hql)
        _ = (bernoulliTail q l.length j - bernoulliTail q l.length (j+1)) *
              (G(V,p)).real (E.record B true).event +
              bernoulliTail q l.length (j+1) * (G(V,p)).real E.event := by
          rw [← hs]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hmono)) le_rfl
        _ = _ := by simp only [List.length_cons,bernoulliTail]; ring


/-- Poisson upper tail. -/
def poissonTail (a : ℝ≥0) (j : ℕ) : ℝ := (poissonMeasure a).real {m : ℕ | j ≤ m}

@[simp] theorem poissonTail_zero (a : ℝ≥0) : poissonTail a 0 = 1 := by
  simp [poissonTail]

theorem poissonTail_succ_le (a : ℝ≥0) (j : ℕ) : poissonTail a (j+1) ≤ poissonTail a j :=
  measureReal_mono (fun _ h => Nat.le_trans (Nat.le_succ _) h)

/-- A positive Poisson variable dominates the one-step Bernoulli increment. -/
theorem poissonTail_add_lower (a b : ℝ≥0) (j : ℕ) :
    (1 - Real.exp (-(a:ℝ))) * poissonTail b j +
      Real.exp (-(a:ℝ)) * poissonTail b (j+1) ≤ poissonTail (a+b) (j+1) := by
  let A : Set ℕ := {0}
  let S : Set ℕ := {m | j ≤ m}
  let T : Set ℕ := {m | j+1 ≤ m}
  let μ := (poissonMeasure a).prod (poissonMeasure b)
  have hd : Disjoint (Aᶜ ×ˢ S) (A ×ˢ T) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hx.1 hy.1
  have hsub : (Aᶜ ×ˢ S) ∪ (A ×ˢ T) ⊆
      (fun x : ℕ × ℕ => x.1+x.2) ⁻¹' {m | j+1 ≤ m} := by
    intro x hx
    rcases hx with h | h
    · have h1 : x.1 ≠ 0 := h.1
      have h2 : j ≤ x.2 := h.2
      change j+1 ≤ x.1+x.2
      omega
    · have h1 : x.1 = 0 := h.1
      have h2 : j+1 ≤ x.2 := h.2
      change j+1 ≤ x.1+x.2
      omega
  have hA : (poissonMeasure a).real A = Real.exp (-(a:ℝ)) := by
    simp [A,poissonMeasure_real_singleton]
  have hAc : (poissonMeasure a).real Aᶜ = 1 - Real.exp (-(a:ℝ)) := by
    rw [measureReal_compl (MeasurableSet.of_discrete), hA]
    simp
  have hsum : μ.real ((Aᶜ ×ˢ S) ∪ (A ×ˢ T)) =
      (1 - Real.exp (-(a:ℝ))) * poissonTail b j +
        Real.exp (-(a:ℝ)) * poissonTail b (j+1) := by
    rw [measureReal_union hd MeasurableSet.of_discrete]
    simp only [μ,measureReal_prod_prod,hA,hAc,poissonTail,S,T]
  rw [← hsum]
  have hmono := measureReal_mono (μ := μ) hsub
  convert hmono using 1
  rw [poissonTail, ← poissonMeasure_conv_poissonMeasure, Measure.conv,
    map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete]

/-- The Bernoulli recursion is dominated by Poisson(n a) whenever the
one-trial success parameter is at most 1-exp(-a). -/
theorem bernoulliTail_le_poissonTail (q : I) (a : ℝ≥0)
    (hq : (q:ℝ) ≤ 1 - Real.exp (-(a:ℝ))) (n j : ℕ) :
    bernoulliTail q n j ≤ poissonTail (n • a) j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [bernoulliTail]
    | succ j => exact measureReal_nonneg
  | succ n ih =>
    cases j with
    | zero => simp [bernoulliTail]
    | succ j =>
      have h1 := ih j
      have h2 := ih (j+1)
      change (q:ℝ)*bernoulliTail q n j + (1-(q:ℝ))*bernoulliTail q n (j+1) ≤ _
      calc
        _ ≤ (q:ℝ)*poissonTail (n•a) j + (1-(q:ℝ))*poissonTail (n•a) (j+1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 q.2.1)
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr q.2.2))
        _ ≤ (1-Real.exp (-(a:ℝ)))*poissonTail (n•a) j +
            Real.exp (-(a:ℝ))*poissonTail (n•a) (j+1) := by
          have h := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (poissonTail_succ_le (n•a) j))
          nlinarith
        _ ≤ _ := by rw [succ_nsmul']; exact poissonTail_add_lower a (n•a) j


omit [Fintype V] in
theorem ridgeBundle_disjoint_of_outside {S A : Finset V} {x y : V}
    (hS : S ⊆ A) (_hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) :
    Disjoint (ridgeBundle x S) (ridgeBundle y S) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨u,hu,rfl⟩ := mem_image.1 he
  obtain ⟨v,hv,he⟩ := mem_image.1 he'
  simp at he
  rcases he with h | h
  · exact hxy h.1.symm
  · exact hy (h.1 ▸ hS hu)

omit [Fintype V] in
theorem rootEdgeSet_disjoint_ridgeBundle {A S : Finset V} {x : V}
    (_hS : S ⊆ A) (hx : x ∉ A) :
    Disjoint (rootEdgeSet A) (ridgeBundle x S) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨y,hy,rfl⟩ := mem_image.1 he'
  obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.1 he
  obtain ⟨hu,hv,_⟩ := Finset.mem_offDiag.1 huv
  simp at he
  rcases he with h | h
  · exact hx (h.1 ▸ hu)
  · exact hx (h.2 ▸ hv)

omit [Fintype V] in
theorem bundleSuccessCount_ridgeBundle (G : SimpleGraph V) (S : Finset V)
    (l : List V) (hl : l.Nodup) :
    bundleSuccessCount G (l.map fun x => ridgeBundle x S) =
      (l.toFinset.filter fun x => G ∈ bundleSuccess (ridgeBundle x S)).card := by
  rw [bundleSuccessCount, List.filter_map]
  rw [List.length_map]
  change (l.filter (fun x => decide (G ∈ bundleSuccess (ridgeBundle x S)))).length = _
  have he : (l.toFinset.filter fun x => G ∈ bundleSuccess (ridgeBundle x S)) =
      (l.filter (fun x => decide (G ∈ bundleSuccess (ridgeBundle x S)))).toFinset := by
    ext x
    simp
  rw [he]
  exact (List.toFinset_card_of_nodup (hl.filter _)).symm

/-- Applied to the actual number of newly introduced vertices in one ridge
test, with all previously forced edges internal to the old arrived set. -/
theorem real_ridgeArrivals_le_poisson (p q : I) (E : DeferredEvidence V)
    (A S : Finset V) (a : ℝ≥0) (j : ℕ)
    (hE : E.loopless) (hS : S ⊆ A) (hknown : E.present ⊆ rootEdgeSet A)
    (hq : (p:ℝ)^S.card ≤ q) (ha : (q:ℝ) ≤ 1 - Real.exp (-(a:ℝ))) :
    (G(V,p)).real (E.event ∩ {G | j ≤ (ridgeArrivals G A S).card}) ≤
      poissonTail ((Finset.univ \ A).card • a) j * (G(V,p)).real E.event := by
  let l := (Finset.univ \ A).toList
  have hl : l.Nodup := nodup_toList _
  have hmem : ∀ x ∈ l, x ∉ A := by
    intro x hx
    exact (mem_sdiff.1 (mem_toList.1 hx)).2
  let bs := l.map (fun x => ridgeBundle x S)
  have hloop : ∀ B ∈ bs, ∀ e ∈ B, ¬ e.IsDiag := by
    intro B hB
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hB
    exact ridgeBundle_loopless (fun h => hmem x hx (hS h))
  have hfresh : ∀ B ∈ bs, Disjoint E.present B := by
    intro B hB
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hB
    exact (rootEdgeSet_disjoint_ridgeBundle hS (hmem x hx)).mono_left hknown
  have hdisj : bs.Pairwise Disjoint := by
    apply List.pairwise_map.2
    apply hl.imp_of_mem
    intro x y hx hy hxy
    exact ridgeBundle_disjoint_of_outside hS (hmem _ hx) (hmem _ hy) hxy
  have hq' : ∀ B ∈ bs, (p:ℝ)^B.card ≤ q := by
    intro B hB
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hB
    simpa only [card_ridgeBundle] using hq
  have heq (G : SimpleGraph V) : bundleSuccessCount G bs = (ridgeArrivals G A S).card := by
    simp [bs,bundleSuccessCount_ridgeBundle G S l hl,l,ridgeArrivals]
  simp_rw [← heq]
  exact (real_bundleSuccessCount_le p q E bs j hE hloop hfresh hdisj hq').trans
    (mul_le_mul_of_nonneg_right (by
      simpa [bs,l] using bernoulliTail_le_poissonTail q a ha bs.length j) measureReal_nonneg)

end TopComb.RandomGraph
