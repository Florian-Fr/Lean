import RandomThresholds.SquareRobustness
import RandomThresholds.LMRootSupply

/-!
# Actual rooted-certificate population first moments

The flag estimate pays the four actual root edges and two absent chords, separately
from the additional original edge tests of a filling certificate. The LM estimate
does not need to condition on its absent root. The population Markov argument
counts bad roots in the actual random complexes, not just individual certificates.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators
namespace RandomThresholds
open TopComb.RandomGraph

/-- Finite present-edge event on the actual random graph. -/
def graphTestEvent {n : ℕ} (T : Finset (Sym2 (Fin n))) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ e ∈ T, e ∈ G.edgeSet}

/-- Present and absent root tests on the actual graph. -/
def graphSignedEvent {n : ℕ} (A B : Finset (Sym2 (Fin n))) : Set (SimpleGraph (Fin n)) :=
  {G | (∀ e ∈ A, e ∈ G.edgeSet) ∧ ∀ e ∈ B, e ∉ G.edgeSet}

theorem graphSignedEvent_probability {n : ℕ} (p : unitInterval)
    (A B : Finset (Sym2 (Fin n))) (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hAB : Disjoint A B) :
    (flagGraphLaw n p).real (graphSignedEvent A B) =
      (p : ℝ)^A.card * (1-(p : ℝ))^B.card := by
  rw [flagGraphLaw, ← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  unfold graphSignedEvent
  rw [measureReal_def, inhomogeneousRandomMeasure_cylinder _ hA hB hAB,
    prod_const, prod_const, ENNReal.toReal_ofReal
      (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))]

/-- Exact joint event with the new original-edge tests, which are disjoint from
the root edges and chords. -/
theorem graphSignedEvent_with_tests {n : ℕ} (p : unitInterval)
    (A B T : Finset (Sym2 (Fin n)))
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hT : ∀ e ∈ T, ¬ e.IsDiag) (hAB : Disjoint A B)
    (hAT : Disjoint A T) (hBT : Disjoint B T) :
    (flagGraphLaw n p).real (graphSignedEvent A B ∩ graphTestEvent T) =
      ((p : ℝ)^A.card*(1-(p : ℝ))^B.card) * (p : ℝ)^T.card := by
  have hE : graphSignedEvent A B ∩ graphTestEvent T = graphSignedEvent (A ∪ T) B := by
    ext G
    simp only [graphSignedEvent,graphTestEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨fun e he => he.elim (h1 e) (h3 e),h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨fun e he => h1 e (.inl he),h2⟩,fun e he => h1 e (.inr he)⟩
  rw [hE, graphSignedEvent_probability p _ _ (fun e he => (mem_union.mp he).elim (hA e) (hT e))
    hB (disjoint_union_left.mpr ⟨hAB,hBT.symm⟩), card_union_of_disjoint hAT, pow_add]
  ring

/-- Exact rooted first moment in the actual graph law, after paying the root's
present/absent sampling weight. -/
theorem graph_signed_root_certificate_count {n : ℕ} {κ : Type*} (p : unitInterval)
    (A B : Finset (Sym2 (Fin n))) (F : Finset κ)
    (T : κ → Finset (Sym2 (Fin n))) (r : ℕ)
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hAB : Disjoint A B)
    (hT : ∀ i ∈ F, ∀ e ∈ T i, ¬ e.IsDiag)
    (hAT : ∀ i ∈ F, Disjoint A (T i)) (hBT : ∀ i ∈ F, Disjoint B (T i))
    (hr : ∀ i ∈ F, r ≤ (T i).card) :
    (flagGraphLaw n p).real (graphSignedEvent A B ∩ (⋃ i ∈ F, graphTestEvent (T i))) ≤
      ((p : ℝ)^A.card*(1-(p : ℝ))^B.card)*((F.card : ℝ)*(p : ℝ)^r) := by
  rw [Set.inter_iUnion]; simp_rw [Set.inter_iUnion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ = ∑ i ∈ F, ((p : ℝ)^A.card*(1-(p : ℝ))^B.card)*(p : ℝ)^(T i).card :=
      Finset.sum_congr rfl fun i hi => graphSignedEvent_with_tests p A B (T i) hA hB
        (hT i hi) hAB (hAT i hi) (hBT i hi)
    _ ≤ ∑ _i ∈ F, ((p : ℝ)^A.card*(1-(p : ℝ))^B.card)*(p : ℝ)^r :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one p.2.1 p.2.2 (hr i hi))
        (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
    _ = _ := by simp; ring

/-- Flag root event along the canonical increasing labelling of a given
four-element set. -/
def squareRootRequired {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 4) : Finset (Sym2 (Fin n)) :=
  reqE squarePattern (S.orderEmbOfFin hS).toEmbedding

def squareRootAbsent {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 4) : Finset (Sym2 (Fin n)) :=
  nonE squarePattern (S.orderEmbOfFin hS).toEmbedding

theorem squareRootRequired_card {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 4) :
    (squareRootRequired S hS).card = 4 := by
  unfold squareRootRequired reqE
  rw [card_map, squarePattern_edge_card]

theorem squareRootAbsent_card {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 4) :
    (squareRootAbsent S hS).card = 2 := by
  unfold squareRootAbsent nonE
  rw [card_map, squarePattern_nonedge_card]

theorem squareRoot_signed_eq {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 4) :
    cpEvent squarePattern S = graphSignedEvent (squareRootRequired S hS) (squareRootAbsent S hS) := by
  rw [cpEvent_eq squarePattern hS]
  ext G
  exact induced_iff

/-- Exact root certificate count for the actual chordless-square event.
This is the conditional root sampling factor used in the manuscript. -/
theorem square_root_certificate_count {n : ℕ} {κ : Type*} (p : unitInterval)
    (S : Finset (Fin n)) (hS : S.card = 4) (F : Finset κ)
    (T : κ → Finset (Sym2 (Fin n))) (r : ℕ)
    (hT : ∀ i ∈ F, ∀ e ∈ T i, ¬ e.IsDiag)
    (hAT : ∀ i ∈ F, Disjoint (squareRootRequired S hS) (T i))
    (hBT : ∀ i ∈ F, Disjoint (squareRootAbsent S hS) (T i))
    (hr : ∀ i ∈ F, r ≤ (T i).card) :
    (flagGraphLaw n p).real (cpEvent squarePattern S ∩ (⋃ i ∈ F, graphTestEvent (T i))) ≤
      ((p : ℝ)^4*(1-(p : ℝ))^2)*((F.card : ℝ)*(p : ℝ)^r) := by
  rw [squareRoot_signed_eq S hS]
  have h := graph_signed_root_certificate_count p (squareRootRequired S hS) (squareRootAbsent S hS)
    F T r (fun _ he => not_isDiag_of_mem_reqE he) (fun _ he => not_isDiag_of_mem_nonE he)
    (disjoint_reqE_nonE (S.orderEmbOfFin hS).toEmbedding)
    hT hAT hBT hr
  rw [squareRootRequired_card,squareRootAbsent_card] at h
  exact h


/-- Finite flag rooted grid bound, with the actual square root probability
multiplied only once. The post-root encoding counts pay n^i labels and
3i+1+j additional original edges. -/
theorem square_root_grid_bound {n : ℕ} {κ : Type*} {c ν R : ℝ} (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (S : Finset (Fin n)) (hS : S.card = 4)
    (N K : ℕ) (F : ℕ → ℕ → Finset κ) (T : κ → Finset (Sym2 (Fin n)))
    (hT : ∀ i < N, ∀ j < K, ∀ w ∈ F i j, ∀ e ∈ T w, ¬ e.IsDiag)
    (hAT : ∀ i < N, ∀ j < K, ∀ w ∈ F i j, Disjoint (squareRootRequired S hS) (T w))
    (hBT : ∀ i < N, ∀ j < K, ∀ w ∈ F i j, Disjoint (squareRootAbsent S hS) (T w))
    (hcard : ∀ i < N, ∀ j < K, ∀ w ∈ F i j, 3*i+1+j ≤ (T w).card)
    (hcount : ∀ i < N, ∀ j < K,
      ((F i j).card : ℝ) ≤ (n : ℝ)^i*ν^i*R^(1+j)) :
    (flagGraphLaw n (scaledParam 3 c n)).real
      (cpEvent squarePattern S ∩ (⋃ i ∈ range N, ⋃ j ∈ range K, ⋃ w ∈ F i j, graphTestEvent (T w))) ≤
      ((scaledParam 3 c n : ℝ)^4*(1-(scaledParam 3 c n : ℝ))^2) *
      (∑ i ∈ range N, ∑ j ∈ range K, (ν*c^3)^i*(R*(scaledParam 3 c n : ℝ))^(1+j)) := by
  let p := scaledParam 3 c n
  let a := (p : ℝ)^4*(1-(p : ℝ))^2
  have ha : 0 ≤ a := mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have hpoint : ∀ i < N, ∀ j < K, (flagGraphLaw n p).real
      (cpEvent squarePattern S ∩ (⋃ w ∈ F i j, graphTestEvent (T w))) ≤
      a*((ν*c^3)^i*(R*(p : ℝ))^(1+j)) := by
    intro i hi j hj
    refine (square_root_certificate_count p S hS (F i j) T (3*i+1+j)
      (hT i hi j hj) (hAT i hi j hj) (hBT i hi j hj) (hcard i hi j hj)).trans ?_
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hcount i hi j hj)
      (pow_nonneg p.2.1 _)).trans_eq ?_) ha
    calc
      _ = ((n : ℝ)^i*(p : ℝ)^(3*i+(1+j)))*(ν^i*R^(1+j)) := by rw [← Nat.add_assoc]; ring
      _ = _ := by
        change ((n : ℝ)^i*(scaledParam 3 c n : ℝ)^(3*i+(1+j)))*(ν^i*R^(1+j)) = _
        rw [density_cancel (by norm_num) hn hc hc1, mul_pow, mul_pow]
        dsimp [p]; ring
  have hset : cpEvent squarePattern S ∩
      (⋃ i ∈ range N, ⋃ j ∈ range K, ⋃ w ∈ F i j, graphTestEvent (T w)) =
      ⋃ i ∈ range N, ⋃ j ∈ range K,
        (cpEvent squarePattern S ∩ (⋃ w ∈ F i j, graphTestEvent (T w))) := by
    ext G; simp only [Set.mem_inter_iff, Set.mem_iUnion]
    aesop
  rw [hset]
  calc
    _ ≤ ∑ i ∈ range N, (flagGraphLaw n p).real
        (⋃ j ∈ range K, (cpEvent squarePattern S ∩ (⋃ w ∈ F i j, graphTestEvent (T w)))) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range K, (flagGraphLaw n p).real
        (cpEvent squarePattern S ∩ (⋃ w ∈ F i j, graphTestEvent (T w))) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range K, a*((ν*c^3)^i*(R*(p : ℝ))^(1+j)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpoint i (mem_range.mp hi) j (mem_range.mp hj)
    _ = _ := by simp only [Finset.mul_sum]; rfl

open scoped Classical in
/-- The finite population of bad roots actually realized in the sample. -/
def realizedRoots {Ω α : Type*} (F : Finset α) (E : α → Set Ω) (ω : Ω) : Finset α :=
  F.filter (fun r => ω ∈ E r)

theorem realizedRoots_count {Ω α : Type*} (F : Finset α) (E : α → Set Ω) (ω : Ω) :
    ((realizedRoots F E ω).card : ℝ) = rootEventCount F E ω := by
  classical
  unfold realizedRoots rootEventCount
  simp only [Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Population Markov with a root sampling scale P. If a fixed root is bad
with probability at most P*q, the number of realized bad roots is less than
δ*L*P except with probability q/δ. Importantly the factor P cancels. -/
theorem realizedRoots_population_tail {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Finset α) (E : α → Set Ω)
    {L P q δ : ℝ} (hL : 0 < L) (hP : 0 < P) (hq : 0 ≤ q) (hδ : 0 < δ)
    (hcard : (F.card : ℝ) ≤ L) (hE : ∀ i ∈ F, MeasurableSet (E i))
    (hprob : ∀ i ∈ F, μ.real (E i) ≤ P*q) :
    μ.real {ω | δ*L*P ≤ (realizedRoots F E ω).card} ≤ q/δ := by
  have hset : {ω | δ*L*P ≤ (realizedRoots F E ω).card} =
    {ω | δ*L*P ≤ rootEventCount F E ω} := by ext ω; simp [realizedRoots_count]
  rw [hset]
  refine (rootEventCount_markov μ F E hE (by positivity : 0 < δ*L*P)).trans ?_
  calc
    _ ≤ ((F.card : ℝ)*(P*q))/(δ*L*P) :=
      div_le_div_of_nonneg_right (finite_root_mass_bound μ F E (P*q) hprob) (by positivity)
    _ ≤ (L*(P*q))/(δ*L*P) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (mul_nonneg hP.le hq)) (by positivity)
    _ = _ := by field_simp [hL.ne',hP.ne',hδ.ne']


/-- The actual local-certificate event at a specified square root. -/
def flagRootGridEvent {n : ℕ} {κ : Type*} (S : Finset (Fin n))
    (N K : ℕ) (F : ℕ → ℕ → Finset κ) (T : κ → Finset (Sym2 (Fin n))) : Set (SimpleGraph (Fin n)) :=
  cpEvent squarePattern S ∩ (⋃ i ∈ range N, ⋃ j ∈ range K, ⋃ w ∈ F i j, graphTestEvent (T w))

/-- The actual LM local-certificate event at a specified root. Absence can be
ignored for the upper bound, so only the additional original tests are listed. -/
def lmRootGridEvent {n : ℕ} {κ : Type*}
    (N K : ℕ) (F : ℕ → ℕ → Finset κ) (T : κ → Finset (Finset (Fin n))) : Set (Set (Finset (Fin n))) :=
  ⋃ i ∈ range N, ⋃ j ∈ range K, ⋃ w ∈ F i j, testEvent (T w)

/-- Uniform flag rooted certificate count implies a negligible *population* of
bad square roots, with normalization n⁴p⁴. This is the proof step after the
geometric encoding estimate and before selecting a surviving root. -/
theorem flag_bad_root_population_vanish {κ : ℕ → Type*} {c ν C δ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hr : 0 ≤ ν*c^3) (hr1 : ν*c^3 < 1)
    (k : ℕ) (N K : ℕ → ℕ)
    (F : ∀ n, Finset (Fin n) → ℕ → ℕ → Finset (κ n))
    (T : ∀ n, Finset (Fin n) → κ n → Finset (Sym2 (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, ∀ e ∈ T n S w, ¬ e.IsDiag)
    (hAT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), ∀ hS : S.card = 4,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, Disjoint (squareRootRequired S hS) (T n S w))
    (hBT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), ∀ hS : S.card = 4,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, Disjoint (squareRootAbsent S hS) (T n S w))
    (hcard : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, 3*i+1+j ≤ (T n S w).card)
    (hcount : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ((F n S i j).card : ℝ) ≤
        (n : ℝ)^i*ν^i*(C*(Real.log (n : ℝ))^k)^(1+j)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | δ*(n : ℝ)^4*(scaledParam 3 c n : ℝ)^4 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (fun S => flagRootGridEvent S (N n) (K n) (F n S) (T n S)) G).card}) atTop (𝓝 0) := by
  let t (n : ℕ) := C*(Real.log (n : ℝ))^k*(scaledParam 3 c n : ℝ)
  let q (n : ℕ) := ∑ i ∈ range (N n), ∑ j ∈ range (K n), (ν*c^3)^i*t n^(1+j)
  have ht := polylog_test_factor_tendsto_zero (by norm_num : 0 < 3) hc.le hc1 C k
  have ht0 : ∀ᶠ n : ℕ in atTop, 0 ≤ t n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _))
      (scaledParam 3 c n).property.1
  have hq : Tendsto q atTop (𝓝 0) := rooted_grid_vanish hr hr1 t ht0 ht N K
  have hlim : Tendsto (fun n => q n/δ) atTop (𝓝 0) := by simpa using hq.div_const δ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, ht0, hT,hAT,hBT,hcard,hcount] with n hn ht0n hTn hATn hBTn hcardn hcountn
  let p := scaledParam 3 c n
  have hp : 0 < (p : ℝ) := by dsimp [p]; rw [scaledParam_coe hn hc.le hc1]; positivity
  have hq0 : 0 ≤ q n := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg hr _) (pow_nonneg ht0n _)
  have hprob : ∀ S ∈ powersetCard 4 (univ : Finset (Fin n)),
      (flagGraphLaw n p).real (flagRootGridEvent S (N n) (K n) (F n S) (T n S)) ≤
        (p : ℝ)^4*q n := by
    intro S hS
    have hS' := (mem_powersetCard.mp hS).2
    have h := square_root_grid_bound hn hc.le hc1 S hS' (N n) (K n) (F n S) (T n S)
      (hTn S hS') (hATn S hS') (hBTn S hS') (hcardn S hS') (hcountn S hS')
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hq0)
    calc
      (p : ℝ)^4*(1-(p : ℝ))^2 ≤ (p : ℝ)^4*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))
          (pow_nonneg p.2.1 _)
      _ = _ := mul_one _
  exact realizedRoots_population_tail (flagGraphLaw n p) (powersetCard 4 (univ : Finset (Fin n)))
    (fun S => flagRootGridEvent S (N n) (K n) (F n S) (T n S))
    (by positivity : 0 < (n : ℝ)^4) (pow_pos hp _) hq0 hδ
    (by rw [card_powersetCard,card_univ,Fintype.card_fin]; exact_mod_cast Nat.choose_le_pow n 4)
    (fun _ _ => (Set.toFinite _).measurableSet) hprob

/-- Uniform LM rooted certificate count implies a negligible population of bad
triangle roots, normalized by n³. The absent root has no test factor to pay. -/
theorem lm_bad_root_population_vanish {κ : ℕ → Type*} {c ν C δ : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hr : 0 ≤ ν*c^2) (hr1 : ν*c^2 < 1)
    (k : ℕ) (N K : ℕ → ℕ)
    (F : ∀ n, Finset (Fin n) → ℕ → ℕ → Finset (κ n))
    (T : ∀ n, Finset (Fin n) → κ n → Finset (Finset (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, ∀ e ∈ T n S w, e.card = 3)
    (hcard : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, 2*i+1+j ≤ (T n S w).card)
    (hcount : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ((F n S i j).card : ℝ) ≤
        (n : ℝ)^i*ν^i*(C*(Real.log (n : ℝ))^k)^(1+j)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | δ*(n : ℝ)^3 ≤ (realizedRoots (triangleRoots n)
        (fun S => lmRootGridEvent (N n) (K n) (F n S) (T n S)) Y).card}) atTop (𝓝 0) := by
  let t (n : ℕ) := C*(Real.log (n : ℝ))^k*(scaledParam 2 c n : ℝ)
  let q (n : ℕ) := ∑ i ∈ range (N n), ∑ j ∈ range (K n), (ν*c^2)^i*t n^(1+j)
  have ht := polylog_test_factor_tendsto_zero (by norm_num : 0 < 2) hc hc1 C k
  have ht0 : ∀ᶠ n : ℕ in atTop, 0 ≤ t n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _))
      (scaledParam 2 c n).property.1
  have hq : Tendsto q atTop (𝓝 0) := rooted_grid_vanish hr hr1 t ht0 ht N K
  have hlim : Tendsto (fun n => q n/δ) atTop (𝓝 0) := by simpa using hq.div_const δ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, ht0,hT,hcard,hcount] with n hn ht0n hTn hcardn hcountn
  let p := scaledParam 2 c n
  have hq0 : 0 ≤ q n := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (pow_nonneg hr _) (pow_nonneg ht0n _)
  have hprob : ∀ S ∈ triangleRoots n, (lmLaw n p).real
      (lmRootGridEvent (N n) (K n) (F n S) (T n S)) ≤ 1*q n := by
    intro S hS
    rw [one_mul]
    exact rooted_certificate_grid_bound {e : Finset (Fin n) | e.card = 3}
      (by norm_num : 0 < 2) hn hc hc1 (N n) (K n) (F n S) (T n S)
      (hTn S hS) (hcardn S hS) (hcountn S hS)
  have h := realizedRoots_population_tail (lmLaw n p) (triangleRoots n)
    (fun S => lmRootGridEvent (N n) (K n) (F n S) (T n S))
    (by positivity : 0 < (n : ℝ)^3) zero_lt_one hq0 hδ
    (by rw [triangleRoots_card]; exact_mod_cast Nat.choose_le_pow n 3)
    (fun _ _ => (Set.toFinite _).measurableSet) hprob
  simpa only [mul_one] using h


/-- Once the actual rooted certificate population is negligible, every small
adaptive exceptional label set leaves a chordless square not carrying one of
the listed certificates. This is independent of what the certificates mean
topologically. -/
theorem flag_survivor_of_root_population {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : ∀ n, Finset (Fin n) → Set (SimpleGraph (Fin n)))
    (hbad : Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (E n) G).card}) atTop (𝓝 0)) :
    WHP (scaledParam 3 c) (fun n G => ∀ U : Finset (Fin n),
      (U.card : ℝ) ≤ (n : ℝ)/10000000 →
      ∃ S ∈ squareCopies G, Disjoint S U ∧ G ∉ E n S) := by
  classical
  let Good (n : ℕ) (G : SimpleGraph (Fin n)) := ∀ U : Finset (Fin n), ∀ bad : Finset (Finset (Fin n)),
    (U.card : ℝ) ≤ (n : ℝ)/10000000 →
    (bad.card : ℝ) ≤ (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 →
    ∃ S ∈ squareCopies G, Disjoint S U ∧ S ∉ bad
  let Bad (n : ℕ) : Set (SimpleGraph (Fin n)) := {G |
     (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤
       (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (E n) G).card}
  have hGood : WHP (scaledParam 3 c) Good := whp_robust_square_supply_avoiding_bad hc hc1
  have hzero := negligible_union (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => {G | ¬ Good n G}) Bad (whp_iff_tendsto_zero.mp hGood) hbad
  apply whp_iff_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  by_contra h
  have hGood' : Good n G := by
    by_contra hn
    exact h (Set.mem_union_left _ hn)
  have hB : ((realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (E n) G).card : ℝ) ≤
      (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 := by
    have hn : ¬ G ∈ Bad n := fun hB => h (Set.mem_union_right _ hB)
    change ¬ ((n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤
      (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (E n) G).card) at hn
    exact (lt_of_not_ge hn).le
  apply hG
  intro U hU
  obtain ⟨S,hS,hD,hnb⟩ := hGood' U _ hU hB
  refine ⟨S,hS,hD,?_⟩
  intro hE
  exact hnb (mem_filter.mpr ⟨(mem_filter.mp hS).1,hE⟩)

/-- LM analogue: a negligible actual population of certificate-bearing roots
leaves an absent triangular root outside every small adaptive exceptional set. -/
theorem lm_survivor_of_root_population {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (E : ∀ n, Finset (Fin n) → Set (Set (Finset (Fin n))))
    (hbad : Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n : ℝ)^3/192 ≤ (realizedRoots (triangleRoots n) (E n) Y).card}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∀ U : Finset (Fin n), (U.card : ℝ) ≤ (n : ℝ)/1000 →
        ∃ t ∈ triangleRoots n, t ∉ Y ∧ Disjoint t U ∧ Y ∉ E n t}) atTop (𝓝 1) := by
  classical
  let Good (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∀ U : Finset (Fin n),
    ∀ bad : Finset (Finset (Fin n)), (U.card : ℝ) ≤ (n : ℝ)/1000 →
    (bad.card : ℝ) ≤ (n : ℝ)^3/192 → ∃ t ∈ triangleRoots n, t ∉ Y ∧ Disjoint t U ∧ t ∉ bad}
  let Bad (n : ℕ) : Set (Set (Finset (Fin n))) := {Y |
    (n : ℝ)^3/192 ≤ (realizedRoots (triangleRoots n) (E n) Y).card}
  have hGood : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (Good n)) atTop (𝓝 1) :=
    lm_robust_absent_triangle_supply hc hc1
  have hGoodcompl : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (Good n)ᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hGood
    simp only [sub_self] at h
    refine h.congr ?_
    intro n
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hzero := negligible_union (fun n => lmLaw n (scaledParam 2 c n))
    (fun n => (Good n)ᶜ) Bad hGoodcompl hbad
  refine tendsto_prob_one_of_bad (fun n => lmLaw n (scaledParam 2 c n)) _ _
    (fun _ => (Set.toFinite _).measurableSet) hzero (Eventually.of_forall fun n => ?_)
  intro Y hY
  by_contra h
  have hGood' : Y ∈ Good n := by
    by_contra hn
    exact h (Set.mem_union_left _ hn)
  have hB : ((realizedRoots (triangleRoots n) (E n) Y).card : ℝ) ≤ (n : ℝ)^3/192 := by
    have hn : ¬ Y ∈ Bad n := fun hB => h (Set.mem_union_right _ hB)
    change ¬ ((n : ℝ)^3/192 ≤ (realizedRoots (triangleRoots n) (E n) Y).card) at hn
    exact (lt_of_not_ge hn).le
  apply hY
  intro U hU
  obtain ⟨S,hS,hAbsent,hD,hnb⟩ := hGood' U _ hU hB
  refine ⟨S,hS,hAbsent,hD,?_⟩
  intro hE
  exact hnb (mem_filter.mpr ⟨hS,hE⟩)

end RandomThresholds
