module

public import Mathlib.Data.Nat.Choose.Cast
public import TopComb.Probability.RandomGraph.Janson

/-!
# Upper tails of counts of increasing events by high moments

Let `X = ∑_{i ∈ s} 1[A_i ⊆ E(G)]` (`evCount`) with `A_i ⊆ pairsIn U_i` and `|U_i| ≤ h`. If for
every set `W` of at most `K` vertices the extension sum `∑_i p^{|A_i ∖ pairsIn W|}` is at most `B`,
then `E[X^r] ≤ B^r` whenever `(r − 1) h ≤ K` (`integral_evCount_pow_le`): adding one more event to
a family whose pairs lie inside `W` costs at most the extension sum at `W`.

`wop_evCount_le`: in `G(n, n^{-α})`, if the extension sums are `O(n^Φ)` for every fixed bound on
`|W|`, then with overwhelming probability `X ≤ n^{Φ + δ}` for every `δ > 0` (Markov's inequality
for a moment of order `r > M / δ`).

`wop_cliqueCount_le`: the number of `k`-cliques is at most `n^{max(φ(k), 0) + δ}` with
overwhelming probability, where `φ(k) = k − α C(k, 2)`: the extension sum over `k`-sets meeting
`W` in `t` vertices is `O(n^{φ(k) − φ(t)})` and `φ(t) ≥ min(φ(k), 0)` for `t ≤ k`.
-/

@[expose] public section

noncomputable section

namespace TopComb.RandomGraph

open MeasureTheory ProbabilityTheory Filter SimpleGraph unitInterval Finset
open scoped Finset

/-! ### Finite conjunctions -/

/-- A fixed finite conjunction of properties that hold with overwhelming probability holds with
overwhelming probability. -/
theorem WOP.finset_forall {p : ℕ → I} {κ : Type*} (s : Finset κ)
    {P : κ → ∀ n, SimpleGraph (Fin n) → Prop} (h : ∀ k ∈ s, WOP p (P k)) :
    WOP p fun n G => ∀ k ∈ s, P k n G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact SuperPolySmall.of_nonpos (Eventually.of_forall fun n => by simp)
  | insert a s ha ih =>
    refine ((h a (mem_insert_self a s)).and
      (ih fun k hk => h k (mem_insert_of_mem hk))).mono fun n G hG k hk => ?_
    rcases mem_insert.mp hk with rfl | hk
    · exact hG.1
    · exact hG.2 k hk

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type*}

/-! ### The moment bound -/

/-- **Moment bound for counts of increasing events.** -/
theorem sum_indicator_mul_evCount_pow_le (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (U : ι → Finset V) (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag)
    (hAU : ∀ i ∈ s, A i ⊆ pairsIn (U i)) {h K : ℕ} (hU : ∀ i ∈ s, #(U i) ≤ h) {B : ℝ}
    (hB : ∀ W : Finset V, #W ≤ K → ∑ i ∈ s, (p : ℝ) ^ #(A i \ pairsIn W) ≤ B) :
    ∀ r : ℕ, ∀ (R : Finset (Sym2 V)) (W : Finset V), (∀ e ∈ R, ¬ e.IsDiag) → R ⊆ pairsIn W →
      #W + r * h ≤ K + h →
      ∑ G, {G : SimpleGraph V | ∀ e ∈ R, e ∈ G.edgeSet}.indicator (bwt p) G *
          evCount A s G ^ r ≤ (p : ℝ) ^ #R * B ^ r := by
  intro r
  induction r with
  | zero =>
    intro R W hR _ _
    simp only [pow_zero, mul_one]
    rw [← real_eq_sum_bwt, real_forall_mem_edgeSet p hR]
  | succ r ih =>
    intro R W hR hRW hW
    have hWK : #W ≤ K := by nlinarith
    have hBW := hB W hWK
    have hB0 : 0 ≤ B := le_trans (sum_nonneg fun i _ => pow_nonneg p.2.1 _) hBW
    -- split the last factor of `X^{r+1}` over the events
    have hsplit : ∀ G, {G : SimpleGraph V | ∀ e ∈ R, e ∈ G.edgeSet}.indicator (bwt p) G *
        evCount A s G ^ (r + 1) = ∑ i ∈ s,
          {G : SimpleGraph V | ∀ e ∈ R ∪ A i, e ∈ G.edgeSet}.indicator (bwt p) G *
            evCount A s G ^ r := by
      intro G
      rw [pow_succ, evCount, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hGR : ∀ e ∈ R, e ∈ G.edgeSet
      · by_cases hGi : ∀ e ∈ A i, e ∈ G.edgeSet
        · have hU' : ∀ e ∈ R ∪ A i, e ∈ G.edgeSet := fun e he =>
            (mem_union.mp he).elim (hGR e) (hGi e)
          rw [Set.indicator_of_mem (show G ∈ {G : SimpleGraph V | ∀ e ∈ R, e ∈ G.edgeSet} from hGR),
            Set.indicator_of_mem (show G ∈ {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from hGi),
            Set.indicator_of_mem
              (show G ∈ {G : SimpleGraph V | ∀ e ∈ R ∪ A i, e ∈ G.edgeSet} from hU'),
            Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem
            (show G ∉ {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from hGi),
            Set.indicator_of_notMem (show G ∉ {G : SimpleGraph V | ∀ e ∈ R ∪ A i,
              e ∈ G.edgeSet} from fun h => hGi fun e he => h e (mem_union_right _ he))]
          simp only [mul_zero, zero_mul]
      · rw [Set.indicator_of_notMem
          (show G ∉ {G : SimpleGraph V | ∀ e ∈ R, e ∈ G.edgeSet} from hGR),
          Set.indicator_of_notMem (show G ∉ {G : SimpleGraph V | ∀ e ∈ R ∪ A i,
            e ∈ G.edgeSet} from fun h => hGR fun e he => h e (mem_union_left _ he)),
          zero_mul, zero_mul]
    rw [sum_congr rfl fun G _ => hsplit G, sum_comm]
    calc ∑ i ∈ s, ∑ G, {G : SimpleGraph V | ∀ e ∈ R ∪ A i, e ∈ G.edgeSet}.indicator (bwt p) G *
            evCount A s G ^ r
        ≤ ∑ i ∈ s, (p : ℝ) ^ #(R ∪ A i) * B ^ r := by
          refine sum_le_sum fun i hi => ih (R ∪ A i) (W ∪ U i) ?_ ?_ ?_
          · intro e he
            exact (mem_union.mp he).elim (hR e) (hA i hi e)
          · exact union_subset (hRW.trans (pairsIn_mono subset_union_left))
              ((hAU i hi).trans (pairsIn_mono subset_union_right))
          · have := card_union_le W (U i)
            have := hU i hi
            nlinarith
      _ ≤ ∑ i ∈ s, (p : ℝ) ^ #R * (p : ℝ) ^ #(A i \ pairsIn W) * B ^ r := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have hcard : #(R ∪ A i) = #R + #(A i \ R) := by
            rw [union_comm, ← card_sdiff_add_card, add_comm]
          rw [hcard, pow_add]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.2.1 p.2.2 ?_)
            (pow_nonneg p.2.1 _)
          exact card_le_card (sdiff_subset_sdiff subset_rfl hRW)
      _ = (p : ℝ) ^ #R * (∑ i ∈ s, (p : ℝ) ^ #(A i \ pairsIn W)) * B ^ r := by
          rw [mul_sum, sum_mul]
      _ ≤ (p : ℝ) ^ #R * B * B ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBW (pow_nonneg p.2.1 _))
            (pow_nonneg hB0 _)
      _ = (p : ℝ) ^ #R * B ^ (r + 1) := by ring

/-- `E[X^r] ≤ B^r` when the extension sums at every set of at most `(r − 1) h` vertices are at
most `B`. -/
theorem integral_evCount_pow_le (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (U : ι → Finset V) (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag)
    (hAU : ∀ i ∈ s, A i ⊆ pairsIn (U i)) {h K : ℕ} (hU : ∀ i ∈ s, #(U i) ≤ h) {B : ℝ}
    (hB : ∀ W : Finset V, #W ≤ K → ∑ i ∈ s, (p : ℝ) ^ #(A i \ pairsIn W) ≤ B) {r : ℕ}
    (hr : r * h ≤ K + h) :
    ∑ G, bwt p G * evCount A s G ^ r ≤ B ^ r := by
  have := sum_indicator_mul_evCount_pow_le p A s U hA hAU hU hB r ∅ ∅ (by simp) (by simp)
    (by simpa using hr)
  simpa using this

/-- **Markov's inequality for a moment.** -/
theorem real_evCount_gt_le (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι) {a : ℝ}
    (ha : 0 < a) (r : ℕ) :
    (G(V, p)).real {G | ¬ evCount A s G ≤ a} ≤ (∑ G, bwt p G * evCount A s G ^ r) / a ^ r := by
  rw [real_eq_sum_bwt, le_div_iff₀ (pow_pos ha r), sum_mul]
  refine sum_le_sum fun G _ => ?_
  by_cases hG : G ∈ {G | ¬ evCount A s G ≤ a}
  · rw [Set.indicator_of_mem hG]
    have hX : a < evCount A s G := not_le.mp hG
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hX.le r) (bwt_nonneg p G)
  · rw [Set.indicator_of_notMem hG, zero_mul]
    exact mul_nonneg (bwt_nonneg p G) (pow_nonneg (evCount_nonneg A s G) r)

/-! ### Overwhelming probability -/

/-- **Upper tail with overwhelming probability.** If, for every fixed bound `K` on `|W|`, the
extension sums `∑_i p^{|A_i ∖ pairsIn W|}` in `G(n, n^{-α})` are eventually at most `C n^Φ`, then
for every `δ > 0`, with overwhelming probability `X ≤ n^{Φ + δ}`. -/
theorem wop_evCount_le {α Φ : ℝ} {κ : ℕ → Type*} (s : ∀ n, Finset (κ n))
    (A : ∀ n, κ n → Finset (Sym2 (Fin n))) (U : ∀ n, κ n → Finset (Fin n)) {h : ℕ}
    (hA : ∀ n, ∀ i ∈ s n, ∀ e ∈ A n i, ¬ e.IsDiag)
    (hAU : ∀ n, ∀ i ∈ s n, A n i ⊆ pairsIn (U n i)) (hU : ∀ n, ∀ i ∈ s n, #(U n i) ≤ h)
    (hB : ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ W : Finset (Fin n), #W ≤ K →
      ∑ i ∈ s n, (pw α n : ℝ) ^ #(A n i \ pairsIn W) ≤ C * (n : ℝ) ^ Φ)
    {δ : ℝ} (hδ : 0 < δ) :
    WOP (pw α) fun n G => evCount (A n) (s n) G ≤ (n : ℝ) ^ (Φ + δ) := by
  intro M
  obtain ⟨r, hr⟩ := exists_nat_gt (((M : ℝ) + 1) / δ)
  have hrδ : (M : ℝ) + 1 ≤ r * δ := by
    rw [div_lt_iff₀ hδ] at hr; linarith
  obtain ⟨C, hC⟩ := hB (r * h)
  filter_upwards [hC, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (|C| ^ r)] with n hCn hn1 hnC
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set B := C * (n : ℝ) ^ Φ
  have hmom := integral_evCount_pow_le (pw α n) (A n) (s n) (U n) (hA n) (hAU n) (hU n)
    (K := r * h) (B := B) (r := r) hCn (by nlinarith)
  have hmk := real_evCount_gt_le (pw α n) (A n) (s n) (a := (n : ℝ) ^ (Φ + δ))
    (Real.rpow_pos_of_pos hn0 _) r
  refine hmk.trans ?_
  have hpow : ((n : ℝ) ^ (Φ + δ)) ^ r = ((n : ℝ) ^ Φ) ^ r * ((n : ℝ) ^ δ) ^ r := by
    rw [Real.rpow_add hn0, mul_pow]
  have hnδ : (n : ℝ) ^ ((M : ℝ) + 1) ≤ ((n : ℝ) ^ δ) ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hn1' hrδ
  have hΦ : 0 < ((n : ℝ) ^ Φ) ^ r := pow_pos (Real.rpow_pos_of_pos hn0 _) r
  have hδr : 0 < ((n : ℝ) ^ δ) ^ r := pow_pos (Real.rpow_pos_of_pos hn0 _) r
  rw [div_le_iff₀ (pow_pos (Real.rpow_pos_of_pos hn0 _) r)]
  refine hmom.trans ?_
  rw [hpow]
  have hBr : B ^ r ≤ |C| ^ r * ((n : ℝ) ^ Φ) ^ r := by
    rw [show B = C * (n : ℝ) ^ Φ from rfl, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ hΦ.le
    calc C ^ r ≤ |C ^ r| := le_abs_self _
      _ = |C| ^ r := abs_pow C r
  have hMn : (n : ℝ) ^ ((M : ℝ) + 1) = (n : ℝ) * (n : ℝ) ^ M := by
    rw [Real.rpow_add hn0, Real.rpow_one, Real.rpow_natCast, mul_comm]
  have hinv : ((n : ℝ)⁻¹) ^ M * (n : ℝ) ^ M = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hn0.ne', one_pow]
  calc B ^ r ≤ |C| ^ r * ((n : ℝ) ^ Φ) ^ r := hBr
    _ ≤ (n : ℝ) * ((n : ℝ) ^ Φ) ^ r := mul_le_mul_of_nonneg_right hnC hΦ.le
    _ = ((n : ℝ)⁻¹) ^ M * (((n : ℝ) ^ Φ) ^ r * ((n : ℝ) * (n : ℝ) ^ M)) := by
        rw [show ((n : ℝ)⁻¹) ^ M * (((n : ℝ) ^ Φ) ^ r * ((n : ℝ) * (n : ℝ) ^ M)) =
          (((n : ℝ)⁻¹) ^ M * (n : ℝ) ^ M) * ((n : ℝ) * ((n : ℝ) ^ Φ) ^ r) by ring, hinv, one_mul]
    _ ≤ ((n : ℝ)⁻¹) ^ M * (((n : ℝ) ^ Φ) ^ r * ((n : ℝ) ^ δ) ^ r) := by
        rw [← hMn]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnδ hΦ.le) (by positivity)

/-! ### Cliques -/

/-- The `k`-sets meeting a fixed set `W` in exactly `t` elements: at most `2^{|W|} |V|^{k − t}`. -/
theorem card_powersetCard_filter_inter_le (W : Finset V) (k t : ℕ) :
    #((powersetCard k (univ : Finset V)).filter fun S => #(S ∩ W) = t) ≤
      2 ^ #W * Fintype.card V ^ (k - t) := by
  have hmaps : ∀ S ∈ (powersetCard k (univ : Finset V)).filter (fun S => #(S ∩ W) = t),
      (S ∩ W, S \ W) ∈ W.powerset ×ˢ powersetCard (k - t) univ := by
    intro S hS
    obtain ⟨hS, ht⟩ := mem_filter.1 hS
    have hc := (mem_powersetCard.1 hS).2
    have := card_sdiff_add_card_inter S W
    exact mem_product.2 ⟨mem_powerset.2 inter_subset_right,
      mem_powersetCard.2 ⟨subset_univ _, show #(S \ W) = k - t by omega⟩⟩
  have hinj : Set.InjOn (fun S => (S ∩ W, S \ W))
      ((powersetCard k (univ : Finset V)).filter fun S => #(S ∩ W) = t) := by
    intro S₁ _ S₂ _ h
    simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter S₁ W, ← sdiff_union_inter S₂ W, h.1, h.2]
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powerset, card_powersetCard, card_univ] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

/-- The number of `k`-cliques of `G`. -/
def cliqueCount (k : ℕ) (G : SimpleGraph V) : ℝ :=
  evCount pairsIn (powersetCard k (univ : Finset V)) G

omit [Fintype V] [DecidableEq V] in
/-- `φ(t) ≥ min(φ(k), 0)` for `t ≤ k`, where `φ(j) = j − α C(j, 2)`. -/
theorem sub_choose_two_le_max {α : ℝ} (hα : 0 ≤ α) {t k : ℕ} (htk : t ≤ k) :
    ((k : ℝ) - α * k.choose 2) - ((t : ℝ) - α * t.choose 2) ≤
      max ((k : ℝ) - α * k.choose 2) 0 := by
  have hk2 : (k.choose 2 : ℝ) = k * (k - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have ht2 : (t.choose 2 : ℝ) = t * (t - 1) / 2 := by
    rw [Nat.cast_choose_two]
  rw [hk2, ht2]
  have htk' : (t : ℝ) ≤ k := by exact_mod_cast htk
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  -- `k φ(t) − t φ(k) = α t k (k − t) / 2 ≥ 0`
  have key : (t : ℝ) * ((k : ℝ) - α * (k * (k - 1) / 2)) ≤
      (k : ℝ) * ((t : ℝ) - α * (t * (t - 1) / 2)) := by
    have : (k : ℝ) * ((t : ℝ) - α * (t * (t - 1) / 2)) -
        (t : ℝ) * ((k : ℝ) - α * (k * (k - 1) / 2)) = α * t * k * (k - t) / 2 := by ring
    have hnn : 0 ≤ α * t * k * (k - t) / 2 := by
      have : 0 ≤ (k : ℝ) - t := by linarith
      positivity
    linarith
  rcases le_or_gt 0 ((k : ℝ) - α * (k * (k - 1) / 2)) with h | h
  · rw [max_eq_left h]
    rcases eq_or_lt_of_le (Nat.cast_nonneg k : (0 : ℝ) ≤ k) with hk | hk
    · have : (t : ℝ) = 0 := le_antisymm (hk ▸ htk') ht0
      rw [this, ← hk]; norm_num
    · have : 0 ≤ (t : ℝ) - α * (t * (t - 1) / 2) := by
        by_contra hneg
        replace hneg := not_le.mp hneg
        have h1 : (k : ℝ) * ((t : ℝ) - α * (t * (t - 1) / 2)) < 0 := mul_neg_of_pos_of_neg hk hneg
        have h2 : 0 ≤ (t : ℝ) * ((k : ℝ) - α * (k * (k - 1) / 2)) := mul_nonneg ht0 h
        linarith
      linarith
  · rw [max_eq_right h.le]
    rcases eq_or_lt_of_le (Nat.cast_nonneg k : (0 : ℝ) ≤ k) with hk | hk
    · have : (t : ℝ) = 0 := le_antisymm (hk ▸ htk') ht0
      rw [this, ← hk]; norm_num
    · -- `k φ(t) ≥ t φ(k) ≥ k φ(k)` since `φ(k) < 0` and `t ≤ k`
      have h3 : (k : ℝ) * ((k : ℝ) - α * (k * (k - 1) / 2)) ≤
          (t : ℝ) * ((k : ℝ) - α * (k * (k - 1) / 2)) :=
        mul_le_mul_of_nonpos_right htk' h.le
      have h4 : (k : ℝ) * ((k : ℝ) - α * (k * (k - 1) / 2)) ≤
          (k : ℝ) * ((t : ℝ) - α * (t * (t - 1) / 2)) := h3.trans key
      have := le_of_mul_le_mul_left h4 hk
      linarith

/-- **Clique counts.** For `α ≥ 0` and `δ > 0`, with overwhelming probability `G(n, n^{-α})` has
at most `n^{max(k − α C(k, 2), 0) + δ}` cliques with `k` vertices. -/
theorem wop_cliqueCount_le {α : ℝ} (hα : 0 ≤ α) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    WOP (pw α) fun n G =>
      cliqueCount k G ≤ (n : ℝ) ^ (max ((k : ℝ) - α * k.choose 2) 0 + δ) := by
  refine wop_evCount_le (fun n => powersetCard k (univ : Finset (Fin n))) (fun _ S => pairsIn S)
    (fun _ S => S) (h := k) (fun n S _ e he => not_isDiag_of_mem_pairsIn he)
    (fun _ _ _ => subset_rfl) (fun n S hS => (mem_powersetCard.mp hS).2.le) ?_ hδ
  intro K
  refine ⟨(k + 1) * 2 ^ K, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1 W hW
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set Φ := max ((k : ℝ) - α * k.choose 2) 0
  have hmaps : ∀ S ∈ powersetCard k (univ : Finset (Fin n)), #(S ∩ W) ∈ range (k + 1) := by
    intro S hS
    exact mem_range.2 (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
      (mem_powersetCard.mp hS).2.le))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ t ∈ range (k + 1), ∑ S ∈ (powersetCard k univ).filter (fun S => #(S ∩ W) = t),
        (pw α n : ℝ) ^ #(pairsIn S \ pairsIn W)
      ≤ ∑ _t ∈ range (k + 1), (2 : ℝ) ^ K * (n : ℝ) ^ Φ := by
        refine sum_le_sum fun t ht => ?_
        have htk : t ≤ k := Nat.lt_succ_iff.1 (mem_range.1 ht)
        have hterm : ∀ S ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun S => #(S ∩ W) = t),
            (pw α n : ℝ) ^ #(pairsIn S \ pairsIn W) =
              (n : ℝ) ^ (-(α * ((k.choose 2 : ℕ) : ℝ) - α * ((t.choose 2 : ℕ) : ℝ))) := by
          intro S hS
          obtain ⟨hS, hSt⟩ := mem_filter.1 hS
          have hSk := (mem_powersetCard.mp hS).2
          have hc : #(pairsIn S \ pairsIn W) = k.choose 2 - t.choose 2 := by
            have hI : pairsIn S ∩ pairsIn W = pairsIn (S ∩ W) := by
              ext e
              simp only [mem_inter, mem_pairsIn]
              constructor
              · rintro ⟨⟨h, hs⟩, -, ht⟩
                exact ⟨h, fun v hv => ⟨hs v hv, ht v hv⟩⟩
              · rintro ⟨h, hst⟩
                exact ⟨⟨h, fun v hv => (hst v hv).1⟩, h, fun v hv => (hst v hv).2⟩
            have h1 := card_sdiff_add_card_inter (pairsIn S) (pairsIn W)
            rw [hI, card_pairsIn, card_pairsIn, hSk, hSt] at h1
            omega
          have hle : t.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 htk
          rw [hc, pw_pow hα hn1]
          congr 1
          push_cast [Nat.cast_sub hle]
          ring
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
        have hcard := card_powersetCard_filter_inter_le W k t
        rw [Fintype.card_fin] at hcard
        have hcard' : (#((powersetCard k (univ : Finset (Fin n))).filter
            fun S => #(S ∩ W) = t) : ℝ) ≤ 2 ^ K * (n : ℝ) ^ ((k : ℝ) - t) := by
          have h1 : ((2 ^ #W * n ^ (k - t) : ℕ) : ℝ) ≤ 2 ^ K * (n : ℝ) ^ ((k : ℝ) - t) := by
            push_cast
            rw [← Nat.cast_sub htk, Real.rpow_natCast]
            gcongr
            norm_num
          exact (Nat.cast_le.mpr hcard).trans h1
        calc (#((powersetCard k (univ : Finset (Fin n))).filter fun S => #(S ∩ W) = t) : ℝ) *
              (n : ℝ) ^ (-(α * ((k.choose 2 : ℕ) : ℝ) - α * ((t.choose 2 : ℕ) : ℝ)))
            ≤ 2 ^ K * (n : ℝ) ^ ((k : ℝ) - t) *
                (n : ℝ) ^ (-(α * ((k.choose 2 : ℕ) : ℝ) - α * ((t.choose 2 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard' (Real.rpow_nonneg hn0.le _)
          _ = 2 ^ K * (n : ℝ) ^ (((k : ℝ) - α * k.choose 2) - ((t : ℝ) - α * t.choose 2)) := by
              rw [mul_assoc, ← Real.rpow_add hn0]
              congr 2
              ring
          _ ≤ 2 ^ K * (n : ℝ) ^ Φ := by
              gcongr
              exact sub_choose_two_le_max hα htk
    _ = ((k + 1) * 2 ^ K) * (n : ℝ) ^ Φ := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end TopComb.RandomGraph
