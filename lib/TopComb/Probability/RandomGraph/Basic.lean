module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Random graphs: "with high probability" and "with overwhelming probability"

The asymptotic vocabulary for statements about the binomial random graph `G(n, p)` (Mathlib's
`SimpleGraph.binomialRandom (Fin n) p`, notation `G(V, p)`):

* `SuperPolySmall f`: `f n ≤ n^{-M}` for all large `n`, for every `M` (that is, `f = n^{-ω(1)}`);
* `pw α n`: the edge probability `n^{-α}`, as an element of `unitInterval`;
* `WHP p P`: the property `P` of graphs on `Fin n` holds with high probability under
  `G(n, p n)`, i.e. its probability tends to `1`;
* `WOP p P`: `P` holds with overwhelming probability, i.e. its failure probability is
  superpolynomially small.

The main tools are the closure properties of `SuperPolySmall` (sums, polynomial factors, union
bounds over polynomially many events: `SuperPolySmall.sum_card_le`), the basic superpolynomially
small sequences `exp (-c n^ε)` (`SuperPolySmall.exp_neg_rpow`), and the corresponding rules for
`WOP` and `WHP` (`WOP.whp`, `WOP.and`, `WOP.forall_of_card_le`, `WHP.and`, `WHP.mono`).
-/

@[expose] public section

noncomputable section

namespace TopComb.RandomGraph

open MeasureTheory ProbabilityTheory Filter Topology SimpleGraph unitInterval

/-! ### Superpolynomially small sequences -/

/-- A real sequence is superpolynomially small (`n^{-ω(1)}`): for every `M`, eventually
`f n ≤ n^{-M}`. -/
def SuperPolySmall (f : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ ((n : ℝ)⁻¹) ^ M

namespace SuperPolySmall

theorem mono {f g : ℕ → ℝ} (hg : SuperPolySmall g) (h : ∀ᶠ n in atTop, f n ≤ g n) :
    SuperPolySmall f :=
  fun M => ((hg M).and h).mono fun _ hn => hn.2.trans hn.1

theorem zero : SuperPolySmall 0 :=
  fun M => Eventually.of_forall fun n => by simp only [Pi.zero_apply]; positivity

theorem of_nonpos {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ 0) : SuperPolySmall f :=
  zero.mono h

/-- A superpolynomially small sequence times a polynomial `C n^K` (`C ≥ 0`) is superpolynomially
small. -/
theorem const_mul_pow {f : ℕ → ℝ} (hf : SuperPolySmall f) {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    SuperPolySmall fun n => C * (n : ℝ) ^ K * f n := by
  intro M
  filter_upwards [hf (M + K + 1), eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C] with n hn h1 hC'
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  calc C * (n : ℝ) ^ K * f n ≤ C * (n : ℝ) ^ K * ((n : ℝ)⁻¹) ^ (M + K + 1) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = C * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ M := by
        have h : (n : ℝ) ^ K * ((n : ℝ)⁻¹) ^ K = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow]
        rw [pow_add, pow_add, pow_one]
        linear_combination (C * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ M) * h
    _ ≤ (n : ℝ) * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ M := by gcongr
    _ = ((n : ℝ)⁻¹) ^ M := by rw [mul_inv_cancel₀ hpos.ne', one_mul]

theorem const_mul {f : ℕ → ℝ} (hf : SuperPolySmall f) {C : ℝ} (hC : 0 ≤ C) :
    SuperPolySmall fun n => C * f n := by
  simpa using hf.const_mul_pow hC 0

theorem pow_mul {f : ℕ → ℝ} (hf : SuperPolySmall f) (K : ℕ) :
    SuperPolySmall fun n => (n : ℝ) ^ K * f n := by
  simpa using hf.const_mul_pow zero_le_one K

theorem add {f g : ℕ → ℝ} (hf : SuperPolySmall f) (hg : SuperPolySmall g) :
    SuperPolySmall (f + g) := by
  intro M
  filter_upwards [hf (M + 1), hg (M + 1), eventually_ge_atTop 2] with n hf hg h2
  have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hpos : (0 : ℝ) < n := by linarith
  calc f n + g n ≤ 2 * ((n : ℝ)⁻¹) ^ (M + 1) := by linarith
    _ = 2 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ M := by ring
    _ ≤ (n : ℝ) * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ M := by gcongr
    _ = ((n : ℝ)⁻¹) ^ M := by rw [mul_inv_cancel₀ hpos.ne', one_mul]

theorem add' {f g : ℕ → ℝ} (hf : SuperPolySmall f) (hg : SuperPolySmall g) :
    SuperPolySmall fun n => f n + g n :=
  hf.add hg

/-- A fixed finite sum of superpolynomially small sequences is superpolynomially small. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, SuperPolySmall (f i)) : SuperPolySmall fun n => ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add'
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Union bound over polynomially many terms.** If the number of terms is at most `C n^K` and
each term is bounded by a superpolynomially small `q n`, the sum is superpolynomially small. -/
theorem sum_card_le {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {f : ∀ n, ι n → ℝ} {q : ℕ → ℝ}
    (hq : SuperPolySmall q) (C K : ℕ)
    (hcard : ∀ᶠ n in atTop, Fintype.card (ι n) ≤ C * n ^ K)
    (hf : ∀ᶠ n in atTop, ∀ i, f n i ≤ q n) : SuperPolySmall fun n => ∑ i, f n i := by
  intro M
  filter_upwards [(hq.const_mul_pow (Nat.cast_nonneg C) K) M, hcard, hf] with n hq hc hf
  have hsum : ∑ i, f n i ≤ Fintype.card (ι n) * q n := by
    calc ∑ i, f n i ≤ ∑ _i : ι n, q n := Finset.sum_le_sum fun i _ => hf i
      _ = _ := by simp
  rcases le_or_gt 0 (q n) with h | h
  · refine hsum.trans (le_trans ?_ hq)
    gcongr
    exact_mod_cast hc
  · exact hsum.trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le).trans
      (by positivity))

/-- `exp (-c n^ε)` is superpolynomially small for `c, ε > 0`. -/
theorem exp_neg_rpow {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    SuperPolySmall fun n => Real.exp (-(c * (n : ℝ) ^ ε)) := by
  intro M
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((M : ℝ) / ε) c hc
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [h3, eventually_ge_atTop 1] with n hn h1n
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1n
  simp only [Function.comp_apply] at hn
  rw [← Real.rpow_mul hpos.le, mul_div_cancel₀ _ hε.ne', Real.rpow_natCast, neg_mul] at hn
  have hM : 0 < (n : ℝ) ^ M := by positivity
  rw [inv_pow, ← one_div, le_div_iff₀ hM, mul_comm]
  exact hn.le

/-- A polynomial times `exp (-c n^ε)` is superpolynomially small. -/
theorem pow_mul_exp_neg_rpow {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (C : ℝ) (hC : 0 ≤ C) (K : ℕ) :
    SuperPolySmall fun n => C * (n : ℝ) ^ K * Real.exp (-(c * (n : ℝ) ^ ε)) :=
  (exp_neg_rpow hc hε).const_mul_pow hC K

/-- A superpolynomially small nonnegative sequence tends to `0`. -/
theorem tendsto_zero {f : ℕ → ℝ} (hf : SuperPolySmall f) (h0 : ∀ᶠ n in atTop, 0 ≤ f n) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) h0 ?_
  filter_upwards [hf 1] with n hn
  simpa using hn

end SuperPolySmall

/-! ### The edge probability `n^{-α}` -/

/-- The edge probability `n^{-α}`, projected to `unitInterval` (it is `n^{-α}` itself for `n ≥ 1`
and `α ≥ 0`, `pw_coe`). -/
def pw (α : ℝ) (n : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one ((n : ℝ) ^ (-α))

theorem pw_coe {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) : (pw α n : ℝ) = (n : ℝ) ^ (-α) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pw, Set.projIcc_of_mem]
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)⟩

theorem pw_nonneg (α : ℝ) (n : ℕ) : (0 : ℝ) ≤ pw α n := (pw α n).2.1

theorem pw_le_one (α : ℝ) (n : ℕ) : (pw α n : ℝ) ≤ 1 := (pw α n).2.2

theorem pw_pow {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (pw α n : ℝ) ^ k = (n : ℝ) ^ (-(k * α)) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [pw_coe hα hn, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  ring_nf

/-- `n^{-α} → 0` for `α > 0`. -/
theorem tendsto_pw {α : ℝ} (hα : 0 < α) : Tendsto (fun n => (pw α n : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (pw_coe hα.le hn).symm

/-- `n^{-γ} → 0` for `γ > 0`, along the natural numbers. -/
theorem tendsto_natCast_rpow_neg {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-γ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop

theorem eventually_pw_le {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (pw α n : ℝ) ≤ c :=
  (tendsto_pw hα).eventually (ge_mem_nhds hc)

/-- `(1 - n^{-α})^ℓ ≥ 1/2` for large `n`, when `α > 0`. -/
theorem eventually_one_sub_pw_pow_ge {α : ℝ} (hα : 0 < α) (ℓ : ℕ) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (1 - (pw α n : ℝ)) ^ ℓ := by
  have h : Tendsto (fun n => (1 - (pw α n : ℝ)) ^ ℓ) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pw hα)).pow ℓ
  exact h.eventually (le_mem_nhds (by norm_num))

/-! ### With high / overwhelming probability -/

/-- A property of graphs on `Fin n` holds **with high probability** under `G(n, p n)`: its
probability tends to `1`. -/
def WHP (p : ℕ → I) (P : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  Tendsto (fun n => (G(Fin n, p n)).real {G | P n G}) atTop (𝓝 1)

/-- A property of graphs on `Fin n` holds **with overwhelming probability** under `G(n, p n)`:
the probability that it fails is `n^{-ω(1)}`. -/
def WOP (p : ℕ → I) (P : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  SuperPolySmall fun n => (G(Fin n, p n)).real {G | ¬ P n G}

theorem wop_iff {p : ℕ → I} {P : ∀ n, SimpleGraph (Fin n) → Prop} :
    WOP p P ↔ ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, (G(Fin n, p n)).real {G | ¬ P n G} ≤ ((n : ℝ)⁻¹) ^ M :=
  Iff.rfl

theorem real_compl_setOf {V : Type*} [Finite V] (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (P : SimpleGraph V → Prop) :
    μ.real {G | ¬ P G} = 1 - μ.real {G | P G} := by
  rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  rfl

theorem whp_iff_tendsto_zero {p : ℕ → I} {P : ∀ n, SimpleGraph (Fin n) → Prop} :
    WHP p P ↔ Tendsto (fun n => (G(Fin n, p n)).real {G | ¬ P n G}) atTop (𝓝 0) := by
  unfold WHP
  simp_rw [real_compl_setOf]
  constructor
  · intro h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · intro h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

namespace WOP

variable {p : ℕ → I} {P Q : ∀ n, SimpleGraph (Fin n) → Prop}

theorem whp (h : WOP p P) : WHP p P :=
  whp_iff_tendsto_zero.mpr (h.tendsto_zero (Eventually.of_forall fun _ => measureReal_nonneg))

theorem mono (h : WOP p P) (hPQ : ∀ n G, P n G → Q n G) : WOP p Q :=
  SuperPolySmall.mono h <| Eventually.of_forall fun _ =>
    measureReal_mono (fun G hG hP => hG (hPQ _ G hP)) (measure_ne_top _ _)

theorem and (hP : WOP p P) (hQ : WOP p Q) : WOP p fun n G => P n G ∧ Q n G := by
  refine (hP.add hQ).mono (Eventually.of_forall fun n => ?_)
  calc (G(Fin n, p n)).real {G | ¬ (P n G ∧ Q n G)}
      ≤ (G(Fin n, p n)).real ({G | ¬ P n G} ∪ {G | ¬ Q n G}) :=
        measureReal_mono (fun G hG => by by_contra h; simp_all) (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _

/-- **Union bound.** If a family of at most `C n^K` properties each fails with probability at most
a superpolynomially small `q n`, then all of them hold with overwhelming probability. -/
theorem forall_of_card_le {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {P : ∀ n, ι n → SimpleGraph (Fin n) → Prop} {q : ℕ → ℝ} (hq : SuperPolySmall q) (C K : ℕ)
    (hcard : ∀ᶠ n in atTop, Fintype.card (ι n) ≤ C * n ^ K)
    (hP : ∀ᶠ n in atTop, ∀ i, (G(Fin n, p n)).real {G | ¬ P n i G} ≤ q n) :
    WOP p fun n G => ∀ i, P n i G := by
  refine (SuperPolySmall.sum_card_le hq C K hcard hP).mono (Eventually.of_forall fun n => ?_)
  calc (G(Fin n, p n)).real {G | ¬ ∀ i, P n i G} = (G(Fin n, p n)).real (⋃ i, {G | ¬ P n i G}) := by
        congr 1; ext G; simp
    _ ≤ _ := measureReal_iUnion_fintype_le _

end WOP

namespace WHP

variable {p : ℕ → I} {P Q : ∀ n, SimpleGraph (Fin n) → Prop}

theorem mono (h : WHP p P) (hPQ : ∀ n G, P n G → Q n G) : WHP p Q := by
  rw [whp_iff_tendsto_zero] at h ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => measureReal_nonneg) fun n => ?_
  exact measureReal_mono (fun G hG hP => hG (hPQ _ G hP)) (measure_ne_top _ _)

theorem and (hP : WHP p P) (hQ : WHP p Q) : WHP p fun n G => P n G ∧ Q n G := by
  rw [whp_iff_tendsto_zero] at hP hQ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hP.add hQ)
    (fun _ => measureReal_nonneg) fun n => ?_
  calc (G(Fin n, p n)).real {G | ¬ (P n G ∧ Q n G)}
      ≤ (G(Fin n, p n)).real ({G | ¬ P n G} ∪ {G | ¬ Q n G}) :=
        measureReal_mono (fun G hG => by by_contra h; simp_all) (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _

end WHP

end TopComb.RandomGraph
