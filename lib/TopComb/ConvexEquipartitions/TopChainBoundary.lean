module

public import TopComb.ConvexEquipartitions.TopChainFan
public import TopComb.TopObstruction.Facet
public import TopComb.TopObstruction.Generic

@[expose] public section

/-!
# The boundary of the chain of maximal chains

For a conical stratification of `V ≅ ℝ^{m+1}` with points `y u` in the strata (`IsConeFan`), the
strictly increasing families `x : Fin (m + 2) → P` of elements `≥ τ` are the maximal chains above
the stratum `τ` of `0`. They begin with `τ`. With the signs `topCoeff x = sign hdet b (y ∘ x)` they
form an integer chain, and

* `IsConeFan.sum_topCoeff_mul_cobdry`: **the boundary of this chain consists of the chains strictly
  above `τ`**, with the signs `rimCoeff f = sign det b (y ∘ f)`.

A chain that contains `τ` and misses one element has exactly two completions, one on each side of
the hyperplane spanned by its points (`IsConeFan.exists_completion_pos`,
`IsConeFan.completion_unique`), so the inner faces cancel in pairs.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

noncomputable section

open Finset TopComb.TopObstruction

namespace TopComb.ConvexEquipartitions

variable {P V : Type*} [PartialOrder P] [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

open scoped Classical in
/-- The coefficient of a maximal chain above `τ`: the orientation of the points `y (x i)`. -/
def topCoeff (b : Module.Basis (Fin (m + 1)) ℝ V) (τ : P) (y : P → V) (x : Fin (m + 2) → P) : ℤ :=
  if StrictMono x ∧ ∀ i, τ ≤ x i then (SignType.sign (hdet b fun i => y (x i)) : ℤ) else 0

open scoped Classical in
/-- The coefficient of a chain strictly above `τ` in the boundary: the sign of the determinant of
the vectors `y (f i)`. -/
def rimCoeff (b : Module.Basis (Fin (m + 1)) ℝ V) (τ : P) (y : P → V) (f : Fin (m + 1) → P) : ℤ :=
  if StrictMono f ∧ ∀ i, τ < f i then (SignType.sign (b.det fun i => y (f i)) : ℤ) else 0

/-- The linear form `v ↦ det (v, t)`. -/
def consDet (b : Module.Basis (Fin (m + 1)) ℝ V) (t : Fin m → V) : V →ₗ[ℝ] ℝ :=
  b.det.toMultilinearMap.toLinearMap (Fin.cons 0 t) 0

theorem consDet_apply (b : Module.Basis (Fin (m + 1)) ℝ V) (t : Fin m → V) (v : V) :
    consDet b t v = b.det (Fin.cons v t) := by
  simp [consDet, MultilinearMap.toLinearMap, Fin.update_cons_zero]

theorem consDet_self (b : Module.Basis (Fin (m + 1)) ℝ V) (t : Fin m → V) (i : Fin m) :
    consDet b t (t i) = 0 := by
  rw [consDet_apply]
  exact b.det.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm

theorem mem_span_of_consDet_eq_zero [FiniteDimensional ℝ V] (b : Module.Basis (Fin (m + 1)) ℝ V)
    {t : Fin m → V} (ht : LinearIndependent ℝ t) {v : V} (hv : consDet b t v = 0) :
    v ∈ Submodule.span ℝ (Set.range t) := by
  by_contra h
  rw [consDet_apply] at hv
  exact det_ne_zero_of_linearIndependent b (linearIndependent_finCons.2 ⟨ht, h⟩) hv

/-- The orientation of points `v, 0, t₁, …, t_m`. -/
theorem hdet_cons_of_eq_zero (b : Module.Basis (Fin (m + 1)) ℝ V) (v : V) {q : Fin (m + 1) → V}
    (hq : q 0 = 0) : hdet b (Fin.cons v q) = -consDet b (Fin.tail q) v := by
  have h1 := hdet_insertNth b 1 v q
  have h2 : ((1 : Fin (m + 2)).insertNth v q : Fin (m + 2) → V) =
      Fin.cons 0 (Fin.cons v (Fin.tail q)) := by
    conv_lhs => rw [← Fin.cons_self_tail q, hq]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Fin.insertNth_apply_below (α := fun _ => V) (i := 1) (j := 0) (by simp) _ _
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact Fin.insertNth_apply_same (α := fun _ => V) 1 _ _
      · exact Fin.insertNth_apply_succAbove (α := fun _ => V) 1 _ _ i.succ
  have h3 := hdet_cons b 0 (Fin.cons v (Fin.tail q) : Fin (m + 1) → V) (lam := 0) (by simp)
  rw [h2, h3] at h1
  rw [consDet_apply]
  simp at h1
  linarith

/-- `u` completes the chain `t` strictly above `τ`. -/
def Completes {k : ℕ} (τ : P) (t : Fin k → P) (u : P) : Prop :=
  τ < u ∧ (∀ i, t i ≠ u) ∧ ∀ i, t i ≤ u ∨ u ≤ t i

theorem chain_cons {k : ℕ} {τ : P} {t : Fin k → P} (ht : StrictMono t) (hτ : ∀ i, τ < t i) {u : P}
    (hu : Completes τ t u) : Function.Injective (Fin.cons u t : Fin (k + 1) → P) ∧
      (∀ i, τ < (Fin.cons u t : Fin (k + 1) → P) i) ∧
      ∀ i j, (Fin.cons u t : Fin (k + 1) → P) i ≤ (Fin.cons u t : Fin (k + 1) → P) j ∨
        (Fin.cons u t : Fin (k + 1) → P) j ≤ (Fin.cons u t : Fin (k + 1) → P) i := by
  refine ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hu.2.1 i hi, ht.injective⟩, fun i => ?_,
    fun i j => ?_⟩
  · cases i using Fin.cases with
    | zero => exact hu.1
    | succ i => exact hτ i
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact Or.inl le_rfl
      | succ j => exact (hu.2.2 j).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact hu.2.2 i
      | succ j => exact (le_total i j).imp (fun h => ht.monotone h) (fun h => ht.monotone h)

open scoped Classical in
private theorem sum_position (b : Module.Basis (Fin (m + 1)) ℝ V) (τ : P) (y : P → V)
    (f : Fin (m + 1) → P) (u : P) :
    ∑ j : Fin (m + 2), (-1) ^ (j : ℕ) * topCoeff b τ y (j.insertNth u f) =
      if (StrictMono f ∧ ∀ i, τ ≤ f i) ∧ τ ≤ u ∧ (∀ i, f i ≠ u) ∧ ∀ i, f i ≤ u ∨ u ≤ f i then
        (SignType.sign (hdet b (Fin.cons (y u) fun i => y (f i))) : ℤ) else 0 := by
  have hterm : ∀ j : Fin (m + 2), (-1) ^ (j : ℕ) * topCoeff b τ y (j.insertNth u f) =
      if StrictMono (j.insertNth u f : Fin (m + 2) → P) ∧ τ ≤ u ∧ ∀ i, τ ≤ f i then
        (SignType.sign (hdet b (Fin.cons (y u) fun i => y (f i))) : ℤ) else 0 := by
    intro j
    have h1 : (∀ i, τ ≤ (j.insertNth u f : Fin (m + 2) → P) i) ↔ τ ≤ u ∧ ∀ i, τ ≤ f i := by
      rw [Fin.forall_iff_succAbove j]
      simp
    have h2 : (fun i => y ((j.insertNth u f : Fin (m + 2) → P) i)) =
        (j.insertNth (y u) fun i => y (f i) : Fin (m + 2) → V) := by
      funext i
      cases i using Fin.succAboveCases j <;> simp
    unfold topCoeff
    simp only [h1]
    split_ifs with h3
    · rw [h2, hdet_insertNth, sign_neg_one_pow_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  split_ifs with hc
  · obtain ⟨⟨hf, hfτ⟩, hu, hne, hcu⟩ := hc
    obtain ⟨j, hj⟩ := exists_strictMono_insertNth hf hne hcu
    rw [Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right fun h' =>
      hj' (insertNth_position_unique h'.1 hj)) (by simp), ite_eq_left ⟨hj, hu, hfτ⟩]
  · refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hc ?_
    have hf := (Fin.strictMono_insertNth_iff _ _ _).1 h'.1
    refine ⟨⟨hf.1, h'.2.2⟩, h'.2.1, fun i => ?_, fun i => ?_⟩
    · rcases lt_or_ge i.castSucc j with h1 | h1
      exacts [(hf.2.1 i h1).ne, (hf.2.2 i h1).ne']
    · rcases lt_or_ge i.castSucc j with h1 | h1
      exacts [Or.inl (hf.2.1 i h1).le, Or.inr (hf.2.2 i h1).le]

namespace IsConeFan

variable [Fintype P] [DecidableEq P] [FiniteDimensional ℝ V] {τ : P} {cell : V → P} {y : P → V}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

/-- The point of a completion does not lie in the hyperplane of the chain. -/
theorem consDet_ne_zero (h : IsConeFan τ cell y) {t : Fin m → P} (ht : StrictMono t)
    (hτ : ∀ i, τ < t i) {u : P} (hu : Completes τ t u) :
    consDet b (fun i => y (t i)) (y u) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := chain_cons ht hτ hu
  have h4 := det_ne_zero_of_linearIndependent b (h.linearIndependent h1 h2 h3)
  rw [consDet_apply]
  convert h4 using 2
  funext i
  cases i using Fin.cases <;> rfl

/-- **There is a completion on each side of the hyperplane**: `σ` is `1` or `-1`, or any number
different from zero. -/
theorem exists_completion_pos (h : IsConeFan τ cell y) {t : Fin m → P} (ht : StrictMono t)
    (hτ : ∀ i, τ < t i) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ u, Completes τ t u ∧ 0 < σ * consDet b (fun i => y (t i)) (y u) := by
  have hch : ∀ i j, t i ≤ t j ∨ t j ≤ t i := fun i j =>
    (le_total i j).imp (fun h => ht.monotone h) (fun h => ht.monotone h)
  have hli := h.linearIndependent ht.injective hτ hch
  set ℓ := consDet b fun i => y (t i) with hℓ
  have hspan : Submodule.span ℝ (Set.range fun i => y (t i)) ≠ ⊤ := by
    intro htop
    have h1 := finrank_range_le_card (R := ℝ) fun i => y (t i)
    rw [Set.finrank, htop, finrank_top, Fintype.card_fin, Module.finrank_eq_card_basis b,
      Fintype.card_fin] at h1
    omega
  obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hspan)
  have hv0 : ℓ v ≠ 0 := fun h0 => hv (mem_span_of_consDet_eq_zero b hli h0)
  obtain ⟨c, hc, hc0, hcτ⟩ := h.exists_extension ht.injective hτ hch ((σ * ℓ v) • v)
  by_contra! hcon
  have h1 : σ * ℓ ((σ * ℓ v) • v) ≤ 0 := by
    rw [← hc, map_sum, Finset.mul_sum]
    refine Finset.sum_nonpos fun u _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hu : ∃ i, t i = u
    · obtain ⟨i, rfl⟩ := hu
      rw [show ℓ (y (t i)) = 0 from consDet_self b (fun i => y (t i)) i]
      simp
    · push Not at hu
      rcases eq_or_ne (c u) 0 with h2 | h2
      · simp [h2]
      · have h3 := hcon u ⟨(hcτ u hu h2).1, hu, (hcτ u hu h2).2⟩
        have h4 := mul_nonneg (hc0 u hu) (neg_nonneg.2 h3)
        linarith
  rw [map_smul, smul_eq_mul] at h1
  have h2 : 0 < (σ * ℓ v) * (σ * ℓ v) := mul_self_pos.2 (mul_ne_zero hσ hv0)
  linarith

/-- **There is only one completion on each side of the hyperplane.** -/
theorem completion_unique (h : IsConeFan τ cell y) {t : Fin m → P} (ht : StrictMono t)
    (hτ : ∀ i, τ < t i) {u u' : P} (hu : Completes τ t u) (hu' : Completes τ t u')
    (hs : 0 < consDet b (fun i => y (t i)) (y u) * consDet b (fun i => y (t i)) (y u')) :
    u' = u := by
  have hli := h.linearIndependent ht.injective hτ fun i j =>
    (le_total i j).imp (fun h => ht.monotone h) (fun h => ht.monotone h)
  have h0 := h.consDet_ne_zero b ht hτ hu
  set ℓ := consDet b fun i => y (t i)
  set r := ℓ (y u') / ℓ (y u) with hr
  have hr0 : 0 < r := by
    rw [hr, div_pos_iff]
    exact (mul_pos_iff.1 hs).imp And.symm And.symm
  have hmem : y u' - r • y u ∈ Submodule.span ℝ (Set.range fun i => y (t i)) := by
    refine mem_span_of_consDet_eq_zero b hli ?_
    change ℓ _ = 0
    rw [map_sub, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ h0, sub_self]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  set K := ∑ i, |c i|
  have hK : ∀ i, |c i| ≤ K := fun i =>
    Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  obtain ⟨h1, h2, h3⟩ := chain_cons ht hτ hu
  obtain ⟨h1', h2', h3'⟩ := chain_cons ht hτ hu'
  have key := h.combination_unique
    (chainCombination_pushFun (c := (Fin.cons 1 fun _ => K : Fin (m + 1) → ℝ))
      (fun i => by
        cases i using Fin.cases with
        | zero => exact zero_le_one
        | succ i => exact (abs_nonneg _).trans (hK i)) h2' h3')
    (chainCombination_pushFun (c := (Fin.cons r fun i => K + c i : Fin (m + 1) → ℝ))
      (fun i => by
        cases i using Fin.cases with
        | zero => exact hr0.le
        | succ i =>
          have := neg_abs_le (c i)
          have := hK i
          simp only [Fin.cons_succ]
          linarith) h2 h3)
    (by
      rw [sum_pushFun_smul, sum_pushFun_smul, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_smul, add_smul, Finset.sum_add_distrib]
      rw [hc]
      abel)
  have h4 := congrFun key u'
  have h5 := pushFun_apply h1' (Fin.cons 1 fun _ => K : Fin (m + 1) → ℝ) 0
  simp only [Fin.cons_zero] at h5
  rw [h5] at h4
  obtain ⟨i, hi⟩ := exists_of_pushFun_ne_zero (h4 ▸ one_ne_zero)
  cases i using Fin.cases with
  | zero => exact hi.symm
  | succ i => exact absurd hi (hu'.2.1 i)

open scoped Classical in
/-- The signs of the completions cancel. -/
theorem sum_sign_completions (h : IsConeFan τ cell y) {t : Fin m → P} (ht : StrictMono t)
    (hτ : ∀ i, τ < t i) :
    ∑ u, (if Completes τ t u then
      (SignType.sign (consDet b (fun i => y (t i)) (y u)) : ℤ) else 0) = 0 := by
  obtain ⟨u, hu, hu0⟩ := h.exists_completion_pos b ht hτ (one_ne_zero)
  obtain ⟨w, hw, hw0⟩ := h.exists_completion_pos b ht hτ (neg_ne_zero.2 one_ne_zero)
  rw [one_mul] at hu0
  rw [neg_one_mul, neg_pos] at hw0
  have huw : u ≠ w := by
    rintro rfl
    exact lt_asymm hu0 hw0
  rw [← Finset.sum_filter, show univ.filter (Completes τ t) = {u, w} from ?_,
    Finset.sum_pair huw, sign_pos hu0, sign_neg hw0]
  · simp
  · ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hx
      rcases (h.consDet_ne_zero b ht hτ hx).lt_or_gt with h1 | h1
      · exact Or.inr (h.completion_unique b ht hτ hw hx (mul_pos_of_neg_of_neg hw0 h1))
      · exact Or.inl (h.completion_unique b ht hτ hu hx (mul_pos hu0 h1))
    · rintro (rfl | rfl)
      exacts [hu, hw]

/-- The coefficient of a chain `f` in the boundary. -/
theorem sum_insertNth (h : IsConeFan τ cell y) (f : Fin (m + 1) → P) :
    ∑ u, ∑ j : Fin (m + 2), (-1) ^ (j : ℕ) * topCoeff b τ y (j.insertNth u f) =
      rimCoeff b τ y f := by
  classical
  rw [Finset.sum_congr rfl fun u _ => sum_position b τ y f u]
  by_cases hf : StrictMono f ∧ ∀ i, τ ≤ f i
  swap
  · rw [rimCoeff, ite_eq_right fun h' => hf ⟨h'.1, fun i => (h'.2 i).le⟩]
    exact Finset.sum_eq_zero fun u _ => ite_eq_right fun h' => hf h'.1
  by_cases h0 : f 0 = τ
  · -- the chain contains `τ`
    rw [rimCoeff, ite_eq_right fun h' => (h'.2 0).ne' h0]
    have ht : StrictMono (Fin.tail f) := fun i j hij => hf.1 (Fin.succ_lt_succ_iff.2 hij)
    have htτ : ∀ i, τ < Fin.tail f i := fun i => h0 ▸ hf.1 (Fin.succ_pos i)
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) ((Finset.sum_neg_distrib _).trans
      (neg_eq_zero.2 (h.sum_sign_completions b ht htτ)))
    have hiff : ((StrictMono f ∧ ∀ i, τ ≤ f i) ∧ τ ≤ u ∧ (∀ i, f i ≠ u) ∧
        ∀ i, f i ≤ u ∨ u ≤ f i) ↔ Completes τ (Fin.tail f) u := by
      constructor
      · rintro ⟨-, h1, h2, h3⟩
        exact ⟨lt_of_le_of_ne h1 (h0 ▸ h2 0), fun i => h2 _, fun i => h3 _⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨hf, h1.le, fun i => ?_, fun i => ?_⟩
        · cases i using Fin.cases with
          | zero => rw [h0]; exact h1.ne
          | succ i => exact h2 i
        · cases i using Fin.cases with
          | zero => rw [h0]; exact Or.inl h1.le
          | succ i => exact h3 i
    simp only [hiff]
    split_ifs with h1
    · rw [hdet_cons_of_eq_zero b _ (by rw [h0, h.value_base]), Left.sign_neg]
      simp only [SignType.coe_neg]
      rfl
    · rfl
  · -- the chain lies strictly above `τ`, and `τ` is the only completion
    have hfτ : ∀ i, τ < f i := fun i =>
      (lt_of_le_of_ne (hf.2 0) (Ne.symm h0)).trans_le (hf.1.monotone (Fin.zero_le i))
    rw [rimCoeff, ite_eq_left ⟨hf.1, hfτ⟩, Finset.sum_eq_single τ]
    · rw [ite_eq_left ⟨hf, le_rfl, fun i => (hfτ i).ne', fun i => Or.inr (hfτ i).le⟩,
        h.value_base, hdet_cons b 0 _ (lam := 0) (by simp)]
      simp
    · intro u _ hu
      refine ite_eq_right fun h' => ?_
      obtain ⟨h1, h2, h3⟩ := chain_cons hf.1 hfτ
        ⟨lt_of_le_of_ne h'.2.1 (Ne.symm hu), h'.2.2.1, h'.2.2.2⟩
      have h4 := h.card_le_finrank h1 h2 h3
      rw [Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin] at h4
      omega
    · simp

/-- **The boundary of the chain of maximal chains above `τ`**: its pairing with a coboundary is the
pairing of the chains strictly above `τ`, with the signs of the determinants, with the cochain. -/
theorem sum_topCoeff_mul_cobdry (h : IsConeFan τ cell y) (e : (Fin (m + 1) → P) → ℤ) :
    ∑ x, topCoeff b τ y x * cobdry e x = ∑ f, rimCoeff b τ y f * e f := by
  calc ∑ x, topCoeff b τ y x * cobdry e x
      = ∑ j : Fin (m + 2), ∑ x : Fin (m + 2) → P,
          topCoeff b τ y x * ((-1) ^ (j : ℕ) * e (x ∘ j.succAbove)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [cobdry, Finset.mul_sum]
    _ = ∑ j : Fin (m + 2), ∑ f : Fin (m + 1) → P, ∑ u : P,
          (-1) ^ (j : ℕ) * topCoeff b τ y (j.insertNth u f) * e f := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (Fin.insertNthEquiv (fun _ => P) j).sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => ?_
        have h1 : (Fin.insertNthEquiv (fun _ => P) j (u, f) : Fin (m + 2) → P) =
          j.insertNth u f := rfl
        have h2 : (j.insertNth u f : Fin (m + 2) → P) ∘ j.succAbove = f := by
          funext i
          simp
        rw [h1, h2]
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← h.sum_insertNth b f, Finset.sum_mul, Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]

include b in
/-- A maximal chain above `τ` begins with `τ`. -/
theorem apply_zero_eq (h : IsConeFan τ cell y) {x : Fin (m + 2) → P} (hx : StrictMono x)
    (hτ : ∀ i, τ ≤ x i) : x 0 = τ := by
  by_contra h0
  have h1 := h.card_le_finrank hx.injective (fun i => (lt_of_le_of_ne (hτ 0) (Ne.symm h0)).trans_le
    (hx.monotone (Fin.zero_le i))) fun i j =>
      (le_total i j).imp (fun h => hx.monotone h) (fun h => hx.monotone h)
  rw [Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin] at h1
  omega

/-- The coefficients of the maximal chains above `τ` are `±1`. -/
theorem topCoeff_eq_one_or (h : IsConeFan τ cell y) {x : Fin (m + 2) → P}
    (hx : StrictMono x) (hτ : ∀ i, τ ≤ x i) :
    topCoeff b τ y x = 1 ∨ topCoeff b τ y x = -1 := by
  have h0 := h.apply_zero_eq b hx hτ
  have hli := h.linearIndependent (f := fun i : Fin (m + 1) => x i.succ)
    (fun i j hij => Fin.succ_injective _ (hx.injective hij)) (fun i => h0 ▸ hx (Fin.succ_pos i))
    fun i j => (le_total i j).imp (fun h => hx.monotone (Fin.succ_le_succ_iff.2 h))
      (fun h => hx.monotone (Fin.succ_le_succ_iff.2 h))
  have h1 : hdet b (fun i => y (x i)) ≠ 0 := by
    rw [hdet_eq_det, h0, h.value_base]
    simpa using det_ne_zero_of_linearIndependent b hli
  rw [topCoeff, ite_eq_left ⟨hx, hτ⟩]
  rcases h1.lt_or_gt with h2 | h2
  · exact Or.inr (by rw [sign_neg h2]; rfl)
  · exact Or.inl (by rw [sign_pos h2]; rfl)

end IsConeFan

end TopComb.ConvexEquipartitions
