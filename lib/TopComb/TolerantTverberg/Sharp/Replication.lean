module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Independent samples: marginals and replication

Let `μ` be a probability distribution on a finite type `G`. The weight of a tuple `h : α → G` of
independent samples is `∏ a, μ (h a)`.

* `sum_prod_weight_eq_one`: the weights of all tuples have the sum `1`.
* `sum_prod_weight_comp`: the expectation of a function that depends only on the samples with
  different indices `j a`.
* `pow_le_sum_replicated`: let `F ≥ 0` be a function of `n` independent samples. Take `N`
  independent samples for each of the `n` positions. Then the expectation of the product of the
  values of `F` at all `N ^ n` transversals is at least `(𝔼 F) ^ (N ^ n)`. The proof replicates one
  position at a time and uses Jensen's inequality.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1 (counting profiles).
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {G α β : Type*} [Fintype G] [Fintype α] [Fintype β] {μ : G → ℝ}

/-- The weights of the tuples of independent samples have the sum `1`. -/
theorem sum_prod_weight_eq_one [DecidableEq α] (hμ1 : ∑ x, μ x = 1) :
    ∑ h : α → G, ∏ a, μ (h a) = 1 := by
  rw [← Fintype.prod_sum fun (_ : α) x => μ x]
  simp [hμ1]

/-- **Marginals.** The expectation of a function of the samples with the different indices `j a` is
an expectation over independent samples indexed by `α`. -/
theorem sum_prod_weight_comp [DecidableEq α] [DecidableEq β] (hμ1 : ∑ x, μ x = 1) (j : α ↪ β)
    (F : (α → G) → ℝ) :
    ∑ ω : β → G, (∏ b, μ (ω b)) * F (fun a => ω (j a)) = ∑ h : α → G, (∏ a, μ (h a)) * F h := by
  classical
  let e : α ⊕ {b // b ∉ Set.range j} ≃ β :=
    ((Equiv.ofInjective j j.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range j))
  have he : ∀ a, e (Sum.inl a) = j a := fun a => rfl
  rw [← ((Equiv.sumArrowEquivProdArrow α {b // b ∉ Set.range j} G).symm.trans
    (e.arrowCongr (Equiv.refl G))).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  have h1 : ∀ k : {b // b ∉ Set.range j} → G,
      (∏ b, μ (((Equiv.sumArrowEquivProdArrow α {b // b ∉ Set.range j} G).symm.trans
        (e.arrowCongr (Equiv.refl G))) (h, k) b)) = (∏ a, μ (h a)) * ∏ b, μ (k b) := fun k => by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp
  have h2 : ∀ k : {b // b ∉ Set.range j} → G,
      (fun a => ((Equiv.sumArrowEquivProdArrow α {b // b ∉ Set.range j} G).symm.trans
        (e.arrowCongr (Equiv.refl G))) (h, k) (j a)) = h := fun k => funext fun a => by
    rw [← he]
    simp
  simp only [h1, h2]
  rw [← sum_mul, ← mul_sum, sum_prod_weight_eq_one hμ1, mul_one]

/-- **Replication** (Section 5.1 of arXiv:2612.30206). For a nonnegative function `F` of `n`
independent samples with expectation `π`, and `N` independent samples `H i s` for each position `i`,
the expected product of the values of `F` at the `N ^ n` transversals is at least `π ^ (N ^ n)`. -/
theorem pow_le_sum_replicated (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (N : ℕ) :
    ∀ (n : ℕ) (F : (Fin n → G) → ℝ), (∀ h, 0 ≤ F h) →
      (∑ h, (∏ i, μ (h i)) * F h) ^ N ^ n ≤
        ∑ H : Fin n → Fin N → G, (∏ i, ∏ s, μ (H i s)) * ∏ u : Fin n → Fin N, F fun i => H i (u i)
  | 0, F, _ => by
    simp only [univ_eq_empty, prod_empty, pow_zero, pow_one, one_mul, univ_unique, sum_singleton,
      prod_singleton]
    exact le_of_eq (congrArg F (Subsingleton.elim _ _))
  | n + 1, F, hF => by
    -- the first position is separated from the others
    let P : G → ℝ := fun x => ∑ h : Fin n → G, (∏ i, μ (h i)) * F (Fin.cons x h)
    let w : (Fin n → Fin N → G) → ℝ := fun H => ∏ i, ∏ s, μ (H i s)
    let Q : G → (Fin n → Fin N → G) → ℝ := fun x H =>
      ∏ u : Fin n → Fin N, F (Fin.cons x fun i => H i (u i))
    have hw : ∀ H, 0 ≤ w H := fun H => prod_nonneg fun i _ => prod_nonneg fun s _ => hμ _
    have hw1 : ∑ H, w H = 1 :=
      sum_prod_weight_eq_one (μ := fun h : Fin N → G => ∏ s, μ (h s)) (sum_prod_weight_eq_one hμ1)
    have hP : ∀ x, 0 ≤ P x := fun x =>
      sum_nonneg fun h _ => mul_nonneg (prod_nonneg fun i _ => hμ _) (hF _)
    have hQ : ∀ x H, 0 ≤ Q x H := fun x H => prod_nonneg fun u _ => hF _
    have hl : ∑ h : Fin (n + 1) → G, (∏ i, μ (h i)) * F h = ∑ x, μ x * P x := by
      rw [← (Fin.consEquiv fun _ => G).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have hr : ∑ H : Fin (n + 1) → Fin N → G, (∏ i, ∏ s, μ (H i s)) *
        ∏ u : Fin (n + 1) → Fin N, F (fun i => H i (u i)) =
        ∑ H, w H * (∑ x, μ x * Q x H) ^ N := by
      rw [← (Fin.consEquiv fun _ => Fin N → G).sum_comp, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun H _ => ?_
      rw [Fintype.sum_pow, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [← (Fin.consEquiv fun _ => Fin N).prod_comp, Fintype.prod_prod_type, prod_mul_distrib]
      have h1 : ∀ s u, (fun i : Fin (n + 1) => (Fin.consEquiv fun _ => Fin N → G) (h, H) i
          ((Fin.consEquiv fun _ => Fin N) (s, u) i)) = Fin.cons (h s) fun i => H i (u i) :=
        fun s u => funext fun i => by
          refine Fin.cases ?_ (fun i => ?_) i <;> simp
      simp only [h1]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, w, Q]
      ring
    rw [hl, hr]
    calc (∑ x, μ x * P x) ^ N ^ (n + 1) = ((∑ x, μ x * P x) ^ N ^ n) ^ N := by
          rw [pow_succ, pow_mul]
      _ ≤ (∑ x, μ x * P x ^ N ^ n) ^ N :=
          pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun x _ => mul_nonneg (hμ x) (hP x)) _)
            (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun x _ => hμ x) hμ1
              (fun x _ => hP x) _) _
      _ ≤ (∑ x, μ x * ∑ H, w H * Q x H) ^ N := by
          refine pow_le_pow_left₀ (sum_nonneg fun x _ =>
            mul_nonneg (hμ x) (pow_nonneg (hP x) _)) (sum_le_sum fun x _ => ?_) _
          exact mul_le_mul_of_nonneg_left
            (pow_le_sum_replicated hμ hμ1 N n (fun h => F (Fin.cons x h)) fun h => hF _) (hμ x)
      _ = (∑ H, w H * ∑ x, μ x * Q x H) ^ N := by
          congr 1
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun H _ => sum_congr rfl fun x _ => by ring
      _ ≤ _ := Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun H _ => hw H) hw1
          (fun H _ => sum_nonneg fun x _ => mul_nonneg (hμ x) (hQ x H)) _

end TopComb.TolerantTverberg
