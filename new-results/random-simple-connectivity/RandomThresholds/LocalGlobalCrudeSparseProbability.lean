import RandomThresholds.LocalGlobalCrudeSparseSum

/-! Actual LM and graph-law weighted sparse-chart exclusion.
The genuine code coverage/counting premise may include arbitrary
internal merged-class tests; only distinct test sets are charged. -/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

theorem crudeSparse_flag_weighted_vanish {κ : ℕ→Type*} (c C0 : ℝ)
    (hc : 0≤c) (hC0 : 0≤C0)
    (Q : ℕ→ℕ) (F : ∀ n, ℕ→Finset (κ n)) (T : ∀ n, κ n→Finset (Sym2 (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ x∈F n q, ∀ t∈T n x, ¬t.IsDiag)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n,
      (∑ x∈F n q, (scaledParam 3 c n:ℝ)^(T n x).card)≤(crudeSparseBase 3 4 2 c C0 n)^(q+1)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      (⋃ q∈range (Q n), ⋃ x∈F n q, {G | ∀ t∈T n x, t∈G.edgeSet})) atTop (𝓝 0) := by
  apply crudeSparse_weighted_events_vanish (fun n => flagGraphLaw n (scaledParam 3 c n)) 3 4 2
    (by decide) (by decide) c C0 hc hC0 Q F (fun n x => {G | ∀ t∈T n x,t∈G.edgeSet})
  filter_upwards [hT,hweight] with n hTn hwn
  intro q hq
  refine le_trans ?_ (hwn q hq)
  exact le_of_eq (Finset.sum_congr rfl fun x hx =>
    flagGraphLaw_real_tests n (scaledParam 3 c n) (T n x) (hTn q hq x hx))

theorem crudeSparse_lm_weighted_vanish {ι κ : ℕ→Type*} (u : ∀ n, Set (ι n))
    (c C0 : ℝ) (hc : 0≤c) (hC0 : 0≤C0)
    (Q : ℕ→ℕ) (F : ∀ n, ℕ→Finset (κ n)) (T : ∀ n, κ n→Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ x∈F n q, (↑(T n x):Set (ι n))⊆u n)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n,
      (∑ x∈F n q, (scaledParam 2 c n:ℝ)^(T n x).card)≤(crudeSparseBase 2 3 3 c C0 n)^(q+1)) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam 2 c n)).real
      (⋃ q∈range (Q n), ⋃ x∈F n q, testEvent (T n x))) atTop (𝓝 0) := by
  apply crudeSparse_weighted_events_vanish (fun n => setBernoulli (u n) (scaledParam 2 c n)) 2 3 3
    (by decide) (by decide) c C0 hc hC0 Q F (fun n x => testEvent (T n x))
  filter_upwards [hT,hweight] with n hTn hwn
  intro q hq
  refine le_trans ?_ (hwn q hq)
  exact le_of_eq (Finset.sum_congr rfl fun x hx =>
    real_testEvent (u n) (scaledParam 2 c n) (T n x) (hTn q hq x hx))

/-- Literal crossing test bound (with the internal weight factor
already at most two per class) is equivalent to the crude base
power. This is the form used by weighted atlas counts. -/
theorem crudeSparseBase_pow_eq_actual {a t k n : ℕ} {c C0 : ℝ}
    (ha : 0<a) (hn : 1≤n) (hc : 0≤c) (hc1 : c≤1) (q : ℕ) :
    (2*(n:ℝ))^q*(crudeRoleCap C0 n:ℝ)^(k*(t*q))*(scaledParam a c n:ℝ)^(t*q) =
      (crudeSparseBase a t k c C0 n)^q := by
  rw [← crudeSparseBase_eq_actual ha hn hc hc1]
  simp only [mul_pow, ← pow_mul, Nat.mul_assoc]

#print axioms crudeSparse_flag_weighted_vanish
#print axioms crudeSparse_lm_weighted_vanish
#print axioms crudeSparseBase_pow_eq_actual
end RandomThresholds
