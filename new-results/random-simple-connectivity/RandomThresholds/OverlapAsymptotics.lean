import RandomThresholds.WitnessCounting

open Filter Topology Finset
open scoped BigOperators
noncomputable section

namespace RandomThresholds.OverlapAsymptotics

/-- Class-count data of an identification pattern after fixing its roots.
    Each free class belongs to exactly one exposed pool. The edge count is
    the number of distinct tested edges, not the number with repetitions. -/
structure Pattern where
  s : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ

def Pattern.mass (P : Pattern) : ℕ := P.s + 2*P.a + 2*P.b + 3*P.d

abbrev Pattern.Labels (P : Pattern) (N A B D roots : ℕ) :=
  (Fin P.s ↪ Fin (N-roots)) × (Fin P.a ↪ Fin A) ×
    (Fin P.b ↪ Fin B) × (Fin P.d ↪ Fin D)

def Pattern.expected (P : Pattern) (N A B D roots : ℕ) (p : ℝ) : ℝ :=
  (Fintype.card (P.Labels N A B D roots) : ℝ) * p^P.e

theorem Pattern.labels_card (P : Pattern) (N A B D roots : ℕ) :
    Fintype.card (P.Labels N A B D roots) =
      (N-roots).descFactorial P.s * A.descFactorial P.a *
        B.descFactorial P.b * D.descFactorial P.d := by
  simp [Pattern.Labels,mul_assoc]

theorem Pattern.expected_split (P : Pattern) (N A B D roots : ℕ) (p : ℝ)
    (h : P.mass ≤ P.e) :
    P.expected N A B D roots p =
      (((N-roots).descFactorial P.s : ℝ)*p^P.s) *
      ((A.descFactorial P.a : ℝ)*(p^2)^P.a) *
      ((B.descFactorial P.b : ℝ)*(p^2)^P.b) *
      ((D.descFactorial P.d : ℝ)*(p^3)^P.d) * p^(P.e-P.mass) := by
  unfold Pattern.expected
  rw [Pattern.labels_card]
  have he : P.e = P.mass + (P.e-P.mass) := by omega
  conv_lhs => rw [he]
  unfold Pattern.mass
  push_cast
  simp only [pow_add,pow_mul]
  ring

section Limits

variable (N A B D : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ) (roots : ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*p n) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n)^3) atTop (𝓝 y))

include hN hA hB hD hp hNp hAp hBp hDp

/-- Every positive-deficit identification pattern vanishes individually,
    even though its assignments are sampled without replacement.  At zero
    deficit the exact leading power survives. -/
theorem Pattern.expected_tendsto (P : Pattern) (he : P.mass ≤ P.e) :
    Tendsto (fun n => P.expected (N n) (A n) (B n) (D n) roots (p n)) atTop
      (𝓝 (y^(P.s+P.a+P.b+P.d)* (0:ℝ)^(P.e-P.mass))) := by
  have h0 := WitnessCounting.descFactorial_scaled_tendsto N p y roots P.s hN hp hNp
  have hp2 : Tendsto (fun n => (p n)^2) atTop (𝓝 0) := by simpa using hp.pow 2
  have hp3 : Tendsto (fun n => (p n)^3) atTop (𝓝 0) := by simpa using hp.pow 3
  have h1 := WitnessCounting.descFactorial_scaled_tendsto A (fun n => (p n)^2) y 0 P.a hA hp2 hAp
  have h2 := WitnessCounting.descFactorial_scaled_tendsto B (fun n => (p n)^2) y 0 P.b hB hp2 hBp
  have h3 := WitnessCounting.descFactorial_scaled_tendsto D (fun n => (p n)^3) y 0 P.d hD hp3 hDp
  have hh := (((h0.mul h1).mul h2).mul h3).mul (hp.pow (P.e-P.mass))
  simp_rw [Pattern.expected_split P _ _ _ _ _ _ he]
  simpa only [Nat.sub_zero,pow_add] using hh

theorem Pattern.expected_tendsto_zero (P : Pattern) (he : P.mass < P.e) :
    Tendsto (fun n => P.expected (N n) (A n) (B n) (D n) roots (p n)) atTop (𝓝 0) := by
  have h := P.expected_tendsto N A B D p y roots hN hA hB hD hp hNp hAp hBp hDp (le_of_lt he)
  simpa [zero_pow (show P.e-P.mass ≠ 0 by omega)] using h

/-- Any finite family of proper-overlap patterns has vanishing total
    weight, uniformly for each fixed set of templates. -/
theorem finite_proper_overlaps_vanish {J : Type*} [Fintype J] (P : J → Pattern)
    (he : ∀ j, (P j).mass < (P j).e) :
    Tendsto (fun n => ∑ j, (P j).expected (N n) (A n) (B n) (D n) roots (p n)) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ
    (fun j _ => (P j).expected_tendsto_zero N A B D p y roots hN hA hB hD hp hNp hAp hBp hDp (he j))

end Limits

/-- The feasible leading same-root prefix pairs of b-block paths have
    length of common prefix i between 0 and b, hence 2b-i blocks in the
    union. The algebraic second-moment constant is exactly this sum. -/
def momentRatio (lam : ℝ) (b : ℕ) : ℝ :=
  ∑ i ∈ range (b+1), lam^(2*b-i)

theorem momentRatio_le (lam : ℝ) (b : ℕ) (hlam : 1 < lam) :
    momentRatio lam b ≤ lam^(2*b) / (1-lam⁻¹) := by
  have hpos : 0 < lam := by linarith
  have hne : lam ≠ 0 := ne_of_gt hpos
  have hinv : lam⁻¹ < 1 := by
    exact (inv_lt_one₀ hpos).mpr hlam
  have hinv0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr hpos.le
  have heq : momentRatio lam b = lam^(2*b) * ∑ i ∈ range (b+1), (lam⁻¹)^i := by
    unfold momentRatio
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hil : i ≤ 2*b := by have := mem_range.mp hi; omega
    rw [inv_pow, pow_sub₀ lam hne hil]
  rw [heq]
  apply (le_div_iff₀ (by linarith : 0 < 1-lam⁻¹)).2
  rw [mul_assoc]
  have hg : (∑ i ∈ range (b+1), (lam⁻¹)^i) * (1-lam⁻¹) = 1 - (lam⁻¹)^(b+1) := by
    have hh := geom_sum_mul (lam⁻¹) (b+1)
    linarith
  rw [hg]
  have := pow_nonneg hinv0 (b+1)
  nlinarith [pow_nonneg hpos.le (2*b)]

end RandomThresholds.OverlapAsymptotics
