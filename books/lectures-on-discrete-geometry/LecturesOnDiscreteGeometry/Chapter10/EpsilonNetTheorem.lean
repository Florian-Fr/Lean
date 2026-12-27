module

public import LecturesOnDiscreteGeometry.Chapter10.SetSystems
public import TopComb.Probability.BinomialLowerTail
public import TopComb.VCDimension.CountableCocountable
public import TopComb.VCDimension.Transversals

/-!
# Chapter 10: The epsilon net theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.2, pp. 237–242.
-/

public section

open Finset MeasureTheory ProbabilityTheory TopComb TopComb.AbstractConvexity TopComb.Piercing
  TopComb.VCDimension

namespace LecturesOnDiscreteGeometry

variable {X : Type*} {F : Set (Set X)} {d : ℕ}

open scoped Classical in
/-- **Definition 10.2.2** (p. 237), ε-nets for probability measures. A set `N` is an `ε`-net for the
system `F` with respect to `μ` if it meets all members of `F` of measure at least `ε`. For
nonnegative weights `w` on finitely many points the measure of `S` is the sum of the weights of the
points in `S`. -/
theorem definition_10_2_2 (F : Set (Set X)) (ε : ℝ) (N : Set X) :
    (∀ [MeasurableSpace X] (μ : Measure X),
      IsMeasureEpsNet μ F ε N ↔ ∀ S ∈ F, ε ≤ μ.real S → N ∩ S ≠ ∅) ∧
    ∀ w : X →₀ ℝ, IsWeightEpsNet w F ε N ↔
      ∀ S ∈ F, ε ≤ ∑ x ∈ w.support with x ∈ S, w x → N ∩ S ≠ ∅ :=
  ⟨fun _ => forall₃_congr fun _ _ _ => Set.nonempty_iff_ne_empty,
    fun _ => forall₃_congr fun _ _ _ => Set.nonempty_iff_ne_empty⟩

/-- **Definition 10.2.3** (p. 238), the Vapnik–Chervonenkis dimension. The dimension of `F` is at
most `d` if every finite shattered set has at most `d` elements; equivalently, no set of `d + 1`
points is shattered, which is the definition used in the library. For a finite system of finite sets
this is the number `Finset.vcDim` of Mathlib. The dimension is infinite, that is, it is not at most
`d` for any `d`, if and only if there are shattered sets of every finite size. -/
theorem definition_10_2_3 :
    (∀ d, HasVCDimLE F d ↔ VCDimLE F d) ∧
    (∀ [DecidableEq X] (𝒜 : Finset (Finset X)) (d : ℕ),
      HasVCDimLE ((fun S : Finset X => (S : Set X)) '' 𝒜) d ↔ 𝒜.vcDim ≤ d) ∧
    ((∀ d, ¬ HasVCDimLE F d) ↔
      ∀ m : ℕ, ∃ A : Finset X, #A = m ∧ ∀ B ⊆ A, ∃ S ∈ F, S ∩ A = B) := by
  have h (G : Set (Set X)) (d : ℕ) : HasVCDimLE G d ↔ VCDimLE G d := vcDimLE_iff.symm
  refine ⟨h F, fun 𝒜 d => (h _ d).trans vcDimLE_image_coe_iff, ?_⟩
  simp only [h]
  exact forall_not_vcDimLE_iff

/-- **Theorem 10.2.4** (p. 239), the epsilon net theorem for countable systems. Let `μ` be a
probability measure and `F` a countable system of measurable sets of dimension at most `d`, `d ≥ 1`,
and let `r ≥ 2`. Then `F` has a `1 / r`-net with respect to `μ` of at most `94 d r ln r` points. -/
theorem theorem_10_2_4 [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hF : HasVCDimLE F d) (hc : F.Countable) (hm : ∀ S ∈ F, MeasurableSet S) (hd : 1 ≤ d) {r : ℝ}
    (hr : 2 ≤ r) :
    ∃ N : Finset X, (#N : ℝ) ≤ 94 * d * r * Real.log r ∧ IsMeasureEpsNet μ F (1 / r) N := by
  classical
  obtain ⟨x, hx⟩ := exists_epsNet_of_countable (μ := μ) (vcDimLE_iff.2 hF) hc hm hd
    (ε := 1 / r) (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  refine ⟨univ.image x, ?_, by simpa using hx⟩
  refine (Nat.cast_le.2 (card_image_le.trans_eq ?_)).trans (netSize_one_div_le hd hr)
  simp

/-- **Theorem 10.2.4** (p. 239), the epsilon net theorem for closed sets. Let `μ` be a Borel
probability measure on a compact space and `F` a system of closed sets, of any cardinality, of
dimension at most `d`, `d ≥ 1`, and let `r ≥ 2`. Then `F` has a `1 / r`-net with respect to `μ` of
at most `94 d r ln r` points. -/
theorem theorem_10_2_4_compact [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (hF : HasVCDimLE F d)
    (hm : ∀ S ∈ F, IsClosed S) (hd : 1 ≤ d) {r : ℝ} (hr : 2 ≤ r) :
    ∃ N : Finset X, (#N : ℝ) ≤ 94 * d * r * Real.log r ∧ IsMeasureEpsNet μ F (1 / r) N := by
  classical
  obtain ⟨x, hx⟩ := exists_epsNet_of_isClosed μ (vcDimLE_iff.2 hF) hm hd
    (ε := 1 / r) (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  refine ⟨univ.image x, ?_, by simpa using hx⟩
  refine (Nat.cast_le.2 (card_image_le.trans_eq ?_)).trans (netSize_one_div_le hd hr)
  simp

/-- **Theorem 10.2.4** (p. 239), the epsilon net theorem for measures concentrated on finitely many
points. Let `w ≥ 0` be weights on finitely many points with the sum `1`, let `F` be a system of
sets, of any cardinality, of dimension at most `d`, `d ≥ 1`, and let `r ≥ 2`. Then `F` has a `1 /
r`-net with respect to `w` of at most `94 d r ln r` points, and these points have positive weights.
-/
theorem theorem_10_2_4_weights (hF : HasVCDimLE F d) {w : X →₀ ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x ∈ w.support, w x = 1) (hd : 1 ≤ d) {r : ℝ} (hr : 2 ≤ r) :
    ∃ N ⊆ w.support, (#N : ℝ) ≤ 94 * d * r * Real.log r ∧ IsWeightEpsNet w F (1 / r) N := by
  obtain ⟨N, hN, h1, h2⟩ := exists_epsNet_mass (vcDimLE_iff.2 hF) (w := w) hw
    ((mass_univ w).trans hw1) hd (ε := 1 / r) (by positivity)
    ((div_le_one (by linarith)).2 (by linarith))
  exact ⟨N, hN, (Nat.cast_le.2 h1).trans (netSize_one_div_le hd hr), h2⟩

/-- **A condition on the system is needed in Theorem 10.2.4** (p. 239). There are a probability
measure on a set `X` and a system `F` of measurable sets of dimension at most `1` and measure `1`
such that no countable set, and in particular no finite set, meets all members of `F`. So the
theorem does not hold for all systems of measurable sets. -/
theorem theorem_10_2_4_condition :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (F : Set (Set X)),
      IsProbabilityMeasure μ ∧ HasVCDimLE F 1 ∧ (∀ S ∈ F, MeasurableSet S ∧ μ S = 1) ∧
      ∀ N : Set X, N.Countable → ∃ S ∈ F, N ∩ S = ∅ := by
  obtain ⟨X, mX, μ, F, h1, h2, h3⟩ := exists_vcDimLE_one_forall_countable_inter_eq_empty
  exact ⟨X, mX, μ, F, h1, vcDimLE_iff.1 h2, h3⟩

/-- **The shatter function** (p. 239). The number `π_F(m)` is the maximum of the numbers of the
different sets `S ∩ Y`, `S ∈ F`, for the sets `Y` of `m` points. Either the dimension of `F` is
infinite and `π_F(m) = 2^m` for all `m`, or it is at most `d` for some `d` and
`π_F(m) ≤ C(m, 0) + ⋯ + C(m, d)` for all `m`. -/
theorem page_239_shatter_function (F : Set (Set X)) :
    (∀ Y : Finset X, {B : Set X | ∃ S ∈ F, B = S ∩ Y}.ncard ≤ shatterFunction F #Y) ∧
    (∀ m, (∃ Y : Finset X, #Y = m) →
      ∃ Y : Finset X, #Y = m ∧ {B : Set X | ∃ S ∈ F, B = S ∩ Y}.ncard = shatterFunction F m) ∧
    (((∀ d, ¬ HasVCDimLE F d) ∧ ∀ m, shatterFunction F m = 2 ^ m) ∨
      ∃ d, HasVCDimLE F d ∧ ∀ m, shatterFunction F m ≤ ∑ i ∈ range (d + 1), m.choose i) := by
  refine ⟨ncard_inter_le_shatterFunction F, fun m hm =>
    exists_ncard_inter_eq_shatterFunction F hm, ?_⟩
  simpa only [HasVCDimLE, vcDimLE_iff, IsShattered] using shatterFunction_eq_two_pow_or F

/-- **Lemma 10.2.6** (p. 240). Let `X_1, …, X_n` be independent random variables with the values `0`
and `1`, where the value `1` has the probability `p`. If `n p ≥ 8`, then the sum of the variables is
at least `n p / 2` with probability at least `1 / 2`. -/
theorem lemma_10_2_6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p : ℝ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) (hp : ∀ i, μ.real {ω | X i ω = 1} = p)
    (hind : iIndepFun X μ) (h : 8 ≤ n * p) : 1 / 2 ≤ μ.real {ω | n * p / 2 ≤ ∑ i, X i ω} := by
  have h1 := half_le_measureReal_sum hX h01 hp (fun i j hij => hind.indepFun hij)
    (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin] at h1

/-- **Corollary 10.2.7** (p. 242). Let `U i` be a finite system of nonempty sets of dimension at
most `d`, `d ≥ 1`, and let `t = max τ* 2`. The system has a transversal of at most `94 d t ln t`
points. -/
theorem corollary_10_2_7 {ι : Type*} [Finite ι] {U : ι → Set X} (hU : ∀ i, (U i).Nonempty)
    (h : HasVCDimLE (Set.range U) d) (hd : 1 ≤ d) :
    ∃ N : Finset X, (#N : ℝ) ≤ 94 * d * max (fractionalTransversalNumber U) 2 *
      Real.log (max (fractionalTransversalNumber U) 2) ∧ ∀ i, ∃ x ∈ N, x ∈ U i :=
  exists_piercing_le_mul_log hU (vcDimLE_iff.2 h) hd

end LecturesOnDiscreteGeometry
