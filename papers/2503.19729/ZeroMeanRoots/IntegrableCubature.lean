module

public import TopComb.Convex.Expectation
public import ZeroMeanRoots.FiniteSubsampling
public import ZeroMeanRoots.PositiveCubature
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Positive cubature on a set of full measure

For a finite positive measure, integrability of the specified moments suffices
to give a formula with nodes in any prescribed set of full measure.
See C. Bayer and J. Teichmann, *The proof of Tchakaloff's theorem*, Corollary 2
and Theorem 2, arXiv:math/0502473.
-/

@[expose] public section

noncomputable section

namespace ZeroMeanRoots

open MeasureTheory Set Module

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The finite-measure vector assertion. The empty sum is permitted for a zero
moment vector. A nonzero moment vector forces at least one node. -/
theorem integrable_cubature [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} (hi : Integrable f μ)
    {A : Set X} (hA : ∀ᵐ x ∂μ, x ∈ A) :
    ∃ (s : Finset X) (w : X → ℝ), ↑s ⊆ A ∧ s.card ≤ finrank ℝ E ∧
      (∀ x ∈ s, 0 < w x) ∧ ∫ x, f x ∂μ = ∑ x ∈ s, w x • f x := by
  classical
  by_cases hμ : μ = 0
  · exact ⟨∅, 0, by simp, by simp, by simp, by simp [hμ]⟩
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨ι, _, z, w, hz, hai, hw, -, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (TopComb.average_mem_convexHull_image hi hA)
  have hpre : ∀ i, ∃ x ∈ A, f x = z i := fun i => hz ⟨i, rfl⟩
  choose y hyA hyz using hpre
  have hy : Function.Injective y := fun i j hij =>
    hai.injective (by rw [← hyz i, ← hyz j, hij])
  obtain ⟨t, v, -, hc, hv, he⟩ := thin_positive_dependence z Finset.univ w
    (fun i _ => (hw i).le)
  let a := Function.extend y (fun i => μ.real univ * v i) 0
  have ha (i : ι) : a (y i) = μ.real univ * v i := hy.extend_apply _ _ _
  refine ⟨t.image y, a, ?_, Finset.card_image_le.trans hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hyA i
  · intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    rw [ha]
    exact mul_pos measureReal_univ_pos (hv i hi')
  · rw [Finset.sum_image hy.injOn]
    simp only [ha, hyz, mul_smul, ← Finset.smul_sum, ← he, hwz, average_eq,
      smul_inv_smul₀ measureReal_univ_pos.ne']

open MvPolynomial

variable {d : ℕ}

local notation "Vd" => EuclideanSpace ℝ (Fin d)

/-- A cubature formula for any finite choice of integrable monomials containing
the constant one. The node bound is the dimension of the polynomial space
spanned by those monomials. -/
theorem cubature_of_monomials (μ : Measure Vd) [IsFiniteMeasure μ]
    {A : Set Vd} (hA : ∀ᵐ x ∂μ, x ∈ A) {T : Set (Fin d →₀ ℕ)}
    (ht : T.Finite) (hz : 0 ∈ T)
    (hi : ∀ a ∈ T, Integrable (fun x : Vd => ∏ i ∈ a.support, x i ^ a i) μ) :
    ∃ (s : Finset Vd) (w : Vd → ℝ), ↑s ⊆ A ∧
      s.card ≤ finrank ℝ (restrictSupport ℝ T) ∧ (∀ x ∈ s, 0 < w x) ∧
      (∑ x ∈ s, w x) = μ.real univ ∧
      ∀ p : MvPolynomial (Fin d) ℝ, (∀ a ∈ p.support, a ∈ T) →
        ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
  classical
  let := ht.fintype
  let f (x : Vd) (a : T) := ∏ i ∈ a.val.support, x i ^ a.val i
  have hfi : ∀ a, Integrable (fun x => f x a) μ := fun a => hi a a.property
  obtain ⟨s, w, hs, hc, hw, he⟩ :=
    integrable_cubature (f := f) (integrable_pi_iff.mpr hfi) hA
  rw [finrank_pi] at hc
  have hmon (a : Fin d →₀ ℕ) (ha : a ∈ T) :
      (∫ x : Vd, ∏ i ∈ a.support, x i ^ a i ∂μ) =
        ∑ x ∈ s, w x * ∏ i ∈ a.support, x i ^ a i := by
    have h := congrFun he ⟨a, ha⟩
    rw [eval_integral hfi, Finset.sum_apply] at h
    exact h
  refine ⟨s, w, hs, ?_, hw, ?_, fun p hp => ?_⟩
  · rw [finrank_eq_nat_card_basis (basisRestrictSupport ℝ T), Nat.card_eq_fintype_card]
    exact hc
  · simpa [integral_const] using (hmon 0 hz).symm
  · simp only [eval_eq]
    rw [integral_finsetSum _ (fun a ha => (hi a (hp a ha)).const_mul (p.coeff a))]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_const_mul, hmon a (hp a ha), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Exponents of monomials of weighted degree at most `m`. -/
def degreeIndices (k : Fin d → ℕ) (m : ℕ) : Set (Fin d →₀ ℕ) :=
  {a | a.sum (fun i e => k i * e) ≤ m}

private theorem degreeIndices_finite {k : Fin d → ℕ} (hk : ∀ i, 1 ≤ k i) (m : ℕ) :
    (degreeIndices k m).Finite := by
  have h : {a : Fin d →₀ ℕ | ∀ i, a i ≤ m}.Finite :=
    (Set.Finite.pi' fun _ => Set.finite_le_nat _).preimage DFunLike.coe_injective.injOn
  apply h.subset
  intro a ha i
  change a.sum (fun j e => k j * e) ≤ m at ha
  rw [Finsupp.sum_fintype _ _ (by simp)] at ha
  exact (Nat.le_mul_of_pos_left _ (hk i)).trans
    ((Finset.single_le_sum (f := fun j => k j * a j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans ha)

/-- Theorem 2 of Bayer and Teichmann for arbitrary positive integer degrees.
A nonzero measure gives a nonempty set of nodes in the specified carrier. -/
theorem bayer_teichmann_theorem_2 (μ : Measure Vd) [IsFiniteMeasure μ] [NeZero μ]
    {A : Set Vd} (hA : ∀ᵐ x ∂μ, x ∈ A) {k : Fin d → ℕ} (hk : ∀ i, 1 ≤ k i)
    (m : ℕ) (hi : ∀ a ∈ degreeIndices k m,
      Integrable (fun x : Vd => ∏ i ∈ a.support, x i ^ a i) μ) :
    ∃ (s : Finset Vd) (w : Vd → ℝ), ↑s ⊆ A ∧ s.Nonempty ∧
      s.card ≤ finrank ℝ (restrictSupport ℝ (degreeIndices k m)) ∧
      (∀ x ∈ s, 0 < w x) ∧ (∑ x ∈ s, w x) = μ.real univ ∧
      ∀ p : MvPolynomial (Fin d) ℝ, (∀ a ∈ p.support, a ∈ degreeIndices k m) →
        ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
  obtain ⟨s, w, hs, hc, hw, hm, he⟩ :=
    cubature_of_monomials μ hA (degreeIndices_finite hk m) (by simp [degreeIndices]) hi
  refine ⟨s, w, hs, Finset.nonempty_of_ne_empty ?_, hc, hw, hm, he⟩
  intro hem
  rw [hem, Finset.sum_empty] at hm
  exact (measureReal_univ_pos (μ := μ)).ne hm

/-- Ordinary total degree, including degree zero and the zero measure. -/
theorem integrable_polynomial_cubature (μ : Measure Vd) [IsFiniteMeasure μ]
    {A : Set Vd} (hA : ∀ᵐ x ∂μ, x ∈ A) (m : ℕ)
    (hi : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m →
      Integrable (fun x : Vd => eval x.ofLp p) μ) :
    ∃ (s : Finset Vd) (w : Vd → ℝ), ↑s ⊆ A ∧
      s.card ≤ (d + m).choose m ∧ (∀ x ∈ s, 0 < w x) ∧ (∑ x ∈ s, w x) = μ.real univ ∧
      ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m →
        ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
  let T := {a : Fin d →₀ ℕ | a.sum (fun _ e => e) ≤ m}
  have ht : T.Finite := by
    simpa [T, degreeIndices] using degreeIndices_finite (k := fun _ : Fin d => 1)
      (fun _ => le_rfl) m
  have hint (a : Fin d →₀ ℕ) (ha : a ∈ T) :
      Integrable (fun x : Vd => ∏ i ∈ a.support, x i ^ a i) μ := by
    simpa only [eval_monomial, one_mul, Finsupp.prod] using
      hi (monomial a 1) ((totalDegree_monomial_le a _).trans ha)
  obtain ⟨s, w, hs, hc, hw, hm, he⟩ :=
    cubature_of_monomials μ hA ht (by simp [T]) hint
  refine ⟨s, w, hs, hc.trans_eq (finrank_restrictTotalDegree d m), hw, hm, ?_⟩
  exact fun p hp => he p fun _ ha => (le_totalDegree ha).trans hp

end ZeroMeanRoots
