module

public import TopComb.MassPartition.OddEquiparting
public import TopComb.MassPartition.Bisector
import Mathlib.Topology.TietzeExtension

/-!
# Equipartition of two masses and bisection of a third in dimension five

The odd count of equiparting matrices gives a test-map zero on the slice where the
first sphere point is on the equator. For a third mass with unique bisectors, an odd
change of parameters maps this equator into its bisecting hyperplanes. Adding a small
Gaussian to the third mass and passing to a limit removes the uniqueness assumption.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TopComb.Products TopComb.GrayCode TopComb.Hyperoctahedral TopComb.Examples

namespace TopComb.MassPartition

variable {d j k : ℕ}

/-- Extend the bisecting offset on unit normals to a continuous odd function. Only its
values on the unit sphere are prescribed. -/
private theorem odd_offset {ν : Measure (E d)} (hν : IsMass ν) (hu : HasUniqueBisectors ν) :
    ∃ b : E d → ℝ, Continuous b ∧ (∀ v, b (-v) = -b v) ∧
      ∀ v, ‖v‖ ^ 2 = 1 → IsBisector ν v (b v) := by
  let A := {v : E d | ‖v‖ ^ 2 = 1}
  have hA : IsClosed A := isClosed_eq (continuous_norm.pow 2) continuous_const
  have hn : A ⊆ {v | v ≠ 0} := by
    intro v hv he
    subst v
    simp [A] at hv
  let f : C(A, ℝ) := ⟨_, ((hu.continuousOn_bisector hν).mono hn).domRestrict⟩
  obtain ⟨g, hg⟩ := f.exists_restrict_eq hA
  have he (v : E d) (hv : v ∈ A) : g v = bisector ν v :=
    DFunLike.congr_fun hg ⟨v, hv⟩
  refine ⟨fun v => (g v - g (-v)) / 2, by fun_prop, fun v => by simp only [neg_neg]; ring, ?_⟩
  intro v hv
  dsimp only
  have hn' : v ≠ 0 := hn hv
  rw [he v hv, he (-v) (by simpa only [A, mem_ofPred_eq, norm_neg] using hv),
    hu.bisector_neg hν hn', show (bisector ν v - -bisector ν v) / 2 = bisector ν v by ring]
  exact hν.isBisector_bisector hn'

/-- Positive rescaling of an oriented affine equation preserves the two half-spaces. -/
private theorem bisector_scale {ν : Measure (E d)} {u : E d} {a c : ℝ}
    (h : IsBisector ν u a) (hc : 0 < c) : IsBisector ν (c • u) (c * a) := by
  have h₁ : upperHalf (c • u) (c * a) = upperHalf u a := by
    ext y
    simp [upperHalf, inner_smul_right, mul_le_mul_iff_right₀ hc]
  have h₂ : lowerHalf (c • u) (c * a) = lowerHalf u a := by
    ext y
    simp [lowerHalf, inner_smul_right, mul_le_mul_iff_right₀ hc]
  simpa only [IsBisector, halfDiff, h₁, h₂] using h

/-- Move the initial coordinate into the offset and add the odd correction. The
correction vanishes at a zero normal, so the resulting parameter never vanishes. -/
private theorem reparametrize_slice {ν : Measure (E d)} (hν : IsMass ν)
    (hu : HasUniqueBisectors ν) :
    ∃ f : Sphere d → Sphere d, Continuous f ∧ (∀ x, f (-x) = -f x) ∧
      ∀ x : Sphere d, x.val 0 = 0 → IsBisector ν (sphereNormal (f x)) (sphereOffset (f x)) := by
  obtain ⟨b, hb, hbneg, hbunit⟩ := odd_offset hν hu
  have hb0 : b 0 = 0 := by
    have ht := hbneg 0
    rw [neg_zero] at ht
    linarith
  let u (x : Sphere d) : E d := WithLp.toLp 2 fun i => x.val i.succ
  let a (x : Sphere d) := x.val 0 + b (u x)
  let P (x : Sphere d) := hypPoint (u x) (a x)
  have huc : Continuous u :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (EuclideanSpace.proj i.succ).continuous.comp continuous_subtype_val)
  have hac : Continuous a :=
    ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).add (hb.comp huc)
  have hpc : Continuous P := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hac
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 _ i).comp huc
  have huunit (x : Sphere d) (hx : x.val 0 = 0) : ‖u x‖ ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp x.prop)
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hx, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, one_pow] using h
  have hp (x : Sphere d) : P x ≠ 0 := by
    by_cases h : u x = 0
    · intro e
      have hlast := congrArg (fun p : E (d + 1) => p (Fin.last d)) e
      have hx : x.val 0 = 0 := by simpa [P, hypPoint, a, h, hb0] using hlast
      have := huunit x hx
      simp [h] at this
    exact hypPoint_ne_zero h _
  have hneg (x : Sphere d) : P (-x) = -P x := by
    have h₁ : u (-x) = -u x := rfl
    have h₂ : a (-x) = -a x := by simp [a, h₁, hbneg, add_comm]
    ext i
    cases i using Fin.lastCases <;> simp [P, hypPoint, h₁, h₂]
  let f (x : Sphere d) : Sphere d := ⟨‖P x‖⁻¹ • P x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp x))]⟩
  refine ⟨f, ((hpc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hp x)).smul hpc).subtype_mk _,
    fun x => Subtype.ext (by simp [f, hneg]), ?_⟩
  intro x hx
  have h₁ : sphereNormal (f x) = ‖P x‖⁻¹ • u x := by
    ext i
    simp [sphereNormal, f, P, hypPoint]
  have h₂ : sphereOffset (f x) = ‖P x‖⁻¹ * b (u x) := by
    simp [sphereOffset, f, P, hypPoint, a, hx]
  rw [h₁, h₂]
  exact bisector_scale (hbunit _ (huunit _ hx)) (inv_pos.mpr (norm_pos_iff.mpr (hp x)))

/-- Applying an odd map to each sphere factor preserves both signed permutation
equivariance and the shield on pairs of equal factors. -/
private theorem reparametrize_testMap {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    {f : Sphere d → Sphere d} (hf : Continuous f) (hneg : ∀ x, f (-x) = -f x) :
    IsWkMapOn univ (fun x : Fin k → Sphere d => testMap μ (f ∘ x)) ∧
    IsShieldedK (fun x : Fin k → Sphere d => testMap μ (f ∘ x)) := by
  have H := isWkMapOn_testMap (k := k) hμ
  have hc : Continuous (fun x : Fin k → Sphere d => f ∘ x) :=
    continuous_pi fun i => hf.comp (continuous_apply i)
  refine ⟨⟨((continuousOn_univ.mp H.continuousOn).comp hc).continuousOn,
    fun x _ => H.sum_eq_zero _ (mem_univ _), ?_⟩, ?_⟩
  · intro g x _
    have he : f ∘ wkAct g x = wkAct g (f ∘ x) := by
      funext i
      simp only [Function.comp_apply, wkAct, signFlip]
      split <;> simp [hneg]
    exact (congrArg (testMap μ) he).trans (H.equivariant g _ (mem_univ _))
  · intro x i j hij he l
    exact isShieldedK_testMap hμ (f ∘ x) i j hij (congrArg f he) l

/-- A zero of the two-mass test map whose first parameter bisects the third mass,
assuming uniqueness of bisecting offsets. -/
private theorem exists_zero_bisector_unique {μ : Fin 2 → Measure (E 5)} (hμ : ∀ l, IsMass (μ l))
    {ν : Measure (E 5)} (hν : IsMass ν) (hu : HasUniqueBisectors ν) :
    ∃ x : Fin 3 → Sphere 5, testMap μ x = 0 ∧
      IsBisector ν (sphereNormal (x 0)) (sphereOffset (x 0)) := by
  obtain ⟨f, hf, hneg, hb⟩ := reparametrize_slice hν hu
  obtain ⟨hF, hs⟩ := reparametrize_testMap (k := 3) hμ hf hneg
  have hd : (2 + 1) * 5 = (2 ^ (2 + 1) - 1) * 2 + ((1 : Fin 5) : ℕ) := by decide
  have hodd : Odd (numEquiparting 2 3 5 (1 : Fin 5)) := by
    change Odd (numEquiparting 2 3 5 1)
    rw [numEquiparting_two_three]
    decide
  obtain ⟨_, _, href⟩ := exists_isReferenceK (k := 2) (d := 5) (j := 2) (ℓ := 1) hd hodd
  obtain ⟨x, hx, hz⟩ := exists_zero_on_slice_of_isReferenceK (by decide) hd href hF hs
  exact ⟨f ∘ x, hz, hb (x 0) (hx 0 (by decide))⟩

/-- Approximate the third mass by adding a vanishing positive Gaussian. The two
equipartition constraints remain fixed throughout the approximation. -/
private theorem exists_zero_bisector {μ : Fin 2 → Measure (E 5)} (hμ : ∀ l, IsMass (μ l))
    {ν : Measure (E 5)} (hν : IsMass ν) :
    ∃ x : Fin 3 → Sphere 5, testMap μ x = 0 ∧
      IsBisector ν (sphereNormal (x 0)) (sphereOffset (x 0)) := by
  have := hν.1
  let γ := stdGaussian (E 5)
  let c (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
  have hc : ∀ n, c n ≠ 0 := fun n => by simp [c]
  choose x hx hb using fun n =>
    exists_zero_bisector_unique hμ (hν.add_smul_stdGaussian (c n))
      (hasUniqueBisectors_add_smul_stdGaussian hν (hc n))
  obtain ⟨z, _, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => trivial
  refine ⟨z, ?_, ?_⟩
  · have ht := ((continuousOn_univ.mp (isWkMapOn_testMap (k := 3) hμ).continuousOn).tendsto z).comp
      hlim
    exact tendsto_nhds_unique ht (by simp only [Function.comp_def, hx]; exact tendsto_const_nhds)
  let B (x : Fin 3 → Sphere 5) := halfDiff ν (sphereNormal (x 0)) (sphereOffset (x 0))
  have hB : Continuous B :=
    (continuous_halfDiff ((isMass_iff_nullHyperplanes _).mp hν).2).comp (continuous_apply 0)
  have hbound (n : ℕ) : ‖B (x n)‖ ≤ (c n : ℝ) := by
    let u := sphereNormal (x n 0)
    let a := sphereOffset (x n 0)
    have he : B (x n) = -(c n : ℝ) * halfDiff γ u a := by
      have hh := hb n
      change halfDiff (ν + c n • stdGaussian (E 5)) u a = 0 at hh
      change halfDiff ν u a = _
      simp only [halfDiff, γ, measureReal_add_smul_stdGaussian] at hh ⊢
      linear_combination hh
    rw [he, Real.norm_eq_abs, abs_mul, abs_neg, NNReal.abs_eq]
    apply mul_le_of_le_one_right (c n).2
    exact (abs_halfDiff_le γ u a).trans (by simp [γ, measureReal_def])
  have hc0 : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => ?_
    simp [c, one_div]
  exact tendsto_nhds_unique ((hB.tendsto z).comp hlim)
    (squeeze_zero_norm (fun n => hbound (φ n)) (hc0.comp hφ.tendsto_atTop))

/-- For a mass the bisecting equality holds also for the two open half-spaces. -/
private theorem open_halves_eq {ν : Measure (E d)} (hν : IsMass ν) {u : E d} (hu : u ≠ 0)
    {a : ℝ} (h : IsBisector ν u a) :
    ν {y | inner ℝ u y < a} = ν {y | a < inner ℝ u y} := by
  have := hν.1
  have hne : ∀ᵐ y ∂ν, inner ℝ u y ≠ a := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hν.2 u hu a
  have hlo : {y | inner ℝ u y < a} =ᵐ[ν] lowerHalf u a := by
    filter_upwards [hne] with y hy
    change (inner ℝ u y < a) ↔ (inner ℝ y u ≤ a)
    rw [real_inner_comm u y, lt_iff_le_and_ne]
    simp [hy]
  have hhi : {y | a < inner ℝ u y} =ᵐ[ν] upperHalf u a := by
    filter_upwards [hne] with y hy
    change (a < inner ℝ u y) ↔ (a ≤ inner ℝ y u)
    rw [real_inner_comm u y, lt_iff_le_and_ne]
    simp [Ne.symm hy]
  rw [measure_congr hlo, measure_congr hhi, ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top _ (upperHalf u a))]
  exact congrArg ENNReal.ofReal (sub_eq_zero.mp h).symm

/-- Theorem 2 of S. T. Vrećica and R. T. Živaljević, *Hyperplane mass equipartition
problem and the shielding functions of Ramos* (arXiv:1508.01552). Three affine hyperplanes
in dimension five simultaneously equipartition two masses into eight orthants, and one
of the three bisects a prescribed third mass. -/
theorem equipart_two_bisect_third {μ : Fin 2 → Measure (E 5)} (hμ : ∀ l, IsMass (μ l))
    {ν : Measure (E 5)} (hν : IsMass ν) :
    ∃ (u : Fin 3 → E 5) (a : Fin 3 → ℝ), (∀ l, IsEquipartitionK (μ l) u a) ∧
      ∃ i, ν {y | inner ℝ (u i) y < a i} = ν {y | a i < inner ℝ (u i) y} := by
  by_cases hall : ∀ l, μ l univ = 0
  · let v : E 5 := EuclideanSpace.single 0 1
    have hv : v ≠ 0 := by simp [v]
    obtain ⟨a, ha⟩ := hν.exists_isBisector hv
    refine ⟨fun _ => v, fun _ => a, fun l => ⟨fun _ => hv, ?_⟩,
      0, open_halves_eq hν hv ha⟩
    intro β γ
    rw [measure_mono_null (subset_univ _) (hall l), measure_mono_null (subset_univ _) (hall l)]
  push Not at hall
  obtain ⟨l₀, hl₀⟩ := hall
  obtain ⟨x, hx, hb⟩ := exists_zero_bisector hμ hν
  have := fun l => (hμ l).1
  rw [testMap_eq_zero_iff] at hx
  have hn (i : Fin 3) : sphereNormal (x i) ≠ 0 := by
    rw [sphereNormal_eq_hypNormal]
    intro h
    obtain ⟨β, hβ⟩ := exists_orthant_eq_empty_of_hypNormal_eq_zero
      (x := fun i => (x i).val) (sphere_ne_zero (x i)) h
    have hval := hx l₀ β
    rw [hβ, measureReal_empty] at hval
    have hpos : 0 < (μ l₀).real univ := ENNReal.toReal_pos hl₀ (measure_ne_top _ _)
    exact (ne_of_gt (show 0 < (μ l₀).real univ / 2 ^ 3 by positivity)) hval.symm
  refine ⟨fun i => sphereNormal (x i), fun i => sphereOffset (x i),
    fun l => ⟨hn, ?_⟩, 0, open_halves_eq hν (hn 0) hb⟩
  intro β γ
  have hO (α : Fin 3 → ZMod 2) :
      affineOrthant (fun i => sphereNormal (x i)) (fun i => sphereOffset (x i)) α =
        orthant (fun i => (x i).val) α := by
    ext y
    simp [affineOrthant, orthant, hypValue, sphereNormal_eq_hypNormal, sphereOffset_eq_last]
  rw [hO, hO, ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top _ (orthant _ γ)), hx l β, hx l γ]

end TopComb.MassPartition
