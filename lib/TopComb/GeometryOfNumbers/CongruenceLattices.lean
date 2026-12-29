module

public import TopComb.GeometryOfNumbers.PrimitivePoints
public import TopComb.LinAlg.IntegerLattice
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# An average over lattices given by congruences

For a prime number `p` and a nonzero vector `a` over the field with `p` elements let `Λ_a` be the
group of the integer vectors that are congruent to a multiple of `a` modulo `p`. It has index `p ^
(d - 1)` in `ℤ ^ d`. An integer vector that is not divisible by `p` lies in `Λ_a` for at most `p -
1` of the `p ^ d - 1` vectors `a`. Therefore, among the lattices `(1/n) Λ_a`, some lattice has at
most the average number of points in a given set.

## Main results

* `GeometryOfNumbers.congruenceLattice`: the group `Λ_a`.
* `GeometryOfNumbers.exists_card_filter_congruenceLattice_le`: for a finite set `T` of integer
  vectors that are not divisible by `p` there is `a ≠ 0` such that `T` has at most
  `|T| / p ^ (d - 1)` points in `Λ_a`.
* `GeometryOfNumbers.exists_congruenceLattice_ncard_lt`: the limit for `p → ∞`.
* `GeometryOfNumbers.scaledLattice`: the lattice `(1/n) Λ_a` in `ℝ ^ d`, with its determinant
  `p ^ (d - 1) / n ^ d`.

## References

* C. A. Rogers, *Packing and covering*, Cambridge University Press, 1964.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 2.2.
-/

noncomputable section

open Filter Metric Module MeasureTheory Set Bornology
open scoped Topology Pointwise

namespace TopComb.GeometryOfNumbers

variable {d : ℕ}

section Prime

variable (p : ℕ)

/-- Reduction of integer vectors modulo `p`. -/
def reduction (p d : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod p) :=
  (Int.castAddHom (ZMod p)).compLeft (Fin d)

@[simp]
theorem reduction_apply (z : Fin d → ℤ) (i : Fin d) : reduction p d z i = (z i : ZMod p) := rfl

theorem reduction_surjective : Function.Surjective (reduction p d) := fun v =>
  ⟨fun i => (ZMod.intCast_surjective (v i)).choose,
    funext fun i => (ZMod.intCast_surjective (v i)).choose_spec⟩

theorem reduction_eq_zero_iff {z : Fin d → ℤ} : reduction p d z = 0 ↔ p ∣ vecGcd z := by
  rw [dvd_vecGcd_iff, funext_iff]
  exact forall_congr' fun i => ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- The integer vectors that are congruent to a multiple of `a` modulo `p`. -/
def congruenceLattice (a : Fin d → ZMod p) : AddSubgroup (Fin d → ℤ) :=
  (Submodule.span (ZMod p) {a}).toAddSubgroup.comap (reduction p d)

variable {p}

theorem mem_congruenceLattice {a : Fin d → ZMod p} {z : Fin d → ℤ} :
    z ∈ congruenceLattice p a ↔ ∃ t : ZMod p, t • a = reduction p d z :=
  Submodule.mem_span_singleton

variable [hp : Fact p.Prime]

/-- The index of the congruence lattice is `p ^ (d - 1)`. -/
theorem index_congruenceLattice {a : Fin d → ZMod p} (ha : a ≠ 0) :
    (congruenceLattice p a).index = p ^ (d - 1) := by
  rw [congruenceLattice, AddSubgroup.index_comap_of_surjective _ (reduction_surjective p)]
  have h1 := AddSubgroup.card_mul_index (Submodule.span (ZMod p) {a}).toAddSubgroup
  have h2 : Nat.card (Submodule.span (ZMod p) {a}).toAddSubgroup = p :=
    (Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton (ZMod p) (Fin d → ZMod p) a
      ha).toEquiv).symm.trans (Nat.card_zmod p)
  have hd : d ≠ 0 := by
    rintro rfl
    exact ha (Subsingleton.elim _ _)
  have h3 : Nat.card (Fin d → ZMod p) = p * p ^ (d - 1) := by
    rw [mul_pow_sub_one hd]
    simp
  rw [h2, h3] at h1
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos h1

/-- A vector that is not divisible by `p` lies in `Λ_a` for at most `p - 1` nonzero vectors `a`. -/
theorem card_filter_mem_congruenceLattice_le [DecidableEq (Fin d → ZMod p)] {z : Fin d → ℤ}
    (hz : reduction p d z ≠ 0) [DecidablePred fun a => z ∈ congruenceLattice p a] :
    ((Finset.univ.erase (0 : Fin d → ZMod p)).filter fun a => z ∈ congruenceLattice p a).card ≤
      p - 1 := by
  have hsub : ((Finset.univ.erase (0 : Fin d → ZMod p)).filter fun a => z ∈ congruenceLattice p a) ⊆
      (Finset.univ.erase (0 : ZMod p)).image fun t => t • reduction p d z := by
    intro a ha
    obtain ⟨-, ha⟩ := Finset.mem_filter.1 ha
    obtain ⟨t, ht⟩ := mem_congruenceLattice.1 ha
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hz (by rw [← ht, zero_smul])
    refine Finset.mem_image.2 ⟨t⁻¹, Finset.mem_erase.2 ⟨inv_ne_zero ht0, Finset.mem_univ _⟩, ?_⟩
    rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- **Averaging.** Let `T` be a finite set of integer vectors that are not divisible by `p`. For
some `a ≠ 0` at most `|T| / p ^ (d - 1)` points of `T` lie in the lattice `Λ_a`. -/
theorem exists_card_filter_congruenceLattice_le (hd : d ≠ 0) (T : Finset (Fin d → ℤ))
    (hT : ∀ z ∈ T, reduction p d z ≠ 0) :
    ∃ a : Fin d → ZMod p, a ≠ 0 ∧
      {z | z ∈ T ∧ z ∈ congruenceLattice p a}.ncard * p ^ (d - 1) ≤ T.card := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard : ∀ a : Fin d → ZMod p, {z | z ∈ T ∧ z ∈ congruenceLattice p a}.ncard =
      (T.filter fun z => z ∈ congruenceLattice p a).card := fun a => by
    rw [← ncard_coe_finset]
    congr 1
    ext z
    simp
  set A := Finset.univ.erase (0 : Fin d → ZMod p)
  have hA : A.card = p ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [ZMod.card]
  have h1 : A.card * (T.card + 1) ≤
      ∑ a ∈ A, (T.filter fun z => z ∈ congruenceLattice p a).card * p ^ (d - 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← hcard]
    exact hcon a (Finset.ne_of_mem_erase ha)
  have h2 : ∑ a ∈ A, (T.filter fun z => z ∈ congruenceLattice p a).card ≤ T.card * (p - 1) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← Finset.card_filter]
    exact card_filter_mem_congruenceLattice_le (hT z hz)
  rw [← Finset.sum_mul, hA] at h1
  have hp1 := hp.out.two_le
  have hpow : p ^ d = p * p ^ (d - 1) := (mul_pow_sub_one hd p).symm
  have hq : 1 ≤ p ^ (d - 1) := Nat.one_le_pow _ _ hp.out.pos
  obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  obtain ⟨q, hq'⟩ : ∃ q, p ^ (d - 1) = q + 1 := ⟨p ^ (d - 1) - 1, by omega⟩
  have h3 := h1.trans (Nat.mul_le_mul_right (p ^ (d - 1)) h2)
  rw [hpow, hq', hr, show r + 2 - 1 = r + 1 by omega,
    show (r + 2) * (q + 1) - 1 = (r + 1) * (q + 1) + q by
      rw [show (r + 2) * (q + 1) = (r + 1) * (q + 1) + q + 1 by ring]; omega] at h3
  nlinarith [Nat.zero_le (T.card * q), Nat.zero_le (r * q)]

end Prime

/-- **The average in the limit.** Let `U` be a bounded set in `ℝ ^ d`, `d ≥ 2`, and `P` a set of
nonzero integer vectors of which asymptotically `θ n ^ d` lie in `n U`. If `θ < m c`, there are a
prime number `p`, a vector `a ≠ 0` and a number `n` such that the lattice `(1/n) Λ_a` has
determinant at most `c` and contains fewer than `m` points `z / n` in `U` with `z ∈ P`. Moreover,
the vectors `z ≠ 0` with `z / n ∈ U` are not divisible by `p`. -/
theorem exists_congruenceLattice_ncard_lt (hd : 2 ≤ d) {P : Set (Fin d → ℤ)} (h0 : 0 ∉ P)
    {U : Set (Fin d → ℝ)} (hU : IsBounded U) {θ c m : ℝ}
    (hP : Tendsto (fun n : ℕ => ({z | z ∈ P ∧ z ∈ dilatePoints U n}.ncard : ℝ) / n ^ d) atTop
      (𝓝 θ)) (hc : 0 < c) (hm : θ < m * c) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (a : Fin d → ZMod p) (n : ℕ), a ≠ 0 ∧ 0 < n ∧
      (p : ℝ) ^ (d - 1) / n ^ d ≤ c ∧ (∀ z ∈ dilatePoints U n, z ≠ 0 → reduction p d z ≠ 0) ∧
      ({z | (z ∈ P ∧ z ∈ dilatePoints U n) ∧ z ∈ congruenceLattice p a}.ncard : ℝ) < m := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨R', hR'⟩ := hU.subset_closedBall 0
  set R := max R' 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : U ⊆ closedBall 0 R := hR'.trans (closedBall_subset_closedBall (le_max_left _ _))
  let x : ℕ → ℝ := fun p => ((p : ℝ) ^ (d - 1) / c) ^ ((d : ℝ)⁻¹)
  have hxpow : ∀ p, x p ^ d = (p : ℝ) ^ (d - 1) / c := fun p =>
    Real.rpow_inv_natCast_pow (by positivity) hd0
  have hxtop : Tendsto x atTop atTop := by
    refine (tendsto_rpow_atTop (by positivity)).comp ?_
    exact ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop).atTop_div_const hc
  have hn1 : Tendsto (fun p => (⌈x p⌉₊ : ℝ) / x p) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp hxtop
  have hntop : Tendsto (fun p => ⌈x p⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp hxtop
  -- the number of points
  have hlim : Tendsto (fun p : ℕ =>
      ({z | z ∈ P ∧ z ∈ dilatePoints U ⌈x p⌉₊}.ncard : ℝ) / (⌈x p⌉₊ : ℝ) ^ d *
        ((⌈x p⌉₊ : ℝ) / x p) ^ d) atTop (𝓝 (θ * 1 ^ d)) :=
    (hP.comp hntop).mul (hn1.pow d)
  -- the vectors are small compared with `p`
  have hxp : Tendsto (fun p : ℕ => x p / p) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ => ((c * p)⁻¹ : ℝ) ^ ((d : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun p : ℕ => ((c * p)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
      have h3 := h2.rpow_const (p := (d : ℝ)⁻¹) (Or.inr (by positivity))
      rwa [Real.zero_rpow (by positivity)] at h3
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have h2 : (p : ℝ) = ((p : ℝ) ^ d) ^ ((d : ℝ)⁻¹) :=
      (Real.pow_rpow_inv_natCast hp'.le hd0).symm
    calc ((c * p)⁻¹ : ℝ) ^ ((d : ℝ)⁻¹)
        = ((p : ℝ) ^ (d - 1) / c) ^ ((d : ℝ)⁻¹) / ((p : ℝ) ^ d) ^ ((d : ℝ)⁻¹) := by
          rw [← Real.div_rpow (by positivity) (by positivity)]
          congr 1
          rw [← mul_pow_sub_one hd0 (p : ℝ)]
          field_simp
      _ = x p / p := by rw [← h2]
  have hnp : Tendsto (fun p : ℕ => (⌈x p⌉₊ : ℝ) / x p * (x p / p)) atTop (𝓝 0) := by
    simpa using hn1.mul hxp
  have hev : ∀ᶠ p : ℕ in atTop,
      ({z | z ∈ P ∧ z ∈ dilatePoints U ⌈x p⌉₊}.ncard : ℝ) / (⌈x p⌉₊ : ℝ) ^ d *
        ((⌈x p⌉₊ : ℝ) / x p) ^ d < m * c ∧
      (⌈x p⌉₊ : ℝ) / x p * (x p / p) < 1 / (R + 1) ∧ 0 < x p ∧ 0 < p := by
    refine (hlim.eventually (gt_mem_nhds ?_)).and ((hnp.eventually (gt_mem_nhds ?_)).and
      ((hxtop.eventually_gt_atTop 0).and (eventually_gt_atTop 0)))
    · simpa using hm
    · positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  obtain ⟨h1, h2, hx0, hp0⟩ := hN p hpN
  set n := ⌈x p⌉₊ with hndef
  have hn0 : 0 < n := Nat.ceil_pos.2 hx0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hfact : Fact p.Prime := ⟨hp⟩
  have hred : ∀ z ∈ dilatePoints U n, z ≠ 0 → reduction p d z ≠ 0 := by
    intro z hz hz0 hr
    rw [reduction_eq_zero_iff, dvd_vecGcd_iff] at hr
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
    have h3 := abs_le_of_mem_dilatePoints hR hn0 hz i
    have h4 : (p : ℝ) ≤ |(z i : ℝ)| := by
      have := Int.le_of_dvd (abs_pos.2 hi) ((dvd_abs _ _).2 (hr i))
      exact_mod_cast this
    have h5 : (n : ℝ) / p < 1 / (R + 1) := by
      rwa [div_mul_div_cancel₀ hx0.ne'] at h2
    rw [div_lt_div_iff₀ hp0' (by positivity)] at h5
    linarith
  have hfin : {z | z ∈ P ∧ z ∈ dilatePoints U n}.Finite :=
    (finite_dilatePoints hU hn0).subset fun z hz => hz.2
  have hmemT : ∀ z, z ∈ hfin.toFinset ↔ z ∈ P ∧ z ∈ dilatePoints U n := fun z => hfin.mem_toFinset
  obtain ⟨a, ha, hacard⟩ := exists_card_filter_congruenceLattice_le (p := p) hd0 hfin.toFinset
    fun z hz => hred z ((hmemT z).1 hz).2 fun h => h0 (h ▸ ((hmemT z).1 hz).1)
  simp only [hmemT] at hacard
  refine ⟨p, hfact, a, n, ha, hn0, ?_, hred, ?_⟩
  · rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hc, ← hxpow]
    exact pow_le_pow_left₀ hx0.le (Nat.le_ceil _) d
  · rw [← ncard_eq_toFinset_card _ hfin] at hacard
    have h3 : (({z | (z ∈ P ∧ z ∈ dilatePoints U n) ∧ z ∈ congruenceLattice p a}.ncard : ℝ)) *
        (p : ℝ) ^ (d - 1) ≤ ({z | z ∈ P ∧ z ∈ dilatePoints U n}.ncard : ℝ) := by
      exact_mod_cast hacard
    rw [div_pow, div_mul_div_cancel₀ (by positivity), hxpow, div_div_eq_mul_div,
      div_lt_iff₀ (by positivity)] at h1
    have h4 : ({z | z ∈ P ∧ z ∈ dilatePoints U n}.ncard : ℝ) < m * (p : ℝ) ^ (d - 1) := by
      refine lt_of_mul_lt_mul_right ?_ hc.le
      linarith
    exact lt_of_mul_lt_mul_right (h3.trans_lt h4) (by positivity)

/-- The points `z / n` for the integer vectors `z` that are congruent to a multiple of `a` modulo
`p`. -/
def scaledLattice {p : ℕ} (a : Fin d → ZMod p) (n : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  (n : ℝ)⁻¹ • (AddSubgroup.toIntSubmodule (congruenceLattice p a)).map (intToReal d)

theorem mem_scaledLattice {p : ℕ} {a : Fin d → ZMod p} {n : ℕ} {x : Fin d → ℝ} :
    x ∈ scaledLattice a n ↔
      ∃ z ∈ congruenceLattice p a, (n : ℝ)⁻¹ • (fun i => (z i : ℝ)) = x := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- The set `(1/n) Λ_a` is a lattice of determinant `p ^ (d - 1) / n ^ d`. -/
theorem scaledLattice_covolume {p : ℕ} [hp : Fact p.Prime] {a : Fin d → ZMod p} (ha : a ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    (∃ _ : DiscreteTopology (scaledLattice a n), IsZLattice ℝ (scaledLattice a n)) ∧
      ZLattice.covolume (scaledLattice a n) = (p : ℝ) ^ (d - 1) / n ^ d := by
  set Z : Submodule ℤ (Fin d → ℝ) := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin d))) with hZ
  set M := (AddSubgroup.toIntSubmodule (congruenceLattice p a)).map (intToReal d) with hM
  have hZtop : Z = (⊤ : Submodule ℤ (Fin d → ℤ)).map (intToReal d) := by
    ext x
    rw [hZ, Submodule.mem_span_range_iff_exists_fun]
    simp only [sum_smul_basisFun]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, trivial, hm⟩, fun ⟨m, _, hm⟩ => ⟨m, hm⟩⟩
  have hle : M ≤ Z := by
    rw [hZtop]
    exact Submodule.map_mono le_top
  have hidx : M.toAddSubgroup.relIndex Z.toAddSubgroup = p ^ (d - 1) := by
    have h := AddSubgroup.relIndex_map_map_of_injective (f := (intToReal d).toAddMonoidHom)
      (congruenceLattice p a) ⊤ (intToReal_injective d)
    rw [AddSubgroup.relIndex_top_right, index_congruenceLattice ha] at h
    rw [hZtop]
    exact h
  have hdM : DiscreteTopology M := DiscreteTopology.of_subset
    (s := (Z : Set (Fin d → ℝ))) ZSpan.discreteTopology_pi_basisFun hle
  have hzM : IsZLattice ℝ M := IsZLattice.of_relIndex_ne_zero (L₂ := Z) (by
    rw [hidx]
    exact pow_ne_zero _ hp.out.ne_zero)
  have hcZ : ZLattice.covolume Z = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Z volume
      (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin d)) volume),
      ZSpan.volume_real_fundamentalDomain, ← Pi.basisFun_det_apply, Basis.det_self, abs_one]
  have hcM := ZLattice.covolume_div_covolume_eq_relIndex M Z hle
  rw [hcZ, div_one, hidx] at hcM
  have : NeZero ((n : ℝ)⁻¹) := ⟨inv_ne_zero (by exact_mod_cast hn.ne')⟩
  refine ⟨⟨(inferInstance : DiscreteTopology ((n : ℝ)⁻¹ • M : Submodule ℤ (Fin d → ℝ))),
    (inferInstance : IsZLattice ℝ ((n : ℝ)⁻¹ • M : Submodule ℤ (Fin d → ℝ)))⟩, ?_⟩
  change ZLattice.covolume ((n : ℝ)⁻¹ • M) = _
  rw [ZLattice.covolume_smul M volume, hcM, finrank_fin_fun, abs_of_nonneg (by positivity),
    Nat.cast_pow, inv_pow, inv_mul_eq_div]

end TopComb.GeometryOfNumbers
