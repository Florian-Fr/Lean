module

public import TopComb.Probability.SampleSizeMoments
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Regions with large excess are rare

A decomposition scheme assigns to each finite set `S` of objects (lines, hyperplanes, points) a
finite set `𝒯(S)` of regions, for example the simplices of a triangulation of the arrangement of
`S`. Each region `Δ` has a defining set `D(Δ)` and a conflict list `I(Δ)`, for example the
hyperplanes through a vertex of `Δ` and those that meet its interior. The structure
`TopComb.RegionScheme` contains the axioms

* (C1) if `Δ ∈ 𝒯(S)`, then `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`;
* (C2) if `Δ` is a region of some set, `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`, then `Δ ∈ 𝒯(S)`.

Two further axioms are hypotheses with explicit constants:

* (C0) `|D(Δ)| ≤ m` for all regions, `RegionScheme.DefinedByAtMost`;
* (C3) `|𝒯(S)| ≤ A (|S| ^ k + 1)` for all `S`, `RegionScheme.SizeAtMost`.

Let `S` be a random subset of `V`, `|V| = n`, drawn by independent trials with probability `p`. The
excess of `Δ` is `p |I(Δ) ∩ V|`; for `p = r / n` it is `|I(Δ) ∩ V| r / n`.

## Main results

* `RegionScheme.bernoulliProb_mem_regions`: a region `Δ` belongs to `𝒯(S)` with probability
  `p ^ |D(Δ)| (1 - p) ^ |I(Δ) ∩ V|`.
* `RegionScheme.bernoulliMean_card_excess_le_mul`: for `t ≥ 1` and `p ≤ 1/2` the expected number
  of regions with excess at least `t` is at most `t ^ m exp (2 - t)` times the expected number of
  all regions for the probability `p / t`.
* `RegionScheme.bernoulliMean_card_excess_le`: if the expected number of regions is at most `B` for
  all probabilities `q ≤ p ≤ 1/2`, then the expected number of regions with excess at least `t` is
  at most `8 m! 4 ^ m B 2 ^ (-t)`.
* `RegionScheme.bernoulliMean_card_conflict_le`: **under (C0)–(C3), for `1 ≤ r ≤ n / 2` and
  `p = r / n`, the expected number of regions with `|I(Δ) ∩ V| ≥ t n / r` is at most
  `C 2 ^ (-t) r ^ k`**, where `C` depends only on `m`, `A` and `k`.
* `RegionScheme.bernoulliMean_sum_excess_le`: if `f x ≤ K exp (x / 2)` for `x ≥ 0`, then the
  expected sum of `f` over the excesses of the regions is at most `80 m! 4 ^ m K B`;
  `RegionScheme.bernoulliMean_sum_excess_pow_le` is the case of the powers `t_Δ ^ c`.

No bound for the number of regions with a given defining set is needed.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Proposition 6.5.2 and p. 161.
* B. Chazelle, J. Friedman, *A deterministic view of random sampling and its use in geometry*,
  Combinatorica 10 (1990).
* K. L. Clarkson, P. W. Shor, *Applications of random sampling in computational geometry II*,
  Discrete Comput. Geom. 4 (1989).
-/

noncomputable section

open Finset Real
open scoped Nat

namespace TopComb

open FiniteSample

/-- **A decomposition scheme** with the axioms (C1) and (C2): each finite set `S` has a finite set
`regions S`, a region `Δ` has the defining set `defining Δ` and the conflict list `conflict Δ`, and
a region that occurs at all is a region of `S` exactly if `S` contains the defining set and no
element of the conflict list. -/
structure RegionScheme (α R : Type*) where
  /-- The regions `𝒯(S)` of the decomposition for `S`. -/
  regions : Finset α → Finset R
  /-- The defining set `D(Δ)`. -/
  defining : R → Finset α
  /-- The conflict list `I(Δ)`. -/
  conflict : R → Finset α
  /-- (C1), first part: the defining set is present. -/
  defining_subset {S : Finset α} {Δ : R} : Δ ∈ regions S → defining Δ ⊆ S
  /-- (C1), second part: no element of the conflict list is present. -/
  disjoint_conflict {S : Finset α} {Δ : R} : Δ ∈ regions S → Disjoint (conflict Δ) S
  /-- (C2): a region is present if it is not excluded by (C1). -/
  mem_regions {S S' : Finset α} {Δ : R} :
    Δ ∈ regions S' → defining Δ ⊆ S → Disjoint (conflict Δ) S → Δ ∈ regions S

namespace RegionScheme

variable {α R : Type*} (𝒯 : RegionScheme α R)

/-- **(C0)**: every region is defined by at most `m` objects. -/
def DefinedByAtMost (m : ℕ) : Prop :=
  ∀ S, ∀ Δ ∈ 𝒯.regions S, #(𝒯.defining Δ) ≤ m

/-- **(C3)**: the decomposition for `S` has at most `A (|S| ^ k + 1)` regions. -/
def SizeAtMost (A : ℝ) (k : ℕ) : Prop :=
  ∀ S, (#(𝒯.regions S) : ℝ) ≤ A * ((#S : ℝ) ^ k + 1)

/-- **The scheme of a family of regions** with given defining sets and conflict lists: the regions
of `S` are the regions `Δ ∈ Reg` with `D(Δ) ⊆ S` and `I(Δ) ∩ S = ∅`. The axioms (C1) and (C2) hold
by definition, and every scheme arises in this way. -/
def ofRegions [DecidableEq α] (Reg : Finset R) (D I : R → Finset α) : RegionScheme α R where
  regions S := {Δ ∈ Reg | D Δ ⊆ S ∧ Disjoint (I Δ) S}
  defining := D
  conflict := I
  defining_subset h := (mem_filter.1 h).2.1
  disjoint_conflict h := (mem_filter.1 h).2.2
  mem_regions h h1 h2 := mem_filter.2 ⟨(mem_filter.1 h).1, h1, h2⟩

variable {𝒯}

theorem SizeAtMost.nonneg {A : ℝ} {k : ℕ} (h : 𝒯.SizeAtMost A k) : 0 ≤ A := by
  have h1 := (Nat.cast_nonneg _).trans (h ∅)
  exact nonneg_of_mul_nonneg_left h1 (by positivity)

variable (𝒯) [DecidableEq α] {p t : ℝ} {V S : Finset α} {m : ℕ}

/-- **The excess** `p |I(Δ) ∩ V|` of a region with respect to a sample of `V` with probability `p`.
For `p = r / n`, `n = |V|`, it is `|I(Δ) ∩ V| r / n`. -/
def excess (p : ℝ) (V : Finset α) (Δ : R) : ℝ :=
  p * #(𝒯.conflict Δ ∩ V)

theorem excess_nonneg (hp : 0 ≤ p) (Δ : R) : 0 ≤ 𝒯.excess p V Δ :=
  mul_nonneg hp (Nat.cast_nonneg _)

theorem excess_le (hp : 0 ≤ p) (Δ : R) : 𝒯.excess p V Δ ≤ p * #V :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_right) hp

open scoped Classical in
/-- The regions of the subsets of `V`. -/
def allRegions (V : Finset α) : Finset R :=
  V.powerset.biUnion 𝒯.regions

variable {𝒯}

omit [DecidableEq α] in
theorem mem_allRegions {Δ : R} : Δ ∈ 𝒯.allRegions V ↔ ∃ S ⊆ V, Δ ∈ 𝒯.regions S := by
  simp [allRegions]

/-- For `S ⊆ V` only the conflicts in `V` matter. -/
theorem mem_regions_iff {Δ : R} (hΔ : Δ ∈ 𝒯.allRegions V) (hS : S ⊆ V) :
    Δ ∈ 𝒯.regions S ↔ 𝒯.defining Δ ⊆ S ∧ Disjoint (𝒯.conflict Δ ∩ V) S := by
  obtain ⟨S', -, hS'⟩ := mem_allRegions.1 hΔ
  refine ⟨fun h => ⟨𝒯.defining_subset h, (𝒯.disjoint_conflict h).mono_left inter_subset_left⟩,
    fun h => 𝒯.mem_regions hS' h.1 ?_⟩
  rw [disjoint_left]
  exact fun x hx hxS => disjoint_left.1 h.2 (mem_inter.2 ⟨hx, hS hxS⟩) hxS

/-- **The probability of a region**: `Δ` belongs to `𝒯(S)` with probability
`p ^ |D(Δ)| (1 - p) ^ |I(Δ) ∩ V|`. -/
theorem bernoulliProb_mem_regions {Δ : R} (hΔ : Δ ∈ 𝒯.allRegions V) (p : ℝ) :
    bernoulliProb p V (fun S => Δ ∈ 𝒯.regions S) =
      p ^ #(𝒯.defining Δ) * (1 - p) ^ #(𝒯.conflict Δ ∩ V) := by
  obtain ⟨S', hS'V, hS'⟩ := mem_allRegions.1 hΔ
  rw [bernoulliProb_congr fun S hS => mem_regions_iff hΔ hS]
  refine bernoulliProb_subset_and_disjoint ((𝒯.defining_subset hS').trans hS'V)
    inter_subset_right ?_ p
  exact ((𝒯.disjoint_conflict hS').mono inter_subset_left (𝒯.defining_subset hS')).symm

/-- The expected number of regions with a property. -/
theorem bernoulliMean_card_filter_regions (P : R → Prop) [DecidablePred P] (p : ℝ) :
    bernoulliMean p V (fun S => (#{Δ ∈ 𝒯.regions S | P Δ} : ℝ)) =
      ∑ Δ ∈ 𝒯.allRegions V with P Δ,
        p ^ #(𝒯.defining Δ) * (1 - p) ^ #(𝒯.conflict Δ ∩ V) := by
  classical
  rw [← sum_congr rfl fun Δ hΔ => bernoulliProb_mem_regions (mem_filter.1 hΔ).1 p,
    ← bernoulliMean_card_filter p V _ fun S Δ => Δ ∈ 𝒯.regions S]
  refine bernoulliMean_congr fun S hS => ?_
  congr 2
  ext Δ
  simp only [mem_filter, mem_allRegions]
  exact ⟨fun h => ⟨⟨⟨S, hS, h.1⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- `exp (-2 x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
private theorem exp_neg_two_mul_le {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    exp (-(2 * x)) ≤ 1 - x := by
  have h1 := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x)
  have h2 : 1 ≤ (1 - x) * exp (2 * x) := by nlinarith [mul_nonneg hx hx]
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact h2

/-- The comparison of the probabilities `p` and `p / t`. -/
private theorem prob_le_mul_prob {a b : ℕ} (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (ht : 1 ≤ t)
    (ha : a ≤ m) (hb : t ≤ p * b) :
    p ^ a * (1 - p) ^ b ≤ t ^ m * exp (2 - t) * ((p / t) ^ a * (1 - p / t) ^ b) := by
  have ht0 : 0 < t := by linarith
  have hq0 : 0 ≤ p / t := by positivity
  have hqp : p / t ≤ p := div_le_self hp ht
  have h1 : p ^ a ≤ t ^ m * (p / t) ^ a := by
    calc p ^ a = t ^ a * (p / t) ^ a := by rw [← mul_pow, mul_div_cancel₀ _ ht0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht ha) (by positivity)
  have h2 : (1 - p) ^ b ≤ exp (2 - t) * (1 - p / t) ^ b := by
    rcases le_total t 2 with h | h
    · have h3 : (1 : ℝ) ≤ exp (2 - t) := one_le_exp (by linarith)
      have h4 : (1 - p) ^ b ≤ (1 - p / t) ^ b := pow_le_pow_left₀ (by linarith) (by linarith) b
      have h5 : (0 : ℝ) ≤ (1 - p) ^ b := pow_nonneg (by linarith) b
      nlinarith
    · have h3 : (1 - p) ^ b ≤ exp (-(p * b)) := by
        rw [show -(p * b) = b * -p by ring, exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) b
      have h4 : exp (-(2 * (p / t) * b)) ≤ (1 - p / t) ^ b := by
        rw [show -(2 * (p / t) * b) = b * -(2 * (p / t)) by ring, exp_nat_mul]
        exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_two_mul_le hq0 (by linarith)) b
      have h5 : -(p * b) ≤ 2 - t + -(2 * (p / t) * b) := by
        have h6 : 2 * (p / t) * b = 2 / t * (p * b) := by field_simp
        have h7 : (1 - 2 / t) * t ≤ (1 - 2 / t) * (p * b) :=
          mul_le_mul_of_nonneg_left hb (sub_nonneg.2 ((div_le_one ht0).2 h))
        have h8 : (1 - 2 / t) * t = t - 2 := by field_simp
        rw [h6]
        linarith
      calc (1 - p) ^ b ≤ exp (-(p * b)) := h3
        _ ≤ exp (2 - t + -(2 * (p / t) * b)) := exp_le_exp.2 h5
        _ = exp (2 - t) * exp (-(2 * (p / t) * b)) := exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (exp_pos _).le
  calc p ^ a * (1 - p) ^ b
      ≤ t ^ m * (p / t) ^ a * (exp (2 - t) * (1 - p / t) ^ b) :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) b) (by positivity)
    _ = _ := by ring

/-- **Comparison of two samples**: for `t ≥ 1` and `p ≤ 1/2` the expected number of regions with
excess at least `t` is at most `t ^ m exp (2 - t)` times the expected number of all regions for the
probability `p / t`. -/
theorem bernoulliMean_card_excess_le_mul (h0 : 𝒯.DefinedByAtMost m) (hp : 0 ≤ p)
    (hp2 : p ≤ 1 / 2) (ht : 1 ≤ t) :
    bernoulliMean p V (fun S => (#{Δ ∈ 𝒯.regions S | t ≤ 𝒯.excess p V Δ} : ℝ)) ≤
      t ^ m * exp (2 - t) * bernoulliMean (p / t) V (fun S => (#(𝒯.regions S) : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hq1 : p / t ≤ 1 := (div_le_self hp ht).trans (by linarith)
  have h1 := bernoulliMean_card_filter_regions (𝒯 := 𝒯) (V := V) (fun _ => True) (p / t)
  simp only [filter_true] at h1
  rw [bernoulliMean_card_filter_regions, h1, mul_sum]
  refine (sum_le_sum fun Δ hΔ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Δ _ _ => ?_)
  · obtain ⟨h2, h3⟩ := mem_filter.1 hΔ
    obtain ⟨S, -, hS⟩ := mem_allRegions.1 h2
    exact prob_le_mul_prob hp hp2 ht (h0 S Δ hS) h3
  · have h2 : (0 : ℝ) ≤ 1 - p / t := by linarith
    positivity

/-- `t ^ m exp (2 - t) ≤ 8 m! 4 ^ m 2 ^ (-t)`. -/
private theorem pow_mul_exp_le (ht : 0 ≤ t) (m : ℕ) :
    t ^ m * exp (2 - t) ≤ 8 * m ! * 4 ^ m * (2 : ℝ) ^ (-t) := by
  have hl := log_two_lt_d9
  have h1 := pow_div_factorial_le_exp (x := t / 4) (by positivity) m
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  have h2 : exp 2 ≤ 8 := by
    have h3 := exp_one_lt_d9
    have h4 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have h5 := exp_pos 1
    nlinarith
  have h6 : (2 : ℝ) ^ (-t) = exp (-(t * log 2)) := by
    rw [rpow_def_of_pos two_pos]; ring_nf
  have h7 : exp (t / 4) * exp (2 - t) ≤ 8 * exp (-(t * log 2)) := by
    have h8 : exp (t / 4) * exp (2 - t) = exp 2 * exp (t / 4 - t) := by
      rw [← exp_add, ← exp_add]; ring_nf
    rw [h8]
    exact mul_le_mul h2 (exp_le_exp.2 (by nlinarith)) (exp_pos _).le (by norm_num)
  calc t ^ m * exp (2 - t)
      ≤ exp (t / 4) * (4 ^ m * m !) * exp (2 - t) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = 4 ^ m * m ! * (exp (t / 4) * exp (2 - t)) := by ring
    _ ≤ 4 ^ m * m ! * (8 * exp (-(t * log 2))) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by rw [h6]; ring

/-- **Regions with large excess are rare.** If the expected number of regions is at most `B` for
all probabilities `q ≤ p`, `p ≤ 1/2`, and the regions are defined by at most `m` objects, then the
expected number of regions with excess at least `t ≥ 0` is at most `8 m! 4 ^ m B 2 ^ (-t)`. -/
theorem bernoulliMean_card_excess_le (h0 : 𝒯.DefinedByAtMost m) (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    {B : ℝ} (hB : ∀ q, 0 ≤ q → q ≤ p → bernoulliMean q V (fun S => (#(𝒯.regions S) : ℝ)) ≤ B)
    (ht : 0 ≤ t) :
    bernoulliMean p V (fun S => (#{Δ ∈ 𝒯.regions S | t ≤ 𝒯.excess p V Δ} : ℝ)) ≤
      8 * m ! * 4 ^ m * B * (2 : ℝ) ^ (-t) := by
  have hB0 : 0 ≤ B :=
    (bernoulliMean_nonneg hp (by linarith) fun S _ => Nat.cast_nonneg _).trans (hB p hp le_rfl)
  rcases le_total t 1 with h | h
  · have h1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-t) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [rpow_neg_one]; norm_num
        _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2 : (1 : ℝ) ≤ m ! * 4 ^ m := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    have h3 : (1 : ℝ) ≤ 8 * m ! * 4 ^ m * (2 : ℝ) ^ (-t) := by nlinarith
    calc _ ≤ bernoulliMean p V (fun S => (#(𝒯.regions S) : ℝ)) :=
          bernoulliMean_mono hp (by linarith) fun S _ => by
            exact_mod_cast card_le_card (filter_subset _ _)
      _ ≤ B := hB p hp le_rfl
      _ ≤ 8 * m ! * 4 ^ m * (2 : ℝ) ^ (-t) * B := le_mul_of_one_le_left hB0 h3
      _ = _ := by ring
  · calc _ ≤ t ^ m * exp (2 - t) * B :=
          (bernoulliMean_card_excess_le_mul h0 hp hp2 h).trans
            (mul_le_mul_of_nonneg_left (hB _ (by positivity) (div_le_self hp h)) (by positivity))
      _ ≤ 8 * m ! * 4 ^ m * (2 : ℝ) ^ (-t) * B :=
          mul_le_mul_of_nonneg_right (pow_mul_exp_le ht m) hB0
      _ = _ := by ring

omit [DecidableEq α] in
/-- **The expected number of regions** under (C3): it is at most `A ((k + 1) ^ k + 1) r ^ k` if
`p |V| ≤ r` and `r ≥ 1`. -/
theorem bernoulliMean_card_regions_le {A : ℝ} {k : ℕ} (h3 : 𝒯.SizeAtMost A k) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) {r : ℝ} (hr : 1 ≤ r) (hpr : p * #V ≤ r) :
    bernoulliMean p V (fun S => (#(𝒯.regions S) : ℝ)) ≤ A * ((k + 1) ^ k + 1) * r ^ k := by
  have hA := h3.nonneg
  have h1 : (p * #V + k) ^ k ≤ ((k + 1) * r) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) k
  have h2 : (1 : ℝ) ≤ r ^ k := one_le_pow₀ hr
  calc _ ≤ bernoulliMean p V (fun S => A * ((#S : ℝ) ^ k + 1)) :=
        bernoulliMean_mono hp hp1 fun S _ => h3 S
    _ = A * (bernoulliMean p V (fun S => (#S : ℝ) ^ k) + 1) := by
        rw [bernoulliMean_const_mul, bernoulliMean_add, bernoulliMean_const]
    _ ≤ A * (((k + 1) * r) ^ k + 1) :=
        mul_le_mul_of_nonneg_left
          (by linarith [(bernoulliMean_card_pow_le hp V k).trans h1]) hA
    _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hA

/-- **Regions with large excess are rare**, Proposition 6.5.2 of J. Matoušek, *Lectures on Discrete
Geometry*, in the abstract form of p. 161. Suppose (C0)–(C3) with the constants `m`, `A` and `k`,
let `|V| = n`, `1 ≤ r ≤ n / 2` and `p = r / n`. Then for `t ≥ 0` the expected number of regions of
the sample with at least `t n / r` conflicts in `V` is at most `C 2 ^ (-t) r ^ k`, where
`C = 8 m! 4 ^ m A ((k + 1) ^ k + 1)`. -/
theorem bernoulliMean_card_conflict_le (h0 : 𝒯.DefinedByAtMost m) {A : ℝ} {k : ℕ}
    (h3 : 𝒯.SizeAtMost A k) {r : ℝ} (hr : 1 ≤ r) (hrV : r ≤ #V / 2) (ht : 0 ≤ t) :
    bernoulliMean (r / #V) V
        (fun S => (#{Δ ∈ 𝒯.regions S | t * (#V / r) ≤ #(𝒯.conflict Δ ∩ V)} : ℝ)) ≤
      8 * m ! * 4 ^ m * (A * ((k + 1) ^ k + 1)) * (2 : ℝ) ^ (-t) * r ^ k := by
  have hV : (0 : ℝ) < #V := by linarith
  have h1 : ∀ Δ, t * (#V / r) ≤ (#(𝒯.conflict Δ ∩ V) : ℝ) ↔ t ≤ 𝒯.excess (r / #V) V Δ := fun Δ => by
    rw [excess, ← mul_div_assoc, div_le_iff₀ (by linarith), div_mul_eq_mul_div,
      le_div_iff₀ hV, mul_comm r]
  simp only [h1]
  refine (bernoulliMean_card_excess_le h0 (by positivity) ((div_le_iff₀ hV).2 (by linarith))
    (fun q hq hqp => bernoulliMean_card_regions_le h3 hq (hqp.trans ((div_le_one hV).2
      (by linarith))) hr ?_) ht).trans (le_of_eq (by ring))
  calc q * #V ≤ r / #V * #V := mul_le_mul_of_nonneg_right hqp hV.le
    _ = r := div_mul_cancel₀ _ hV.ne'

/-! ### Averages of functions of the excess -/

/-- The layers of `exp (x / 2)`. -/
private theorem exp_half_le_sum {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : x < N) :
    exp (x / 2) ≤ exp (1 / 2) * ∑ i ∈ range N, if (i : ℝ) ≤ x then exp (1 / 2) ^ i else 0 := by
  have h1 : exp (x / 2) ≤ exp (1 / 2) * exp (1 / 2) ^ ⌊x⌋₊ := by
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith [Nat.lt_floor_add_one x]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have h2 := single_le_sum (f := fun i : ℕ => if (i : ℝ) ≤ x then exp (1 / 2) ^ i else 0)
    (s := range N) (fun i _ => by split_ifs <;> positivity)
    (mem_range.2 ((Nat.floor_lt hx).2 hN))
  simpa [Nat.floor_le hx] using h2

private theorem sum_exp_half_le (N : ℕ) :
    exp (1 / 2) * ∑ i ∈ range N, exp (1 / 2) ^ i * (2 : ℝ) ^ (-(i : ℝ)) ≤ 10 := by
  have h1 : exp (1 / 2) ≤ 1.6488 := by
    have h2 := exp_one_lt_d9
    have h3 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    by_contra! h4
    nlinarith
  have h5 := exp_pos (1 / 2)
  have h6 : ∀ i ∈ range N, exp (1 / 2) ^ i * (2 : ℝ) ^ (-(i : ℝ)) = (exp (1 / 2) / 2) ^ i :=
    fun i _ => by rw [rpow_neg zero_le_two, rpow_natCast, div_pow]; rfl
  rw [sum_congr rfl h6]
  have h7 : (∑ i ∈ range N, (exp (1 / 2) / 2) ^ i) * (1 - exp (1 / 2) / 2) ≤ 1 := by
    rw [geom_sum_mul_neg]
    linarith [pow_pos (half_pos h5) N]
  have h8 : (0 : ℝ) ≤ ∑ i ∈ range N, (exp (1 / 2) / 2) ^ i := by positivity
  nlinarith

/-- **Averages over the excess.** Under the assumptions of `bernoulliMean_card_excess_le`, if
`f x ≤ K exp (x / 2)` for `x ≥ 0`, then the expected sum of `f` over the excesses of all regions of
the sample is at most `80 m! 4 ^ m K B`. -/
theorem bernoulliMean_sum_excess_le (h0 : 𝒯.DefinedByAtMost m) (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    {B : ℝ} (hB : ∀ q, 0 ≤ q → q ≤ p → bernoulliMean q V (fun S => (#(𝒯.regions S) : ℝ)) ≤ B)
    {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ x, 0 ≤ x → f x ≤ K * exp (x / 2)) :
    bernoulliMean p V (fun S => ∑ Δ ∈ 𝒯.regions S, f (𝒯.excess p V Δ)) ≤
      80 * m ! * 4 ^ m * K * B := by
  have hB0 : 0 ≤ B :=
    (bernoulliMean_nonneg hp (by linarith) fun S _ => Nat.cast_nonneg _).trans (hB p hp le_rfl)
  have hp1 : p ≤ 1 := by linarith
  set N := #V + 1
  have h1 : ∀ S ⊆ V, ∑ Δ ∈ 𝒯.regions S, f (𝒯.excess p V Δ) ≤ K * exp (1 / 2) *
      ∑ i ∈ range N, exp (1 / 2) ^ i * #{Δ ∈ 𝒯.regions S | (i : ℝ) ≤ 𝒯.excess p V Δ} := by
    intro S _
    calc ∑ Δ ∈ 𝒯.regions S, f (𝒯.excess p V Δ)
        ≤ ∑ Δ ∈ 𝒯.regions S, K * (exp (1 / 2) * ∑ i ∈ range N,
            if (i : ℝ) ≤ 𝒯.excess p V Δ then exp (1 / 2) ^ i else 0) := by
          refine sum_le_sum fun Δ _ => (hf _ (𝒯.excess_nonneg hp Δ)).trans
            (mul_le_mul_of_nonneg_left (exp_half_le_sum (𝒯.excess_nonneg hp Δ) ?_) hK)
          have h2 := 𝒯.excess_le (V := V) hp Δ
          have h3 : p * (#V : ℝ) ≤ #V := mul_le_of_le_one_left (Nat.cast_nonneg _) hp1
          simp only [N, Nat.cast_add, Nat.cast_one]
          linarith
      _ = _ := by
          rw [← mul_sum, ← mul_sum, ← mul_assoc, sum_comm]
          refine congrArg _ (sum_congr rfl fun i _ => ?_)
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine (bernoulliMean_mono hp hp1 h1).trans ?_
  rw [bernoulliMean_const_mul, bernoulliMean_sum]
  simp only [bernoulliMean_const_mul]
  have h4 : ∀ i ∈ range N, exp (1 / 2) ^ i * bernoulliMean p V
      (fun S => (#{Δ ∈ 𝒯.regions S | (i : ℝ) ≤ 𝒯.excess p V Δ} : ℝ)) ≤
      8 * m ! * 4 ^ m * B * (exp (1 / 2) ^ i * (2 : ℝ) ^ (-(i : ℝ))) := fun i _ => by
    refine (mul_le_mul_of_nonneg_left
      (bernoulliMean_card_excess_le h0 hp hp2 hB (Nat.cast_nonneg i)) (by positivity)).trans
        (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h4) (by positivity)).trans ?_
  rw [← mul_sum]
  calc _ = 8 * m ! * 4 ^ m * B * K *
        (exp (1 / 2) * ∑ i ∈ range N, exp (1 / 2) ^ i * (2 : ℝ) ^ (-(i : ℝ))) := by ring
    _ ≤ 8 * m ! * 4 ^ m * B * K * 10 :=
        mul_le_mul_of_nonneg_left (sum_exp_half_le N) (by positivity)
    _ = _ := by ring

/-- `max 1 (x ^ c) ≤ 2 ^ c c! exp (x / 2)`. -/
theorem max_one_pow_le {x : ℝ} (hx : 0 ≤ x) (c : ℕ) :
    max 1 (x ^ c) ≤ 2 ^ c * c ! * exp (x / 2) := by
  have h1 := pow_div_factorial_le_exp (x := x / 2) (by positivity) c
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  have h2 : (1 : ℝ) ≤ 2 ^ c * c ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have h3 : (1 : ℝ) ≤ exp (x / 2) := one_le_exp (by positivity)
  exact max_le (by nlinarith) (by linarith)

/-- **The average of the `c`-th power of the excess is bounded**: under (C0)–(C3), for
`1 ≤ r ≤ n / 2` and `p = r / n`, the expected sum of `max (1, t_Δ ^ c)` over the regions of the
sample is at most a constant times `r ^ k`; the constant depends only on `m`, `A`, `k` and `c`. -/
theorem bernoulliMean_sum_excess_pow_le (h0 : 𝒯.DefinedByAtMost m) {A : ℝ} {k : ℕ}
    (h3 : 𝒯.SizeAtMost A k) {r : ℝ} (hr : 1 ≤ r) (hrV : r ≤ #V / 2) (c : ℕ) :
    bernoulliMean (r / #V) V
        (fun S => ∑ Δ ∈ 𝒯.regions S, max 1 (𝒯.excess (r / #V) V Δ ^ c)) ≤
      80 * m ! * 4 ^ m * (2 ^ c * c !) * (A * ((k + 1) ^ k + 1)) * r ^ k := by
  have hV : (0 : ℝ) < #V := by linarith
  refine (bernoulliMean_sum_excess_le (f := fun x => max 1 (x ^ c)) h0 (by positivity)
    ((div_le_iff₀ hV).2 (by linarith))
    (fun q hq hqp => bernoulliMean_card_regions_le h3 hq (hqp.trans ((div_le_one hV).2
      (by linarith))) hr ?_) (by positivity) fun x hx => max_one_pow_le hx c).trans
        (le_of_eq (by ring))
  calc q * #V ≤ r / #V * #V := mul_le_mul_of_nonneg_right hqp hV.le
    _ = r := div_mul_cancel₀ _ hV.ne'

end RegionScheme

end TopComb
