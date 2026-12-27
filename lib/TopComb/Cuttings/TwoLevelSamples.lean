module

public import TopComb.Cuttings.RegionScheme
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Cuttings from decomposition schemes

Let `𝒯` be a decomposition scheme (`TopComb.RegionScheme`) in which every region is defined by at
most `m` objects and the decomposition for `S` has at most `A (|S| ^ k + 1)` regions. Let `V` be a
finite set with `n` elements.

## Main results

* `RegionScheme.exists_sample_forall_card_conflict_le`, the **suboptimal cutting lemma**: for
  `u ≥ 1` there is a set `S ⊆ V` such that `𝒯(S)` has at most `K (u log (u + 1)) ^ k` regions and
  every region has at most `n / u` conflicts in `V`.
* `RegionScheme.exists_two_level_sample`, the **refinement by excess**: for `r ≥ 1` there are a
  set `S ⊆ V` and sets `S'(Δ) ⊆ I(Δ) ∩ V` such that the sum of `|𝒯(S'(Δ))|` over the regions `Δ`
  of `S` is at most `K r ^ k`, and for all regions `Δ` of `S` and `Γ` of `S'(Δ)` at most `n / r`
  elements of `V` are in conflict with both `Δ` and `Γ`.
* `RegionScheme.exists_covering_cells`: if the regions of each sample cover a set `Y`, and the
  intersection of two regions is divided into at most `M` cells whose conflicts are common
  conflicts of the two regions, then `Y` is covered by at most `M K r ^ k` cells with at most
  `n / r` conflicts each.

The constants `K` depend only on `m`, `A` and `k`. For the simplices of a triangulation of an
arrangement of `n` hyperplanes the second theorem gives the cutting lemma: `S` is a sample with
probability `r / n`, and a region with excess `t > 1` is refined by a `1/t`-cutting for the
hyperplanes that meet it. If `r > n / 2`, the full set `S = V` is used; its regions have no
conflicts.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 6.5.1 and pp. 154–161.
* B. Chazelle, J. Friedman, *A deterministic view of random sampling and its use in geometry*,
  Combinatorica 10 (1990).
-/

noncomputable section

open Finset Real Filter
open scoped Nat Topology

universe u v w x

namespace TopComb.RegionScheme

open FiniteSample

/-- The factor `a` in the size `a u log (u + 1)` of the sample. -/
private theorem exists_factor {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∃ a : ℝ, 2 ≤ a ∧ ∀ u : ℝ, 1 ≤ u →
      C * (2 : ℝ) ^ (-(a * log (u + 1))) * (a * (u * log (u + 1))) ^ k ≤ 1 / 3 := by
  have h1 : Tendsto (fun x : ℝ => C * 4 ^ k * exp k * (x ^ k * exp (-x))) atTop
      (𝓝 (C * 4 ^ k * exp k * 0)) := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul _
  rw [mul_zero] at h1
  obtain ⟨x, hx1, hx2, hx3⟩ := ((h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3)).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (k : ℝ)))).exists
  refine ⟨4 * x, by linarith, fun u hu => ?_⟩
  set L := log (u + 1)
  have hl2 := log_two_gt_d9
  have hL : 1 / 2 ≤ L := by
    have h2 : log 2 ≤ L := log_le_log two_pos (by linarith)
    linarith
  have hu1 : u ≤ exp L := by rw [exp_log (by linarith)]; linarith
  have hL1 : L ≤ exp L := by linarith [add_one_le_exp L]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (u * L) ^ k ≤ exp (k * (2 * L)) := by
    rw [exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [two_mul, exp_add]
    exact mul_le_mul hu1 hL1 (by linarith) (exp_pos _).le
  have h4 : (2 : ℝ) ^ (-(4 * x * L)) = exp (-(4 * x * L * log 2)) := by
    rw [rpow_def_of_pos two_pos]; ring_nf
  have h5 : -(4 * x * L * log 2) + k * (2 * L) ≤ k + -x := by
    have h6 : 0 ≤ x * L := by positivity
    have h7 : 4 * x * L * (1 / 2) ≤ 4 * x * L * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hx3) (by linarith : (0 : ℝ) ≤ L - 1 / 2)]
  calc C * (2 : ℝ) ^ (-(4 * x * L)) * (4 * x * (u * L)) ^ k
      = C * 4 ^ k * x ^ k * (exp (-(4 * x * L * log 2)) * (u * L) ^ k) := by
        rw [h4, mul_pow, mul_pow]; ring
    _ ≤ C * 4 ^ k * x ^ k * (exp (-(4 * x * L * log 2)) * exp (k * (2 * L))) := by gcongr
    _ ≤ C * 4 ^ k * x ^ k * exp (k + -x) := by
        rw [← exp_add]
        gcongr
    _ = C * 4 ^ k * exp k * (x ^ k * exp (-x)) := by rw [exp_add]; ring
    _ ≤ 1 / 3 := hx1

variable {m k : ℕ} {A : ℝ}

/-- The full set `V` if `r > |V| / 2`. -/
private theorem card_regions_le_of_lt {α : Type u} {R : Type v} {𝒯 : RegionScheme α R}
    (h3 : 𝒯.SizeAtMost A k) {V : Finset α} {r : ℝ} (hr : 1 ≤ r) (hrV : #V / 2 ≤ r) :
    (#(𝒯.regions V) : ℝ) ≤ A * (2 ^ k + 1) * r ^ k := by
  have h1 : (#V : ℝ) ^ k ≤ (2 * r) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2 : (1 : ℝ) ≤ r ^ k := one_le_pow₀ hr
  rw [mul_pow] at h1
  calc _ ≤ A * ((#V : ℝ) ^ k + 1) := h3 V
    _ ≤ A * ((2 ^ k + 1) * r ^ k) := mul_le_mul_of_nonneg_left (by linarith) h3.nonneg
    _ = _ := by ring

private theorem conflict_inter_eq_empty {α : Type u} {R : Type v} [DecidableEq α]
    {𝒯 : RegionScheme α R} {V : Finset α} {Δ : R} (hΔ : Δ ∈ 𝒯.regions V) :
    𝒯.conflict Δ ∩ V = ∅ :=
  disjoint_iff_inter_eq_empty.1 (𝒯.disjoint_conflict hΔ)

/-- **The suboptimal cutting lemma for decomposition schemes**, Lemma 6.5.1 of J. Matoušek,
*Lectures on Discrete Geometry*, in abstract form: under (C0)–(C3) there is a constant `K` that
depends only on `m`, `A` and `k`, such that for every finite set `V` and `u ≥ 1` some `S ⊆ V` has
at most `K (u log (u + 1)) ^ k` regions, each with at most `|V| / u` conflicts in `V`. -/
theorem exists_sample_forall_card_conflict_le (m k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type u} {R : Type v} [DecidableEq α] (𝒯 : RegionScheme α R),
      𝒯.DefinedByAtMost m → 𝒯.SizeAtMost A k → ∀ (V : Finset α) (u : ℝ), 1 ≤ u →
        ∃ S ⊆ V, (#(𝒯.regions S) : ℝ) ≤ K * (u * log (u + 1)) ^ k ∧
          ∀ Δ ∈ 𝒯.regions S, (#(𝒯.conflict Δ ∩ V) : ℝ) ≤ #V / u := by
  set B : ℝ := A * ((k + 1) ^ k + 1) with hBdef
  have hB : 0 ≤ B := by positivity
  obtain ⟨a, ha, hau⟩ := exists_factor (C := 8 * m ! * 4 ^ m * B) (by positivity) k
  refine ⟨(2 * (B + 1) + A * (2 ^ k + 1)) * a ^ k, by positivity, ?_⟩
  intro α R _ 𝒯 h0 h3 V u hu
  have hL : 1 / 2 ≤ log (u + 1) := by
    have h2 : log 2 ≤ log (u + 1) := log_le_log two_pos (by linarith)
    linarith [log_two_gt_d9]
  set L := log (u + 1) with hLdef
  have huL : 1 / 2 ≤ u * L := by nlinarith
  set r := a * (u * L) with hr
  have hr1 : 1 ≤ r := by nlinarith
  have hrk : r ^ k = a ^ k * (u * L) ^ k := mul_pow _ _ _
  have hrk1 : 1 ≤ r ^ k := one_le_pow₀ hr1
  rcases le_total r (#V / 2) with hrV | hrV
  · have hV : (0 : ℝ) < #V := by linarith
    have hp : 0 ≤ r / #V := by positivity
    have hp1 : r / #V ≤ 1 := (div_le_one hV).2 (by linarith)
    have h1 := bernoulliMean_card_conflict_le h0 h3 hr1 hrV (t := a * L) (by positivity)
    have h2 := bernoulliMean_card_regions_le h3 hp hp1 hr1 (V := V)
      (div_mul_cancel₀ _ hV.ne').le
    rw [← hBdef] at h1 h2
    have h4 : a * L * (#V / r) = #V / u := by
      rw [hr]
      have : 0 < L := by linarith
      field_simp
    rw [h4] at h1
    have h5 := h1.trans (hau u hu)
    obtain ⟨S, hS, hmin⟩ := exists_le_bernoulliMean hp hp1 V fun S =>
      (#{Δ ∈ 𝒯.regions S | (#V : ℝ) / u ≤ #(𝒯.conflict Δ ∩ V)} : ℝ) +
        (3 * (B + 1) * r ^ k)⁻¹ * #(𝒯.regions S)
    rw [bernoulliMean_add, bernoulliMean_const_mul] at hmin
    have hpos : 0 < 3 * (B + 1) * r ^ k := by positivity
    have h6 : (3 * (B + 1) * r ^ k)⁻¹ *
        bernoulliMean (r / #V) V (fun S => (#(𝒯.regions S) : ℝ)) ≤ 1 / 3 := by
      rw [inv_mul_le_iff₀ hpos]
      nlinarith
    have h7 : (0 : ℝ) ≤ (3 * (B + 1) * r ^ k)⁻¹ * #(𝒯.regions S) := by positivity
    have h8 : (0 : ℝ) ≤ #{Δ ∈ 𝒯.regions S | (#V : ℝ) / u ≤ #(𝒯.conflict Δ ∩ V)} :=
      Nat.cast_nonneg _
    refine ⟨S, hS, ?_, fun Δ hΔ => ?_⟩
    · have h9 : (3 * (B + 1) * r ^ k)⁻¹ * #(𝒯.regions S) ≤ 2 / 3 := by linarith
      rw [inv_mul_le_iff₀ hpos] at h9
      have h10 : 0 ≤ A * (2 ^ k + 1) * r ^ k := by positivity
      rw [mul_assoc, ← hrk]
      linarith
    · by_contra! h
      have h9 : 1 ≤ #{Δ ∈ 𝒯.regions S | (#V : ℝ) / u ≤ #(𝒯.conflict Δ ∩ V)} :=
        card_pos.2 ⟨Δ, mem_filter.2 ⟨hΔ, h.le⟩⟩
      have h10 : (1 : ℝ) ≤ #{Δ ∈ 𝒯.regions S | (#V : ℝ) / u ≤ #(𝒯.conflict Δ ∩ V)} := by
        exact_mod_cast h9
      linarith
  · refine ⟨V, subset_rfl, ?_, fun Δ hΔ => ?_⟩
    · have h1 := card_regions_le_of_lt h3 hr1 hrV
      have h2 : 0 ≤ 2 * (B + 1) * r ^ k := by positivity
      rw [mul_assoc, ← hrk]
      linarith
    · rw [conflict_inter_eq_empty hΔ, card_empty, Nat.cast_zero]
      positivity

/-- **Refinement by excess: optimal cuttings for decomposition schemes.** Under (C0)–(C3) there is a
constant `K` that depends only on `m`, `A` and `k`, such that for every finite set `V` and `r ≥ 1`
there are a set `S ⊆ V` and sets `S'(Δ) ⊆ I(Δ) ∩ V` with the following properties: the numbers of
regions of the sets `S'(Δ)`, for the regions `Δ` of `S`, have a sum of at most `K r ^ k`, and for a
region `Δ` of `S` and a region `Γ` of `S'(Δ)` at most `|V| / r` elements of `V` are in conflict with
both. -/
theorem exists_two_level_sample (m k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type u} {R : Type v} [DecidableEq α] (𝒯 : RegionScheme α R),
      𝒯.DefinedByAtMost m → 𝒯.SizeAtMost A k → ∀ (V : Finset α) (r : ℝ), 1 ≤ r →
        ∃ S ⊆ V, ∃ S' : R → Finset α, (∀ Δ, S' Δ ⊆ 𝒯.conflict Δ ∩ V) ∧
          ∑ Δ ∈ 𝒯.regions S, (#(𝒯.regions (S' Δ)) : ℝ) ≤ K * r ^ k ∧
          ∀ Δ ∈ 𝒯.regions S, ∀ Γ ∈ 𝒯.regions (S' Δ),
            (#(𝒯.conflict Δ ∩ 𝒯.conflict Γ ∩ V) : ℝ) ≤ #V / r := by
  obtain ⟨K, hK, hKu⟩ := exists_sample_forall_card_conflict_le.{u, v} m k hA
  set C : ℝ := 80 * m ! * 4 ^ m * (2 ^ (2 * k) * (2 * k)!) * (A * ((k + 1) ^ k + 1)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨(K + 2 * A) * C + A * (2 ^ k + 1) * (2 * A) + 1, by positivity, ?_⟩
  intro α R _ 𝒯 h0 h3 V r hr
  have hrk : 1 ≤ r ^ k := one_le_pow₀ hr
  have hempty : (#(𝒯.regions ∅) : ℝ) ≤ 2 * A := by
    have h1 := h3 ∅
    have h2 : ((#(∅ : Finset α) : ℕ) : ℝ) ^ k ≤ 1 := pow_le_one₀ (by simp) (by simp)
    nlinarith
  rcases le_total r (#V / 2) with hrV | hrV
  · have hV : (0 : ℝ) < #V := by linarith
    have hp : 0 ≤ r / #V := by positivity
    have hp1 : r / #V ≤ 1 := (div_le_one hV).2 (by linarith)
    set t : R → ℝ := 𝒯.excess (r / #V) V with ht
    have htV : ∀ Δ, 0 < t Δ → (#(𝒯.conflict Δ ∩ V) : ℝ) / t Δ = #V / r := fun Δ hΔ => by
      have h1 : t Δ = r / #V * #(𝒯.conflict Δ ∩ V) := rfl
      have h2 : (#(𝒯.conflict Δ ∩ V) : ℝ) ≠ 0 := fun h => by
        rw [h1, h, mul_zero] at hΔ
        exact lt_irrefl _ hΔ
      rw [h1]
      field_simp
    have hS' : ∀ Δ, ∃ S' ⊆ 𝒯.conflict Δ ∩ V,
        (#(𝒯.regions S') : ℝ) ≤ (K + 2 * A) * max 1 (t Δ ^ (2 * k)) ∧
          ∀ Γ ∈ 𝒯.regions S', (#(𝒯.conflict Δ ∩ 𝒯.conflict Γ ∩ V) : ℝ) ≤ #V / r := by
      intro Δ
      have h1 : 1 ≤ max 1 (t Δ ^ (2 * k)) := le_max_left _ _
      rcases le_or_gt (t Δ) 1 with h | h
      · refine ⟨∅, empty_subset _, by nlinarith, fun Γ _ => ?_⟩
        have h2 : (#(𝒯.conflict Δ ∩ 𝒯.conflict Γ ∩ V) : ℝ) ≤ #(𝒯.conflict Δ ∩ V) := by
          exact_mod_cast card_le_card (inter_subset_inter_right inter_subset_left)
        refine h2.trans ?_
        have h4 : r / #V * #(𝒯.conflict Δ ∩ V) ≤ 1 := h
        rw [div_mul_eq_mul_div, div_le_one hV] at h4
        rw [le_div_iff₀ (by linarith)]
        linarith
      · obtain ⟨S', hS', h2, h4⟩ := hKu 𝒯 h0 h3 (𝒯.conflict Δ ∩ V) (t Δ) h.le
        refine ⟨S', hS', ?_, fun Γ hΓ => ?_⟩
        · have h5 : log (t Δ + 1) ≤ t Δ := by
            have := log_le_sub_one_of_pos (by linarith : 0 < t Δ + 1)
            linarith
          have h6 : 0 ≤ log (t Δ + 1) := log_nonneg (by linarith)
          have h7 : (t Δ * log (t Δ + 1)) ^ k ≤ max 1 (t Δ ^ (2 * k)) := by
            refine le_trans ?_ (le_max_right _ _)
            rw [pow_mul, sq]
            exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h5 (by linarith)) k
          nlinarith [mul_le_mul_of_nonneg_left h7 hK.le]
        · have h5 := h4 Γ hΓ
          rw [htV Δ (by linarith)] at h5
          rwa [inter_comm (𝒯.conflict Δ), inter_assoc]
    choose S' h1 h2 h4 using hS'
    obtain ⟨S, hS, hmin⟩ := exists_le_bernoulliMean hp hp1 V fun S =>
      ∑ Δ ∈ 𝒯.regions S, max 1 (t Δ ^ (2 * k))
    have h5 := hmin.trans (bernoulliMean_sum_excess_pow_le h0 h3 hr hrV (2 * k))
    refine ⟨S, hS, S', h1, ?_, fun Δ _ => h4 Δ⟩
    calc _ ≤ ∑ Δ ∈ 𝒯.regions S, (K + 2 * A) * max 1 (t Δ ^ (2 * k)) :=
          sum_le_sum fun Δ _ => h2 Δ
      _ ≤ (K + 2 * A) * (C * r ^ k) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := by
          have h6 : 0 ≤ (A * (2 ^ k + 1) * (2 * A) + 1) * r ^ k := by positivity
          linarith
  · refine ⟨V, subset_rfl, fun _ => ∅, fun _ => empty_subset _, ?_, fun Δ hΔ Γ _ => ?_⟩
    · rw [sum_const, nsmul_eq_mul]
      calc _ ≤ A * (2 ^ k + 1) * r ^ k * (2 * A) :=
            mul_le_mul (card_regions_le_of_lt h3 hr hrV) hempty (Nat.cast_nonneg _) (by positivity)
        _ ≤ _ := by
            have h6 : 0 ≤ ((K + 2 * A) * C + 1) * r ^ k := by positivity
            linarith
    · have h1 : 𝒯.conflict Δ ∩ 𝒯.conflict Γ ∩ V = ∅ :=
        subset_empty.1 ((inter_subset_inter_right inter_subset_left).trans
          (conflict_inter_eq_empty hΔ).subset)
      rw [h1, card_empty, Nat.cast_zero]
      positivity

/-- **Coverings by cells with few conflicts.** Suppose (C0)–(C3), that the regions of every sample
of `V` cover a set `Y`, and that the intersection of two regions `Δ, Γ` is covered by at most `M`
cells `q ∈ sub Δ Γ`, whose conflicts are common conflicts of `Δ` and `Γ`. Then for `r ≥ 1` the set
`Y` is covered by at most `M K r ^ k` such cells, each with at most `|V| / r` conflicts in `V`; the
constant `K` depends only on `m`, `A` and `k`. -/
theorem exists_covering_cells (m k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type u} {R : Type v} {Q : Type w} {X : Type x} [DecidableEq α]
      (𝒯 : RegionScheme α R), 𝒯.DefinedByAtMost m → 𝒯.SizeAtMost A k →
      ∀ (V : Finset α) (carrier : R → Set X) (cell : Q → Set X) (conf : Q → Finset α) (Y : Set X)
        (sub : R → R → Finset Q) (M : ℕ),
      (∀ S ⊆ V, Y ⊆ ⋃ Δ ∈ 𝒯.regions S, carrier Δ) →
      (∀ Δ ∈ 𝒯.allRegions V, ∀ Γ ∈ 𝒯.allRegions V, #(sub Δ Γ) ≤ M ∧
        carrier Δ ∩ carrier Γ ⊆ ⋃ q ∈ sub Δ Γ, cell q ∧
        ∀ q ∈ sub Δ Γ, conf q ⊆ 𝒯.conflict Δ ∩ 𝒯.conflict Γ) →
      ∀ r : ℝ, 1 ≤ r → ∃ 𝒬 : Finset Q, (#𝒬 : ℝ) ≤ M * (K * r ^ k) ∧ Y ⊆ ⋃ q ∈ 𝒬, cell q ∧
        (∀ q ∈ 𝒬, (#(conf q ∩ V) : ℝ) ≤ #V / r) ∧
        ∀ q ∈ 𝒬, ∃ Δ ∈ 𝒯.allRegions V, ∃ Γ ∈ 𝒯.allRegions V, q ∈ sub Δ Γ := by
  obtain ⟨K, hK, h⟩ := exists_two_level_sample.{u, v} m k hA
  refine ⟨K, hK, ?_⟩
  intro α R Q X _ 𝒯 h0 h3 V carrier cell conf Y sub M hcov hsub r hr
  classical
  obtain ⟨S, hS, S', hS', h1, h2⟩ := h 𝒯 h0 h3 V r hr
  have hV : ∀ Δ, S' Δ ⊆ V := fun Δ => (hS' Δ).trans inter_subset_right
  have hΔ : ∀ Δ ∈ 𝒯.regions S, Δ ∈ 𝒯.allRegions V := fun Δ h => mem_allRegions.2 ⟨S, hS, h⟩
  have hΓ : ∀ Δ, ∀ Γ ∈ 𝒯.regions (S' Δ), Γ ∈ 𝒯.allRegions V := fun Δ Γ h =>
    mem_allRegions.2 ⟨S' Δ, hV Δ, h⟩
  refine ⟨(𝒯.regions S).biUnion fun Δ => (𝒯.regions (S' Δ)).biUnion (sub Δ), ?_, ?_, ?_, ?_⟩
  · have h4 : #((𝒯.regions S).biUnion fun Δ => (𝒯.regions (S' Δ)).biUnion (sub Δ)) ≤
        ∑ Δ ∈ 𝒯.regions S, #(𝒯.regions (S' Δ)) * M :=
      card_biUnion_le.trans (sum_le_sum fun Δ hΔ' =>
        card_biUnion_le_card_mul _ _ _ fun Γ hΓ' => (hsub Δ (hΔ Δ hΔ') Γ (hΓ Δ Γ hΓ')).1)
    calc _ ≤ ((∑ Δ ∈ 𝒯.regions S, #(𝒯.regions (S' Δ)) * M : ℕ) : ℝ) := by exact_mod_cast h4
      _ = M * ∑ Δ ∈ 𝒯.regions S, (#(𝒯.regions (S' Δ)) : ℝ) := by
          push_cast
          rw [← sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  · intro y hy
    obtain ⟨Δ, hΔ', hyΔ⟩ := Set.mem_iUnion₂.1 (hcov S hS hy)
    obtain ⟨Γ, hΓ', hyΓ⟩ := Set.mem_iUnion₂.1 (hcov (S' Δ) (hV Δ) hy)
    obtain ⟨q, hq, hyq⟩ :=
      Set.mem_iUnion₂.1 ((hsub Δ (hΔ Δ hΔ') Γ (hΓ Δ Γ hΓ')).2.1 ⟨hyΔ, hyΓ⟩)
    exact Set.mem_iUnion₂.2
      ⟨q, mem_biUnion.2 ⟨Δ, hΔ', mem_biUnion.2 ⟨Γ, hΓ', hq⟩⟩, hyq⟩
  · intro q hq
    obtain ⟨Δ, hΔ', hq⟩ := mem_biUnion.1 hq
    obtain ⟨Γ, hΓ', hq⟩ := mem_biUnion.1 hq
    refine le_trans ?_ (h2 Δ hΔ' Γ hΓ')
    exact_mod_cast card_le_card
      (inter_subset_inter_right ((hsub Δ (hΔ Δ hΔ') Γ (hΓ Δ Γ hΓ')).2.2 q hq))
  · intro q hq
    obtain ⟨Δ, hΔ', hq⟩ := mem_biUnion.1 hq
    obtain ⟨Γ, hΓ', hq⟩ := mem_biUnion.1 hq
    exact ⟨Δ, hΔ Δ hΔ', Γ, hΓ Δ Γ hΓ', hq⟩

end TopComb.RegionScheme
