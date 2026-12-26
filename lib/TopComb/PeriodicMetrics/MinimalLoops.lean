module

public import TopComb.PeriodicMetrics.Plane
public import TopComb.LengthSpaces.HopfRinow

/-!
# Minimal loops in tori and lines of periodic metrics

Let `L` be a lattice in a vector space `V`. A loop `γ` in the torus `V / L` has a lift
`c : [0, 1] → V`, and the vector `c 1 - c 0 ∈ L` is the rotation vector of `γ`.

* `exists_self_intersection`: in dimension two a loop with the rotation vector `n • v`, `n ≥ 2`,
  `v ≠ 0`, is composed of two loops with the rotation vectors `v` and `(n - 1) • v`; in particular
  it is not simple.

Let `d` be a periodic length metric on a plane `V`. A minimal loop with the rotation vector `v`,
passed infinitely often with unit speed, is the image of a curve `γ : ℝ → V` with
`γ (t + ℓ v) = γ t + v`.

* `dist_eq_abs_sub_of_minimal`: such a curve is a line: `d (γ s, γ t) = |s - t|` for all `s`, `t`.
* `exists_line`: for every `v ∈ L`, `v ≠ 0`, there is such a curve through every point `x` with
  `d (x, x + v) = ℓ v`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.5.2
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti

namespace TopComb.PeriodicMetrics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}

/-- **Loops in a two-dimensional torus with a divisible rotation vector.** Let `γ : [0, 1] → V / L`
be a curve with a lift `c` such that `c 1 = c 0 + n • v`, where `v ∈ L`, `v ≠ 0` and `n ≥ 2`. Then
there are parameters `s < t` with `(s, t) ≠ (0, 1)` and `γ s = γ t`, and `γ` is composed of the loop
`γ | [s, t]` and of the loop that consists of `γ | [t, 1]` and `γ | [0, s]`. The rotation vectors of
the two loops are `v` and `(n - 1) • v`, in one of the two orders. (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Lemma 8.5.14.) -/
theorem exists_self_intersection (hV : finrank ℝ V = 2) {c : ℝ → V} (hc : ContinuousOn c (Icc 0 1))
    {γ : ℝ → V ⧸ L} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = L.mkQ (c t)) {v : V} (hvL : v ∈ L) (hv : v ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (h : c 1 = c 0 + n • v) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧ (s, t) ≠ (0, 1) ∧ γ s = γ t ∧
      ((c t - c s = v ∧ (c 1 - c t) + (c s - c 0) = (n - 1) • v) ∨
        (c t - c s = (n - 1) • v ∧ (c 1 - c t) + (c s - c 0) = v)) := by
  have hsplit : (n - 1) • v + v = n • v := by
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  have h0 : (n - 1) • v ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_ne_zero (by exact_mod_cast (by omega : n - 1 ≠ 0)) hv
  obtain ⟨s, hs, t, ht, hst, h'⟩ := exists_chord_nsmul hV hc hv hn h
  have key (a b : V) (ha : a ∈ L) (hb : b ≠ 0) (hab : a + b = n • v) (h1 : c t = c s + a) :
      (s, t) ≠ (0, 1) ∧ γ s = γ t ∧ c t - c s = a ∧ (c 1 - c t) + (c s - c 0) = b := by
    refine ⟨fun h2 ↦ hb ?_, ?_, by rw [h1]; abel, ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [h, ← hab] at h1
      simpa using add_left_cancel h1
    · rw [hγ s hs, hγ t ht, h1, map_add,
        show L.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero L).2 ha, add_zero]
    · rw [h, ← hab, h1]; abel
  rcases h' with h1 | h1
  · obtain ⟨h2, h3, h4, h5⟩ := key v _ hvL h0 (by rw [add_comm, hsplit]) h1
    exact ⟨s, hs, t, ht, hst, h2, h3, .inl ⟨h4, h5⟩⟩
  · obtain ⟨h2, h3, h4, h5⟩ := key _ v (L.nsmul_mem hvL _) hv hsplit h1
    exact ⟨s, hs, t, ht, hst, h2, h3, .inr ⟨h4, h5⟩⟩

namespace PeriodicMetric

variable (d : PeriodicMetric L)

/-- A curve `γ` with `γ (t + l) = γ t + v` satisfies `γ (t + m * l) = γ t + m • v`. -/
private theorem apply_add_int_mul {γ : ℝ → V} {l : ℝ} (hl : 0 < l) {v : V}
    (hγ : ∀ t, γ (t + l) = γ t + v) (t : ℝ) (m : ℤ) : γ (t + m * l) = γ t + m • v := by
  have hp : Function.Periodic (fun t ↦ γ t - (t / l) • v) l := fun t ↦ by
    change γ (t + l) - ((t + l) / l) • v = γ t - (t / l) • v
    rw [hγ, add_div, div_self hl.ne', add_smul, one_smul]
    abel
  have h : γ (t + m * l) - ((t + m * l) / l) • v = γ t - (t / l) • v := hp.int_mul m t
  rw [add_div, mul_div_cancel_right₀ _ hl.ne', add_smul, Int.cast_smul_eq_zsmul ℝ] at h
  rw [sub_eq_iff_eq_add.1 h]
  abel

/-- The distances of the points of a periodic curve are at most the differences of the parameters,
if this holds on one period. -/
private theorem dist_le_sub_of_period {γ : ℝ → V} {l : ℝ} (hl : 0 < l) {v : V} (hv : v ∈ L)
    (hγ : ∀ t, γ (t + l) = γ t + v)
    (h : ∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, s ≤ t → d.dist (γ s) (γ t) ≤ t - s) {s t : ℝ} (hst : s ≤ t) :
    d.dist (γ s) (γ t) ≤ t - s := by
  -- the estimate in one cell
  have hcell (m : ℤ) {s t : ℝ} (h1 : m * l ≤ s) (h2 : s ≤ t) (h3 : t ≤ (m + 1) * l) :
      d.dist (γ s) (γ t) ≤ t - s := by
    have h4 := h (s - m * l) ⟨by linarith, by linarith⟩ (t - m * l) ⟨by linarith, by linarith⟩
      (by linarith)
    rw [← d.dist_add_right (L.smul_mem m hv), ← apply_add_int_mul hl hγ, ← apply_add_int_mul hl hγ,
      sub_add_cancel, sub_add_cancel] at h4
    linarith
  -- the estimate for multiples of `l`
  have hmul (t : ℝ) (n : ℕ) (h1 : d.dist (γ t) (γ (t + l)) ≤ l) :
      d.dist (γ t) (γ (t + n * l)) ≤ n * l := by
    induction n with
    | zero => simp [d.dist_self]
    | succ n ih =>
      have h2 := d.dist_add_right (L.smul_mem (n : ℤ) hv) (γ t) (γ (t + l))
      rw [← apply_add_int_mul hl hγ, ← apply_add_int_mul hl hγ] at h2
      have h3 := d.dist_triangle (γ t) (γ (t + n * l)) (γ (t + (n + 1 : ℕ) * l))
      have h4 : t + (n + 1 : ℕ) * l = t + l + (n : ℤ) * l := by push_cast; ring
      have h5 : t + (n : ℝ) * l = t + (n : ℤ) * l := by push_cast; ring
      rw [h4] at h3 ⊢
      rw [h5] at h3 ih
      rw [h2] at h3
      push_cast at *
      linarith
  have hs1 := Int.floor_le (s / l)
  have hs2 := Int.lt_floor_add_one (s / l)
  have ht1 := Int.floor_le (t / l)
  have ht2 := Int.lt_floor_add_one (t / l)
  rw [le_div_iff₀ hl] at hs1 ht1
  rw [div_lt_iff₀ hl] at hs2 ht2
  have hle : ⌊s / l⌋ ≤ ⌊t / l⌋ := Int.floor_mono (div_le_div_of_nonneg_right hst hl.le)
  rcases hle.eq_or_lt with heq | hlt
  · exact hcell ⌊s / l⌋ hs1 hst (by rw [heq]; exact ht2.le)
  · obtain ⟨n, hn⟩ := Int.le.dest (Int.add_one_le_iff.2 hlt)
    have hn' : ((⌊s / l⌋ : ℝ) + 1) + n = ⌊t / l⌋ := by exact_mod_cast hn
    set a : ℝ := (⌊s / l⌋ + 1) * l with ha
    have h1 : d.dist (γ s) (γ a) ≤ a - s := hcell ⌊s / l⌋ hs1 hs2.le le_rfl
    have h2 : d.dist (γ a) (γ (a + n * l)) ≤ n * l := hmul a n (by
      have := hcell (⌊s / l⌋ + 1) (s := a) (t := a + l) (by push_cast; exact le_rfl) (by linarith)
        (by push_cast; linarith)
      linarith)
    have h3 : a + n * l = ⌊t / l⌋ * l := by rw [← hn', ha]; ring
    have h4 : d.dist (γ (⌊t / l⌋ * l)) (γ t) ≤ t - ⌊t / l⌋ * l := hcell ⌊t / l⌋ le_rfl ht1 ht2.le
    rw [h3] at h2
    have h5 := d.dist_triangle (γ s) (γ a) (γ t)
    have h6 := d.dist_triangle (γ a) (γ (⌊t / l⌋ * l)) (γ t)
    linarith

variable [DiscreteTopology L] [IsZLattice ℝ L] [IsLengthSpace d.Space]

theorem translationLength_pos [FiniteDimensional ℝ V] {v : V} (hv : v ∈ L) (hv0 : v ≠ 0) :
    0 < d.translationLength v :=
  (lt_of_le_of_ne (apply_nonneg _ _) fun h ↦ hv0 (d.eq_zero_of_stableNorm_eq_zero h.symm)).trans_le
    (d.stableNorm_le_translationLength hv)

/-- **The lifts of minimal loops are lines.** Let `γ : ℝ → V` satisfy `γ (t + l) = γ t + v`, where
`l = ℓ v` is the translation length of `v ∈ L`, `v ≠ 0`, and let `d (γ s, γ t) ≤ t - s` for
`0 ≤ s ≤ t ≤ l`, for example because `γ` is parametrised by arc length. Then
`d (γ s, γ t) = |s - t|` for all `s` and `t`: the loop in `V / L` that is given by `γ | [0, l]`,
passed `n` times, is minimal for every `n`, and every interval of `γ` is a shortest curve. (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.5.11.) -/
theorem dist_eq_abs_sub_of_minimal (hV : finrank ℝ V = 2) {v : V} (hv : v ∈ L) (hv0 : v ≠ 0)
    {γ : ℝ → V} (hγ : ∀ t, γ (t + d.translationLength v) = γ t + v)
    (h : ∀ s ∈ Icc 0 (d.translationLength v), ∀ t ∈ Icc 0 (d.translationLength v), s ≤ t →
      d.dist (γ s) (γ t) ≤ t - s) (s t : ℝ) : d.dist (γ s) (γ t) = |s - t| := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  have hl := d.translationLength_pos hv hv0
  set l := d.translationLength v with hldef
  wlog hst : s ≤ t generalizing s t
  · rw [d.dist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have hle {s t : ℝ} (hst : s ≤ t) := d.dist_le_sub_of_period hl hv hγ h hst
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  refine le_antisymm (hle hst) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - s) / l)
  rw [div_le_iff₀ hl] at hn
  have h1 := d.translationLength_le (γ s) (n • v)
  have h2 : γ s + n • v = γ (s + n * l) := by
    have := apply_add_int_mul hl hγ s n
    rw [natCast_zsmul, Int.cast_natCast] at this
    exact this.symm
  rw [d.translationLength_nsmul hV hv, h2, ← hldef] at h1
  have h3 := hle (s := t) (t := s + n * l) (by linarith)
  have h4 := d.dist_triangle (γ s) (γ t) (γ (s + n * l))
  linarith

/-- **Existence of periodic lines.** Let `v ∈ L`, `v ≠ 0`, and let `x` be a point with
`d (x, x + v) = ℓ v`; there are such points by `exists_translationLength_eq`. Then there is a line
`γ : ℝ → V` through `x` that is invariant under the translation by `v`. -/
theorem exists_line (hV : finrank ℝ V = 2) {v : V} (hv : v ∈ L) (hv0 : v ≠ 0) {x : V}
    (hx : d.dist x (x + v) = d.translationLength v) :
    ∃ γ : ℝ → V, γ 0 = x ∧ (∀ t, γ (t + d.translationLength v) = γ t + v) ∧
      ∀ s t, d.dist (γ s) (γ t) = |s - t| := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  have hl := d.translationLength_pos hv hv0
  set l := d.translationLength v with hldef
  have := d.properSpace
  have : IsGeodesicSpace d.Space := isGeodesicSpace_of_properSpace
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (d.toSpace x) (d.toSpace (x + v))
  let c : ℝ → V := fun t ↦ d.toSpace.symm (σ t)
  have hc0 : c 0 = x := by simp [c, hσ.source]
  have hc1 : c 1 = x + v := by simp [c, hσ.target]
  have hcd {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      d.dist (c s) (c t) = |s - t| * l := by
    rw [← hx]
    exact hσ.dist_eq s hs t ht
  let γ : ℝ → V := fun t ↦ c (Int.fract (t / l)) + ⌊t / l⌋ • v
  have hγ (t : ℝ) : γ (t + l) = γ t + v := by
    simp only [γ, add_div, div_self hl.ne', Int.fract_add_one, Int.floor_add_one, add_smul,
      one_smul, add_assoc]
  have hγc {t : ℝ} (ht : t ∈ Icc 0 l) : γ t = c (t / l) := by
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp only [γ, div_self hl.ne', Int.fract_one, Int.floor_one, one_smul, hc0, hc1]
    · have h1 : Int.fract (t / l) = t / l :=
        Int.fract_eq_self.2 ⟨div_nonneg ht.1 hl.le, (div_lt_one hl).2 hlt⟩
      have h2 : ⌊t / l⌋ = 0 :=
        Int.floor_eq_zero_iff.2 ⟨div_nonneg ht.1 hl.le, (div_lt_one hl).2 hlt⟩
      simp only [γ, h1, h2, zero_smul, add_zero]
  refine ⟨γ, by rw [hγc ⟨le_rfl, hl.le⟩, zero_div, hc0], hγ,
    d.dist_eq_abs_sub_of_minimal hV hv hv0 hγ fun s hs t ht hst ↦ ?_⟩
  have hI {t : ℝ} (ht : t ∈ Icc 0 l) : t / l ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hl.le, (div_le_one hl).2 ht.2⟩
  rw [hγc hs, hγc ht, hcd (hI hs) (hI ht), ← sub_div, abs_div, abs_of_pos hl,
    div_mul_cancel₀ _ hl.ne', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]

end PeriodicMetric

end TopComb.PeriodicMetrics
