module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Derivative bounds with a weight

Let `a` be a positive function on a set `S` of a normed space. A function `u` has order `d` up to
`n` derivatives if `‖Dᵏu(z)‖ ≤ C a(z)^(d-k)` for `z ∈ S` and `k ≤ n` (`WeightedBound`). For `a` the
distance to a closed set these are the usual bounds of functions that are homogeneous of degree
`d` near the set. The bounds are stable under sums, bilinear products, derivatives and inverses.
-/

@[expose] public section

open Set Topology Filter
open scoped ContDiff

namespace TopComb.NonprincipalTube

variable {V F F₁ F₂ F₃ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The derivatives of `u` of order `k ≤ n` are bounded by multiples of `a ^ (d - k)` on `S`. -/
def WeightedBound (S : Set V) (a : V → ℝ) (n : ℕ) (d : ℤ) (u : V → F) : Prop :=
  ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ‖iteratedFDeriv ℝ k u z‖ ≤ C * a z ^ (d - k)

variable {S Ω : Set V} {a b : V → ℝ} {n : ℕ} {d e : ℤ}

theorem WeightedBound.of_le {m : ℕ} {u : V → F} (h : WeightedBound S a n d u) (hm : m ≤ n) :
    WeightedBound S a m d u := fun k hk => h k (hk.trans hm)

theorem WeightedBound.norm_le {u : V → F} (h : WeightedBound S a n d u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ‖u z‖ ≤ C * a z ^ d := by
  obtain ⟨C, hC, h⟩ := h 0 n.zero_le
  exact ⟨C, hC, fun z hz => by simpa using h z hz⟩

theorem weightedBound_zero {u : V → F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ S, ‖u z‖ ≤ C * a z ^ d) : WeightedBound S a 0 d u := by
  intro k hk
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  exact ⟨C, hC, fun z hz => by simpa using h z hz⟩

theorem weightedBound_succ {u : V → F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ S, ‖u z‖ ≤ C * a z ^ d) (h' : WeightedBound S a n (d - 1) (fderiv ℝ u)) :
    WeightedBound S a (n + 1) d u := by
  intro k hk
  cases k with
  | zero => exact ⟨C, hC, fun z hz => by simpa using h z hz⟩
  | succ k =>
    obtain ⟨C', hC', h'⟩ := h' k (by omega)
    refine ⟨C', hC', fun z hz => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    refine (h' z hz).trans_eq ?_
    congr 2
    push_cast
    ring

theorem WeightedBound.fderiv {u : V → F} (h : WeightedBound S a (n + 1) d u) :
    WeightedBound S a n (d - 1) (fderiv ℝ u) := by
  intro k hk
  obtain ⟨C, hC, h⟩ := h (k + 1) (by omega)
  refine ⟨C, hC, fun z hz => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  refine (h z hz).trans_eq ?_
  congr 2
  push_cast
  ring

/-- The bounds only depend on the function near the points of `S`. -/
theorem WeightedBound.congr {u v : V → F} (h : WeightedBound S a n d u) (hΩ : IsOpen Ω)
    (hS : S ⊆ Ω) (huv : EqOn v u Ω) : WeightedBound S a n d v := by
  intro k hk
  obtain ⟨C, hC, h⟩ := h k hk
  refine ⟨C, hC, fun z hz => ?_⟩
  have he : v =ᶠ[𝓝 z] u := by
    filter_upwards [hΩ.mem_nhds (hS hz)] with w hw using huv hw
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact h z hz

theorem weightedBound_const_zero : WeightedBound S a n d (fun _ : V => (0 : F)) := by
  intro k _
  refine ⟨0, le_rfl, fun z _ => ?_⟩
  have h : iteratedFDeriv ℝ k (fun _ : V => (0 : F)) z = 0 := by
    simp
  rw [h, norm_zero, zero_mul]

theorem WeightedBound.add {u v : V → F} (hu : WeightedBound S a n d u)
    (hv : WeightedBound S a n d v) (hΩ : IsOpen Ω) (hS : S ⊆ Ω) (hu' : ContDiffOn ℝ ∞ u Ω)
    (hv' : ContDiffOn ℝ ∞ v Ω) : WeightedBound S a n d (fun z => u z + v z) := by
  intro k hk
  obtain ⟨C, hC, hu⟩ := hu k hk
  obtain ⟨D, hD, hv⟩ := hv k hk
  refine ⟨C + D, add_nonneg hC hD, fun z hz => ?_⟩
  have h1 := (hu'.contDiffAt (hΩ.mem_nhds (hS hz))).of_le (m := k) (by exact_mod_cast le_top)
  have h2 := (hv'.contDiffAt (hΩ.mem_nhds (hS hz))).of_le (m := k) (by exact_mod_cast le_top)
  have h3 : iteratedFDeriv ℝ k (fun z => u z + v z) z =
      iteratedFDeriv ℝ k u z + iteratedFDeriv ℝ k v z := iteratedFDeriv_add_apply h1 h2
  rw [h3, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hu z hz) (hv z hz))

theorem WeightedBound.sum {ι : Type*} {s : Finset ι} {u : ι → V → F}
    (hu : ∀ i ∈ s, WeightedBound S a n d (u i)) (hΩ : IsOpen Ω) (hS : S ⊆ Ω)
    (hu' : ∀ i ∈ s, ContDiffOn ℝ ∞ (u i) Ω) :
    WeightedBound S a n d (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedBound_const_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have h2 := fun j hj => hu' j (Finset.mem_insert_of_mem hj)
    exact (hu i (Finset.mem_insert_self _ _)).add (ih h1 h2) hΩ hS
      (hu' i (Finset.mem_insert_self _ _)) (ContDiffOn.sum h2)

/-- Orders add under bilinear products. -/
theorem WeightedBound.bilinear {u : V → F₁} {v : V → F₂} (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hu : WeightedBound S a n d u) (hv : WeightedBound S a n e v) (hΩ : IsOpen Ω) (hS : S ⊆ Ω)
    (hu' : ContDiffOn ℝ ∞ u Ω) (hv' : ContDiffOn ℝ ∞ v Ω) (ha : ∀ z ∈ S, 0 < a z) :
    WeightedBound S a n (d + e) (fun z => B (u z) (v z)) := by
  intro k hk
  have hu1 : ∀ i, ∃ C : ℝ, i ≤ n → 0 ≤ C ∧
      ∀ z ∈ S, ‖iteratedFDeriv ℝ i u z‖ ≤ C * a z ^ (d - i) := fun i => by
    by_cases hi : i ≤ n
    · obtain ⟨C, hC⟩ := hu i hi
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  have hv1 : ∀ i, ∃ C : ℝ, i ≤ n → 0 ≤ C ∧
      ∀ z ∈ S, ‖iteratedFDeriv ℝ i v z‖ ≤ C * a z ^ (e - i) := fun i => by
    by_cases hi : i ≤ n
    · obtain ⟨C, hC⟩ := hv i hi
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using hu1
  choose D hD using hv1
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C i * D (k - i), ?_, ?_⟩
  · refine mul_nonneg (norm_nonneg B) (Finset.sum_nonneg fun i hi => ?_)
    have h1 := Finset.mem_range.mp hi
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i (by omega)).1) (hD (k - i) (by omega)).1
  · intro z hz
    have hzΩ := hS hz
    have h := B.norm_iteratedFDerivWithin_le_of_bilinear hu' hv' hΩ.uniqueDiffOn hzΩ
      (n := k) (by exact_mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ hΩ hzΩ] at h
    refine h.trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg B)
    have h1 := Finset.mem_range.mp hi
    obtain ⟨hC0, hC1⟩ := hC i (by omega)
    obtain ⟨hD0, hD1⟩ := hD (k - i) (by omega)
    have h2 : a z ^ (d + e - k) = a z ^ (d - i) * a z ^ (e - (k - i : ℕ)) := by
      rw [← zpow_add₀ (ha z hz).ne']
      congr 1
      rw [Nat.cast_sub (by omega)]
      ring
    rw [h2]
    calc _ ≤ (k.choose i : ℝ) * (C i * a z ^ (d - i)) * (D (k - i) * a z ^ (e - (k - i : ℕ))) := by
          have h3 := (norm_nonneg _).trans (hC1 z hz)
          gcongr
          · exact hC1 z hz
          · exact hD1 z hz
      _ = _ := by ring

/-- Continuous linear maps preserve the order. -/
theorem WeightedBound.clm_comp {u : V → F₁} (L : F₁ →L[ℝ] F₂) (hu : WeightedBound S a n d u)
    (hΩ : IsOpen Ω) (hS : S ⊆ Ω) (hu' : ContDiffOn ℝ ∞ u Ω) :
    WeightedBound S a n d (fun z => L (u z)) := by
  intro k hk
  obtain ⟨C, hC, hu⟩ := hu k hk
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun z hz => ?_⟩
  have h1 := (hu'.contDiffAt (hΩ.mem_nhds (hS hz))).of_le (m := k) (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ k (fun z => L (u z)) z =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k u z) :=
    L.iteratedFDeriv_comp_left h1 le_rfl
  rw [h2, mul_assoc]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hu z hz) (norm_nonneg _))

/-- For `a ≤ 1` the order can be lowered. -/
theorem WeightedBound.mono_order {u : V → F} (hu : WeightedBound S a n d u) (hde : e ≤ d)
    (ha : ∀ z ∈ S, 0 < a z) (ha1 : ∀ z ∈ S, a z ≤ 1) : WeightedBound S a n e u := by
  intro k hk
  obtain ⟨C, hC, hu⟩ := hu k hk
  refine ⟨C, hC, fun z hz => (hu z hz).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact zpow_le_zpow_right_of_le_one₀ (ha z hz) (ha1 z hz) (by omega)

/-- For negative orders the weight can be replaced by a smaller one. -/
theorem WeightedBound.mono_weight {u : V → F} (hu : WeightedBound S b n d u) (hd : d ≤ 0)
    (ha : ∀ z ∈ S, 0 < a z) (hab : ∀ z ∈ S, a z ≤ b z) : WeightedBound S a n d u := by
  intro k hk
  obtain ⟨C, hC, hu⟩ := hu k hk
  refine ⟨C, hC, fun z hz => (hu z hz).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d - k = -(m : ℤ) := ⟨(k - d).toNat, by omega⟩
  rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos (ha z hz) _) (pow_le_pow_left₀ (ha z hz).le (hab z hz) _)

/-- A smooth function on a neighbourhood of a compact set has bounded derivatives on it. -/
theorem exists_norm_iteratedFDeriv_le {u : V → F} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖iteratedFDeriv ℝ k u z‖ ≤ C := by
  have h1 : ContinuousOn (iteratedFDeriv ℝ k u) Ω :=
    (hu.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hΩ.uniqueDiffOn).congr fun z hz => (iteratedFDerivWithin_of_isOpen k hΩ hz).symm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h1.mono hKΩ)
  exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩

/-- Smooth functions have order zero. -/
theorem weightedBound_of_contDiffOn {u : V → F} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hS : S ⊆ K) (ha : ∀ z ∈ S, 0 < a z)
    (ha1 : ∀ z ∈ S, a z ≤ 1) : WeightedBound S a n 0 u := by
  intro k _
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le hΩ hu hK hKΩ k
  refine ⟨C, hC, fun z hz => (h z (hS hz)).trans (le_mul_of_one_le_right hC ?_)⟩
  rw [zero_sub, zpow_neg, zpow_natCast]
  exact (one_le_inv₀ (pow_pos (ha z hz) _)).mpr (pow_le_one₀ (ha z hz).le (ha1 z hz))

/-- Smooth functions of size at most a multiple of the weight have order one. The weight is only
assumed to be bounded. -/
theorem weightedBound_one_of_contDiffOn {u : V → F} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hS : S ⊆ K) (ha : ∀ z ∈ S, 0 < a z)
    {A : ℝ} (haA : ∀ z ∈ S, a z ≤ A) {C : ℝ} (hC : 0 ≤ C) (huC : ∀ z ∈ S, ‖u z‖ ≤ C * a z) :
    WeightedBound S a n 1 u := by
  intro k _
  cases k with
  | zero => exact ⟨C, hC, fun z hz => by simpa using huC z hz⟩
  | succ k =>
    obtain ⟨D, hD, h⟩ := exists_norm_iteratedFDeriv_le hΩ hu hK hKΩ (k + 1)
    refine ⟨D * |A| ^ k, by positivity, fun z hz => (h z (hS hz)).trans ?_⟩
    have h1 : a z ^ ((1 : ℤ) - (k + 1 : ℕ)) = (a z ^ k)⁻¹ := by
      rw [show (1 : ℤ) - (k + 1 : ℕ) = -(k : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [h1, mul_assoc]
    refine le_mul_of_one_le_right hD ?_
    rw [← div_eq_mul_inv, one_le_div (pow_pos (ha z hz) _)]
    exact pow_le_pow_left₀ (ha z hz).le ((haA z hz).trans (le_abs_self A)) _

/-- The inverse of a function of order `d` with the matching lower bound has order `-d`. -/
theorem WeightedBound.inv {p : V → ℝ} (hΩ : IsOpen Ω) (hS : S ⊆ Ω) (hp' : ContDiffOn ℝ ∞ p Ω)
    (hp0 : ∀ z ∈ Ω, p z ≠ 0) (ha : ∀ z ∈ S, 0 < a z) {c : ℝ} (hc : 0 < c)
    (hpc : ∀ z ∈ S, c * a z ^ d ≤ |p z|) :
    ∀ {n : ℕ}, WeightedBound S a n d p → WeightedBound S a n (-d) (fun z => (p z)⁻¹) := by
  have h0 : ∀ z ∈ S, ‖(p z)⁻¹‖ ≤ c⁻¹ * a z ^ (-d) := fun z hz => by
    rw [norm_inv, Real.norm_eq_abs, zpow_neg, ← mul_inv]
    exact inv_anti₀ (mul_pos hc (zpow_pos (ha z hz) _)) (hpc z hz)
  have hi : ContDiffOn ℝ ∞ (fun z => (p z)⁻¹) Ω := hp'.inv hp0
  have hd : ContDiffOn ℝ ∞ (_root_.fderiv ℝ p) Ω := hp'.fderiv_of_isOpen hΩ (by simp)
  intro n
  induction n with
  | zero => exact fun _ => weightedBound_zero (inv_nonneg.mpr hc.le) h0
  | succ n ih =>
    intro hp
    have h1 := ih (hp.of_le (Nat.le_succ n))
    have h2 := h1.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h1 hΩ hS hi hi ha
    have h3 := h2.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hp.fderiv hΩ hS
      (by simpa using hi.mul hi) hd ha
    have h4 := h3.clm_comp (-ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)) hΩ hS
      ((hi.mul hi).smul hd)
    have h5 : -d + -d + (d - 1) = -d - 1 := by ring
    rw [h5] at h4
    refine weightedBound_succ (inv_nonneg.mpr hc.le) h0 (h4.congr hΩ hS fun z hz => ?_)
    have h6 : DifferentiableAt ℝ p z :=
      (hp'.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have h7 := ((hasDerivAt_inv (hp0 z hz)).comp_hasFDerivAt z h6.hasFDerivAt).fderiv
    change _root_.fderiv ℝ (Inv.inv ∘ p) z = _
    rw [h7]
    ext v
    simp [pow_two]

end TopComb.NonprincipalTube
