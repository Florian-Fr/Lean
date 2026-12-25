module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import NormedGH.Jung
public import TopComb.Convex.EnclosingBallHilbert
public import TopComb.Convex.EnclosingBallL1
public import TopComb.Convex.EnclosingBallSup

/-!
# Values and bounds of Jung constants from the literature

Section 2 of arXiv:2607.18447 quotes values and bounds of the Jung constant `J(V)`
(`NormedGH.jungConst`) and of the relative Jung constant `J_s(V)` (`NormedGH.relJungConst`). This
file derives the following ones from the theorems on enclosing balls of the library.

* `NormedGH.jungConst_le_finrank_div`: `J(V) ≤ n/(n+1)` for a normed space of dimension `n`
  (F. Bohnenblust 1938).
* `NormedGH.jungConst_l1_eq_iff`: `J(ℓ₁ⁿ) = n/(n+1)` if and only if there is a Hadamard matrix of
  order `n + 1` (V. L. Dol'nikov 1987).
* `NormedGH.jungConst_l1_le_of_even`: `J(ℓ₁ⁿ) ≤ (n-1)/n` for even `n ≥ 2` (V. L. Dol'nikov 1987).
* `NormedGH.jungConst_l1_of_isHadamard`: a Hadamard matrix of order `h ≥ 2` gives
  `J(ℓ₁ʰ⁻¹) = J(ℓ₁ʰ) = (h-1)/h`.
* `NormedGH.jungConst_eq_one_div_sqrt_two`: `J(V) = 1/√2` for a Hilbert space of infinite dimension
  (N. A. Routledge 1952).
* `NormedGH.relJungConst_pi`: `J_s(ℓ_∞ⁿ) = (n-1)/n` for `n ≥ 2` (S. V. Berdyshev 1998).
-/

@[expose] public section

open Metric Set Bornology Module
open scoped ENNReal

namespace NormedGH

section Criteria

variable {Z : Type*} [MetricSpace Z]

/-- If every bounded set of `Z` lies in a closed ball whose radius is `ρ` times its diameter, then
`J(Z) ≤ ρ`. -/
theorem jungConst_le_of_forall_exists {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ X : Set Z, IsBounded X → X.Nonempty → ∃ c, ∀ x ∈ X, dist x c ≤ ρ * diam X) :
    jungConst Z ≤ ρ := by
  refine Real.sSup_le ?_ hρ
  rintro _ ⟨X, ⟨hX, hXn⟩, rfl⟩
  obtain ⟨c, hc⟩ := h X hX hXn.nonempty
  refine (div_le_iff₀ (diam_pos hXn hX)).2 ?_
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hρ diam_nonneg) ?_
  refine relChebyshevRadius_le (mem_univ c) fun x hx ↦ ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hc x hx)

/-- If all closed balls with centre in `Y` that contain the bounded set `X` have radius at least
`ρ`, then `ρ ≤ R_Y(X)`. -/
theorem le_toReal_relChebyshevRadius {ρ : ℝ} {Y X : Set Z} (hX : IsBounded X)
    (hY : Y.Nonempty)
    (hc : ∀ c ∈ Y, ∀ r : ℝ, (∀ x ∈ X, dist x c ≤ r) → ρ ≤ r) :
    ρ ≤ (relChebyshevRadius Y X).toReal := by
  by_contra! hlt
  obtain ⟨r, h1, h2⟩ := exists_between hlt
  have h3 : relChebyshevRadius Y X < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (relChebyshevRadius_ne_top hX hY)).2 h1
  obtain ⟨c, hcY, hc'⟩ := exists_forall_dist_lt_of_relChebyshevRadius_lt h3
  exact absurd (hc c hcY r fun x hx ↦ (hc' x hx).le) (not_le.2 h2)

/-- If the set `X` has pairwise distances at most one and all closed balls that contain it have
radius at least `ρ`, then `ρ ≤ J(Z)`. -/
theorem le_jungConst_of_forall [Nonempty Z] {ρ : ℝ} {X : Set Z}
    (hX : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hc : ∀ (c : Z) (r : ℝ), (∀ x ∈ X, dist x c ≤ r) → ρ ≤ r) : ρ ≤ jungConst Z := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact hρ.trans jungConst_nonneg
  obtain ⟨z⟩ := ‹Nonempty Z›
  have hXb : IsBounded X := isBounded_iff.2 ⟨1, fun x hx y hy ↦ hX x hx y hy⟩
  have hXn : X.Nontrivial := by
    by_contra h
    rcases (not_nontrivial_iff.1 h).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · exact absurd (hc z 0 (by simp)) (not_le.2 hρ)
    · exact absurd (hc x 0 (by simp)) (not_le.2 hρ)
  have hd := diam_pos hXn hXb
  have hd1 : diam X ≤ 1 := diam_le_of_forall_dist_le zero_le_one hX
  refine le_trans ?_ (le_jungConst hXb hXn)
  rw [le_div_iff₀ hd]
  calc ρ * diam X ≤ ρ * 1 := mul_le_mul_of_nonneg_left hd1 hρ.le
    _ = ρ := mul_one ρ
    _ ≤ _ := le_toReal_relChebyshevRadius hXb ⟨z, mem_univ z⟩ fun c _ ↦ hc c

end Criteria

section Values

/-- **Bohnenblust's bound**: `J(V) ≤ n/(n+1)` for a normed space `V` of dimension `n`
(F. Bohnenblust, *Convex regions and projections in Minkowski spaces* (1938); quoted in Section 2
of arXiv:2607.18447). -/
theorem jungConst_le_finrank_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : jungConst V ≤ finrank ℝ V / (finrank ℝ V + 1) :=
  jungConst_le_of_forall_exists (by positivity) fun _ hX _ ↦
    TopComb.exists_forall_dist_le_div_mul fun _ hx _ hy ↦ dist_le_diam_of_mem hX hx hy

section L1

variable {ι : Type*} [Fintype ι]

/-- A Hadamard matrix of order `n + 1` gives the lower bound `n/(n+1)` for `J(ℓ₁ᵈ)`, `d ≥ n`. -/
theorem le_jungConst_l1_of_isHadamard {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hH : H.IsHadamard) (hι : n ≤ Fintype.card ι) :
    (n : ℝ) / (n + 1) ≤ jungConst (PiLp 1 fun _ : ι ↦ ℝ) := by
  obtain ⟨v, hv, hvc⟩ := TopComb.exists_points_of_isHadamard (ι := ι) hH hι
  refine le_jungConst_of_forall (X := range v) ?_ fun c r hr ↦ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases h : i = j
    · subst h; simp
    · exact (hv i j h).le
  · obtain ⟨i, hi⟩ := hvc c
    exact hi.trans (hr _ ⟨i, rfl⟩)

/-- **Dol'nikov's criterion**: `J(ℓ₁ⁿ) = n/(n+1)` if and only if there is a Hadamard matrix of order
`n + 1` (V. L. Dol'nikov, *Jung constant in `l₁ⁿ`* (1987)). -/
theorem jungConst_l1_eq_iff :
    jungConst (PiLp 1 fun _ : ι ↦ ℝ) = Fintype.card ι / (Fintype.card ι + 1) ↔
      ∃ H : Matrix (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) ℝ, H.IsHadamard := by
  constructor
  · intro h
    refine TopComb.exists_isHadamard_iff_forall_le.2 fun ρ hρ ↦ ?_
    have hρ0 : 0 ≤ ρ := by
      obtain ⟨c, hc⟩ := hρ {0} 1 (by simp)
      simpa using dist_nonneg.trans (hc 0 rfl)
    rw [← h]
    exact jungConst_le_of_forall_exists hρ0 fun X hX _ ↦
      hρ X (diam X) fun _ hx _ hy ↦ dist_le_diam_of_mem hX hx hy
  · rintro ⟨H, hH⟩
    refine le_antisymm ?_ (le_jungConst_l1_of_isHadamard hH le_rfl)
    have := jungConst_le_finrank_div (V := PiLp 1 fun _ : ι ↦ ℝ)
    rwa [TopComb.finrank_piLp_one] at this

/-- **Dol'nikov's bound**: `J(ℓ₁ⁿ) ≤ (n-1)/n` for even `n ≥ 2` (V. L. Dol'nikov, *Jung constant in
`l₁ⁿ`* (1987)). -/
theorem jungConst_l1_le_of_even [Nonempty ι] (hι : Even (Fintype.card ι)) :
    jungConst (PiLp 1 fun _ : ι ↦ ℝ) ≤ (Fintype.card ι - 1) / Fintype.card ι := by
  obtain ⟨m, hm⟩ := hι
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hpos
  refine jungConst_le_of_forall_exists (div_nonneg (by linarith) (by linarith)) fun X hX _ ↦ ?_
  obtain ⟨c, hc⟩ := TopComb.exists_forall_dist_le_of_card_eq_two_mul (ι := ι) (m := m) (by omega)
    (by omega) fun _ hx _ hy ↦ dist_le_diam_of_mem hX hx hy
  refine ⟨c, fun x hx ↦ (hc x hx).trans_eq ?_⟩
  rw [hm]
  push_cast
  rw [← two_mul]

/-- If there is a Hadamard matrix of order `h ≥ 2`, then `J(ℓ₁ⁿ) = (h-1)/h` for `n = h - 1` and for
`n = h`. The matrix of order two, for example, gives `J(ℓ₁¹) = J(ℓ₁²) = 1/2`. -/
theorem jungConst_l1_of_isHadamard {h : ℕ} (hh : 2 ≤ h) {H : Matrix (Fin h) (Fin h) ℝ}
    (hH : H.IsHadamard) (hι : Fintype.card ι = h - 1 ∨ Fintype.card ι = h) :
    jungConst (PiLp 1 fun _ : ι ↦ ℝ) = (h - 1) / h := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  have hval : (((n + 1 : ℕ) : ℝ) - 1) / (n + 1 : ℕ) = n / (n + 1) := by push_cast; ring_nf
  rw [hval]
  refine le_antisymm ?_ (le_jungConst_l1_of_isHadamard hH (by omega))
  rcases hι with hι | hι
  · have := jungConst_le_finrank_div (V := PiLp 1 fun _ : ι ↦ ℝ)
    rwa [TopComb.finrank_piLp_one, hι, Nat.add_sub_cancel] at this
  · have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have heven : Even (n + 1) := by
      -- the product of the first two rows has sum zero and entries `1` and `-1`
      let i : Fin (n + 1) := ⟨0, by omega⟩
      let j : Fin (n + 1) := ⟨1, by omega⟩
      have h1 := congrFun (congrFun hH.mul_conjTranspose i) j
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (by simp [i, j]),
        smul_zero] at h1
      simp only [Matrix.conjTranspose_apply, star_trivial] at h1
      have h2 (t u : Fin (n + 1)) : H t u = 1 ∨ H t u = -1 :=
        mul_self_eq_one_iff.1 (by simpa using (Unitary.mem_iff.1 (hH.apply_mem t u)).1)
      have h3 (u : Fin (n + 1)) :
          H i u * H j u = (if H i u * H j u = 1 then (2 : ℝ) else 0) - 1 := by
        rcases h2 i u with h | h <;> rcases h2 j u with h' | h' <;> rw [h, h'] <;> norm_num
      rw [Finset.sum_congr rfl fun u _ ↦ h3 u, Finset.sum_sub_distrib, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, sub_eq_zero] at h1
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m * 2 = n + 1 := ⟨_, by exact_mod_cast h1⟩
      exact ⟨m, by omega⟩
    have := jungConst_l1_le_of_even (ι := ι) (hι ▸ heven)
    rwa [hι, hval] at this

end L1

/-- **Routledge's theorem**: `J(V) = 1/√2` for a real Hilbert space `V` of infinite dimension
(N. A. Routledge, *A result in Hilbert space* (1952); quoted in Section 2 of arXiv:2607.18447). -/
theorem jungConst_eq_one_div_sqrt_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (hV : ¬ FiniteDimensional ℝ V) : jungConst V = 1 / √2 := by
  refine le_antisymm (jungConst_le_of_forall_exists (by positivity) fun X hX _ ↦ ?_) ?_
  · rw [one_div_mul_eq_div]
    exact TopComb.exists_forall_dist_le_div_sqrt_two fun _ hx _ hy ↦ dist_le_diam_of_mem hX hx hy
  · obtain ⟨A, hA, hc⟩ := TopComb.exists_orthonormal_enclosing_radius_ge hV
    exact le_jungConst_of_forall hA hc

/-- **Berdyshev's theorem**: `J_s(ℓ_∞ⁿ) = (n-1)/n` for `n ≥ 2` (S. V. Berdyshev, *The relative Jung
constant in the space `ℓ_∞ⁿ`* (1998); quoted in Section 2 of arXiv:2607.18447). -/
theorem relJungConst_pi {n : ℕ} (hn : 2 ≤ n) : relJungConst (Fin n → ℝ) = (n - 1) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm (Real.sSup_le ?_ (div_nonneg (by linarith) hn0.le)) ?_
  · rintro _ ⟨X, hX, rfl⟩
    have hXb := isBounded_of_diam_eq_one hX
    obtain ⟨c, hc, hcX⟩ := TopComb.exists_mem_closure_convexHull_forall_dist_le
      (ι := Fin n) (by simpa using hn) (nontrivial_of_diam_eq_one hX).nonempty
      fun x hx y hy ↦ hX ▸ dist_le_diam_of_mem hXb hx hy
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c', hc', hd⟩ := Metric.mem_closure_iff.1 hc ε hε
    refine ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (div_nonneg (by linarith) hn0.le) hε.le) ?_
    refine relChebyshevRadius_le hc' fun x hx ↦ ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ((dist_triangle x c c').trans (add_le_add ?_ hd.le))
    simpa using hcX x hx
  · let X : Set (Fin n → ℝ) := range fun i ↦ Pi.single i 1
    have hle : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1 := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact TopComb.dist_single_one_le i j
    have hXb : IsBounded X := (finite_range _).isBounded
    have hdiam : diam X = 1 := by
      refine le_antisymm (diam_le_of_forall_dist_le zero_le_one hle) ?_
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have hij : i ≠ j := by simp [i, j]
      have h1 : (1 : ℝ) ≤ dist (Pi.single i 1 : Fin n → ℝ) (Pi.single j 1) := by
        refine le_trans ?_ (dist_le_pi_dist _ _ i)
        simp [hij]
      exact h1.trans (dist_le_diam_of_mem hXb ⟨i, rfl⟩ ⟨j, rfl⟩)
    refine (le_toReal_relChebyshevRadius hXb
      ((range_nonempty _).mono (subset_convexHull ℝ X)) fun c hc r hr ↦ ?_).trans
        (le_relJungConst hdiam)
    obtain ⟨i, hi⟩ := TopComb.exists_single_dist_ge hc
    rw [Fintype.card_fin] at hi
    exact hi.trans (hr _ ⟨i, rfl⟩)

end Values

end NormedGH
