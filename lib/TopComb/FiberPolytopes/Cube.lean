module

public import TopComb.FiberPolytopes.Basic
public import TopComb.Polytopes.Permutohedron
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The monotone path polytope of the cube

* `mem_permutohedron_iff`: the description of the permutohedron by inequalities. A vector `x`
  belongs to the permutohedron with the vertices `(σ 0, …, σ (n - 1))` if and only if its entries
  have the sum `0 + 1 + ⋯ + (n - 1)` and for every set `A` of coordinates the sum of the entries in
  `A` is at least `0 + 1 + ⋯ + (|A| - 1)`. This is a theorem of Rado.
* `fiberPolytope_cube`: **the monotone path polytope of the cube is a permutohedron.** The fiber
  polytope of the projection of the cube `[0, 1]ⁿ` to the segment `[0, n]` by the sum of the
  coordinates is the image of the permutohedron under `x ↦ n⁻¹ (x + (1/2, …, 1/2))`.

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* R. Rado, *An inequality*.
-/

@[expose] public section

open MeasureTheory Finset Module TopComb.Polytopes
open Set (range)

namespace TopComb.FiberPolytopes

variable {n : ℕ}

/-- **The inequalities of the permutohedron.** -/
theorem mem_permutohedron_iff {x : Fin n → ℝ} :
    x ∈ permutohedron n ↔
      ∑ i, x i = ∑ i : Fin n, ((i : ℕ) : ℝ) ∧ ∀ A : Finset (Fin n), permBound A ≤ ∑ i ∈ A, x i := by
  refine ⟨fun hx => ⟨sum_of_mem_permutohedron hx, fun A => ?_⟩, fun ⟨hsum, hA⟩ => ?_⟩
  · simpa using permBound_le_of_mem A hx
  by_contra hx
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range (permPoint (n := n))))
    (isPolytope_permutohedron n).isCompact.isClosed hx
  -- a vertex at which the functional is maximal
  obtain ⟨r, μ, hμ, hl⟩ := exists_levels_functional f.toLinearMap
  set L := levels fun i => f.toLinearMap (Pi.single i 1)
  have hprop : ∀ A ∈ L, A ≠ ⊥ ∧ A ≠ ⊤ := fun A hA =>
    ⟨(mem_levels.1 hA).1.ne_empty, (mem_levels.1 hA).2.1⟩
  obtain ⟨z, hz, hzL⟩ := (tightSystem_permutohedron n).nonempty (L.subtype _) (by
    intro A hA B hB _
    rcases (isChain_levels _).total (Finset.mem_subtype.1 hA) (Finset.mem_subtype.1 hB) with h | h
    · exact Or.inl h
    · exact Or.inr h)
  have h1 : f z < u := hf z hz
  have h2 : f.toLinearMap x ≤ f.toLinearMap z := by
    rw [hl x, hl z, hsum, sum_of_mem_permutohedron hz]
    refine sub_le_sub_left (sum_le_sum fun A hAL => mul_le_mul_of_nonneg_left ?_ (hμ A hAL).le) _
    have := hzL ⟨A, hprop A hAL⟩ (Finset.mem_subtype.2 hAL)
    rw [permSum_apply] at this
    rw [this]
    exact hA A
  exact lt_irrefl _ (hu.trans_le (h2.trans h1.le))

/-- The function that grows from `0` to `1` between `m` and `m + 1`. -/
def ramp (m : ℕ) (t : ℝ) : ℝ := min t (m + 1) - min t m

theorem continuous_ramp (m : ℕ) : Continuous (ramp m) := by unfold ramp; fun_prop

theorem ramp_mem (m : ℕ) (t : ℝ) : ramp m t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ramp
  constructor
  · linarith [min_le_min_left t (by linarith : (m : ℝ) ≤ m + 1)]
  · rcases le_total t m with h | h
    · rw [min_eq_left h]; linarith [min_le_left t ((m : ℝ) + 1)]
    · rw [min_eq_right h]; linarith [min_le_right t ((m : ℝ) + 1)]

theorem sum_ramp {t : ℝ} (h0 : 0 ≤ t) (hn : t ≤ n) : ∑ i : Fin n, ramp i t = t := by
  rw [Fin.sum_univ_eq_sum_range fun m => ramp m t]
  have := sum_range_sub (fun m : ℕ => min t (m : ℝ)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, min_eq_right h0, min_eq_left hn,
      sub_zero] at this
  exact this

theorem integral_ramp {m : ℕ} (hm : m < n) :
    ∫ t in Set.Icc (0 : ℝ) n, ramp m t = n - m - 1 / 2 := by
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hi (a b : ℝ) : IntervalIntegrable (ramp m) volume a b :=
      (continuous_ramp m).intervalIntegrable a b
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 m) (hi m n),
    ← intervalIntegral.integral_add_adjacent_intervals (hi m (m + 1)) (hi (m + 1) n)]
  have h1 : ∫ t in (0 : ℝ)..m, ramp m t = ∫ t in (0 : ℝ)..m, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at ht
    simp only [ramp]
    rw [min_eq_left ht.2, min_eq_left (by linarith [ht.2]), sub_self]
  have h2 : ∫ t in (m : ℝ)..(m + 1), ramp m t = ∫ t in (m : ℝ)..(m + 1), (t - m) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [ramp]
    rw [min_eq_left ht.2, min_eq_right ht.1]
  have h3 : ∫ t in ((m : ℝ) + 1)..n, ramp m t = ∫ t in ((m : ℝ) + 1)..n, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hmn] at ht
    simp only [ramp]
    rw [min_eq_right ht.1, min_eq_right (by linarith [ht.1])]
    ring
  rw [h1, h2, h3, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The projection of the cube by the sum of the coordinates. -/
def coordSum (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

@[simp] theorem coordSum_apply (x : Fin n → ℝ) : coordSum n x = ∑ i, x i := by
  simp [coordSum, LinearMap.sum_apply]

theorem coordSum_image : coordSum n '' Set.Icc 0 1 = Set.Icc (0 : ℝ) n := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [coordSum_apply]
    refine ⟨sum_nonneg fun i _ => hx.1 i, (sum_le_sum fun i _ => hx.2 i).trans ?_⟩
    simp
  · rintro ⟨h0, hn⟩
    exact ⟨fun i => ramp i t, ⟨fun i => (ramp_mem _ t).1, fun i => (ramp_mem _ t).2⟩,
      by rw [coordSum_apply, sum_ramp h0 hn]⟩

theorem setAverage_Icc (γ : ℝ → Fin n → ℝ) :
    ⨍ t in Set.Icc (0 : ℝ) n, γ t = (n : ℝ)⁻¹ • ∫ t in Set.Icc (0 : ℝ) n, γ t := by
  rw [setAverage_eq, Real.volume_real_Icc_of_le (Nat.cast_nonneg n), sub_zero]

/-- **The monotone path polytope of the cube** `[0, 1]ⁿ` for the sum of the coordinates is the
permutohedron, translated by `(1/2, …, 1/2)` and multiplied by `n⁻¹`. -/
theorem fiberPolytope_cube (n : ℕ) :
    fiberPolytope volume (Set.Icc 0 1) (coordSum n) =
      (fun x => (n : ℝ)⁻¹ • (x + fun _ => (1 / 2 : ℝ))) '' permutohedron n := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hc, hmem, hmap⟩ := hγ
    rw [coordSum_image] at hc hmem hmap
    rw [coordSum_image, setAverage_Icc]
    refine ⟨(∫ t in Set.Icc (0 : ℝ) n, γ t) - fun _ => (1 / 2 : ℝ), ?_, by simp⟩
    have hci (i : Fin n) : ContinuousOn (fun t => γ t i) (Set.Icc (0 : ℝ) n) :=
      (continuous_apply i).comp_continuousOn hc
    have hint (i : Fin n) : IntegrableOn (fun t => γ t i) (Set.Icc (0 : ℝ) n) :=
      (hci i).integrableOn_compact isCompact_Icc
    have hsumA (A : Finset (Fin n)) :
        ∑ i ∈ A, ((∫ t in Set.Icc (0 : ℝ) n, γ t) - fun _ => (1 / 2 : ℝ) : Fin n → ℝ) i =
          (∫ t in Set.Icc (0 : ℝ) n, ∑ i ∈ A, γ t i) - A.card / 2 := by
      rw [integral_finsetSum _ fun i _ => hint i]
      simp only [Pi.sub_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
      congr 1
      · exact sum_congr rfl fun i _ => eval_integral hint i
      · ring
    have hgauss (k : ℕ) : ((∑ j ∈ range k, j : ℕ) : ℝ) = (k : ℝ) ^ 2 / 2 - k / 2 := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, Nat.cast_add, ih]; push_cast; ring
    have hid (a b : ℝ) (hab : a ≤ b) : ∫ t in Set.Icc a b, (t - a) = (b - a) ^ 2 / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_sub (by simp) (by simp)]
      simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
      ring
    rw [mem_permutohedron_iff]
    refine ⟨?_, fun A => ?_⟩
    · rw [hsumA, Fin.sum_univ_eq_sum_range fun m => (m : ℝ), ← Nat.cast_sum, hgauss, card_univ,
        Fintype.card_fin]
      congr 1
      rw [← sub_zero (n : ℝ), ← hid 0 n (Nat.cast_nonneg n), sub_zero]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have := hmap ht
      rw [coordSum_apply] at this
      simp [this]
    · rw [hsumA, permBound, hgauss]
      have hA : (A.card : ℝ) ≤ n := by
        have := card_le_univ A
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      have hintA : IntegrableOn (fun t => ∑ i ∈ A, γ t i) (Set.Icc (0 : ℝ) n) :=
        integrable_finsetSum _ fun i _ => hint i
      have hsub : Set.Icc ((n : ℝ) - A.card) n ⊆ Set.Icc (0 : ℝ) n := Set.Icc_subset_Icc_left
          (by linarith)
      have h1 : ∫ t in Set.Icc ((n : ℝ) - A.card) n, (t - (n - A.card)) ≤
          ∫ t in Set.Icc ((n : ℝ) - A.card) n, ∑ i ∈ A, γ t i := by
        refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)) (hintA.mono_set hsub)
          measurableSet_Icc fun t ht => ?_
        have h2 := hmap (hsub ht)
        rw [coordSum_apply, ← sum_add_sum_compl A] at h2
        have h3 : ∑ i ∈ Aᶜ, γ t i ≤ (n : ℝ) - A.card := by
          refine (sum_le_sum fun i _ => (hmem (hsub ht)).2 i).trans ?_
          have := card_compl_add_card A
          rw [Fintype.card_fin] at this
          have : (Aᶜ.card : ℝ) + A.card = n := by exact_mod_cast this
          simp only [Pi.one_apply, sum_const, nsmul_eq_mul, mul_one]
          linarith
        linarith
      have h2 : ∫ t in Set.Icc ((n : ℝ) - A.card) n, ∑ i ∈ A, γ t i ≤
          ∫ t in Set.Icc (0 : ℝ) n, ∑ i ∈ A, γ t i := by
        refine setIntegral_mono_set hintA ?_ (.of_forall hsub)
        exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht =>
          sum_nonneg fun i _ => (hmem ht).1 i)
      rw [hid _ _ (by linarith)] at h1
      have h3 : (n : ℝ) - (n - A.card) = A.card := by ring
      rw [h3] at h1
      linarith
  · rw [Set.image_subset_iff]
    let L : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
      (n : ℝ)⁻¹ • (AffineMap.id ℝ (Fin n → ℝ) + AffineMap.const ℝ _ fun _ => (1 / 2 : ℝ))
    refine convexHull_min ?_ ((convex_fiberPolytope volume isCompact_Icc
        (convex_Icc 0 1)).affine_preimage L)
    rintro _ ⟨σ, rfl⟩
    let τ : Equiv.Perm (Fin n) := σ.trans Fin.revPerm
    have hcont : Continuous fun (t : ℝ) (i : Fin n) => ramp (τ i) t :=
      continuous_pi fun i => continuous_ramp _
    refine ⟨fun t i => ramp (τ i) t, ⟨hcont.continuousOn, fun _ =>
      ⟨fun i => (ramp_mem _ _).1, fun i => (ramp_mem _ _).2⟩, fun ht => ?_⟩, ?_⟩
    · rw [coordSum_image] at ht
      rw [coordSum_apply, Equiv.sum_comp τ fun i => ramp i _, sum_ramp ht.1 ht.2]
    · rw [coordSum_image, setAverage_Icc]
      change _ = (n : ℝ)⁻¹ • (permPoint σ + fun _ => (1 / 2 : ℝ))
      congr 1
      ext i
      rw [eval_integral (f := fun t i => ramp (τ i) t)
        (fun i => (continuous_ramp (τ i)).integrableOn_Icc) i, integral_ramp (τ i).2]
      have : ((τ i : ℕ) : ℝ) + σ i + 1 = n := by
        have h := Fin.val_rev (σ i)
        have h' : (τ i : ℕ) = n - (σ i + 1) := h
        have := (σ i).2
        exact_mod_cast (by omega : (τ i : ℕ) + σ i + 1 = n)
      simp only [Pi.add_apply, permPoint]
      linarith

end TopComb.FiberPolytopes
