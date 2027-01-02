module

public import TopComb.GeometryOfNumbers.AntiBlockingBodies

/-!
# Shaking decreases the integral of an increasing function

Let `F` be a positive function on `ℝ^ι` that is strictly increasing in the `i`-th coordinate, and
let `K` be a compact convex set in the half space `x i ≥ 0`. The integral of `F` over the shaken set
`shake i K` is at most the integral over `K`, with equality only for `shake i K = K`.

* `volume_eq_zero_of_lintegral_le`: if the integrals of two functions along the lines in one
  direction are ordered, and the total integrals are equal, then they are equal along almost all
  lines;
* `shake_eq_self_of_lintegral_le`: the equality case for shaking.
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {i : ι} {K N : Set (ι → ℝ)}

/-- Let the integrals of `g` along the lines in the direction `i` be at most the integrals of `f`,
and let `N` be a set that meets every line on which they are equal in a null set. If the integral of
`f` is at most the integral of `g`, then `N` is a null set. -/
theorem volume_eq_zero_of_lintegral_le {f g : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hN : MeasurableSet N) (i : ι)
    (hle : ∀ x, ∫⁻ t, g (update x i t) ≤ ∫⁻ t, f (update x i t))
    (h : ∀ x, ∫⁻ t, f (update x i t) ≤ ∫⁻ t, g (update x i t) → volume (coordFiber i N x) = 0)
    (hfin : ∫⁻ x, g x ≠ ∞) (hfg : ∫⁻ x, f x ≤ ∫⁻ x, g x) : volume N = 0 := by
  have h1 {φ : (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ x, φ x =
      ∫⁻ y : ↥((Finset.univ : Finset ι).erase i) → ℝ,
        ∫⁻ t, φ (update (updateFinset 0 (Finset.univ.erase i) y) i t) := by
    rw [volume_pi, lintegral_eq_lmarginal_univ 0, lmarginal_erase' φ hφ (Finset.mem_univ i)]
    rfl
  have hm {φ : (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
      Measurable fun y : ↥((Finset.univ : Finset ι).erase i) → ℝ =>
        ∫⁻ t, φ (update (updateFinset 0 (Finset.univ.erase i) y) i t) := by
    have h2 : Measurable fun x : ι → ℝ => ∫⁻ t, φ (update x i t) := by
      refine Measurable.lintegral_prod_right' (f := fun p : (ι → ℝ) × ℝ => φ (update p.1 i p.2)) ?_
      exact hφ.comp measurable_update'
    exact h2.comp measurable_updateFinset
  rw [h1 hg] at hfin
  rw [h1 hf, h1 hg] at hfg
  have h2 := ae_eq_of_ae_le_of_lintegral_le (.of_forall fun y => hle _) hfin
    (hm hf).aemeasurable hfg
  rw [← lintegral_indicator_one hN, h1 (measurable_one.indicator hN)]
  refine (lintegral_eq_zero_iff (hm (measurable_one.indicator hN))).2 ?_
  filter_upwards [h2] with y hy
  have h3 := h _ hy.ge
  have h4 : MeasurableSet (coordFiber i N (updateFinset 0 (Finset.univ.erase i) y)) :=
    hN.preimage (measurable_update _)
  rw [← lintegral_indicator_one h4] at h3
  exact h3

/-- **Equality in the comparison of integrals under shaking.** Let `F` be finite and strictly
increasing in the `i`-th coordinate on the half space `x i ≥ 0`, and let `K` be a compact convex set
with interior points in this half space. If the integral of `F` over `K` is at most the integral
over `shake i K`, then `shake i K = K`. -/
theorem shake_eq_self_of_lintegral_le {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hfin : ∀ x, F x ≠ ∞) (hmono : ∀ x s t, 0 ≤ s → s < t → F (update x i s) < F (update x i t))
    (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (h0 : ∀ x ∈ K, 0 ≤ x i)
    (hint : ∫⁻ x in shake i K, F x ≠ ∞) (h : ∫⁻ x in K, F x ≤ ∫⁻ x in shake i K, F x) :
    shake i K = K := by
  have hKm := hc.measurableSet
  have hSm := (isCompact_shake (i := i) hc).measurableSet
  have hcont : Continuous fun x : ι → ℝ => update x i 0 := continuous_id.update i continuous_const
  have hcl : IsClosed {x | update x i 0 ∈ K} := hc.isClosed.preimage hcont
  have hfib {M : Set (ι → ℝ)} (hM : MeasurableSet M) (x : ι → ℝ) :
      ∫⁻ t, M.indicator F (update x i t) = ∫⁻ t in coordFiber i M x, F (update x i t) := by
    have h2 : MeasurableSet (coordFiber i M x) := hM.preimage (measurable_update x)
    rw [← lintegral_indicator h2]; rfl
  have hFx (x : ι → ℝ) : Measurable fun t => F (update x i t) := hF.comp (measurable_update x)
  have hshift (x : ι → ℝ) (a b : ℝ) : ∫⁻ t in Icc a b, F (update x i t) =
      ∫⁻ t in Icc 0 (b - a), F (update x i (t + a)) := by
    have h2 := (measurePreserving_add_right volume a).setLIntegral_comp_preimage
      (measurableSet_Icc (a := a) (b := b)) (hFx x)
    rw [← h2]; simp
  -- the integrals along a line
  have hN : volume (K \ {x | update x i 0 ∈ K}) = 0 := by
    refine volume_eq_zero_of_lintegral_le (hF.indicator hKm) (hF.indicator hSm)
      (hKm.diff hcl.measurableSet) i (fun x => ?_) (fun x hx => ?_)
      (by rwa [lintegral_indicator hSm])
      (by rwa [lintegral_indicator hSm, lintegral_indicator hKm])
    · rw [hfib hSm, hfib hKm]
      rcases coordFiber_cases hc hK i x with ⟨h1, h2⟩ | ⟨a, b, hab, h1, h2⟩
      · rw [h1, h2]
      · have ha : 0 ≤ a := by
          have h3 : update x i a ∈ K := by
            rw [← mem_coordFiber, h1]; exact left_mem_Icc.2 hab
          simpa using h0 _ h3
        rw [h1, h2, hshift x a b]
        refine setLIntegral_mono' (measurableSet_Icc (a := (0 : ℝ)) (b := b - a)) fun t ht => ?_
        rcases ha.eq_or_lt with rfl | ha
        · simp
        · exact (hmono x t (t + a) ht.1 (by linarith)).le
    · rw [hfib hSm, hfib hKm] at hx
      rcases coordFiber_cases hc hK i x with ⟨h1, -⟩ | ⟨a, b, hab, h1, h2⟩
      · refine measure_mono_null (fun t ht => ?_) measure_empty
        have h3 : t ∈ coordFiber i K x := ht.1
        rwa [h1] at h3
      have ha : 0 ≤ a := by
        have h3 : update x i a ∈ K := by
          rw [← mem_coordFiber, h1]; exact left_mem_Icc.2 hab
        simpa using h0 _ h3
      rcases ha.eq_or_lt with rfl | ha
      · refine measure_mono_null (fun t ht => ?_) measure_empty
        refine ht.2 ?_
        have h3 : (0 : ℝ) ∈ coordFiber i K x := by rw [h1]; exact left_mem_Icc.2 hab
        simpa [mem_coordFiber] using h3
      rcases hab.eq_or_lt with rfl | hab
      · refine measure_mono_null (fun t ht => ?_) (measure_singleton a)
        have h3 : t ∈ coordFiber i K x := ht.1
        rwa [h1, Icc_self] at h3
      · rw [h1, h2, hshift x a b] at hx
        refine absurd hx (not_le.2 (setLIntegral_strict_mono measurableSet_Icc ?_
          ((hFx x).comp (measurable_id.add_const a)) ?_
          (.of_forall fun t ht => hmono x t (t + a) ht.1 (by linarith))))
        · simp [hab]
        · refine ((setLIntegral_mono' measurableSet_Icc (g := fun _ => F (update x i (b - a)))
            fun t ht => ?_).trans_lt ?_).ne
          · rcases ht.2.eq_or_lt with h3 | h3
            · rw [h3]
            · exact (hmono x t (b - a) ht.1 h3).le
          · rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (hfin _).lt_top (by simp)
  have hsub : K ⊆ {x | update x i 0 ∈ K} := by
    have h1 : interior K \ {x | update x i 0 ∈ K} = ∅ :=
      (isOpen_interior.sdiff hcl).eq_empty_of_measure_zero
        (measure_mono_null (sdiff_subset_sdiff_left interior_subset) hN)
    calc K ⊆ closure (interior K) := by
          rw [hK.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure
      _ ⊆ _ := closure_minimal (sdiff_eq_empty.1 h1) hcl
  refine Subset.antisymm ?_ fun x hx => ⟨h0 x hx, 0, hsub hx, by simpa using hx⟩
  rintro x ⟨hx, t, ht, ht'⟩
  have h1 : (0 : ℝ) ∈ coordFiber i K x := by simpa [mem_coordFiber] using hsub ht
  have ht0 : 0 ≤ t := by simpa using h0 _ ht
  have h2 : x i ∈ coordFiber i K x :=
    (convex_coordFiber hK).ordConnected.out h1 ht' ⟨hx, by linarith⟩
  simpa [mem_coordFiber] using h2

end TopComb.GeometryOfNumbers
