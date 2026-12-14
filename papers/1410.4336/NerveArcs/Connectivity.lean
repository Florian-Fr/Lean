module

public import NerveArcs.CircularGraph
public import TopComb.Nerve.Circular.HomotopyType
public import TopComb.Index.Conn
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Connectivity of circular-arc nerves and circular complete graphs

The sphere and bouquet classification gives the exact connectivity, including the
disconnected zero-dimensional case. These formulas yield Corollary 4.2 of
arXiv:1410.4336 for the chromatic number of a circular complete graph.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AbstractSimplicialComplex
open TopComb TopComb.Nerve TopComb.Nerve.Circular
open scoped ContinuousMap

namespace NerveArcs

/-- A sphere is not connected in its own dimension. -/
theorem not_isNConnected_sphere (d : ℕ) : ¬ IsNConnected d (Examples.Sphere d) := by
  cases d with
  | zero => exact TopologicalSpace.not_isNConnected_zero_sphere_zero
  | succ d => exact TopologicalSpace.not_isNConnected_succ_sphere d

/-- The exact connectivity of `S^d`, also for `d = 0`. -/
theorem conn_sphere (d : ℕ) : conn (Examples.Sphere d) = ((d : ℤ) - 1 : ℤ) := by
  rw [conn_eq_iff]
  constructor
  · cases d with
    | zero => exact connGE_neg_one_iff.mpr (sphere_nonempty 0)
    | succ d =>
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        (connGE_natCast_iff.mpr (TopologicalSpace.isNConnected_sphere d))
  · intro h
    have hc : ConnGE (Examples.Sphere d) (d : ℤ) := by simpa using h
    exact not_isNConnected_sphere d (connGE_natCast_iff.mp hc)

/-- A nonempty bouquet of `d`-spheres is not `d`-connected, because its reduced
degree-`d` rational homology has positive dimension. -/
theorem not_isNConnected_sphereBouquet {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ¬ IsNConnected d (TopCat.sphereBouquet m d) := by
  intro h
  have hz : Limits.IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) d).obj
        (TopCat.sphereBouquet m d)) := by
    cases d with
    | zero =>
      let : PathConnectedSpace (TopCat.sphereBouquet m 0) :=
        isNConnected_zero_iff_pathConnectedSpace.mp h
      exact TauCeti.isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of ℚ ℚ) _
    | succ d =>
      exact (h.isZero_singularHomology ℚ (by omega) le_rfl).of_iso
        ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) d).app _)
  let : Subsingleton
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) d).obj
        (TopCat.sphereBouquet m d)) := ModuleCat.isZero_iff_subsingleton.mp hz
  have hr : Module.finrank ℚ
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) d).obj
        (TopCat.sphereBouquet m d)) = m := by
    simpa only [ite_true] using
      TopCat.finrank_reducedSingularHomology_sphereBouquet ℚ m d d
  have hzrank : Module.finrank ℚ
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) d).obj
        (TopCat.sphereBouquet m d)) = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- The exact connectivity of a nonempty bouquet of `d`-spheres. -/
theorem conn_sphereBouquet {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    conn (TopCat.sphereBouquet m d) = ((d : ℤ) - 1 : ℤ) := by
  rw [conn_eq_iff]
  constructor
  · cases d with
    | zero => exact connGE_neg_one_iff.mpr inferInstance
    | succ d =>
      have h := TopCat.isNConnected_sphereBouquet m (by omega : 1 ≤ d + 1)
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] using (connGE_natCast_iff.mpr h)
  · intro h
    have hc : ConnGE (TopCat.sphereBouquet m d) (d : ℤ) := by simpa using h
    exact not_isNConnected_sphereBouquet hm d (connGE_natCast_iff.mp hc)

/-- The odd-sphere regime of Theorem 3.6 gives exact connectivity. -/
theorem conn_nerve_odd {n k : ℕ} [NeZero n] (l : ℕ)
    (h₁ : l * n < k * (l + 1)) (h₂ : k * (l + 2) < (l + 1) * n) :
    conn (Poly (nervePre n k)) = (2 * (l : ℤ) : ℤ) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_nerveComplex_odd l h₁ h₂
  rw [conn_congr ((realizationHomeomorph (nerveComplex n k)).symm.toHomotopyEquiv.trans e),
    conn_sphere]
  norm_num

/-- The nontrivial even-bouquet regime of Theorem 3.6 gives exact connectivity. -/
theorem conn_nerve_even {n k : ℕ} [NeZero n] (l : ℕ)
    (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) :
    conn (Poly (nervePre n k)) = (2 * (l : ℤ) - 1 : ℤ) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_nerveComplex_even l h
  rw [conn_congr ((realizationHomeomorph (nerveComplex n k)).symm.toHomotopyEquiv.trans e),
    conn_sphereBouquet (by omega : 1 ≤ n - k - 1)]
  norm_num

/-- Exact connectivity of the neighborhood complex, expressed by Euclidean division.
This is the computation in the proof of Corollary 4.2 of arXiv:1410.4336. -/
theorem conn_neighborhood_circularComplete {n d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    conn (Poly (neighborhoodPre (circularComplete n d))) =
      if n % (2 * d) = 0 then (2 * ((n / (2 * d) : ℕ) : ℤ) - 3 : ℤ)
      else (2 * ((n / (2 * d) : ℕ) : ℤ) - 2 : ℤ) := by
  let : NeZero n := ⟨by omega⟩
  rw [neighborhoodPre_circularComplete hd hn]
  have hq : 1 ≤ n / (2 * d) := Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa)
  have hdiv := Nat.mod_add_div n (2 * d)
  have hmod := Nat.mod_lt n (by omega : 0 < 2 * d)
  have hsub : n - 2 * d + 2 * d = n := Nat.sub_add_cancel hn
  have hql : n / (2 * d) - 1 + 1 = n / (2 * d) := by omega
  by_cases hr : n % (2 * d) = 0
  · rw [ite_eq_left hr]
    have he : (n - 2 * d) * (n / (2 * d) - 1 + 1) = (n / (2 * d) - 1) * n := by
      rw [hql]
      nlinarith
    rw [conn_nerve_even (n / (2 * d) - 1) he (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hr]
    have hrpos : 0 < n % (2 * d) := by omega
    have h₁ : (n / (2 * d) - 1) * n < (n - 2 * d) * (n / (2 * d) - 1 + 1) := by
      rw [hql]
      nlinarith
    have h₂ : (n - 2 * d) * (n / (2 * d) - 1 + 2) <
        (n / (2 * d) - 1 + 1) * n := by
      rw [hql]
      nlinarith
    rw [conn_nerve_odd (n / (2 * d) - 1) h₁ h₂]
    congr 1
    omega

/-- The chromatic number in the same remainder coordinates as the connectivity formula. -/
theorem chromaticNumber_toNat_cases {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    (circularComplete n d).chromaticNumber.toNat =
      if n % (2 * d) = 0 then 2 * (n / (2 * d))
      else if n % (2 * d) ≤ d then 2 * (n / (2 * d)) + 1
      else 2 * (n / (2 * d)) + 2 := by
  rw [chromaticNumber_circularComplete hd hn, ENat.toNat_natCast]
  have hdiv := Nat.mod_add_div n (2 * d)
  have hmod := Nat.mod_lt n (by omega : 0 < 2 * d)
  have hpred : n + d - 1 + 1 = n + d := by omega
  split_ifs with hz hle
  · apply Nat.div_eq_of_lt_le <;> nlinarith
  · have hzpos : 0 < n % (2 * d) := by omega
    apply Nat.div_eq_of_lt_le <;> nlinarith
  · have hgt : d < n % (2 * d) := by omega
    apply Nat.div_eq_of_lt_le <;> nlinarith

/-- The fractional part in Corollary 4.2 is at most one half precisely in the
lower half of the remainder interval. -/
theorem fract_ratio_le_half_iff {n d : ℕ} (hd : 1 ≤ d) :
    Int.fract ((n : ℝ) / (2 * d)) ≤ 1 / 2 ↔ n % (2 * d) ≤ d := by
  have hden : (0 : ℝ) < 2 * d := by positivity
  have hf : Int.fract ((n : ℝ) / (2 * d)) = (n % (2 * d) : ℕ) / (2 * (d : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Int.fract_div_natCast_eq_div_natCast_mod (m := n) (n := 2 * d) (k := ℝ))
  rw [hf, div_le_iff₀ hden]
  have he : (1 / 2 : ℝ) * (2 * d) = d := by ring
  rw [he]
  exact Nat.cast_le

/-- **Corollary 4.2 of arXiv:1410.4336.** The chromatic number is three more than
the neighborhood complex's connectivity in the lower half of the fractional-part
interval, and four more in the upper half. Finiteness of the graph's
chromatic number is recorded by `chromaticNumber_circularComplete_ne_top`. -/
theorem corollary_4_2_ite {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    ((circularComplete n d).chromaticNumber.toNat : WithTop ℤ) =
      if Int.fract ((n : ℝ) / (2 * d)) ≤ 1 / 2 then
        conn (Poly (neighborhoodPre (circularComplete n d))) + 3
      else conn (Poly (neighborhoodPre (circularComplete n d))) + 4 := by
  rw [chromaticNumber_toNat_cases hd hn, conn_neighborhood_circularComplete hd hn]
  by_cases hz : n % (2 * d) = 0
  · have hf := (fract_ratio_le_half_iff (n := n) hd).mpr (by omega)
    simp only [ite_eq_left hz, ite_eq_left hf]
    apply congrArg (fun z : ℤ => (z : WithTop ℤ))
    push_cast
    omega
  · by_cases hle : n % (2 * d) ≤ d
    · have hf := (fract_ratio_le_half_iff (n := n) hd).mpr hle
      simp only [ite_eq_right hz, ite_eq_left hle, ite_eq_left hf]
      apply congrArg (fun z : ℤ => (z : WithTop ℤ))
      push_cast
      omega
    · have hf : ¬ Int.fract ((n : ℝ) / (2 * d)) ≤ 1 / 2 :=
        mt (fract_ratio_le_half_iff (n := n) hd).mp hle
      simp only [ite_eq_right hz, ite_eq_right hle, ite_eq_right hf]
      apply congrArg (fun z : ℤ => (z : WithTop ℤ))
      push_cast
      omega

/-- **Corollary 4.2 of arXiv:1410.4336**, in the paper's two-case form. The first conjunct
says that the chromatic number is finite, so `toNat` is the chromatic number itself. -/
theorem corollary_4_2 {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    (circularComplete n d).chromaticNumber ≠ ⊤ ∧
    (Int.fract ((n : ℝ) / (2 * d)) ≤ 1 / 2 →
      ((circularComplete n d).chromaticNumber.toNat : WithTop ℤ) =
        conn (Poly (neighborhoodPre (circularComplete n d))) + 3) ∧
    (1 / 2 < Int.fract ((n : ℝ) / (2 * d)) →
      ((circularComplete n d).chromaticNumber.toNat : WithTop ℤ) =
        conn (Poly (neighborhoodPre (circularComplete n d))) + 4) := by
  refine ⟨chromaticNumber_circularComplete_ne_top hd hn, ?_, ?_⟩
  · intro h
    simpa only [ite_eq_left h] using corollary_4_2_ite hd hn
  · intro h
    simpa only [ite_eq_right (not_le.mpr h)] using corollary_4_2_ite hd hn

end NerveArcs
