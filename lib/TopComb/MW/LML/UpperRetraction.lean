module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Pushing the punctured normal fibers out of the cut

In the proof of the relative local model, the moving sheet is a product over a
neighborhood of the origin in the transverse coordinates. Radial expansion there
retracts the punctured moving sheet onto its part outside the open cut. The
homotopy is continuous for nonzero transverse coordinates and fixes the entire
exterior, including its inner boundary.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval ContinuousMap

namespace TopComb.MW.LinearFrame.LML

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V}

/-- Expand each transverse ray until it first leaves the interior of `K`. -/
def cutPush (K : Set V) (t : ℝ) (v : V) : V :=
  (1 - t + t / min 1 (gauge K v)) • v

private theorem cut_scale_pos {t r : ℝ} (ht : t ∈ Icc 0 1) (hr : 0 < r) :
    0 < 1 - t + t / min 1 r := by
  have hm : 0 < min 1 r := lt_min one_pos hr
  have hle : t ≤ t / min 1 r :=
    (le_div_iff₀ hm).2 (by simpa using mul_le_mul_of_nonneg_left (min_le_left 1 r) ht.1)
  linarith

private theorem gauge_pos_of_ne (hK : IsCompact K) (h0 : K ∈ 𝓝 (0 : V))
    {v : V} (hv : v ≠ 0) : 0 < gauge K v :=
  (gauge_pos (absorbent_nhds_zero h0) (NormedSpace.isVonNBounded_of_isBounded ℝ
    hK.isBounded)).2 hv

theorem cutPush_zero (K : Set V) (v : V) : cutPush K 0 v = v := by simp [cutPush]

/-- Boundary points and exterior points remain fixed at every time. -/
theorem cutPush_of_outside (hcv : Convex ℝ K) (h0 : K ∈ 𝓝 (0 : V))
    {v : V} (hv : v ∉ interior K) (t : ℝ) : cutPush K t v = v := by
  have hg : 1 ≤ gauge K v := le_of_not_gt (fun h => hv ((gauge_lt_one_iff_mem_interior hcv h0).1 h))
  simp [cutPush, min_eq_left hg]

theorem cutPush_ne_zero (hK : IsCompact K) (h0 : K ∈ 𝓝 (0 : V))
    {v : V} (hv : v ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 1) : cutPush K t v ≠ 0 :=
  smul_ne_zero (cut_scale_pos ht (gauge_pos_of_ne hK h0 hv)).ne' hv

private theorem gauge_cutPush_of_mem (hK : IsCompact K) (h0 : K ∈ 𝓝 (0 : V))
    {v : V} (hv : v ≠ 0) (hvin : v ∈ K) {t : ℝ} (ht : t ∈ Icc 0 1) :
    gauge K (cutPush K t v) = (1 - t) * gauge K v + t := by
  have hg := gauge_pos_of_ne hK h0 hv
  have hle := gauge_le_one_of_mem hvin
  rw [cutPush, gauge_smul_of_nonneg (cut_scale_pos ht hg).le, smul_eq_mul,
    min_eq_right hle, add_mul, div_mul_cancel₀ _ hg.ne']

/-- A point inside the cut remains in the closed cut until it reaches the frontier. -/
theorem cutPush_mem (hcv : Convex ℝ K) (hK : IsCompact K) (h0 : K ∈ 𝓝 (0 : V))
    {v : V} (hv : v ≠ 0) (hvin : v ∈ K) {t : ℝ} (ht : t ∈ Icc 0 1) : cutPush K t v ∈ K := by
  have hle : gauge K (cutPush K t v) ≤ 1 := by
    rw [gauge_cutPush_of_mem hK h0 hv hvin ht]
    have : (1 - t) * gauge K v ≤ (1 - t) * 1 :=
      mul_le_mul_of_nonneg_left (gauge_le_one_of_mem hvin) (sub_nonneg.2 ht.2)
    linarith
  simpa [hK.isClosed.closure_eq] using (gauge_le_one_iff_mem_closure hcv h0).1 hle

theorem cutPush_one_outside (hcv : Convex ℝ K) (hK : IsCompact K) (h0 : K ∈ 𝓝 (0 : V))
    {v : V} (hv : v ≠ 0) : cutPush K 1 v ∉ interior K := by
  by_cases hi : v ∈ interior K
  · have he := gauge_cutPush_of_mem hK h0 hv (interior_subset hi) (right_mem_Icc.2 zero_le_one)
    intro h
    have := (gauge_lt_one_iff_mem_interior hcv h0).2 h
    linarith
  · rwa [cutPush_of_outside hcv h0 hi]

theorem continuousOn_cutPush (hcv : Convex ℝ K) (hK : IsCompact K) (h0 : K ∈ 𝓝 (0 : V)) :
    ContinuousOn (fun p : ℝ × V => cutPush K p.1 p.2) (univ ×ˢ {v | v ≠ 0}) := by
  have hg := (continuous_gauge hcv h0).comp (continuous_snd : Continuous (Prod.snd : ℝ × V → V))
  have hden : ∀ p ∈ (univ : Set ℝ) ×ˢ {v : V | v ≠ 0}, min 1 (gauge K p.2) ≠ 0 :=
    fun _ hp => (lt_min one_pos (gauge_pos_of_ne hK h0 hp.2)).ne'
  exact (((continuous_const.sub continuous_fst).continuousOn).add
    (continuousOn_fst.div (continuous_const.min hg).continuousOn hden)).smul continuousOn_snd

variable {X : Type*} [TopologicalSpace X]

/-- The exterior and punctured sheet are homotopy equivalent by the inclusion.
Only the fibers meeting the closed cut need the exact-product property. -/
def exteriorHomotopyEquiv (S : Set (X × V)) (K : Set V) (hcv : Convex ℝ K)
    (hK : IsCompact K) (h0 : K ∈ 𝓝 (0 : V))
    (hvert : ∀ x v, (x, v) ∈ S → v ∈ K → ∀ v' ∈ K, (x, v') ∈ S) :
    {p : X × V // p ∈ S ∧ p.2 ∉ interior K} ≃ₕ {p : X × V // p ∈ S ∧ p.2 ≠ 0} := by
  let A : Set (X × V) := {p | p ∈ S ∧ p.2 ∉ interior K}
  let B : Set (X × V) := {p | p ∈ S ∧ p.2 ≠ 0}
  have hAB : A ⊆ B := fun p hp =>
    ⟨hp.1, fun he => hp.2 (he ▸ mem_interior_iff_mem_nhds.2 h0)⟩
  let H : unitInterval × B → X × V := fun p =>
    ((p.2 : X × V).1, cutPush K p.1 (p.2 : X × V).2)
  have hc : Continuous H := by
    have cin : Continuous (fun p : unitInterval × B => ((p.1 : ℝ), (p.2 : X × V).2)) := by fun_prop
    refine (show Continuous (fun p : unitInterval × B => (p.2 : X × V).1) by fun_prop).prodMk ?_
    exact (continuousOn_cutPush hcv hK h0).comp_continuous cin fun p => ⟨mem_univ _, p.2.2.2⟩
  have hB : ∀ p, H p ∈ B := by
    rintro ⟨t, p⟩
    refine ⟨?_, cutPush_ne_zero hK h0 p.2.2 t.2⟩
    by_cases hi : (p : X × V).2 ∈ interior K
    · exact hvert _ _ p.2.1 (interior_subset hi) _ (cutPush_mem hcv hK h0 p.2.2 (interior_subset hi) t.2)
    · simp only [H, cutPush_of_outside hcv h0 hi]; exact p.2.1
  let i : C(A, B) := ContinuousMap.inclusion hAB
  let r : C(B, A) := ⟨fun p => ⟨H (1, p), (hB (1, p)).1, cutPush_one_outside hcv hK h0 p.2.2⟩,
    ((hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  refine ⟨i, r, ?_, ?_⟩
  · have hi : r.comp i = ContinuousMap.id A := ContinuousMap.ext fun p =>
      Subtype.ext (Prod.ext rfl (cutPush_of_outside hcv h0 p.2.2 _))
    rw [hi]
    exact ContinuousMap.Homotopic.refl _
  · exact ⟨ContinuousMap.Homotopy.symm
      { toFun := fun p => ⟨H p, hB p⟩
        continuous_toFun := hc.subtype_mk _
        map_zero_left := fun p => Subtype.ext (Prod.ext rfl (cutPush_zero K _))
        map_one_left := fun _ => rfl }⟩

end TopComb.MW.LinearFrame.LML
