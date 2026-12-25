module

public import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Reduction of the Brouwer degree to a subspace

Let `g` be a map from the closure of a bounded open set `W` in a finite-dimensional space `E` to a
linear subspace `Q`, without fixed points on the frontier of `W`. The degree of `x ↦ x - g x` on
`W` is the degree of its restriction to `W ∩ Q` as a map of `Q`
(`TopComb.LeraySchauder.brouwerDegree_id_sub_linearIsometry`, stated for a linear isometry
`ι : Q → E` in place of an inclusion). This is the property of the Brouwer degree
that makes the Leray–Schauder degree independent of the finite-dimensional approximation.

Both sides are computed for a smooth approximation of `g` with a regular value. The zeros are the
same, and the derivatives `1 - ι A` and `1 - A ι` have equal determinants.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti MeasureTheory
open scoped ContDiff Topology

namespace TopComb.LeraySchauder

/-- The Weinstein–Aronszajn identity for linear maps between two finite-dimensional spaces. -/
theorem linearMap_det_one_sub_comp_comm {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (B : F →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.id - B ∘ₗ A) = LinearMap.det (LinearMap.id - A ∘ₗ B) := by
  classical
  let b := finBasis ℝ E
  let c := finBasis ℝ F
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, map_sub, map_sub,
    LinearMap.toMatrix_comp b c b, LinearMap.toMatrix_comp c b c, LinearMap.toMatrix_id,
    LinearMap.toMatrix_id, Matrix.det_one_sub_mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The preimage of a bounded set under a linear isometry is bounded. -/
theorem isBounded_preimage_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : F →ₗᵢ[ℝ] E) {W : Set E} (hW : Bornology.IsBounded W) : Bornology.IsBounded (ι ⁻¹' W) :=
  ι.isometry.antilipschitzWith.isBounded_preimage hW

/-- A continuous map on a compact set without zeros is bounded away from zero. -/
theorem exists_pos_forall_le_norm {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {f : X → F} (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, f x ≠ 0) :
    ∃ m > 0, ∀ x ∈ K, m ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne hf.norm
    exact ⟨‖f x‖, norm_pos_iff.2 (h0 x hx), fun y hy => hm hy⟩

variable [FiniteDimensional ℝ E]

/-- A smooth self-map of a finite-dimensional space has arbitrarily small regular values. -/
theorem exists_norm_lt_forall_det_ne_zero {f : E → E} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : E, ‖c‖ < ε ∧ ∀ x, f x = c → (fderiv ℝ f x).det ≠ 0 := by
  borelize E
  let μ : Measure E := (finBasis ℝ E).addHaar
  have h0 : μ (f '' {x | (fderiv ℝ f x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x _ => (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) fun _ hx => hx
  have hb : 0 < μ (ball (0 : E) ε) := measure_ball_pos μ _ hε
  obtain ⟨c, hc, hn⟩ : ∃ c ∈ ball (0 : E) ε, c ∉ f '' {x | (fderiv ℝ f x).det = 0} := by
    by_contra! h
    exact hb.ne' (measure_mono_null h h0)
  exact ⟨c, by simpa using hc, fun x hx hd => hn ⟨x, hd, hx⟩⟩

/-- **Reduction to a subspace.** Let `ι : Q → E` be a linear isometry, for example the inclusion
of a subspace. If `g` maps the closure of the bounded open set `W` to `Q` and `ι ∘ g` has no fixed
point on the frontier of `W`, the degree of `x ↦ x - ι (g x)` on `W` at `0` equals the degree of
`q ↦ q - g (ι q)` on the preimage of `W`. -/
theorem brouwerDegree_id_sub_linearIsometry {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (ι : Q →ₗᵢ[ℝ] E) {W : Set E} (hW : IsOpen W)
    (hb : Bornology.IsBounded W) {g : E → Q} (hg : ContinuousOn g (closure W))
    (h0 : ∀ x ∈ frontier W, x ≠ ι (g x)) :
    brouwerDegree (fun x => x - ι (g x)) W 0 =
      brouwerDegree (fun q : Q => q - g (ι q)) (ι ⁻¹' W) 0 := by
  -- Extend `g` continuously to the whole space.
  obtain ⟨g', hg'⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨(closure W).domRestrict g, hg.domRestrict⟩
  have hgg (x : E) (hx : x ∈ closure W) : g' x = g x := congrArg (· ⟨x, hx⟩) hg'
  have hWQ : IsOpen (ι ⁻¹' W) := hW.preimage ι.continuous
  have hbQ := isBounded_preimage_linearIsometry ι hb
  -- The field is bounded away from zero on the frontier.
  obtain ⟨m, hm, hmle⟩ := exists_pos_forall_le_norm
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    (f := fun x => x - ι (g' x)) (by fun_prop)
    (fun x hx => sub_ne_zero.2 (by rw [hgg x (frontier_subset_closure hx)]; exact h0 x hx))
  -- A smooth approximation, translated by a small regular value.
  obtain ⟨h, hh, hd, -⟩ := g'.continuous.exists_contDiff_approx (⊤ : ℕ∞)
    (continuous_const (y := m / 2)) (fun _ => half_pos hm)
  have hhQ : ContDiff ℝ ∞ (fun q : Q => q - h (ι q)) :=
    contDiff_id.sub (hh.comp ι.contDiff)
  obtain ⟨c, hc, hreg⟩ := exists_norm_lt_forall_det_ne_zero hhQ (half_pos hm)
  let k : E → Q := fun x => h x + c
  have hk : ContDiff ℝ ∞ k := hh.add contDiff_const
  have hkg (x : E) : ‖k x - g' x‖ < m := by
    have h1 : ‖h x - g' x‖ < m / 2 := by simpa [dist_eq_norm] using hd x
    calc ‖k x - g' x‖ = ‖(h x - g' x) + c‖ := by congr 1; simp only [k]; abel
      _ < m := (norm_add_le _ _).trans_lt (by linarith)
  -- Both degrees are those of `k`.
  have e1 : brouwerDegree (fun x => x - ι (g x)) W 0 =
      brouwerDegree (fun x => x - ι (k x)) W 0 := by
    rw [brouwerDegree_congr_on (g := fun x => x - ι (g' x))
      fun x hx => by simp only [hgg x (subset_closure hx)]]
    refine brouwerDegree_eq_of_norm_sub_lt hW hb (by fun_prop)
      (continuous_id.sub (ι.continuous.comp hk.continuous)).continuousOn fun x hx => ?_
    rw [sub_zero]
    refine lt_of_lt_of_le ?_ (hmle x hx)
    rw [sub_sub_sub_cancel_left, norm_sub_rev, ← map_sub, ι.norm_map]
    exact hkg _
  have e2 : brouwerDegree (fun q : Q => q - g (ι q)) (ι ⁻¹' W) 0 =
      brouwerDegree (fun q : Q => q - k (ι q)) (ι ⁻¹' W) 0 := by
    rw [brouwerDegree_congr_on (g := fun q : Q => q - g' (ι q))
      fun x hx => by simp only [hgg (ι x) (subset_closure hx)]]
    refine brouwerDegree_eq_of_norm_sub_lt hWQ hbQ (by fun_prop)
      (continuous_id.sub (hk.continuous.comp ι.continuous)).continuousOn fun x hx => ?_
    rw [sub_zero]
    have h1 := hmle (ι x) (ι.continuous.frontier_preimage_subset W hx)
    rw [← map_sub, ι.norm_map] at h1
    refine lt_of_lt_of_le ?_ h1
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hkg _
  rw [e1, e2]
  -- Derivatives.
  have hD (x : E) : HasFDerivAt k (fderiv ℝ k x) x := (hk.differentiable (by simp) x).hasFDerivAt
  have hF (x : E) : HasFDerivAt (fun x => x - ι (k x))
      (ContinuousLinearMap.id ℝ E - ι.toContinuousLinearMap ∘L fderiv ℝ k x) x :=
    (hasFDerivAt_id x).sub (ι.toContinuousLinearMap.hasFDerivAt.comp x (hD x))
  have hf (q : Q) : HasFDerivAt (fun q : Q => q - k (ι q))
      (ContinuousLinearMap.id ℝ Q - fderiv ℝ k (ι q) ∘L ι.toContinuousLinearMap) q :=
    (hasFDerivAt_id q).sub ((hD (ι q)).comp q ι.toContinuousLinearMap.hasFDerivAt)
  have hdet (q : Q) :
      (ContinuousLinearMap.id ℝ E - ι.toContinuousLinearMap ∘L fderiv ℝ k (ι q)).det =
        (ContinuousLinearMap.id ℝ Q - fderiv ℝ k (ι q) ∘L ι.toContinuousLinearMap).det :=
    linearMap_det_one_sub_comp_comm (fderiv ℝ k (ι q) : E →ₗ[ℝ] Q) ι.toLinearMap
  have hdetne (q : Q) (hq : q - k (ι q) = 0) :
      (ContinuousLinearMap.id ℝ Q - fderiv ℝ k (ι q) ∘L ι.toContinuousLinearMap).det ≠ 0 := by
    have h1 : q - h (ι q) = c := by
      rw [← sub_eq_zero, ← hq]; simp only [k]; abel
    have h2 := hreg q h1
    have h3 : HasFDerivAt (fun q : Q => q - h (ι q))
        (ContinuousLinearMap.id ℝ Q - fderiv ℝ k (ι q) ∘L ι.toContinuousLinearMap) q := by
      convert (hf q).add_const c using 1
      funext y; simp only [k]; abel
    rwa [h3.fderiv] at h2
  have hne (x : E) (hx : x ∈ frontier W) : x - ι (k x) ≠ 0 := fun h => by
    have h1 := hmle x hx
    have h2 : x - ι (g' x) = ι (k x - g' x) := by
      rw [map_sub, ← sub_eq_zero.1 h]
    rw [h2, ι.norm_map] at h1
    exact (hkg x).not_ge h1
  have hzero (x : E) (hx : x - ι (k x) = 0) : ι (k x) = x := (sub_eq_zero.1 hx).symm
  rw [brouwerDegree_eq_sum_sign_det (f := fun x => x - ι (k x)) hW hb
      (continuous_id.sub (ι.continuous.comp hk.continuous)).continuousOn
      (by rintro ⟨x, hx, h⟩; exact hne x hx h) (fun x _ _ => hF x)
      (fun x _ hx => by
        have h1 := hdet (k x)
        rw [hzero x hx] at h1
        rw [h1]
        have h2 := hdetne (k x) (by rw [hzero x hx, sub_self])
        rwa [hzero x hx] at h2),
    brouwerDegree_eq_sum_sign_det (f := fun q : Q => q - k (ι q)) hWQ hbQ
      (continuous_id.sub (hk.continuous.comp ι.continuous)).continuousOn
      (by
        rintro ⟨x, hx, h⟩
        exact hne (ι x) (ι.continuous.frontier_preimage_subset W hx) (by simpa using congrArg ι h))
      (fun x _ _ => hf x) (fun x _ hx => hdetne x hx)]
  refine Finset.sum_bij' (fun x _ => k x) (fun q _ => ι q) (fun x hx => ?_) (fun q hq => ?_)
    (fun x hx => ?_) (fun q hq => ?_) (fun x hx => ?_)
  · simp only [Finite.mem_toFinset, mem_ofPred_eq] at hx ⊢
    have h := hzero x hx.2
    exact ⟨by rw [mem_preimage, h]; exact hx.1, by rw [h, sub_self]⟩
  · simp only [Finite.mem_toFinset, mem_ofPred_eq] at hq ⊢
    exact ⟨hq.1, by simpa using congrArg ι hq.2⟩
  · simp only [Finite.mem_toFinset, mem_ofPred_eq] at hx
    exact hzero x hx.2
  · simp only [Finite.mem_toFinset, mem_ofPred_eq] at hq
    exact (sub_eq_zero.1 hq.2).symm
  · simp only [Finite.mem_toFinset, mem_ofPred_eq] at hx
    have h := hzero x hx.2
    have h1 := hdet (k x)
    rw [h] at h1
    rw [h1, h]

end TopComb.LeraySchauder
