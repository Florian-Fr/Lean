import SphericalRips.RipsLift
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Pentagon threshold: a local maximum of the smallest inner product carries a stress

Proof of Theorem `thm:pent` of the manuscript (`SphericalRips.tex`): "Taking the convex
hull of the gradients of the tight inner products on the product of spheres, a separating
tangent direction would increase all of them.  Hence zero lies in that convex hull, which gives
an equilibrium stress supported on the tight pairs.  This is the stress of (MW2)."

`exists_stress_of_localMax`: if the smallest pairwise inner product of a configuration `x` of
unit vectors equals `c < 0` and no nearby configuration of unit vectors has all pairwise inner
products above `c`, then `x` carries a nonzero equilibrium stress at the closed bound `-c`
(`IsStress x (-c) w`).  This is proved directly (separation in the finite
dimensional space of tangent fields and a normalized straight-line perturbation); it does not
use the Mémoli–Wang criterion.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized straight-line perturbation. -/
def perturb (x u : ι → Eu d) (t : ℝ) (k : ι) : Eu d :=
  ‖x k + t • u k‖⁻¹ • (x k + t • u k)

theorem norm_add_tangent_sq {x u : Eu d} (hx : ‖x‖ = 1) (hu : ⟪u, x⟫ = 0) (t : ℝ) :
    ‖x + t • u‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, hx, norm_smul, real_inner_smul_right, real_inner_comm, hu,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

theorem one_le_norm_add_tangent {x u : Eu d} (hx : ‖x‖ = 1) (hu : ⟪u, x⟫ = 0) (t : ℝ) :
    1 ≤ ‖x + t • u‖ := by
  have h := norm_add_tangent_sq hx hu t
  have h1 : 1 ≤ ‖x + t • u‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg (t * ‖u‖)]
  nlinarith [norm_nonneg (x + t • u)]

theorem perturb_unit {x u : ι → Eu d} (hx : IsUnit x) (hu : ∀ k, ⟪u k, x k⟫ = 0) (t : ℝ) :
    IsUnit (perturb x u t) := by
  intro k
  have h := one_le_norm_add_tangent (hx k) (hu k) t
  rw [perturb, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

theorem perturb_zero {x u : ι → Eu d} (hx : IsUnit x) : perturb x u 0 = x := by
  funext k; simp [perturb, hx k]

theorem continuous_perturb {x u : ι → Eu d} (hx : IsUnit x) (hu : ∀ k, ⟪u k, x k⟫ = 0) :
    Continuous (perturb x u) := by
  refine continuous_pi fun k => ?_
  have h1 : Continuous fun t : ℝ => x k + t • u k := continuous_const.add
    (continuous_id.smul continuous_const)
  exact (h1.norm.inv₀ fun t => by
    have := one_le_norm_add_tangent (hx k) (hu k) t; linarith).smul h1

theorem inner_perturb {x u : ι → Eu d} (i j : ι) (t : ℝ) :
    ⟪perturb x u t i, perturb x u t j⟫ = (‖x i + t • u i‖⁻¹ * ‖x j + t • u j‖⁻¹) *
      (⟪x i, x j⟫ + t * (⟪x i, u j⟫ + ⟪u i, x j⟫) + t ^ 2 * ⟪u i, u j⟫) := by
  simp only [perturb, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right]
  ring

/-- **Local maxima of the smallest inner product are stressed** (the KKT step in the proof of
Theorem `thm:pent`). -/
theorem exists_stress_of_localMax (x : ι → Eu d) (hx : IsUnit x) {c : ℝ} (hc : c < 0)
    (hmin : ∀ i j, i ≠ j → c ≤ ⟪x i, x j⟫)
    (hloc : ∀ᶠ y in 𝓝 x, IsUnit y → ∃ i j, i ≠ j ∧ ⟪y i, y j⟫ ≤ c) :
    ∃ w, IsStress x (-c) w ∧ w ≠ 0 := by
  set T : Finset (ι × ι) := univ.filter fun e => e.1 ≠ e.2 ∧ ⟪x e.1, x e.2⟫ = c with hT
  set G : ι × ι → ι → Eu d := fun e =>
    Pi.single e.1 (x e.2 - c • x e.1) + Pi.single e.2 (x e.1 - c • x e.2) with hG
  set Δ : Set (ι × ι → ℝ) := {l | (∀ e, 0 ≤ l e) ∧ (∀ e ∉ T, l e = 0) ∧ ∑ e, l e = 1} with hΔ
  let Lmap : (ι × ι → ℝ) →L[ℝ] (ι → Eu d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun l => ∑ e, l e • G e
        map_add' := fun l l' => by simp [add_smul, sum_add_distrib]
        map_smul' := fun r l => by simp [smul_sum, mul_smul] }
  have hLmap : ∀ l, Lmap l = ∑ e, l e • G e := fun l => rfl
  set C := Lmap '' Δ with hC
  have hΔc : IsCompact Δ := by
    have hcl : IsClosed Δ := by
      show IsClosed ({l : ι × ι → ℝ | ∀ e, 0 ≤ l e} ∩
        ({l | ∀ e ∉ T, l e = 0} ∩ {l | ∑ e, l e = 1}))
      refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun e => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply e) continuous_const
      · exact isClosed_eq (continuous_finsetSum (f := fun e (l : ι × ι → ℝ) => l e) univ
          fun e _ => continuous_apply e) continuous_const
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hcl fun l hl e _ => ⟨hl.1 e, ?_⟩
    rw [← hl.2.2]; exact single_le_sum (fun e' _ => hl.1 e') (mem_univ e)
  have hΔv : Convex ℝ Δ := by
    intro l hl l' hl' s t hs ht hst
    refine ⟨fun e => ?_, fun e he => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (hl.1 e)) (mul_nonneg ht (hl'.1 e))
    · simp [hl.2.1 e he, hl'.2.1 e he]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        hl.2.2, hl'.2.2, mul_one, hst]
  by_cases h0 : (0 : ι → Eu d) ∈ C
  · -- zero is a convex combination of the gradients: an equilibrium stress
    obtain ⟨l, hl, hl0⟩ := h0
    rw [hLmap] at hl0
    refine ⟨fun i j => l (i, j) + l (j, i), ⟨fun i j => by ring, fun i j =>
      add_nonneg (hl.1 _) (hl.1 _), fun i j hw => ?_, fun k => ?_⟩, ?_⟩
    · by_cases h1 : (i, j) ∈ T
      · simp only [hT, mem_filter, mem_univ, true_and] at h1; exact ⟨h1.1, by rw [h1.2]; ring⟩
      · have h2 : (j, i) ∈ T := by
          by_contra h2; apply hw; show l (i, j) + l (j, i) = 0
          rw [hl.2.1 _ h1, hl.2.1 _ h2]; ring
        simp only [hT, mem_filter, mem_univ, true_and] at h2
        exact ⟨h2.1.symm, by rw [real_inner_comm, h2.2]; ring⟩
    · have hGk : ∀ e : ι × ι, G e k = (if e.1 = k then x e.2 - c • x e.1 else 0) +
          (if e.2 = k then x e.1 - c • x e.2 else 0) := by
        intro e; simp only [hG, Pi.add_apply, Pi.single_apply, eq_comm]
      have e := congrFun hl0 k
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hGk, smul_add,
        sum_add_distrib] at e
      have e1 : ∑ e : ι × ι, l e • (if e.1 = k then x e.2 - c • x e.1 else 0)
          = ∑ j, l (k, j) • (x j - c • x k) := by
        rw [Fintype.sum_prod_type, sum_eq_single k (fun i _ hik => by simp [hik]) (by simp)]
        simp
      have e2 : ∑ e : ι × ι, l e • (if e.2 = k then x e.1 - c • x e.2 else 0)
          = ∑ i, l (i, k) • (x i - c • x k) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single k (fun j _ hjk => by simp [hjk]) (by simp)]; simp
      rw [e1, e2, ← sum_add_distrib] at e
      show ∑ j, (l (k, j) + l (j, k)) • x j = (- -c * ∑ j, (l (k, j) + l (j, k))) • x k
      have h3 : ∑ j, (l (k, j) + l (j, k)) • x j - (- -c * ∑ j, (l (k, j) + l (j, k))) • x k
          = ∑ j, (l (k, j) • (x j - c • x k) + l (j, k) • (x j - c • x k)) := by
        rw [mul_sum, sum_smul, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by module
      rw [e] at h3; exact sub_eq_zero.mp h3
    · intro hw0
      have h := congrArg (fun w : ι → ι → ℝ => ∑ i, ∑ j, w i j) hw0
      simp only [Pi.zero_apply, sum_const_zero, sum_add_distrib] at h
      have h1 : ∑ i, ∑ j, l (i, j) = 1 := by
        rw [← hl.2.2, ← Fintype.sum_prod_type' (f := fun i j => l (i, j))]
      have h2 : ∑ i, ∑ j, l (j, i) = 1 := by rw [sum_comm]; exact h1
      rw [h1, h2] at h; norm_num at h
  · -- a separating tangent direction increases all tight inner products
    exfalso
    have hCc : IsCompact C := hΔc.image Lmap.continuous
    have hCv : Convex ℝ C := hΔv.linear_image Lmap.toLinearMap
    obtain ⟨f, s₁, s₂, hf1, hs12, hf2⟩ := geometric_hahn_banach_compact_closed hCv hCc
      (convex_singleton 0) isClosed_singleton (Set.disjoint_singleton_right.mpr h0)
    have hf0 := hf2 0 rfl
    rw [map_zero] at hf0
    have hGe : ∀ e ∈ T, f (G e) < 0 := by
      intro e he
      have : G e ∈ C := ⟨Pi.single e 1, ⟨fun e' => by
        by_cases h : e' = e <;> simp [h], fun e' he' => by
        have : e' ≠ e := fun h => he' (h ▸ he)
        simp [this], by simp⟩, by
        rw [hLmap]; simp [Pi.single_apply, ite_smul]⟩
      linarith [hf1 _ this]
    set v : ι → Eu d := fun k =>
      (InnerProductSpace.toDual ℝ (Eu d)).symm (-(f.comp (ContinuousLinearMap.single ℝ
        (fun _ : ι => Eu d) k))) with hv
    have hvrep : ∀ k z, ⟪v k, z⟫ = -f (Pi.single k z) := by
      intro k z; simp only [hv, InnerProductSpace.toDual_symm_apply]; rfl
    set u : ι → Eu d := fun k => v k - ⟪v k, x k⟫ • x k with hu
    have hutan : ∀ k, ⟪u k, x k⟫ = 0 := by
      intro k; simp only [hu, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hx k]; ring
    have hβ : ∀ e ∈ T, 0 < ⟪x e.1, u e.2⟫ + ⟪u e.1, x e.2⟫ := by
      intro e he
      have h1 := hGe e he
      have he' := he
      simp only [hT, mem_filter, mem_univ, true_and] at he'
      have : f (G e) = -(⟪v e.1, x e.2 - c • x e.1⟫ + ⟪v e.2, x e.1 - c • x e.2⟫) := by
        rw [hvrep, hvrep, hG]; simp only [map_add]; ring
      rw [this] at h1
      have e2 : ⟪x e.1, u e.2⟫ + ⟪u e.1, x e.2⟫
          = ⟪v e.1, x e.2 - c • x e.1⟫ + ⟪v e.2, x e.1 - c • x e.2⟫ := by
        simp only [hu, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right]
        rw [he'.2, real_inner_comm (v e.2) (x e.1)]; ring
      rw [e2]; linarith
    -- every pair ends up strictly above `c`
    have hpair : ∀ e : ι × ι, e.1 ≠ e.2 →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), c < ⟪perturb x u t e.1, perturb x u t e.2⟫ := by
      intro e hne
      by_cases heT : e ∈ T
      · have hb := hβ e heT
        have he' := heT
        simp only [hT, mem_filter, mem_univ, true_and] at he'
        set β := ⟪x e.1, u e.2⟫ + ⟪u e.1, x e.2⟫
        set γ := ⟪u e.1, u e.2⟫
        have hlin : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < β + t * γ := by
          have hc' : Continuous fun t : ℝ => β + t * γ := by fun_prop
          exact hc'.continuousAt.eventually (lt_mem_nhds (by simpa using hb))
        filter_upwards [nhdsWithin_le_nhds hlin, self_mem_nhdsWithin] with t ht htp
        have htp' : (0 : ℝ) < t := htp
        rw [inner_perturb, he'.2]
        have n1 := one_le_norm_add_tangent (hx e.1) (hutan e.1) t
        have n2 := one_le_norm_add_tangent (hx e.2) (hutan e.2) t
        set N := ‖x e.1 + t • u e.1‖ * ‖x e.2 + t • u e.2‖
        have hN : 1 ≤ N := by nlinarith
        have hpos : 0 < t * (β + t * γ) := mul_pos htp' ht
        rw [← mul_inv, inv_mul_eq_div, lt_div_iff₀ (by linarith)]
        nlinarith
      · have hgt : c < ⟪x e.1, x e.2⟫ := by
          refine lt_of_le_of_ne (hmin _ _ hne) (fun h => heT ?_)
          simp only [hT, mem_filter, mem_univ, true_and]; exact ⟨hne, h.symm⟩
        have hcont : Continuous fun t => ⟪perturb x u t e.1, perturb x u t e.2⟫ :=
          (((continuous_apply e.1).comp (continuous_perturb hx hutan)).inner
            ((continuous_apply e.2).comp (continuous_perturb hx hutan)))
        have := hcont.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by
          simpa [perturb_zero hx] using hgt))
        exact nhdsWithin_le_nhds this
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e : ι × ι, e.1 ≠ e.2 →
        c < ⟪perturb x u t e.1, perturb x u t e.2⟫ := by
      rw [eventually_all]; intro e
      by_cases hne : e.1 ≠ e.2
      · filter_upwards [hpair e hne] with t ht _ using ht
      · exact Eventually.of_forall fun _ h => absurd h hne
    have hloc' : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (perturb x u t) →
        ∃ i j, i ≠ j ∧ ⟪perturb x u t i, perturb x u t j⟫ ≤ c := by
      have h1 : Tendsto (perturb x u) (𝓝 0) (𝓝 x) := by
        have := (continuous_perturb hx hutan).tendsto 0
        rwa [perturb_zero hx] at this
      exact nhdsWithin_le_nhds (h1.eventually hloc)
    obtain ⟨t, ht1, ht2⟩ := (hall.and hloc').exists
    obtain ⟨i, j, hij, hle⟩ := ht2 (perturb_unit hx hutan t)
    have := ht1 (i, j) hij
    linarith

end SphericalRips
