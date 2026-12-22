module

public import TopComb.MetricThickening.Complex
import Mathlib.Analysis.MeanInequalities

/-!
# The p-diameter of a finitely supported probability measure

Adams, Mémoli, Moy and Wang, arXiv:2109.15061, §3.1 and Theorem B.
The p-diameter measures distances between two independent samples.
Minkowski's inequality controls it under any coupling on which the
pairwise distances increase by at most a fixed amount.
-/

@[expose] public section

noncomputable section

namespace TopComb.FiniteProbability

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]

/-- The p-th root of the mean p-th power of the distance between independent samples. -/
def powerDiameter (p : ℝ) (μ : FiniteProbability X) : ℝ :=
  (linearExt (fun x => linearExt (fun y => dist x y ^ p) μ) μ) ^ (1 / p)

theorem powerDiameter_nonneg (p : ℝ) (μ : FiniteProbability X) :
    0 ≤ powerDiameter p μ := by
  unfold powerDiameter
  apply Real.rpow_nonneg
  simp only [linearExt, Finsupp.sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (μ.nonneg j) (Real.rpow_nonneg dist_nonneg p))

/-- The cross terms of a two-point law have total weight `2t(1-t)`. -/
theorem powerDiameter_two_atoms {p : ℝ} (hp : 1 ≤ p) (t : unitInterval) (x y : X) :
    powerDiameter p (mix t (dirac x) (dirac y)) =
      (2 * t.val * (1 - t.val)) ^ (1 / p) * dist x y := by
  have h : p ≠ 0 := by linarith
  have ht : 0 ≤ 2 * t.val * (1 - t.val) :=
    mul_nonneg (mul_nonneg (by norm_num) t.property.1) (sub_nonneg.mpr t.property.2)
  rw [powerDiameter, linearExt_mix]
  simp only [linearExt_dirac, linearExt_mix, dist_self, Real.zero_rpow h, dist_comm y x]
  rw [show (1 - t.val) * ((1 - t.val) * 0 + t.val * dist x y ^ p) +
      t.val * ((1 - t.val) * dist x y ^ p + t.val * 0) =
      2 * t.val * (1 - t.val) * dist x y ^ p by ring,
    Real.mul_rpow ht (Real.rpow_nonneg dist_nonneg p), one_div,
    Real.rpow_rpow_inv dist_nonneg h]

theorem powerDiameter_dirac {p : ℝ} (hp : 1 ≤ p) (x : X) :
    powerDiameter p (dirac x) = 0 := by
  have h : p ≠ 0 := by linarith
  simp [powerDiameter, Real.zero_rpow h, h]

theorem powerDiameter_map_of_isometry (p : ℝ) (f : X → Y)
    (hf : Isometry f) (μ : FiniteProbability X) :
    powerDiameter p (map f μ) = powerDiameter p μ := by
  simp only [powerDiameter, linearExt_map, Function.comp_def, hf.dist_eq]

omit [MetricSpace X] in
theorem powerDiameter_map_const {p : ℝ} (hp : 1 ≤ p) (y : Y) (μ : FiniteProbability X) :
    powerDiameter p (map (fun _ => y) μ) = 0 := by
  have h : p ≠ 0 := by linarith
  simp [powerDiameter, linearExt_map, Function.comp_def, linearExt_const, Real.zero_rpow h, h]

private def weighted (p : ℝ) (μ : FiniteProbability I) (d : I → I → ℝ) (a : I × I) : ℝ :=
  (μ.weights a.1 * μ.weights a.2) ^ p⁻¹ * d a.1 a.2

private theorem weighted_nonneg (p : ℝ) (μ : FiniteProbability I)
    (d : I → I → ℝ) (hd : ∀ i j, 0 ≤ d i j) (a : I × I) :
    0 ≤ weighted p μ d a :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _)) _) (hd _ _)

private theorem sum_weighted_pow {p : ℝ} (hp : 1 ≤ p) (μ : FiniteProbability I)
    (d : I → I → ℝ) (hd : ∀ i j, 0 ≤ d i j) :
    (∑ a ∈ μ.weights.support ×ˢ μ.weights.support, weighted p μ d a ^ p) =
      linearExt (fun i => linearExt (fun j => d i j ^ p) μ) μ := by
  rw [Finset.sum_product]
  simp only [linearExt, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := mul_nonneg (μ.nonneg i) (μ.nonneg j)
  dsimp [weighted]
  rw [Real.mul_rpow (Real.rpow_nonneg h _) (hd i j), Real.rpow_inv_rpow h (by linarith),
    mul_assoc]

private theorem diameter_of_samples {p : ℝ} (hp : 1 ≤ p) (μ : FiniteProbability I)
    (f : I → X) :
    powerDiameter p (map f μ) =
      (∑ a ∈ μ.weights.support ×ˢ μ.weights.support,
        weighted p μ (fun i j => dist (f i) (f j)) a ^ p) ^ (1 / p) := by
  rw [sum_weighted_pow hp _ _ (fun _ _ => dist_nonneg)]
  simp only [powerDiameter, linearExt_map, Function.comp_def]

/-- A coupling represented by a finite law and two sampling functions.
The bound on distortions is required only on the support. -/
theorem powerDiameter_le_of_coupling {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ)
    (μ : FiniteProbability I) (f : I → X) (g : I → Y)
    (h : ∀ i ∈ μ.weights.support, ∀ j ∈ μ.weights.support,
      dist (g i) (g j) ≤ dist (f i) (f j) + δ) :
    powerDiameter p (map g μ) ≤ powerDiameter p (map f μ) + δ := by
  let s := μ.weights.support ×ˢ μ.weights.support
  let F := weighted p μ (fun i j => dist (f i) (f j))
  let G := weighted p μ (fun i j => dist (g i) (g j))
  let D := weighted p μ (fun _ _ => δ)
  have hF : ∀ a, 0 ≤ F a := weighted_nonneg p μ _ (fun _ _ => dist_nonneg)
  have hG : ∀ a, 0 ≤ G a := weighted_nonneg p μ _ (fun _ _ => dist_nonneg)
  have hD : ∀ a, 0 ≤ D a := weighted_nonneg p μ _ (fun _ _ => hδ)
  have hd : (∑ a ∈ s, D a ^ p) ^ (1 / p) = δ := by
    unfold s D
    rw [sum_weighted_pow hp _ _ (fun _ _ => hδ)]
    simp only [linearExt_const, one_div, Real.rpow_rpow_inv hδ (show p ≠ 0 by linarith)]
  rw [diameter_of_samples hp μ f, diameter_of_samples hp μ g]
  have hp0 : 0 ≤ p := by linarith
  calc
    (∑ a ∈ s, G a ^ p) ^ (1 / p) ≤ (∑ a ∈ s, (F a + D a) ^ p) ^ (1 / p) := by
      apply Real.rpow_le_rpow
      · exact Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hG a) p
      · refine Finset.sum_le_sum fun a ha => Real.rpow_le_rpow (hG a) ?_ hp0
        obtain ⟨hi,hj⟩ := Finset.mem_product.mp ha
        unfold G F D weighted
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (h _ hi _ hj)
          (Real.rpow_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _)) _)
      · positivity
    _ ≤ (∑ a ∈ s, F a ^ p) ^ (1 / p) + (∑ a ∈ s, D a ^ p) ^ (1 / p) :=
      Real.Lp_add_le_of_nonneg s hp (fun a _ => hF a) (fun a _ => hD a)
    _ = _ := by rw [hd]

theorem powerDiameter_map_le {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ)
    (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y + δ) (μ : FiniteProbability X) :
    powerDiameter p (map f μ) ≤ powerDiameter p μ + δ := by
  simpa using powerDiameter_le_of_coupling hp hδ μ id f (fun i _ j _ => hf i j)

omit [MetricSpace X] in
private theorem map_mix_eq (t : unitInterval) (μ ν : FiniteProbability I) (f : I → X) :
    map f (mix t μ ν) = mix t (map f μ) (map f ν) := by
  apply ext
  simp only [weights_map, weights_mix, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]

/-- Coupling an atom to itself or its image controls the entire straight-line
homotopy by twice the pointwise displacement. -/
theorem powerDiameter_mix_map_le {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ)
    (f : X → X) (hf : ∀ x, dist x (f x) ≤ δ) (μ : FiniteProbability X) (t : unitInterval) :
    powerDiameter p (mix t μ (map f μ)) ≤ powerDiameter p μ + (δ + δ) := by
  classical
  let a : X → X × X := fun x => (x, x)
  let b : X → X × X := fun x => (x, f x)
  let ν := mix t (map a μ) (map b μ)
  have h₁ : map Prod.fst ν = μ := by
    unfold ν
    rw [map_mix_eq, map_map, map_map, show Prod.fst ∘ a = id from rfl,
      show Prod.fst ∘ b = id from rfl, map_id]
    apply ext
    rw [weights_mix, ← add_smul, sub_add_cancel, one_smul]
  have h₂ : map Prod.snd ν = mix t μ (map f μ) := by
    unfold ν
    rw [map_mix_eq, map_map, map_map, show Prod.snd ∘ a = id from rfl,
      show Prod.snd ∘ b = f from rfl, map_id]
  have hdist : ∀ i ∈ ν.weights.support, dist i.1 i.2 ≤ δ := by
    intro i hi
    rcases support_mix_subset t (map a μ) (map b μ) hi with ha | hb
    · rw [support_map, Finset.mem_coe, Finset.mem_image] at ha
      obtain ⟨x, _, rfl⟩ := ha
      simpa [a] using hδ
    · rw [support_map, Finset.mem_coe, Finset.mem_image] at hb
      obtain ⟨x, _, rfl⟩ := hb
      exact hf x
  have h := powerDiameter_le_of_coupling hp (add_nonneg hδ hδ) ν Prod.fst Prod.snd
    (fun i hi j hj => by
      have h₃ := dist_triangle i.2 i.1 j.2
      rw [dist_comm i.2 i.1] at h₃
      linarith [dist_triangle i.1 j.1 j.2, hdist i hi, hdist j hj])
  rwa [h₁, h₂] at h

end TopComb.FiniteProbability
