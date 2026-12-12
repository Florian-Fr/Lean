module

public import TopComb.MetricThickening.FiniteProbability
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite transport plans

A coupling is a finite nonnegative matrix with prescribed marginals. Integrating a
function of either coordinate recovers its integral against the corresponding law.
-/

noncomputable section

open Finsupp Finset

namespace TopComb.FiniteProbability

variable {X Y Z : Type*}

/-- A finite transport plan with prescribed probability marginals. -/
structure Coupling (μ : FiniteProbability X) (ν : FiniteProbability Y) where
  weights : (X × Y) →₀ ℝ
  nonneg : ∀ p, 0 ≤ weights p
  fst_eq : weights.mapDomain Prod.fst = μ.weights
  snd_eq : weights.mapDomain Prod.snd = ν.weights

namespace Coupling

variable {μ : FiniteProbability X} {ν : FiniteProbability Y}

theorem sum_fst (π : Coupling μ ν) (f : X → ℝ) :
    π.weights.sum (fun p t => t * f p.1) = linearExt f μ := by
  rw [linearExt, ← π.fst_eq]
  simp [Finsupp.sum_mapDomain_index, add_mul]

theorem sum_snd (π : Coupling μ ν) (f : Y → ℝ) :
    π.weights.sum (fun p t => t * f p.2) = linearExt f ν := by
  rw [linearExt, ← π.snd_eq]
  simp [Finsupp.sum_mapDomain_index, add_mul]

@[simp] theorem total (π : Coupling μ ν) : π.weights.sum (fun _ t => t) = 1 := by
  simpa using π.sum_fst (fun _ => 1)

theorem weight_le_fst (π : Coupling μ ν) (x : X) (y : Y) :
    π.weights (x, y) ≤ μ.weights x := by
  classical
  rw [← π.fst_eq, Finsupp.mapDomain_apply]
  by_cases h : π.weights (x, y) = 0
  · rw [h]
    exact Finset.sum_nonneg fun p _ => by
      simp only [Finsupp.single_apply]
      split_ifs
      · exact π.nonneg p
      · exact le_refl 0
  · simpa [Finsupp.sum] using (Finset.single_le_sum (f := fun p : X × Y =>
      Finsupp.single p.1 (π.weights p) x)
      (fun p _ => (Finsupp.single_nonneg.mpr (π.nonneg p)) _)
      (Finsupp.mem_support_iff.mpr h))

theorem weight_le_snd (π : Coupling μ ν) (x : X) (y : Y) :
    π.weights (x, y) ≤ ν.weights y := by
  classical
  rw [← π.snd_eq, Finsupp.mapDomain_apply]
  by_cases h : π.weights (x, y) = 0
  · rw [h]
    exact Finset.sum_nonneg fun p _ => by
      simp only [Finsupp.single_apply]
      split_ifs
      · exact π.nonneg p
      · exact le_refl 0
  · simpa [Finsupp.sum] using (Finset.single_le_sum (f := fun p : X × Y =>
      Finsupp.single p.2 (π.weights p) y)
      (fun p _ => (Finsupp.single_nonneg.mpr (π.nonneg p)) _)
      (Finsupp.mem_support_iff.mpr h))

theorem support_subset (π : Coupling μ ν) :
    π.weights.support ⊆ μ.weights.support ×ˢ ν.weights.support := by
  intro p hp
  have hpos : 0 < π.weights p := lt_of_le_of_ne (π.nonneg p)
    (Ne.symm (Finsupp.mem_support_iff.mp hp))
  exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr
    (ne_of_gt (hpos.trans_le (π.weight_le_fst p.1 p.2))),
    Finsupp.mem_support_iff.mpr (ne_of_gt (hpos.trans_le (π.weight_le_snd p.1 p.2)))⟩

theorem sum_eq (π : Coupling μ ν) (f : X × Y → ℝ) :
    π.weights.sum (fun p t => t * f p) =
      ∑ x ∈ μ.weights.support, ∑ y ∈ ν.weights.support, π.weights (x, y) * f (x, y) := by
  rw [Finsupp.sum_of_support_subset _ π.support_subset _ (by simp)]
  exact Finset.sum_product _ _ _

theorem row_sum (π : Coupling μ ν) (x : X) :
    ∑ y ∈ ν.weights.support, π.weights (x, y) = μ.weights x := by
  classical
  by_cases hx : x ∈ μ.weights.support
  · have h := π.sum_fst (fun z => if z = x then 1 else 0)
    rw [π.sum_eq] at h
    simpa [linearExt, Finsupp.sum, hx] using h
  · have hzero : μ.weights x = 0 := Finsupp.notMem_support_iff.mp hx
    rw [hzero]
    exact Finset.sum_eq_zero fun y _ => le_antisymm
      ((π.weight_le_fst x y).trans_eq hzero) (π.nonneg (x, y))

theorem col_sum (π : Coupling μ ν) (y : Y) :
    ∑ x ∈ μ.weights.support, π.weights (x, y) = ν.weights y := by
  classical
  by_cases hy : y ∈ ν.weights.support
  · have h := π.sum_snd (fun z => if z = y then 1 else 0)
    rw [π.sum_eq] at h
    simpa [linearExt, Finsupp.sum, hy] using h
  · have hzero : ν.weights y = 0 := Finsupp.notMem_support_iff.mp hy
    rw [hzero]
    exact Finset.sum_eq_zero fun x _ => le_antisymm
      ((π.weight_le_snd x y).trans_eq hzero) (π.nonneg (x, y))

/-- The product coupling of two finite laws. -/
def prod (μ : FiniteProbability X) (ν : FiniteProbability Y) : Coupling μ ν where
  weights := Finsupp.onFinset (μ.weights.support ×ˢ ν.weights.support)
    (fun p => μ.weights p.1 * ν.weights p.2) (by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp),
        Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp)⟩)
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  fst_eq := by
    classical
    ext x
    rw [Finsupp.mapDomain_apply, Finsupp.sum_onFinset _ _ _ _ (by simp)]
    have hν : ∑ y ∈ ν.weights.support, ν.weights y = 1 := ν.total
    simp [Finset.sum_product, Finsupp.single_apply, ← Finset.mul_sum, hν,
      Finsupp.mem_support_iff]
    exact Eq.symm
  snd_eq := by
    classical
    ext y
    rw [Finsupp.mapDomain_apply, Finsupp.sum_onFinset _ _ _ _ (by simp)]
    have hμ : ∑ x ∈ μ.weights.support, μ.weights x = 1 := μ.total
    simp [Finset.sum_product, Finsupp.single_apply, ← Finset.sum_mul, hμ,
      Finsupp.mem_support_iff]
    exact Eq.symm

@[simp] theorem weights_prod (μ : FiniteProbability X) (ν : FiniteProbability Y) (p : X × Y) :
    (prod μ ν).weights p = μ.weights p.1 * ν.weights p.2 := rfl

instance : Nonempty (Coupling μ ν) := ⟨prod μ ν⟩

/-- The diagonal coupling. -/
def diag (μ : FiniteProbability X) : Coupling μ μ where
  weights := μ.weights.mapDomain fun x => (x, x)
  nonneg := Finsupp.mapDomain_nonneg μ.nonneg
  fst_eq := by simp [← Finsupp.mapDomain_comp]
  snd_eq := by simp [← Finsupp.mapDomain_comp]

/-- Transposing a transport plan exchanges its marginals. -/
def swap (π : Coupling μ ν) : Coupling ν μ where
  weights := π.weights.mapDomain Prod.swap
  nonneg := Finsupp.mapDomain_nonneg π.nonneg
  fst_eq := by simpa [← Finsupp.mapDomain_comp, Function.comp_def] using π.snd_eq
  snd_eq := by simpa [← Finsupp.mapDomain_comp, Function.comp_def] using π.fst_eq

/-- Push a coupling forward along one map on each coordinate. -/
def map {X' Y' : Type*} (f : X → X') (g : Y → Y') (π : Coupling μ ν) :
    Coupling (FiniteProbability.map f μ) (FiniteProbability.map g ν) where
  weights := π.weights.mapDomain (Prod.map f g)
  nonneg := Finsupp.mapDomain_nonneg π.nonneg
  fst_eq := by
    rw [← Finsupp.mapDomain_comp, weights_map, ← π.fst_eq, ← Finsupp.mapDomain_comp]
    rfl
  snd_eq := by
    rw [← Finsupp.mapDomain_comp, weights_map, ← π.snd_eq, ← Finsupp.mapDomain_comp]
    rfl

end Coupling
end TopComb.FiniteProbability
