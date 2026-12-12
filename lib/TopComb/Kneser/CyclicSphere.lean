module

public import TopComb.Kneser.DeletedJoinMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Cyclic actions and the target sphere of a deleted-join map

The reduced permutation representation is free away from zero for the cyclic group of
prime order. Together with the continuous extension and color constraint, this gives the
free sphere map in Theorem 5.4 of arXiv:1710.09434. The target is identified with the
Euclidean sphere of dimension `N + (r - 1) * c`.
-/

@[expose] public section

noncomputable section

open Finset Metric
open scoped ContinuousMap

namespace TopComb

variable {r c n N : ℕ}

/-- Identify the cyclic group of order `r` with the `r` join labels. -/
def cyclicLabelEquiv (hr : 0 < r) : Multiplicative (ZMod r) ≃ Fin r := by
  have : NeZero r := ⟨hr.ne'⟩
  exact Multiplicative.toAdd.trans (ZMod.finEquiv r).toEquiv.symm

/-- The cyclic group acts regularly on the join labels. -/
def cyclicLabelPerm (hr : 0 < r) : Multiplicative (ZMod r) →* Equiv.Perm (Fin r) where
  toFun g := ((cyclicLabelEquiv hr).symm.trans (Equiv.mulLeft g)).trans (cyclicLabelEquiv hr)
  map_one' := by
    ext i
    simp
  map_mul' g h := by
    ext i
    simp [Equiv.Perm.mul_apply]

theorem cyclicLabelPerm_apply (hr : 0 < r) (g : Multiplicative (ZMod r)) (i : Fin r) :
    cyclicLabelPerm hr g i = cyclicLabelEquiv hr (g * (cyclicLabelEquiv hr).symm i) := rfl

theorem cyclicLabelPerm_ne (hr : 0 < r) {g : Multiplicative (ZMod r)} (hg : g ≠ 1)
    (i : Fin r) : cyclicLabelPerm hr g i ≠ i := by
  intro h
  have heq : g * (cyclicLabelEquiv hr).symm i = 1 * (cyclicLabelEquiv hr).symm i := by
    apply (cyclicLabelEquiv hr).injective
    simpa only [cyclicLabelPerm_apply, one_mul, Equiv.apply_symm_apply] using h
  exact hg (mul_right_cancel heq)

/-- A nonidentity element of the prime cyclic group has no nonzero fixed vector in
`W_r^{⊕c}`. This proves freeness of the added representation in Theorem 5.4 of
arXiv:1710.09434. -/
theorem eq_zero_of_cyclic_fixed_W (hr : r.Prime) {g : Multiplicative (ZMod r)} (hg : g ≠ 1)
    {y : Fin r → Fin c → ℝ} (hy : y ∈ W r c)
    (hfix : tupAct (cyclicLabelPerm hr.pos g) y = y) : y = 0 := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  let π := cyclicLabelPerm hr.pos g
  have hfp : ∀ i, π i ≠ i := cyclicLabelPerm_ne hr.pos hg
  have hπ : π ≠ 1 := fun h => hfp ⟨0, hr.pos⟩ (by rw [h]; rfl)
  have hgpow : g ^ r = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
    simp
  have hpow : π ^ r = 1 := by
    change (cyclicLabelPerm hr.pos g) ^ r = 1
    rw [← map_pow, hgpow, map_one]
  have hord : orderOf π = r := orderOf_eq_prime hpow hπ
  have hcycle : π.IsCycle := Equiv.Perm.isCycle_of_prime_order'' (by simpa using hr)
    (by simpa using hord)
  have hstep : ∀ i, y (π i) = y i := by
    intro i
    change tupAct π y = y at hfix
    have h := congrFun hfix (π i)
    simpa only [tupAct_apply, Equiv.symm_apply_apply] using h.symm
  have hiter : ∀ m : ℕ, ∀ i, y ((π ^ m) i) = y i := by
    intro m
    induction m with
    | zero => intro i; rfl
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  have hconst : ∀ i j, y i = y j := by
    intro i j
    obtain ⟨m, hm⟩ := hcycle.exists_pow_eq (hfp i) (hfp j)
    rw [← hm]
    exact (hiter m i).symm
  funext i
  have hsum : ∑ j, y j = (r : ℝ) • y i := by
    rw [sum_congr rfl (fun j _ => hconst j i)]
    simp [← Nat.cast_smul_eq_nsmul ℝ]
  have hz : (r : ℝ) • y i = 0 := hsum.symm.trans hy
  exact (smul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hr.ne_zero)

/-- A permutation acts isometrically on the reduced permutation representation. -/
def WsubPermutationIsometry (π : Equiv.Perm (Fin r)) : Wsub r c ≃ₗᵢ[ℝ] Wsub r c where
  toLinearEquiv :=
    { toFun y := ⟨tupAct π y, mem_Wsub.2 (tupAct_mem_W π (mem_Wsub.1 y.property))⟩
      invFun y := ⟨tupAct π⁻¹ y, mem_Wsub.2 (tupAct_mem_W π⁻¹ (mem_Wsub.1 y.property))⟩
      left_inv y := Subtype.ext (tupAct_inv_tupAct π (y : Fin r → Fin c → ℝ))
      right_inv y := Subtype.ext (tupAct_tupAct_inv π (y : Fin r → Fin c → ℝ))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  norm_map' y := π.symm.surjective.pi_norm_comp (y : Fin r → Fin c → ℝ)

/-- The permutation action on `W_r^{⊕c}` as a linear isometric representation. -/
def WsubPermutation : Equiv.Perm (Fin r) →* (Wsub r c ≃ₗᵢ[ℝ] Wsub r c) where
  toFun := WsubPermutationIsometry
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro y
    apply Subtype.ext
    exact tupAct_one (y : Fin r → Fin c → ℝ)
  map_mul' π σ := by
    apply LinearIsometryEquiv.ext
    intro y
    apply Subtype.ext
    exact tupAct_mul π σ (y : Fin r → Fin c → ℝ)

section Representation

variable {G E : Type} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear action free away from the origin, equivalently free on its unit sphere. -/
def FreeLinearSphereAction (ρ : G →* (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ g x, x ≠ 0 → ρ g x = x → g = 1

/-- The direct sum of the given representation and the color representation. -/
def sumSphereRepresentation (α : G →* Equiv.Perm (Fin r)) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* ((E × Wsub r c) ≃ₗᵢ[ℝ] (E × Wsub r c)) where
  toFun g :=
    { toLinearEquiv := (ρ g).toLinearEquiv.prodCongr
        (WsubPermutation (c := c) (α g)).toLinearEquiv
      norm_map' x := by
        change max ‖ρ g x.1‖ ‖WsubPermutation (α g) x.2‖ = max ‖x.1‖ ‖x.2‖
        rw [(ρ g).norm_map, (WsubPermutation (α g)).norm_map] }
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Prod.ext <;> simp
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Prod.ext <;> simp [map_mul, LinearIsometryEquiv.coe_mul]

theorem sumSphereRepresentation_apply (α : G →* Equiv.Perm (Fin r))
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (x : E × Wsub r c) :
    sumSphereRepresentation α ρ g x = (ρ g x.1, WsubPermutation (α g) x.2) := rfl

/-- For a prime cyclic group, adjoining the color representation preserves freeness.
This is the target-action assertion of Theorem 5.4 of arXiv:1710.09434. -/
theorem free_sumSphereRepresentation (hr : r.Prime)
    (ρ : Multiplicative (ZMod r) →* (E ≃ₗᵢ[ℝ] E)) (hρ : FreeLinearSphereAction ρ) :
    FreeLinearSphereAction (sumSphereRepresentation (c := c) (cyclicLabelPerm hr.pos) ρ) := by
  intro g x hx hfix
  by_contra hg
  have hx₁ : x.1 = 0 := by
    by_contra hne
    exact hg (hρ g x.1 hne (congrArg Prod.fst hfix))
  have hx₂ : x.2 = 0 := by
    apply Subtype.ext
    exact eq_zero_of_cyclic_fixed_W hr hg (mem_Wsub.1 x.2.property)
      (congrArg (fun y : E × Wsub r c => (y.2 : Fin r → Fin c → ℝ)) hfix)
  exact hx (Prod.ext hx₁ hx₂)

end Representation

end TopComb
