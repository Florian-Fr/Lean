module

public import TopComb.Cech.FreeInvolutionSpheres
public import TopComb.Cech.Acyclic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
# The infinite sphere is not finitistic

Bredon, *Introduction to Compact Transformation Groups*, remark after Corollary III.7.15 (p. 148):
the hypothesis "finitistic" of Theorem III.7.11 cannot be dropped, since the antipodal map of the
infinite sphere `S^∞` has no fixed points although `S^∞` is contractible.

* **Contractible spaces are acyclic** (`Cech.isAcyclic_of_contractibleSpace`), for paracompact
  Hausdorff spaces.
* **Free involutions of acyclic spaces** (`Cech.not_finitistic_of_free_involution`): a paracompact
  Hausdorff space that is mod `2` acyclic and carries an involution without fixed points is not
  finitistic, by Theorem III.7.11 for the disk `(X, ∅)` of dimension `0`.
* **The infinite sphere** (`Cech.infiniteSphere`): the unit vectors of `ℓ²(ℕ)` with finitely many
  nonzero coordinates, with the metric topology. It is contractible
  (`Cech.contractibleSpace_infiniteSphere`): the shift `x ↦ (0, x₀, x₁, …)` is joined to the
  identity by the normalized segments `(1 − t) x + t Sx`, and to the constant map at `e₀` by
  `(1 − t) Sx + t e₀`. Hence `S^∞` is acyclic and not finitistic
  (`Cech.not_finitistic_infiniteSphere`).
-/

universe u

open Set Function
open scoped Pointwise unitInterval

namespace TopComb.Cech

section Acyclic

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **Contractible spaces are Čech acyclic**: a contractible paracompact Hausdorff space `X` has
`Ȟ*(X; ℤ) ≅ Ȟ*(pt; ℤ)` through `X → pt`. -/
theorem isAcyclic_of_contractibleSpace [ContractibleSpace X] : IsAcyclic X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
  exact ⟨⟨e.invFun PUnit.unit⟩, fun n =>
    (cohomologyIsoOfHomotopyEquiv .rel intCoeff.{u} n e).isIso_hom⟩

/-- **A free involution forbids finitism of an acyclic space** (Bredon, *Introduction to Compact
Transformation Groups*, remark after Corollary III.7.15, p. 148): a paracompact Hausdorff space
`X` with `Ȟ*(X; ℤ₂) ≅ Ȟ*(pt; ℤ₂)` and a map `τ : X → X` of period `2` without fixed points is
not finitistic, by Theorem III.7.11. -/
theorem not_finitistic_of_free_involution (hX : IsModCohomologyDisk 2 X ∅ 0) {τ : X → X}
    (hτc : Continuous τ) (hτ : Involutive τ) (hfix : ∀ x, τ x ≠ x) : ¬ Finitistic X := by
  intro hfin
  let _ := involutionAction τ hτ
  have _ := continuousConstSMul_involutionAction τ hτ hτc
  have hG : IsPGroup 2 ℤˣ := IsPGroup.of_card (n := 1) (by rw [nat_card_units_int, pow_one])
  obtain ⟨r, hr, hD, -⟩ := fixed_isModCohomologyDisk (G := ℤˣ) hG hfin isClosed_empty
    (fun c => (smul_set_empty (a := c) : c • (∅ : Set X) = ∅).subset) hX
  obtain rfl : r = 0 := Nat.le_zero.1 hr
  obtain ⟨x⟩ := nonempty_of_isModCohomologyDisk hD
  exact hfix x.1 ((mem_fixedPoints_involutionAction τ hτ).1 x.2)

end Acyclic

noncomputable section Sphere

local notation "ℓ²" => lp (fun _ : ℕ => ℝ) 2

/-- **The infinite sphere** `S^∞`: the unit vectors of `ℓ²(ℕ)` with finitely many nonzero
coordinates, with the topology of `ℓ²(ℕ)`. -/
def infiniteSphere : Set ℓ² := {x | ‖x‖ = 1 ∧ ∃ N, ∀ n, N ≤ n → x n = 0}

/-- The coordinates of the shift `(0, x₀, x₁, …)`. -/
def lpShiftFun (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => f k

@[simp] theorem lpShiftFun_zero (f : ℕ → ℝ) : lpShiftFun f 0 = 0 := rfl

@[simp] theorem lpShiftFun_succ (f : ℕ → ℝ) (k : ℕ) : lpShiftFun f (k + 1) = f k := rfl

theorem lp_two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

theorem tsum_lpShiftFun (x : ℓ²) :
    ∑' i, ‖lpShiftFun x i‖ ^ (2 : ENNReal).toReal = ∑' i, ‖x i‖ ^ (2 : ENNReal).toReal := by
  have hs := (lp.memℓp x).summable (by rw [lp_two_toReal]; norm_num)
  rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).1 hs)]
  simp

theorem memℓp_lpShiftFun (x : ℓ²) : Memℓp (lpShiftFun x) 2 := by
  have hs := (lp.memℓp x).summable (by rw [lp_two_toReal]; norm_num)
  exact memℓp_gen ((summable_nat_add_iff 1).1 hs)

/-- **The shift** `x ↦ (0, x₀, x₁, …)` of `ℓ²(ℕ)`, an additive isometry. -/
def lpShift : ℓ² →+ ℓ² where
  toFun x := ⟨lpShiftFun x, memℓp_lpShiftFun x⟩
  map_zero' := lp.ext (funext fun n => by cases n <;> rfl)
  map_add' x y := lp.ext <| funext fun n => by
    change lpShiftFun ⇑(x + y) n = lpShiftFun ⇑x n + lpShiftFun ⇑y n
    cases n <;> simp [lpShiftFun]

@[simp] theorem lpShift_apply_zero (x : ℓ²) : lpShift x 0 = 0 := rfl

@[simp] theorem lpShift_apply_succ (x : ℓ²) (k : ℕ) : lpShift x (k + 1) = x k := rfl

theorem norm_lpShift (x : ℓ²) : ‖lpShift x‖ = ‖x‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by rw [lp_two_toReal]; norm_num
  have h := lp.norm_rpow_eq_tsum hp (lpShift x)
  rw [show (⇑(lpShift x) : ℕ → ℝ) = lpShiftFun x from rfl, tsum_lpShiftFun,
    ← lp.norm_rpow_eq_tsum hp x, lp_two_toReal] at h
  exact (Real.rpow_left_injOn two_ne_zero (norm_nonneg _) (norm_nonneg _) h)

theorem continuous_lpShift : Continuous lpShift :=
  (AddMonoidHomClass.isometry_of_norm lpShift norm_lpShift).continuous

section Normalize

variable {Z : Type*} [TopologicalSpace Z] {a : Z → ℓ²} (ha : Continuous a) (h0 : ∀ z, a z ≠ 0)
  (hN : ∀ z, ∃ N, ∀ n, N ≤ n → a z n = 0)

/-- **Normalization** `z ↦ a(z)/‖a(z)‖` of a map with nonzero values with finitely many nonzero
coordinates, as a map to `S^∞`. -/
def infiniteSphereNormalize : C(Z, infiniteSphere) where
  toFun z := ⟨‖a z‖⁻¹ • a z, norm_smul_inv_norm (𝕜 := ℝ) (h0 z), by
    obtain ⟨N, hN⟩ := hN z
    exact ⟨N, fun n hn => by rw [lp.coeFn_smul, Pi.smul_apply, hN n hn, smul_zero]⟩⟩
  continuous_toFun := Continuous.subtype_mk
    ((ha.norm.inv₀ fun z => norm_ne_zero_iff.2 (h0 z)).smul ha) _

theorem infiniteSphereNormalize_apply_eq {z : Z} {v : ℓ²} (hv : a z = v) (h : ‖v‖ = 1) :
    (infiniteSphereNormalize ha h0 hN z : ℓ²) = v := by
  change ‖a z‖⁻¹ • a z = v
  rw [hv, h, inv_one, one_smul]

end Normalize

theorem exists_lpShift_eq_zero {x : ℓ²} (hx : ∃ N, ∀ n, N ≤ n → x n = 0) :
    ∃ N, ∀ n, N ≤ n → lpShift x n = 0 := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact hN k (by omega)

theorem lp_exists_combination_eq_zero {x y : ℓ²} (hx : ∃ N, ∀ n, N ≤ n → x n = 0)
    (hy : ∃ N, ∀ n, N ≤ n → y n = 0) (b c : ℝ) : ∃ N, ∀ n, N ≤ n → (b • x + c • y) n = 0 := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  refine ⟨max N M, fun n hn => ?_⟩
  rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), smul_zero, smul_zero, add_zero]

theorem lp_combination_apply (x y : ℓ²) (b c : ℝ) (n : ℕ) : (b • x + c • y) n = b * x n + c * y n :=
  rfl

/-- The first unit vector `e₀ = (1, 0, 0, …)`. -/
def lpUnitVector₀ : ℓ² := lp.single 2 0 (1 : ℝ)

theorem norm_lpUnitVector₀ : ‖lpUnitVector₀‖ = 1 := by
  rw [lpUnitVector₀, lp.norm_single (by norm_num), norm_one]

theorem lpUnitVector₀_apply_zero : lpUnitVector₀ 0 = 1 :=
  lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 0 1

theorem lpUnitVector₀_mem : lpUnitVector₀ ∈ infiniteSphere :=
  ⟨norm_lpUnitVector₀, 1, fun n hn => lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 0 1 (by omega)⟩

theorem lpShift_segment_ne_zero {x : ℓ²} (hx : ‖x‖ = 1) (t : ℝ) :
    (1 - t) • x + t • lpShift x ≠ 0 := by
  intro h
  have hc : ∀ n, (1 - t) * x n + t * lpShift x n = 0 := fun n => by
    rw [← lp_combination_apply, h]
    rfl
  by_cases ht : t = 1
  · subst ht
    have h' : lpShift x = 0 := by simpa using h
    have h1 := norm_lpShift x
    rw [h', norm_zero, hx] at h1
    norm_num at h1
  · have ht' : 1 - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    have hz : ∀ n, x n = 0 := by
      intro n
      induction n with
      | zero =>
        have h1 := hc 0
        rw [lpShift_apply_zero, mul_zero, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left ht'
      | succ k ih =>
        have h1 := hc (k + 1)
        rw [lpShift_apply_succ, ih, mul_zero, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left ht'
    have h0 : x = 0 := lp.ext (funext hz)
    rw [h0, norm_zero] at hx
    norm_num at hx

theorem lpShift_unitVector₀_segment_ne_zero {x : ℓ²} (hx : ‖x‖ = 1) (t : ℝ) :
    (1 - t) • lpShift x + t • lpUnitVector₀ ≠ 0 := by
  intro h
  have h1 : (1 - t) * lpShift x 0 + t * lpUnitVector₀ 0 = 0 := by
    rw [← lp_combination_apply, h]
    rfl
  rw [lpShift_apply_zero, lpUnitVector₀_apply_zero, mul_zero, zero_add, mul_one] at h1
  subst h1
  have h' : lpShift x = 0 := by simpa using h
  have h2 := norm_lpShift x
  rw [h', norm_zero, hx] at h2
  norm_num at h2

local notation "S∞" => Set.Elem infiniteSphere

/-- **The shift of `S^∞`**: `x ↦ (0, x₀, x₁, …)`. -/
def infiniteSphereShift : C(S∞, S∞) where
  toFun x := ⟨lpShift x, (norm_lpShift _).trans x.2.1, exists_lpShift_eq_zero x.2.2⟩
  continuous_toFun := (continuous_lpShift.comp continuous_subtype_val).subtype_mk _

theorem continuous_infiniteSphere_segment {f g : I × S∞ → ℓ²} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun p : I × S∞ => (1 - (p.1 : ℝ)) • f p + (p.1 : ℝ) • g p :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hf).add
    ((continuous_subtype_val.comp continuous_fst).smul hg)

theorem continuous_infiniteSphere_snd : Continuous fun p : I × S∞ => (p.2 : ℓ²) :=
  continuous_subtype_val.comp continuous_snd

/-- **The identity of `S^∞` is homotopic to the shift**, through the normalized segments
`(1 − t) x + t Sx`. -/
def infiniteSphereShiftHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id S∞) infiniteSphereShift where
  toContinuousMap := infiniteSphereNormalize
    (a := fun p : I × S∞ => (1 - (p.1 : ℝ)) • (p.2 : ℓ²) + (p.1 : ℝ) • lpShift p.2)
    (continuous_infiniteSphere_segment continuous_infiniteSphere_snd
      (continuous_lpShift.comp continuous_infiniteSphere_snd))
    (fun p => lpShift_segment_ne_zero p.2.2.1 _)
    (fun p => lp_exists_combination_eq_zero p.2.2.2 (exists_lpShift_eq_zero p.2.2.2) _ _)
  map_zero_left x := Subtype.ext (infiniteSphereNormalize_apply_eq _ _ _ (by simp) x.2.1)
  map_one_left x := Subtype.ext (infiniteSphereNormalize_apply_eq _ _ _ (by simp; rfl)
    ((norm_lpShift _).trans x.2.1))

/-- **The shift of `S^∞` is homotopic to a constant map**, through the normalized segments
`(1 − t) Sx + t e₀`. -/
def infiniteSphereConstHomotopy :
    ContinuousMap.Homotopy infiniteSphereShift
      (ContinuousMap.const S∞ ⟨lpUnitVector₀, lpUnitVector₀_mem⟩) where
  toContinuousMap := infiniteSphereNormalize
    (a := fun p : I × S∞ => (1 - (p.1 : ℝ)) • lpShift p.2 + (p.1 : ℝ) • lpUnitVector₀)
    (continuous_infiniteSphere_segment (continuous_lpShift.comp continuous_infiniteSphere_snd)
      continuous_const)
    (fun p => lpShift_unitVector₀_segment_ne_zero p.2.2.1 _)
    (fun p =>
      lp_exists_combination_eq_zero (exists_lpShift_eq_zero p.2.2.2) lpUnitVector₀_mem.2 _ _)
  map_zero_left x := Subtype.ext (infiniteSphereNormalize_apply_eq _ _ _ (by simp; rfl)
    ((norm_lpShift _).trans x.2.1))
  map_one_left x :=
    Subtype.ext (infiniteSphereNormalize_apply_eq _ _ _ (by simp) norm_lpUnitVector₀)

/-- **`S^∞` is contractible** (Bredon, *Introduction to Compact Transformation Groups*, remark
after Corollary III.7.15, p. 148). -/
instance contractibleSpace_infiniteSphere : ContractibleSpace S∞ :=
  (contractible_iff_id_nullhomotopic _).2
    ⟨⟨lpUnitVector₀, lpUnitVector₀_mem⟩,
      ⟨infiniteSphereShiftHomotopy.trans infiniteSphereConstHomotopy⟩⟩

/-- **`S^∞` is Čech acyclic**. -/
theorem isAcyclic_infiniteSphere : IsAcyclic S∞ :=
  isAcyclic_of_contractibleSpace

/-- **The antipodal map of `S^∞`**. -/
def infiniteSphereNeg (x : S∞) : S∞ :=
  ⟨-(x : ℓ²), (norm_neg _).trans x.2.1, by
    obtain ⟨N, hN⟩ := x.2.2
    exact ⟨N, fun n hn => by rw [lp.coeFn_neg, Pi.neg_apply, hN n hn, neg_zero]⟩⟩

theorem continuous_infiniteSphereNeg : Continuous infiniteSphereNeg :=
  continuous_subtype_val.neg.subtype_mk _

theorem infiniteSphereNeg_involutive : Involutive infiniteSphereNeg :=
  fun _ => Subtype.ext (neg_neg _)

/-- **The antipodal map of `S^∞` has no fixed points.** -/
theorem infiniteSphereNeg_ne (x : S∞) : infiniteSphereNeg x ≠ x := fun h => by
  have h1 : -(x : ℓ²) = x := congrArg Subtype.val h
  have h2 : (x : ℓ²) = 0 := by
    have := congrArg (· + (x : ℓ²)) h1
    simp only [neg_add_cancel] at this
    rw [← two_smul ℝ (x : ℓ²)] at this
    exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
  have h3 := x.2.1
  rw [h2, norm_zero] at h3
  norm_num at h3

/-- **`S^∞` is not finitistic** (Bredon, *Introduction to Compact Transformation Groups*, remark
after Corollary III.7.15, p. 148): `S^∞` is contractible and its antipodal map has no fixed
points, so Theorem III.7.11 does not extend to spaces that are not finitistic. -/
theorem not_finitistic_infiniteSphere : ¬ Finitistic S∞ :=
  not_finitistic_of_free_involution (isAcyclic_infiniteSphere.isModCohomologyDisk 2)
    continuous_infiniteSphereNeg infiniteSphereNeg_involutive infiniteSphereNeg_ne

end Sphere

end TopComb.Cech
