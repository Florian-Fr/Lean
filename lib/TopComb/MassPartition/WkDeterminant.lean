module

public import TopComb.MassPartition.WkDegree
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# `W_k` acts on `U_k^{⊕j}` with positive determinants for `k ≥ 3`

`wkTest j k g` permutes the coordinates `[j] × (ℤ/2)^k` of `ℝ^{[j] × (ℤ/2)^k}` by
`α ↦ (α + β) ∘ σ` in every block (`labelPerm`), and `U_k^{⊕j}` is the kernel of the block sums,
whose quotient is fixed. So `det (wkTest j k g)` is the sign of the permutation `α ↦ (α + β) ∘ σ`
of `(ℤ/2)^k`, to the power `j`. The translation by `β ≠ 0` is an involution without fixed points
and a transposition of two coordinates is an involution with `2^{k−1}` fixed points, so both are
even for `k ≥ 3` (`sign_addRight`, `sign_precomp`), and `det (wkTest j k g) = 1`
(`det_wkTest`).

This is hypothesis (ii) of Theorem 6.3 of arXiv:1502.02975 as verified in the proof of Theorem 6.1.
-/

noncomputable section

open Equiv Module TopComb.SphereDegree

namespace TopComb.MassPartition

variable {j k : ℕ}

theorem card_vec : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  simp

/-- An involution of a finite type with `2m` non-fixed points, `m` even, is even. -/
theorem sign_eq_one_of_sq {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} (hσ : σ ^ 2 = 1)
    (h : Even ((Fintype.card α - Fintype.card (Function.fixedPoints σ)) / 2)) : Perm.sign σ = 1 := by
  rw [Perm.sign_of_pow_two_eq_one hσ, h.neg_one_pow]

theorem even_two_pow_div_two {m : ℕ} (hm : 2 ≤ m) : Even (2 ^ m / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [pow_succ, Nat.mul_div_cancel _ two_pos]
  exact Nat.even_pow.2 ⟨even_two, by omega⟩

theorem zmod2_add_add (a b : ZMod 2) : a + b + b = a := by
  revert a b
  decide

/-- **Translations of `(ℤ/2)^k` are even** for `k ≥ 2`. -/
theorem sign_addRight (hk : 2 ≤ k) (β : Fin k → ZMod 2) : Perm.sign (Equiv.addRight β) = 1 := by
  by_cases hβ : β = 0
  · subst hβ
    have : Equiv.addRight (0 : Fin k → ZMod 2) = 1 := Equiv.ext fun α => by simp
    rw [this, map_one]
  refine sign_eq_one_of_sq (Equiv.ext fun α => ?_) ?_
  · funext i
    simp [pow_two, zmod2_add_add]
  · have : Fintype.card (Function.fixedPoints (Equiv.addRight β)) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun x => hβ ?_⟩
      have := x.2
      simp only [Function.mem_fixedPoints, Function.IsFixedPt, coe_addRight] at this
      simpa using this
    rw [this, card_vec, Nat.sub_zero]
    exact even_two_pow_div_two hk

/-- Precomposition with a permutation of the coordinates. -/
def precomp (σ : Perm (Fin k)) : Perm (Fin k → ZMod 2) :=
  Equiv.arrowCongr σ.symm (Equiv.refl _)

@[simp] theorem precomp_apply (σ : Perm (Fin k)) (β : Fin k → ZMod 2) :
    precomp σ β = β ∘ σ := by
  funext i
  simp [precomp]

theorem precomp_mul (σ τ : Perm (Fin k)) : precomp (σ * τ) = precomp τ * precomp σ :=
  Equiv.ext fun β => by simp [Function.comp_assoc]

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

theorem zmod2_add_one_eq_iff (a b : ZMod 2) : a + 1 = b ↔ ¬ a = b := by
  revert a b
  decide

/-- The vectors of `(ℤ/2)^k` with two equal coordinates: half of them. -/
theorem card_eq_coord (hk : 2 ≤ k) {x y : Fin k} (hxy : x ≠ y) :
    Fintype.card {β : Fin k → ZMod 2 // β x = β y} = 2 ^ k / 2 := by
  have hflip : ∀ β : Fin k → ZMod 2, (β + Pi.single x (1 : ZMod 2) : Fin k → ZMod 2) x =
      (β + Pi.single x (1 : ZMod 2) : Fin k → ZMod 2) y ↔ ¬ β x = β y :=
    fun β => by
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hxy), add_zero]
      exact zmod2_add_one_eq_iff _ _
  let e : {β : Fin k → ZMod 2 // β x = β y} ≃ {β : Fin k → ZMod 2 // ¬ β x = β y} :=
    { toFun := fun β => ⟨β.1 + Pi.single x (1 : ZMod 2), fun h => (hflip β.1).1 h β.2⟩
      invFun := fun β => ⟨β.1 + Pi.single x (1 : ZMod 2), (hflip β.1).2 β.2⟩
      left_inv := fun β => Subtype.ext (by funext i; simp [add_assoc, zmod2_add_self])
      right_inv := fun β => Subtype.ext (by funext i; simp [add_assoc, zmod2_add_self]) }
  have h1 := Fintype.card_congr e
  rw [Fintype.card_subtype_compl, card_vec] at h1
  have h2 : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hk)
  omega

/-- **Transpositions of two coordinates of `(ℤ/2)^k` are even** for `k ≥ 3`. -/
theorem sign_precomp_swap (hk : 3 ≤ k) {x y : Fin k} (hxy : x ≠ y) :
    Perm.sign (precomp (Equiv.swap x y)) = 1 := by
  refine sign_eq_one_of_sq (Equiv.ext fun β => ?_) ?_
  · funext i
    simp [pow_two]
  · have hfix : Fintype.card (Function.fixedPoints (precomp (Equiv.swap x y))) =
        Fintype.card {β : Fin k → ZMod 2 // β x = β y} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun β => ?_)
      simp only [Function.mem_fixedPoints, Function.IsFixedPt, precomp_apply]
      constructor
      · intro h
        have := congrFun h y
        simp only [Function.comp_apply, Equiv.swap_apply_right] at this
        exact this
      · intro h
        funext i
        by_cases hx : i = x
        · subst hx; simp [h]
        · by_cases hy : i = y
          · subst hy; simp [h]
          · simp [Equiv.swap_apply_of_ne_of_ne hx hy]
    rw [hfix, card_eq_coord (by omega) hxy, card_vec]
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
    have : 2 ^ (n + 3) - 2 ^ (n + 3) / 2 = 2 ^ (n + 2) := by
      rw [pow_succ, Nat.mul_div_cancel _ two_pos]
      omega
    rw [this]
    exact even_two_pow_div_two (by omega)

/-- **Coordinate permutations of `(ℤ/2)^k` are even** for `k ≥ 3`. -/
theorem sign_precomp (hk : 3 ≤ k) (σ : Perm (Fin k)) : Perm.sign (precomp σ) = 1 := by
  induction σ using Perm.swap_induction_on with
  | one =>
    have : precomp (1 : Perm (Fin k)) = 1 := Equiv.ext fun β => by simp
    rw [this, map_one]
  | swap_mul f x y hxy ih => rw [precomp_mul, map_mul, ih, sign_precomp_swap hk hxy, mul_one]

/-- **The label permutation of `g ∈ W_k` is even** for `k ≥ 3`. -/
theorem sign_labelPerm (hk : 3 ≤ k) (g : Wk k) : Perm.sign (labelPerm (j := j) g) = 1 := by
  unfold labelPerm
  rw [Perm.sign_prodCongrRight]
  refine Finset.prod_eq_one fun _ _ => ?_
  have : Equiv.ofBijective _ (bijective_label (Multiplicative.toAdd g.left) g.right) =
      precomp g.right * Equiv.addRight (Multiplicative.toAdd g.left) := Equiv.ext fun α => rfl
  rw [this, map_mul, sign_precomp hk, sign_addRight (by omega), mul_one]

/-- `det (tgtLin g)` is the sign of the label permutation. -/
theorem det_tgtLin (g : Wk k) :
    LinearMap.det (tgtLin (j := j) g) = (Perm.sign (labelPerm (j := j) g) : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin j × (Fin k → ZMod 2)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_permutation (R := ℝ) (labelPerm g)]
  congr 1
  ext p q
  rw [LinearMap.toMatrix_apply]
  simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  change (EuclideanSpace.single q (1 : ℝ)).ofLp (labelPerm g p) = _
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- **`det (wkTest j k g) = 1`** for `k ≥ 3`. -/
theorem det_wkTest (hk : 3 ≤ k) (g : Wk k) :
    LinearMap.det ((wkTest j k g : testSpace j k →L[ℝ] testSpace j k) :
      testSpace j k →ₗ[ℝ] testSpace j k) = 1 := by
  let e := tgtLin (j := j) g
  have he : testSpace j k ≤ (testSpace j k).comap e := fun v hv => tgtLin_mem hv
  have hrestr : ((wkTest j k g : testSpace j k →L[ℝ] testSpace j k) :
      testSpace j k →ₗ[ℝ] testSpace j k) = e.restrict he := LinearMap.ext fun v => rfl
  have hq : (testSpace j k).mapQ (testSpace j k) e he = LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.id_comp]
    rw [Submodule.Quotient.eq, mem_testSpace]
    intro l
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_bijective _ (bijective_label _ _) _ _ fun _ => rfl
  have h := LinearMap.det_eq_det_mul_det (testSpace j k) e he
  rw [hq, LinearMap.det_id, mul_one, det_tgtLin, sign_labelPerm hk] at h
  rw [hrestr, ← h]
  simp
