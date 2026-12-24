module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The determinant of a linear map of finite order

Let `f` be an endomorphism of finite order of a finite-dimensional real vector space `V`, and `V^f`
its space of fixed vectors. Then `det f = (-1)^(dim V - dim V^f)`; in the form
`(-1)^(dim V^f) = (-1)^(dim V) det f` this is `neg_one_pow_finrank_fixed`.

If `f` has no fixed vector except `0`, then `1 - t f` is invertible for `0 ≤ t ≤ 1`, so that
`det (1 - f) > 0`, and the same holds for `f⁻¹`; since `1 - f = - f (1 - f⁻¹)`, the number
`(-1)^(dim V) det f` is positive, and it is `±1`. The general case follows by passing to the
quotient `V/V^f`.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If a real matrix `A` of finite order has no fixed vector except `0`, then `det (1 - A) > 0`. -/
theorem det_one_sub_pos_of_pow_eq_one {A : Matrix n n ℝ} {m : ℕ} (hm : m ≠ 0) (hA : A ^ m = 1)
    (h : ∀ v, A.mulVec v = v → v = 0) : 0 < (1 - A).det := by
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t • A).det ≠ 0 := by
    intro t ht h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hv0
    have hk : ∀ k : ℕ, v = t ^ k • (A ^ k).mulVec v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, mul_smul, ← Matrix.mulVec_smul, ← ih]
        exact hv0
    have h1 := hk m
    rw [hA, Matrix.one_mulVec] at h1
    have h2 : t ^ m = 1 := by
      have : (1 - t ^ m) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      linarith [(smul_eq_zero.1 this).resolve_right hv]
    rw [(pow_eq_one_iff_of_nonneg ht.1 hm).1 h2, one_smul] at hv0
    exact hv (h v hv0.symm)
  have hc : Continuous fun t : ℝ => (1 - t • A).det := by fun_prop
  by_contra hneg
  have h0 : (1 - (0 : ℝ) • A).det = 1 := by rw [zero_smul, sub_zero, Matrix.det_one]
  have h1 : (1 - (1 : ℝ) • A).det ≤ 0 := by rw [one_smul]; exact not_lt.1 hneg
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h1, by rw [h0]; exact zero_le_one⟩)
  exact hne t ht ht0

/-- If a real `n × n`-matrix `A` of finite order has no fixed vector except `0`, then
`det A = (-1)^n`. -/
theorem det_eq_neg_one_pow_of_pow_eq_one {A : Matrix n n ℝ} {m : ℕ} (hm : m ≠ 0) (hA : A ^ m = 1)
    (h : ∀ v, A.mulVec v = v → v = 0) : A.det = (-1) ^ Fintype.card n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hAB : A * A ^ k = 1 := by rw [← pow_succ', hA]
  have h1 := det_one_sub_pos_of_pow_eq_one hm hA h
  have h2 : 0 < (1 - A ^ k).det := by
    refine det_one_sub_pos_of_pow_eq_one hm ?_ fun v hv => h v ?_
    · rw [← pow_mul, mul_comm, pow_mul, hA, one_pow]
    · conv_lhs => rw [← hv]
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have h3 : 1 - A = -(A * (1 - A ^ k)) := by rw [mul_sub, mul_one, hAB, neg_sub]
  rw [h3, Matrix.det_neg, Matrix.det_mul, ← mul_assoc] at h1
  have h4 : 0 < (-1) ^ Fintype.card n * A.det := pos_of_mul_pos_left h1 h2.le
  have h5 : ((-1) ^ Fintype.card n * A.det) ^ (2 * (k + 1)) = 1 := by
    rw [mul_pow, ← pow_mul, mul_left_comm, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm 2,
      pow_mul, ← Matrix.det_pow, hA, Matrix.det_one, one_pow]
  have h6 := (pow_eq_one_iff_of_nonneg h4.le (by positivity)).1 h5
  calc A.det = (-1) ^ Fintype.card n * ((-1) ^ Fintype.card n * A.det) := by
        rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = _ := by rw [h6, mul_one]

end Matrix

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- An endomorphism `f` of finite order without fixed vectors except `0` has determinant
`(-1)^(dim V)`. -/
theorem linearMap_det_eq_neg_one_pow {f : V →ₗ[ℝ] V} {m : ℕ} (hm : m ≠ 0) (hf : f ^ m = 1)
    (h : ∀ v, f v = v → v = 0) : LinearMap.det f = (-1) ^ finrank ℝ V := by
  classical
  let b := finBasis ℝ V
  rw [← LinearMap.det_toMatrix b, det_eq_neg_one_pow_of_pow_eq_one hm, Fintype.card_fin]
  · rw [LinearMap.toMatrix_pow, hf, LinearMap.toMatrix_one]
  · intro v hv
    have h1 : f (b.equivFun.symm v) = b.equivFun.symm v := by
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      have h2 := LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm v)
      have h3 : ⇑(b.repr (b.equivFun.symm v)) = v := b.equivFun.apply_symm_apply v
      rw [h3, hv] at h2
      exact h2.symm
    exact b.equivFun.symm.map_eq_zero_iff.1 (h _ h1)

/-- **The parity of the dimension of the fixed space.** For an endomorphism `f` of finite order of
a finite-dimensional real vector space `V`, `(-1)^(dim V^f) = (-1)^(dim V) det f`. -/
theorem neg_one_pow_finrank_fixed {f : V →ₗ[ℝ] V} {m : ℕ} (hm : m ≠ 0) (hf : f ^ m = 1)
    (W : Submodule ℝ V) (hW : ∀ v, v ∈ W ↔ f v = v) :
    (-1 : ℝ) ^ finrank ℝ W = (-1) ^ finrank ℝ V * LinearMap.det f := by
  have hle : W ≤ W.comap f := fun v hv => by
    rw [Submodule.mem_comap, (hW v).1 hv]
    exact hv
  have h1 : f.restrict hle = 1 := LinearMap.ext fun v => Subtype.ext ((hW v).1 v.2)
  have h2 : W.mapQ W f hle ^ m = 1 := by
    rw [← Submodule.mapQ_pow]
    refine LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := W.mkQ_surjective x
    change W.mkQ ((f ^ m) v) = W.mkQ v
    rw [hf]
    rfl
  have h3 : ∀ x, W.mapQ W f hle x = x → x = 0 := by
    intro x hx
    obtain ⟨v, rfl⟩ := W.mkQ_surjective x
    have hv : f v - v ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hx
    have hk : ∀ k : ℕ, (f ^ k) v = v + (k : ℝ) • (f v - v) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, (hW _).1 hv, Nat.cast_succ,
          add_smul, one_smul]
        abel
    have h4 := hk m
    rw [hf, one_apply_eq_self, left_eq_add, smul_eq_zero] at h4
    have h5 := h4.resolve_left (Nat.cast_ne_zero.2 hm)
    exact (Submodule.Quotient.mk_eq_zero W).2 ((hW v).2 (sub_eq_zero.1 h5))
  rw [LinearMap.det_eq_det_mul_det W f hle, h1, map_one, one_mul,
    linearMap_det_eq_neg_one_pow hm h2 h3, ← W.finrank_quotient_add_finrank, pow_add,
    mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Linear

end TopComb
