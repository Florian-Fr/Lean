module

public import HypercubeHalving.NorthFacing

/-!
# From north-facing frames of `ℝ^{d+1}` to frames of `ℝ^d`

Let `p = (v₀, …, v_d)` be a north-facing frame, and let `s = ⟪v₀, N⟫` and `t = ⟪v_d, N⟫`. Then
`s² + t² = 1`, and the vector `w = t v₀ - s v_d` is a unit vector in `span {v₀, v_d}` orthogonal to
`N`. For `m < d` the vectors `w, v₁, …, v_m` are an orthonormal frame `lower p` of `ℝ^d = N^⊥`. Its
span is the subspace `L(p)` of the proof of Theorem 1 of arXiv:2612.31138, for `k = m + 1`. For
`s ≠ 0` the line `ℝ v₀` meets the hyperplane `ℝ^d × {1}` in `((t / s) w, 1)`.

* `lower_negAt_zero`, `lower_negAt_last`: the change of the sign of `v₀` or of `v_d` changes the
  sign of the first vector of `lower p`; for the signs of the other vectors see `lower_negAt`.
* `mem_range_lower`: a vector `x ∈ ℝ^d` with `(x, 0) ⊥ v_i` for `m < i < d` is in the span of
  `lower p`.
-/

@[expose] public section

noncomputable section

open Set
open TopComb
open scoped Matrix

namespace HypercubeHalving

variable {m d : ℕ}

/-- The number `s = ⟪v₀, N⟫`. -/
def north₀ (p : northFacing d) : ℝ := p.1.vec 0 (Fin.last d)

/-- The number `t = ⟪v_d, N⟫`. -/
def north₁ (p : northFacing d) : ℝ := p.1.vec (Fin.last d) (Fin.last d)

theorem continuous_north₀ : Continuous (north₀ (d := d)) :=
  (continuous_apply _).comp ((continuous_apply _).comp
    ((Z2.Stiefel.continuous_vec _ _).comp continuous_subtype_val))

theorem continuous_north₁ : Continuous (north₁ (d := d)) :=
  (continuous_apply _).comp ((continuous_apply _).comp
    ((Z2.Stiefel.continuous_vec _ _).comp continuous_subtype_val))

theorem last_ne_zero (h : m + 1 ≤ d) : Fin.last d ≠ 0 := fun e => by
  have := congrArg Fin.val e
  simp at this
  omega

theorem north_sq (h : m + 1 ≤ d) (p : northFacing d) : north₀ p ^ 2 + north₁ p ^ 2 = 1 := by
  have h1 := congrFun (sum_dotProduct_smul_vec p.1 (north d)) (Fin.last d)
  rw [Finset.sum_apply, Finset.sum_eq_add 0 (Fin.last d) (last_ne_zero h).symm
    (fun i _ hi => by
      simp [dotProduct_north, mem_northFacing_iff.1 p.2 i hi.1 hi.2]) (by simp) (by simp)] at h1
  simpa [dotProduct_north, north, north₀, north₁, sq] using h1

/-- The vectors `w = t v₀ - s v_d, v₁, …, v_m` in `ℝ^{d+1}`. -/
def lowerVec (h : m + 1 ≤ d) (p : northFacing d) (i : Fin (m + 1)) : Fin (d + 1) → ℝ :=
  if i = 0 then north₁ p • p.1.vec 0 - north₀ p • p.1.vec (Fin.last d)
  else p.1.vec (i.castLE (by omega))

theorem castLE_ne_zero (h : m + 1 ≤ d) {i : Fin (m + 1)} (hi : i ≠ 0) :
    i.castLE (show m + 1 ≤ d + 1 by omega) ≠ 0 := fun e =>
  hi (Fin.ext (by simpa using congrArg Fin.val e))

theorem castLE_ne_last (h : m + 1 ≤ d) (i : Fin (m + 1)) :
    i.castLE (show m + 1 ≤ d + 1 by omega) ≠ Fin.last d := fun e => by
  have := congrArg Fin.val e
  have := i.isLt
  simp at *
  omega

theorem lowerVec_last (h : m + 1 ≤ d) (p : northFacing d) (i : Fin (m + 1)) :
    lowerVec h p i (Fin.last d) = 0 := by
  by_cases hi : i = 0
  · simp only [lowerVec, hi, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change north₁ p * north₀ p - north₀ p * north₁ p = 0
    ring
  · simp only [lowerVec, hi, ↓reduceIte]
    exact mem_northFacing_iff.1 p.2 _ (castLE_ne_zero h hi) (castLE_ne_last h i)

theorem lowerVec_dotProduct (h : m + 1 ≤ d) (p : northFacing d) (i j : Fin (m + 1)) :
    lowerVec h p i ⬝ᵥ lowerVec h p j = if i = j then 1 else 0 := by
  have hl := last_ne_zero h
  have hs := north_sq h p
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp only [lowerVec, hi, hj, ↓reduceIte, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, vec_dotProduct_vec, hl, hl.symm, smul_eq_mul]
    linarith
  · simp [lowerVec, hi, hj, sub_dotProduct, smul_dotProduct, vec_dotProduct_vec,
      (castLE_ne_zero h hj).symm, (castLE_ne_last h j).symm, Ne.symm hj]
  · simp [lowerVec, hi, hj, dotProduct_sub, dotProduct_smul, vec_dotProduct_vec,
      castLE_ne_zero h hi, castLE_ne_last h i]
  · simp [lowerVec, hi, hj, vec_dotProduct_vec, (Fin.castLE_injective _).eq_iff]

/-- The orthonormal frame `(w, v₁, …, v_m)` of `ℝ^d`, `w = t v₀ - s v_d`, of a north-facing frame.
-/
def lower (h : m + 1 ≤ d) (p : northFacing d) : Stiefel (m + 1) d :=
  (⟨fun i a => lowerVec h p i a.castSucc, by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← lowerVec_dotProduct h p i j, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, dotProduct, dotProduct, Fin.sum_univ_castSucc, lowerVec_last, zero_mul,
      add_zero]⟩ : TauCeti.finiteOrthonormalFrame ℝ (m + 1) d)

theorem lower_vec (h : m + 1 ≤ d) (p : northFacing d) (i : Fin (m + 1)) (a : Fin d) :
    (lower h p).vec i a = lowerVec h p i a.castSucc := rfl

theorem continuous_lower (h : m + 1 ≤ d) : Continuous (lower h) := by
  have hc (i j : Fin (d + 1)) : Continuous fun p : northFacing d => p.1.vec i j :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((Z2.Stiefel.continuous_vec _ _).comp continuous_subtype_val))
  refine (continuous_pi fun i => continuous_pi fun a => ?_).subtype_mk _
  by_cases hi : i = 0
  · simp only [lowerVec, hi, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (continuous_north₁.mul (hc _ _)).sub (continuous_north₀.mul (hc _ _))
  · simp only [lowerVec, hi, ↓reduceIte]
    exact hc _ _

/-! ### Signs -/

theorem negAt_vec_self (p : northFacing d) (i : Fin (d + 1)) :
    (negAt i p).1.vec i = -p.1.vec i := Z2.Stiefel.negAt_vec_self _ _

theorem negAt_vec_of_ne (p : northFacing d) {i j : Fin (d + 1)} (h : j ≠ i) :
    (negAt i p).1.vec j = p.1.vec j := Z2.Stiefel.negAt_vec_of_ne _ h

theorem lower_negAt_zero (h : m + 1 ≤ d) (p : northFacing d) :
    lower h (negAt 0 p) = (lower h p).negAt 0 ∧ north₀ (negAt 0 p) = -north₀ p ∧
      north₁ (negAt 0 p) = north₁ p := by
  have h0 : north₀ (negAt 0 p) = -north₀ p := by simp [north₀, negAt_vec_self]
  have h1 : north₁ (negAt 0 p) = north₁ p := by
    simp only [north₁, negAt_vec_of_ne p (last_ne_zero h)]
  refine ⟨Z2.Stiefel.ext (funext fun i => funext fun a => ?_), h0, h1⟩
  by_cases hi : i = 0
  · subst hi
    rw [Z2.Stiefel.negAt_vec_self, Pi.neg_apply, lower_vec, lower_vec]
    simp only [lowerVec, ↓reduceIte, h0, h1, negAt_vec_self, negAt_vec_of_ne p (last_ne_zero h),
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · rw [Z2.Stiefel.negAt_vec_of_ne _ hi, lower_vec, lower_vec]
    simp only [lowerVec, hi, ↓reduceIte, negAt_vec_of_ne p (castLE_ne_zero h hi)]

theorem lower_negAt_last (h : m + 1 ≤ d) (p : northFacing d) :
    lower h (negAt (Fin.last d) p) = (lower h p).negAt 0 ∧
      north₀ (negAt (Fin.last d) p) = north₀ p ∧ north₁ (negAt (Fin.last d) p) = -north₁ p := by
  have h0 : north₀ (negAt (Fin.last d) p) = north₀ p := by
    simp only [north₀, negAt_vec_of_ne p (last_ne_zero h).symm]
  have h1 : north₁ (negAt (Fin.last d) p) = -north₁ p := by simp [north₁, negAt_vec_self]
  refine ⟨Z2.Stiefel.ext (funext fun i => funext fun a => ?_), h0, h1⟩
  by_cases hi : i = 0
  · subst hi
    rw [Z2.Stiefel.negAt_vec_self, Pi.neg_apply, lower_vec, lower_vec]
    simp only [lowerVec, ↓reduceIte, h0, h1, negAt_vec_self,
      negAt_vec_of_ne p (last_ne_zero h).symm, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  · rw [Z2.Stiefel.negAt_vec_of_ne _ hi, lower_vec, lower_vec]
    simp only [lowerVec, hi, ↓reduceIte, negAt_vec_of_ne p (castLE_ne_last h i)]

/-- The change of the sign of `v_j`, `0 < j < d`, changes the sign of at most one vector of
`lower p`, which is not the first one. -/
theorem lower_negAt (h : m + 1 ≤ d) (p : northFacing d) {j : Fin (d + 1)} (h0 : j ≠ 0)
    (h1 : j ≠ Fin.last d) :
    (lower h (negAt j p) = lower h p ∨ ∃ i ≠ 0, lower h (negAt j p) = (lower h p).negAt i) ∧
      north₀ (negAt j p) = north₀ p ∧ north₁ (negAt j p) = north₁ p := by
  have e0 : north₀ (negAt j p) = north₀ p := by simp only [north₀, negAt_vec_of_ne p h0.symm]
  have e1 : north₁ (negAt j p) = north₁ p := by simp only [north₁, negAt_vec_of_ne p h1.symm]
  have hz (a : Fin d) : (lower h (negAt j p)).vec 0 a = (lower h p).vec 0 a := by
    rw [lower_vec, lower_vec]
    simp only [lowerVec, ↓reduceIte, e0, e1, negAt_vec_of_ne p h0.symm, negAt_vec_of_ne p h1.symm]
  refine ⟨?_, e0, e1⟩
  by_cases hj : (j : ℕ) < m + 1
  · refine Or.inr ⟨⟨j, hj⟩, fun e => h0 (Fin.ext (by simpa using congrArg Fin.val e)),
      Z2.Stiefel.ext (funext fun i => funext fun a => ?_)⟩
    by_cases hi : i = ⟨j, hj⟩
    · have hi0 : i ≠ 0 := fun e => h0 (Fin.ext (by rw [hi] at e; simpa using congrArg Fin.val e))
      have hij : i.castLE (show m + 1 ≤ d + 1 by omega) = j := by rw [hi]; rfl
      rw [← hi, Z2.Stiefel.negAt_vec_self, Pi.neg_apply, lower_vec, lower_vec]
      simp only [lowerVec, hi0, ↓reduceIte, hij, negAt_vec_self, Pi.neg_apply]
    · rw [Z2.Stiefel.negAt_vec_of_ne _ hi]
      by_cases hi0 : i = 0
      · rw [hi0, hz]
      · rw [lower_vec, lower_vec]
        simp only [lowerVec, hi0, ↓reduceIte]
        rw [negAt_vec_of_ne p fun e => hi (Fin.ext (by simpa using congrArg Fin.val e))]
  · refine Or.inl (Z2.Stiefel.ext (funext fun i => funext fun a => ?_))
    by_cases hi0 : i = 0
    · rw [hi0, hz]
    · rw [lower_vec, lower_vec]
      simp only [lowerVec, hi0, ↓reduceIte]
      rw [negAt_vec_of_ne p fun e => hj (by rw [← e]; exact i.isLt)]

/-! ### The span -/

/-- A vector `x ∈ ℝ^d` with `(x, 0) ⊥ v_i` for all `m < i < d` is in the span of `lower p`. -/
theorem mem_range_lower (h : m + 1 ≤ d) (p : northFacing d) (x : E d)
    (hx : ∀ i : Fin (d + 1), m < i → i ≠ Fin.last d →
      p.1.vec i ⬝ᵥ (Fin.snoc (WithLp.ofLp x) 0 : Fin (d + 1) → ℝ) = 0) :
    x ∈ LinearMap.range (frameMap (lower h p)).toLinearMap := by
  set y : Fin (d + 1) → ℝ := Fin.snoc (WithLp.ofLp x) 0 with hy
  have hyl : y (Fin.last d) = 0 := by simp [hy]
  have hl := last_ne_zero h
  -- the coordinates of `x`
  let c : Fin (d + 1) → ℝ := fun i => p.1.vec i ⬝ᵥ y
  have hsum := sum_dotProduct_smul_vec p.1 y
  have hs := north_sq h p
  let e : Fin (m + 1) → ℝ := fun i =>
    if i = 0 then c 0 * north₁ p - c (Fin.last d) * north₀ p else c (i.castLE (by omega))
  have hnorth : c 0 * north₀ p + c (Fin.last d) * north₁ p = 0 := by
    have h1 := congrFun hsum (Fin.last d)
    rw [Finset.sum_apply, Finset.sum_eq_add 0 (Fin.last d) hl.symm
      (fun i _ hi => by simp [mem_northFacing_iff.1 p.2 i hi.1 hi.2]) (by simp) (by simp), hyl]
      at h1
    exact h1
  have hyy : ∑ i, e i • lowerVec h p i = y := by
    rw [← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (m + 1))),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (d + 1))),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hl, Finset.mem_univ (Fin.last d)⟩),
      add_assoc]
    congr 1
    · refine Finset.sum_of_injOn (Fin.castLE (show m + 1 ≤ d + 1 by omega))
        (Fin.castLE_injective _).injOn ?_ ?_ ?_
      · intro i hi
        have hi : i ≠ 0 := by simpa using hi
        simpa using ⟨castLE_ne_zero h hi, castLE_ne_last h i⟩
      · intro i hi hi'
        have hi : i ≠ 0 ∧ i ≠ Fin.last d := by simpa [and_comm] using hi
        have him : m < i := by
          by_contra hle
          refine hi' ⟨⟨i, by omega⟩, ?_, rfl⟩
          refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hi.1 ?_, Finset.mem_univ _⟩)
          exact Fin.ext (by simpa using congrArg (Fin.val (n := m + 1)) e)
        rw [hx i him hi.2, zero_smul]
      · intro i hi
        have hi : i ≠ 0 := by simpa using hi
        simp only [e, lowerVec, hi, ↓reduceIte, c]
    · simp only [e, lowerVec, ↓reduceIte]
      ext a
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      change _ = c (Fin.last d) * _ + c 0 * _
      linear_combination (p.1.vec 0 a * c 0 + p.1.vec (Fin.last d) a * c (Fin.last d)) * hs -
        (p.1.vec 0 a * north₀ p + p.1.vec (Fin.last d) a * north₁ p) * hnorth
  refine ⟨WithLp.toLp 2 e, ?_⟩
  change frameMap (lower h p) _ = x
  rw [frameMap_apply]
  ext a
  have h2 := congrFun hyy a.castSucc
  rw [Finset.sum_apply] at h2
  simpa [hy, lower_vec] using h2

end HypercubeHalving
