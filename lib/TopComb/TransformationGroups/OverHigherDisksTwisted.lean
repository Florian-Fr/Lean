module

public import TopComb.TransformationGroups.OverHigherDisksClasses
public import TopComb.TransformationGroups.TwistedProduct

/-!
# Extending the group: `O(n + 2) ×_{O(n + 1)} X`

Exercise V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 295, second part: for every space `X` of the exercise, `O(n + 2) ×_{O(n + 1)} X` is
equivalent to `O(n + 2) ×_{O(n - 1)} S^{n + k - 1}`
(`TopComb.exists_twistedProduct_homeomorph_sphere`).

Let `O(N) ⊆ O(N + l)` be the subgroup fixing the first `l` basis vectors
(`TopComb.orthogonalStabilizerEquiv`). For a map `v` to the unit ball of `ℝ^{m+1}` put
`X(v) = {(x, M) | MᵀM = 1 - v(x) v(x)ᵀ}`, `M` an `N × (m + 1)` matrix. Then
`[g, (x, M)] ↦ (x, g (1 ⊕ M))` is an equivariant homeomorphism `O(N + l) ×_{O(N)} X(v) ≅ X(0 ⊕ v)`
(`TopComb.exists_twistedProduct_defectSpace`). For `X = X_φ`, `φ : S^k → S²`, and `l = 1` this
gives the space of the map `S^k → S³`, `b ↦ (0, φ(b))`, which is homotopic to a constant map; for
the sphere `S^{n+k-1} = {(v, y) ∈ ℝ^{n-1} × ℝ^{k+1} | |v|² = 1 - |y|²}` and `l = 3` it gives the
space of a constant map `S^k → S³`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix unitInterval Module Topology Filter

namespace TopComb

/-! ### Block matrices -/

section Blocks

variable {a b l : ℕ}

variable (a b l) in
/-- The `a × b` matrix `(e_l, …, e_{l+b-1})`. -/
def shiftMatrix : Matrix (Fin a) (Fin b) ℝ :=
  fun i j => if (i : ℕ) = j + l then 1 else 0

theorem shiftMatrix_apply (i : Fin a) (j : Fin b) :
    shiftMatrix a b l i j = if (i : ℕ) = j + l then 1 else 0 :=
  rfl

theorem mul_shiftMatrix_apply (h : a = b + l) {ι : Type*} (A : Matrix ι (Fin a) ℝ) (i : ι)
    (j : Fin b) : (A * shiftMatrix a b l) i j = A i ⟨j + l, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j + l, by omega⟩]
  · rw [shiftMatrix_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [shiftMatrix_apply, ite_eq_right fun h' => hc (Fin.ext h'), mul_zero]
  · exact fun h' => absurd (Finset.mem_univ _) h'

theorem transpose_shiftMatrix_mul (h : a = b + l) :
    (shiftMatrix a b l)ᵀ * shiftMatrix a b l = 1 := by
  ext i j
  rw [mul_shiftMatrix_apply h, transpose_apply, shiftMatrix_apply, Matrix.one_apply]
  simp [Fin.ext_iff, eq_comm]

theorem transpose_frame_mul_frame_self (h : a = b + l) :
    (frameMatrix a l l)ᵀ * frameMatrix a l l = 1 := by
  rw [transpose_frameMatrix_mul (by omega), ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i => ite_eq_left i.2)

theorem transpose_frame_mul_shiftMatrix (h : a = b + l) :
    (frameMatrix a l l)ᵀ * shiftMatrix a b l = 0 := by
  ext i j
  rw [mul_shiftMatrix_apply h, transpose_apply, frameMatrix_apply, ite_eq_right, Matrix.zero_apply]
  have := i.2
  simp only [not_and]
  omega

theorem transpose_shiftMatrix_mul_frame (h : a = b + l) :
    (shiftMatrix a b l)ᵀ * frameMatrix a l l = 0 := by
  rw [← transpose_transpose ((shiftMatrix a b l)ᵀ * _), transpose_mul, transpose_transpose,
    transpose_frame_mul_shiftMatrix h, transpose_zero]

theorem frame_mul_transpose_add (h : a = b + l) :
    frameMatrix a l l * (frameMatrix a l l)ᵀ + shiftMatrix a b l * (shiftMatrix a b l)ᵀ = 1 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) < l
  · rw [Finset.sum_eq_single ⟨i, hi⟩, Finset.sum_eq_zero, add_zero, frameMatrix_apply,
      transpose_apply, frameMatrix_apply, ite_eq_left ⟨rfl, hi⟩, one_mul]
    · simp [Fin.ext_iff, hi, eq_comm]
    · intro c _
      rw [shiftMatrix_apply, ite_eq_right (by omega), zero_mul]
    · intro c _ hc
      rw [frameMatrix_apply, ite_eq_right (fun h' => hc (Fin.ext h'.1.symm)), zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · have hi2 := i.2
    rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single ⟨i - l, by omega⟩, shiftMatrix_apply,
      transpose_apply, shiftMatrix_apply, ite_eq_left (by simp only; omega), one_mul]
    · have : (j : ℕ) = i - l + l ↔ i = j := by
        rw [Fin.ext_iff]
        omega
      simp only [this]
    · intro c _ hc
      rw [shiftMatrix_apply, ite_eq_right (fun h' => hc (Fin.ext (by simp only; omega))), zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
    · intro c _
      have := c.2
      rw [frameMatrix_apply, ite_eq_right (by omega), zero_mul]

end Blocks

/-! ### `O(N) ≅` the subgroup of `O(N + l)` fixing `e₀, …, e_{l-1}` -/

section Group

variable {N N' l : ℕ}

/-- `F = (e₀, …, e_{l-1})`. -/
local notation "F" => frameMatrix N' l l

/-- `U = (e_l, …, e_{N'-1})`. -/
local notation "U" => shiftMatrix N' N l

theorem stabilizer_mul_frame (hN : N' = N + l) (h : orthogonalStabilizer N' l) :
    h.1.1 * F = F :=
  (mul_frameMatrix_eq_iff (by omega) le_rfl).2 h.2

theorem transpose_frame_mul_stabilizer (hN : N' = N + l) (h : orthogonalStabilizer N' l) :
    (F)ᵀ * h.1.1 = (F)ᵀ := by
  have h1 := congrArg Matrix.transpose (stabilizer_mul_frame hN h⁻¹)
  rw [transpose_mul] at h1
  exact h1

/-- `h U = U (Uᵀ h U)` for `h` fixing `e₀, …, e_{l-1}`. -/
theorem stabilizer_mul_shiftMatrix (hN : N' = N + l) (h : orthogonalStabilizer N' l) :
    h.1.1 * U = U * ((U)ᵀ * (h.1.1 * U)) := by
  have h1 : (F * (F)ᵀ + U * (U)ᵀ) * (h.1.1 * U) = h.1.1 * U := by
    rw [frame_mul_transpose_add hN, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.mul_assoc F, ← Matrix.mul_assoc (F)ᵀ,
    transpose_frame_mul_stabilizer hN, transpose_frame_mul_shiftMatrix hN, Matrix.mul_zero,
    zero_add, Matrix.mul_assoc] at h1
  exact h1.symm

theorem lowerBlock_mem (hN : N' = N + l) (h : orthogonalStabilizer N' l) :
    (U)ᵀ * (h.1.1 * U) ∈ orthogonalGroup (Fin N) ℝ := by
  rw [mem_orthogonalGroup_iff']
  have h1 : (h.1.1 * U)ᵀ * (h.1.1 * U) = 1 := by
    rw [transpose_mul_self_smul, transpose_shiftMatrix_mul hN]
  rw [transpose_mul (U)ᵀ, transpose_transpose, Matrix.mul_assoc,
    ← stabilizer_mul_shiftMatrix hN, h1]

variable (N' l) in
/-- The matrix `1 ⊕ B = F Fᵀ + U B Uᵀ`. -/
def blockSum (B : orthogonalGroup (Fin N) ℝ) : Matrix (Fin N') (Fin N') ℝ :=
  F * (F)ᵀ + U * B.1 * (U)ᵀ

theorem blockSum_mul_frame (hN : N' = N + l) (B : orthogonalGroup (Fin N) ℝ) :
    blockSum N' l B * F = F := by
  rw [blockSum, Matrix.add_mul, Matrix.mul_assoc, transpose_frame_mul_frame_self hN,
    Matrix.mul_one, Matrix.mul_assoc, transpose_shiftMatrix_mul_frame hN, Matrix.mul_zero,
    add_zero]

theorem blockSum_mul_shiftMatrix (hN : N' = N + l) (B : orthogonalGroup (Fin N) ℝ) :
    blockSum N' l B * U = U * B.1 := by
  rw [blockSum, Matrix.add_mul, Matrix.mul_assoc, transpose_frame_mul_shiftMatrix hN,
    Matrix.mul_zero, Matrix.mul_assoc, transpose_shiftMatrix_mul hN, Matrix.mul_one, zero_add]

theorem blockSum_mem (hN : N' = N + l) (B : orthogonalGroup (Fin N) ℝ) :
    blockSum N' l B ∈ orthogonalGroup (Fin N') ℝ := by
  rw [mem_orthogonalGroup_iff]
  have h : (blockSum N' l B)ᵀ = F * (F)ᵀ + U * (B.1ᵀ * (U)ᵀ) := by
    rw [blockSum, transpose_add, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose]
  rw [h, Matrix.mul_add, ← Matrix.mul_assoc, blockSum_mul_frame hN, ← Matrix.mul_assoc,
    blockSum_mul_shiftMatrix hN, Matrix.mul_assoc U, ← Matrix.mul_assoc B.1,
    orthogonalGroup_mul_transpose, Matrix.one_mul, frame_mul_transpose_add hN]

variable (N l) in
/-- **`O(N) ≅ {g ∈ O(N + l) | g e_i = e_i for i < l}`**, `B ↦ 1 ⊕ B`: the standard inclusion
`O(N) ⊆ O(N + l)`. The isomorphism takes `1 ⊕ B` to `B`. -/
def orthogonalStabilizerEquiv (hN : N' = N + l) :
    orthogonalStabilizer N' l ≃* orthogonalGroup (Fin N) ℝ where
  toFun h := ⟨(U)ᵀ * (h.1.1 * U), lowerBlock_mem hN h⟩
  invFun B := ⟨⟨blockSum N' l B, blockSum_mem hN B⟩,
    (mul_frameMatrix_eq_iff (by omega) le_rfl).1 (blockSum_mul_frame hN B)⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    change F * (F)ᵀ + U * ((U)ᵀ * (h.1.1 * U)) * (U)ᵀ = h.1.1
    rw [← stabilizer_mul_shiftMatrix hN, Matrix.mul_assoc h.1.1]
    have h1 := congrArg (h.1.1 * ·) (frame_mul_transpose_add hN)
    simp only [Matrix.mul_add, Matrix.mul_one] at h1
    rwa [← Matrix.mul_assoc h.1.1 F, stabilizer_mul_frame hN] at h1
  right_inv B := by
    apply Subtype.ext
    change (U)ᵀ * (blockSum N' l B * U) = B.1
    rw [blockSum_mul_shiftMatrix hN, ← Matrix.mul_assoc, transpose_shiftMatrix_mul hN,
      Matrix.one_mul]
  map_mul' h h' := by
    apply Subtype.ext
    change (U)ᵀ * (h.1.1 * h'.1.1 * U) = (U)ᵀ * (h.1.1 * U) * ((U)ᵀ * (h'.1.1 * U))
    rw [Matrix.mul_assoc (U)ᵀ (h.1.1 * U), Matrix.mul_assoc h.1.1 U,
      ← stabilizer_mul_shiftMatrix hN h', Matrix.mul_assoc]

theorem mul_shiftMatrix_eq (hN : N' = N + l) (h : orthogonalStabilizer N' l) :
    h.1.1 * U = U * (orthogonalStabilizerEquiv N l hN h).1 :=
  stabilizer_mul_shiftMatrix hN h

theorem continuous_orthogonalStabilizerEquiv (hN : N' = N + l) :
    Continuous (orthogonalStabilizerEquiv N l hN) :=
  (continuous_const.matrix_mul ((continuous_subtype_val.comp continuous_subtype_val).matrix_mul
    continuous_const)).subtype_mk _

/-- **An `O(N)`-space as a space over the subgroup `O(N) ⊆ O(N + l)`**: `1 ⊕ B` acts as `B`. -/
abbrev orthogonalSubgroupAction (hN : N' = N + l) (X : Type*)
    [MulAction (orthogonalGroup (Fin N) ℝ) X] : MulAction (orthogonalStabilizer N' l) X :=
  MulAction.compHom X (orthogonalStabilizerEquiv N l hN).toMonoidHom

end Group

/-! ### `O(N + l) ×_{O(N)} X(v) ≅ X(0 ⊕ v)` -/

section Defect

variable {N N' l m m' : ℕ} {X : Type*} [TopologicalSpace X]

/-- `F = (e₀, …, e_{l-1})`, with `N'` rows. -/
local notation "F" => frameMatrix N' l l

/-- `U = (e_l, …, e_{N'-1})`, with `N'` rows. -/
local notation "U" => shiftMatrix N' N l

/-- `F = (e₀, …, e_{l-1})`, with `m' + 1` rows. -/
local notation "F'" => frameMatrix (m' + 1) l l

/-- `U = (e_l, …, e_{m'})`, with `m' + 1` rows. -/
local notation "U'" => shiftMatrix (m' + 1) (m + 1) l

variable (N' l m') in
/-- The matrix `1 ⊕ M = F F'ᵀ + U M U'ᵀ`. -/
def blockFrame (M : Matrix (Fin N) (Fin (m + 1)) ℝ) : Matrix (Fin N') (Fin (m' + 1)) ℝ :=
  F * (F')ᵀ + U * M * (U')ᵀ

theorem blockFrame_mul_frame (hm : m' + 1 = m + 1 + l) (M : Matrix (Fin N) (Fin (m + 1)) ℝ) :
    blockFrame N' l m' M * F' = F := by
  rw [blockFrame, Matrix.add_mul, Matrix.mul_assoc, transpose_frame_mul_frame_self hm,
    Matrix.mul_one, Matrix.mul_assoc, transpose_shiftMatrix_mul_frame hm, Matrix.mul_zero,
    add_zero]

theorem blockFrame_mul_shiftMatrix (hm : m' + 1 = m + 1 + l)
    (M : Matrix (Fin N) (Fin (m + 1)) ℝ) : blockFrame N' l m' M * U' = U * M := by
  rw [blockFrame, Matrix.add_mul, Matrix.mul_assoc, transpose_frame_mul_shiftMatrix hm,
    Matrix.mul_zero, Matrix.mul_assoc, transpose_shiftMatrix_mul hm, Matrix.mul_one, zero_add]

theorem eq_of_mul_frame_of_mul_shiftMatrix (hm : m' + 1 = m + 1 + l) {ι : Type*}
    {A B : Matrix ι (Fin (m' + 1)) ℝ} (h₁ : A * F' = B * F') (h₂ : A * U' = B * U') : A = B := by
  rw [← Matrix.mul_one A, ← Matrix.mul_one B, ← frame_mul_transpose_add hm, Matrix.mul_add,
    Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h₁, h₂]

theorem transpose_blockFrame_mul (hN : N' = N + l) (hm : m' + 1 = m + 1 + l)
    {w : EuclideanSpace ℝ (Fin (m + 1))} {w' : EuclideanSpace ℝ (Fin (m' + 1))}
    (hw : outer w' = U' * outer w * (U')ᵀ) {M : Matrix (Fin N) (Fin (m + 1)) ℝ}
    (hM : Mᵀ * M = 1 - outer w) :
    (blockFrame N' l m' M)ᵀ * blockFrame N' l m' M = 1 - outer w' := by
  have hT : (blockFrame N' l m' M)ᵀ = F' * (F)ᵀ + U' * (U * M)ᵀ := by
    rw [blockFrame, transpose_add, transpose_mul, transpose_transpose, transpose_mul _ (U')ᵀ,
      transpose_transpose]
  refine eq_of_mul_frame_of_mul_shiftMatrix hm ?_ ?_
  · rw [Matrix.mul_assoc, blockFrame_mul_frame hm, hT, Matrix.add_mul, Matrix.mul_assoc,
      transpose_frame_mul_frame_self hN, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      transpose_shiftMatrix_mul_frame hN, hw, Matrix.sub_mul, Matrix.mul_assoc _ _ F',
      transpose_shiftMatrix_mul_frame hm]
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero, sub_zero]
  · rw [Matrix.mul_assoc, blockFrame_mul_shiftMatrix hm, hT, Matrix.add_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (F)ᵀ, transpose_frame_mul_shiftMatrix hN, transpose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (U)ᵀ, transpose_shiftMatrix_mul hN, Matrix.one_mul, hM,
      hw, Matrix.sub_mul, Matrix.mul_assoc _ _ U', transpose_shiftMatrix_mul hm]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, zero_add,
      Matrix.mul_sub]

theorem mul_blockFrame (hN : N' = N + l) (h : orthogonalStabilizer N' l)
    (M : Matrix (Fin N) (Fin (m + 1)) ℝ) :
    h.1.1 * blockFrame N' l m' M =
      blockFrame N' l m' ((orthogonalStabilizerEquiv N l hN h).1 * M) := by
  rw [blockFrame, Matrix.mul_add, ← Matrix.mul_assoc, stabilizer_mul_frame hN, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, mul_shiftMatrix_eq hN, blockFrame, Matrix.mul_assoc U]

/-- **`O(N + l) ×_{O(N)} X(v) ≅ X(0 ⊕ v)`.** Let `v` be a map from a compact Hausdorff space `X` to
`ℝ^{m+1}` and `v' = 0 ⊕ v : X → ℝ^{m+1+l}`, the first `l` coordinates being `0`. Then
`[g, (x, M)] ↦ (x, g (1 ⊕ M))` is an `O(N + l)`-equivariant homeomorphism of
`O(N + l) ×_{O(N)} X(v)` with `X(v')`. -/
theorem exists_twistedProduct_defectSpace [CompactSpace X] [T2Space X] (hN : N' = N + l)
    (hm : m' + 1 = m + 1 + l) (v : C(X, EuclideanSpace ℝ (Fin (m + 1))))
    (v' : C(X, EuclideanSpace ℝ (Fin (m' + 1))))
    (hv : ∀ x, outer (v' x) = U' * outer (v x) * (U')ᵀ) :
    letI := orthogonalSubgroupAction hN (DefectSpace N v)
    ∃ e : TwistedProduct (orthogonalStabilizer N' l) (DefectSpace N v) ≃ₜ DefectSpace N' v',
      (∀ (g : orthogonalGroup (Fin N') ℝ) z, e (g • z) = g • e z) ∧
        ∀ g p, (e (TwistedProduct.mk g p)).base = p.base := by
  let _ := orthogonalSubgroupAction hN (DefectSpace N v)
  have : ContinuousConstSMul (orthogonalStabilizer N' l) (DefectSpace N v) :=
    ⟨fun h => continuous_const_smul (orthogonalStabilizerEquiv N l hN h)⟩
  have hsm : ∀ (h : orthogonalStabilizer N' l) (p : DefectSpace N v),
      h • p = orthogonalStabilizerEquiv N l hN h • p := fun _ _ => rfl
  have hF : ∀ (g : orthogonalGroup (Fin N') ℝ) (p : DefectSpace N v),
      (g.1 * blockFrame N' l m' p.mat)ᵀ * (g.1 * blockFrame N' l m' p.mat) =
        1 - outer (v' p.base) := fun g p => by
    rw [transpose_mul_self_smul, transpose_blockFrame_mul hN hm (hv _) p.transpose_mat_mul]
  have hlift : ∀ (g : orthogonalGroup (Fin N') ℝ) (h : orthogonalStabilizer N' l)
      (p : DefectSpace N v),
      DefectSpace.mk (v := v') p.base ((g * h.1).1 * blockFrame N' l m' p.mat) (hF (g * h.1) p) =
        DefectSpace.mk (h • p).base (g.1 * blockFrame N' l m' (h • p).mat) (hF g (h • p)) :=
    fun g h p => by
      apply DefectSpace.ext
      · rw [DefectSpace.base_mk, DefectSpace.base_mk, hsm, DefectSpace.base_smul]
      · rw [DefectSpace.mat_mk, DefectSpace.mat_mk, hsm, DefectSpace.mat_smul,
          ← mul_blockFrame hN, ← Matrix.mul_assoc]
        rfl
  let f : TwistedProduct (orthogonalStabilizer N' l) (DefectSpace N v) → DefectSpace N' v' :=
    TwistedProduct.lift
      (fun g p => DefectSpace.mk p.base (g.1 * blockFrame N' l m' p.mat) (hF g p)) hlift
  have hf : ∀ g p, f (TwistedProduct.mk g p) =
      DefectSpace.mk p.base (g.1 * blockFrame N' l m' p.mat) (hF g p) :=
    fun g p => TwistedProduct.lift_mk _ _ _ _
  have hfb : ∀ g p, (f (TwistedProduct.mk g p)).base = p.base := fun g p => by
    rw [hf, DefectSpace.base_mk]
  have hfm : ∀ g p, (f (TwistedProduct.mk g p)).mat = g.1 * blockFrame N' l m' p.mat :=
    fun g p => by rw [hf, DefectSpace.mat_mk]
  have hfc : Continuous f := TwistedProduct.continuous_lift
    (DefectSpace.continuous_mk (DefectSpace.continuous_base.comp continuous_snd)
      ((continuous_subtype_val.comp continuous_fst).matrix_mul
        (continuous_const.add ((continuous_const.matrix_mul (DefectSpace.continuous_mat.comp
          continuous_snd)).matrix_mul continuous_const))) fun q => hF q.1 q.2)
  have hinj : Injective f := by
    intro z z' h
    obtain ⟨g, p, rfl⟩ := TwistedProduct.mk_surjective z
    obtain ⟨g', p', rfl⟩ := TwistedProduct.mk_surjective z'
    have hb : p.base = p'.base := by rw [← hfb g, h, hfb]
    have hM : g.1 * blockFrame N' l m' p.mat = g'.1 * blockFrame N' l m' p'.mat := by
      rw [← hfm, h, hfm]
    have h1 := congrArg (· * F') hM
    have h2 := congrArg (· * U') hM
    simp only [Matrix.mul_assoc, blockFrame_mul_frame hm, blockFrame_mul_shiftMatrix hm] at h1 h2
    have h3 : (g⁻¹ * g').1 * F = F := by
      change g.1ᵀ * g'.1 * F = F
      rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, orthogonalGroup_transpose_mul,
        Matrix.one_mul]
    let k : orthogonalStabilizer N' l :=
      ⟨g⁻¹ * g', (mul_frameMatrix_eq_iff (by omega) le_rfl).1 h3⟩
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨k, (mul_inv_cancel_left g g').symm, ?_⟩
    rw [hsm]
    refine DefectSpace.ext (by rw [DefectSpace.base_smul, hb]) ?_
    rw [DefectSpace.mat_smul]
    have h4 : U * p.mat = U * ((orthogonalStabilizerEquiv N l hN k).1 * p'.mat) := by
      rw [← Matrix.mul_assoc, ← mul_shiftMatrix_eq hN]
      change _ = g.1ᵀ * g'.1 * U * p'.mat
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc,
        orthogonalGroup_transpose_mul, Matrix.one_mul]
    have h5 := congrArg ((U)ᵀ * ·) h4
    simpa only [← Matrix.mul_assoc, transpose_shiftMatrix_mul hN, Matrix.one_mul] using h5
  have hsurj : Surjective f := by
    intro q
    have hUF : (U')ᵀ * F' = 0 := transpose_shiftMatrix_mul_frame hm
    have hq := q.transpose_mat_mul
    have h0 : (F)ᵀ * F = (q.mat * F')ᵀ * (q.mat * F') := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc q.matᵀ, hq, hv, Matrix.sub_mul,
        Matrix.mul_assoc _ _ F', hUF, Matrix.mul_zero, sub_zero, Matrix.one_mul,
        transpose_frame_mul_frame_self hN, transpose_frame_mul_frame_self hm]
    obtain ⟨g, hg⟩ := exists_orthogonalGroup_mul_eq h0
    -- the columns `q U'` are orthogonal to `g F`
    have h1 : (F)ᵀ * (g.1ᵀ * (q.mat * U')) = 0 := by
      rw [← Matrix.mul_assoc, ← transpose_mul, hg, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc q.matᵀ, hq, hv, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        transpose_frame_mul_shiftMatrix hm, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (F')ᵀ, transpose_frame_mul_shiftMatrix hm, Matrix.zero_mul, sub_zero]
    have h2 : U * ((U)ᵀ * (g.1ᵀ * (q.mat * U'))) = g.1ᵀ * (q.mat * U') := by
      have h := congrArg (· * (g.1ᵀ * (q.mat * U'))) (frame_mul_transpose_add hN)
      simpa only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, zero_add, Matrix.one_mul]
        using h
    set M := (U)ᵀ * (g.1ᵀ * (q.mat * U')) with hMdef
    have hM : Mᵀ * M = 1 - outer (v q.base) := by
      have h3 : (U * M)ᵀ * (U * M) = Mᵀ * M := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U)ᵀ,
          transpose_shiftMatrix_mul hN, Matrix.one_mul]
      rw [← h3, h2, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc g.1,
        orthogonalGroup_mul_transpose, Matrix.one_mul, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc q.matᵀ, hq, hv, Matrix.sub_mul, Matrix.mul_assoc _ _ U',
        transpose_shiftMatrix_mul hm, Matrix.mul_one, Matrix.mul_sub, Matrix.one_mul,
        ← Matrix.mul_assoc, transpose_shiftMatrix_mul hm, Matrix.one_mul]
    refine ⟨TwistedProduct.mk g (DefectSpace.mk q.base M hM), ?_⟩
    refine DefectSpace.ext (by rw [hfb, DefectSpace.base_mk]) ?_
    rw [hfm, DefectSpace.mat_mk]
    refine eq_of_mul_frame_of_mul_shiftMatrix hm ?_ ?_
    · rw [Matrix.mul_assoc, blockFrame_mul_frame hm, hg]
    · rw [Matrix.mul_assoc, blockFrame_mul_shiftMatrix hm, h2, ← Matrix.mul_assoc,
        orthogonalGroup_mul_transpose, Matrix.one_mul]
  have : CompactSpace (TwistedProduct (orthogonalStabilizer N' l) (DefectSpace N v)) :=
    ⟨by
      rw [← TwistedProduct.isOpenQuotientMap_mk'.surjective.range_eq]
      exact isCompact_range TwistedProduct.continuous_mk'⟩
  refine ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun g z => ?_,
    fun g p => ?_⟩
  · obtain ⟨g', p, rfl⟩ := TwistedProduct.mk_surjective z
    change f (g • TwistedProduct.mk g' p) = g • f (TwistedProduct.mk g' p)
    rw [TwistedProduct.smul_mk]
    apply DefectSpace.ext
    · rw [DefectSpace.base_smul, hfb, hfb]
    · rw [DefectSpace.mat_smul, hfm, hfm, ← Matrix.mul_assoc]
      rfl
  · exact hfb g p

end Defect

/-! ### Suspended maps of spheres -/

section Sphere

variable {k m m' l : ℕ}

/-- The disk `D^{k+1}`. -/
local notation "𝔻" k => closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The sphere `S^k`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- `U' = (e_l, …, e_{m'})`. -/
local notation "U'" => shiftMatrix (m' + 1) (m + 1) l

variable (l m') in
/-- The vector `(0, v) ∈ ℝ^l × ℝ^{m+1}`. -/
def shiftVector (v : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m' + 1)) :=
  WithLp.toLp 2 (U' *ᵥ v.ofLp)

theorem outer_shiftVector (v : EuclideanSpace ℝ (Fin (m + 1))) :
    outer (shiftVector m' l v) = U' * outer v * (U')ᵀ := by
  ext i j
  rw [outer_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, outer_apply, transpose_apply]
  change (∑ a, U' i a * v a) * (∑ b, U' j b * v b) = _
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem norm_shiftVector (hm : m' + 1 = m + 1 + l) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖shiftVector m' l v‖ = ‖v‖ := by
  have h : ‖shiftVector m' l v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← dotProduct_self_eq_norm_sq, ← dotProduct_self_eq_norm_sq]
    change (U' *ᵥ v.ofLp) ⬝ᵥ (U' *ᵥ v.ofLp) = _
    rw [dotProduct_mulVec, vecMul_mulVec, transpose_shiftMatrix_mul hm, vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem shiftVector_smul (t : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    shiftVector m' l (t • v) = t • shiftVector m' l v := by
  apply PiLp.ext
  intro i
  exact congrFun (mulVec_smul U' t v.ofLp) i

theorem continuous_shiftVector : Continuous (shiftVector (m := m) m' l) :=
  (PiLp.continuous_toLp 2 _).comp
    (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))

theorem shiftVector_mem_sphere (hm : m' + 1 = m + 1 + l) (v : 𝕊 m) :
    shiftVector m' l v.1 ∈ 𝕊 m' := by
  rw [mem_sphere_zero_iff_norm, norm_shiftVector hm, norm_eq_of_mem_sphere]

/-- **The map `b ↦ (0, φ(b))`** to `S^{m+l}` of a map `φ` to `S^m`. -/
def shiftSphereMap (hm : m' + 1 = m + 1 + l) (φ : C(𝕊 k, 𝕊 m)) : C(𝕊 k, 𝕊 m') :=
  ⟨fun b => ⟨shiftVector m' l (φ b).1, shiftVector_mem_sphere hm (φ b)⟩,
    (continuous_shiftVector.comp (continuous_subtype_val.comp φ.continuous)).subtype_mk _⟩

theorem sphereConeMap_shiftSphereMap (hm : m' + 1 = m + 1 + l) (φ : C(𝕊 k, 𝕊 m)) (x : 𝔻 k) :
    sphereConeMap (shiftSphereMap hm φ) x = shiftVector m' l (sphereConeMap φ x) := by
  by_cases hx : x.1 = 0
  · rw [sphereConeMap_of_eq_zero _ hx, sphereConeMap_of_eq_zero _ hx]
    have h := shiftVector_smul (m' := m') (l := l) 0 (0 : EuclideanSpace ℝ (Fin (m + 1)))
    rw [zero_smul, zero_smul] at h
    exact h.symm
  · rw [sphereConeMap_of_ne_zero _ hx, sphereConeMap_of_ne_zero _ hx, shiftVector_smul]
    rfl

theorem inner_shiftVector_single (hl : 1 ≤ l) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (shiftVector m' l v) (EuclideanSpace.single 0 1) = 0 := by
  rw [EuclideanSpace.inner_single_right]
  have h : shiftVector m' l v 0 = 0 := by
    change ∑ a, U' 0 a * v a = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [shiftMatrix_apply, ite_eq_right (by simp only [Fin.val_zero]; omega), zero_mul]
  rw [h]
  simp

/-- Maps to a sphere with orthogonal values are homotopic. -/
theorem homotopic_of_inner_eq_zero {f g : C(𝕊 k, 𝕊 m)}
    (h : ∀ b, inner ℝ (f b).1 (g b).1 = 0) : f.Homotopic g := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 * 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
  have hmem : ∀ b, (Real.sqrt 2)⁻¹ • ((f b).1 + (g b).1) ∈ 𝕊 m := fun b => by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_smul, mul_pow, norm_add_sq_real, h, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hc : Continuous fun b => (Real.sqrt 2)⁻¹ • ((f b).1 + (g b).1) := by fun_prop
  let q : C(𝕊 k, 𝕊 m) := ⟨fun b => ⟨_, hmem b⟩, hc.subtype_mk _⟩
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  refine (homotopic_of_inner_pos (g := q) fun b => ?_).trans (homotopic_of_inner_pos fun b => ?_)
  · change 0 < inner ℝ (f b).1 ((Real.sqrt 2)⁻¹ • ((f b).1 + (g b).1))
    rw [inner_smul_right, inner_add_right, h, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    linarith
  · change 0 < inner ℝ ((Real.sqrt 2)⁻¹ • ((f b).1 + (g b).1)) (g b).1
    rw [real_inner_smul_left, inner_add_left, h, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    linarith

/-- **`b ↦ (0, φ(b))` and `b ↦ (0, ψ(b))` are homotopic**: both are homotopic to the constant map
`e₀`. Here `φ : S^k → S^m`, `ψ : S^k → S^{m₂}` and the first `l ≥ 1`, respectively `l₂ ≥ 1`
coordinates are `0`. -/
theorem shiftSphereMap_homotopic {m₂ l₂ : ℕ} (hm : m' + 1 = m + 1 + l) (hl : 1 ≤ l)
    (hm₂ : m' + 1 = m₂ + 1 + l₂) (hl₂ : 1 ≤ l₂) (φ : C(𝕊 k, 𝕊 m)) (ψ : C(𝕊 k, 𝕊 m₂)) :
    (shiftSphereMap hm φ).Homotopic (shiftSphereMap hm₂ ψ) := by
  have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m' + 1))) ∈ 𝕊 m' := by
    rw [mem_sphere_zero_iff_norm]
    simp
  let c : C(𝕊 k, 𝕊 m') := ContinuousMap.const _ ⟨_, he⟩
  exact (homotopic_of_inner_eq_zero (g := c) fun b => inner_shiftVector_single hl _).trans
    (homotopic_of_inner_eq_zero (g := c) fun b => inner_shiftVector_single hl₂ _).symm

end Sphere

/-! ### The sphere `S^{n+k-1} ⊆ ℝ^{n-1} × ℝ^{k+1}` -/

section BlockSphere

variable {r j k : ℕ}

/-- The disk `D^{k+1}`. -/
local notation "𝔻" k => closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The sphere `S^k`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

variable (r j) in
/-- **The unit sphere `S^{r+j-1}` of `ℝ^r × ℝ^j`**, the pairs `(v, y)` with `|v|² + |y|² = 1`. -/
def BlockSphere : Type :=
  {p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin j) // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

namespace BlockSphere

instance : TopologicalSpace (BlockSphere r j) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- **`O(r)` acts on `S^{r+j-1} ⊆ ℝ^r × ℝ^j`** by the standard representation on `ℝ^r` plus the
trivial representation on `ℝ^j`: `g (v, y) = (g v, y)`. -/
instance : MulAction (orthogonalGroup (Fin r) ℝ) (BlockSphere r j) where
  smul g p := ⟨(g • p.1.1, p.1.2), by rw [norm_orthogonalGroup_smul]; exact p.2⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ _) rfl)
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul _ _ _) rfl)

theorem smul_fst (g : orthogonalGroup (Fin r) ℝ) (p : BlockSphere r j) :
    (g • p).1.1 = g • p.1.1 :=
  rfl

theorem smul_snd (g : orthogonalGroup (Fin r) ℝ) (p : BlockSphere r j) : (g • p).1.2 = p.1.2 :=
  rfl

end BlockSphere

theorem outer_fin_one (v : EuclideanSpace ℝ (Fin (0 + 1))) :
    outer v = Matrix.of fun _ _ => ‖v‖ ^ 2 := by
  ext i i'
  rw [Matrix.of_apply, EuclideanSpace.norm_sq_eq, outer_apply, Fin.sum_univ_one,
    Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero i', Real.norm_eq_abs, sq_abs, pow_two]

/-- **`S^{r+k} ≅ X_c`** for a constant map `c : S^k → S⁰`: `(v, y) ↦ (y, v)`, `v` as an `r × 1`
matrix. -/
theorem exists_blockSphere_homeomorph (φ : C(𝕊 k, 𝕊 0)) :
    ∃ e : BlockSphere r (k + 1) ≃ₜ DefectSpace r (sphereConeMap φ),
      (∀ (g : orthogonalGroup (Fin r) ℝ) p, e (g • p) = g • e p) ∧
        ∀ p, (e p).base.1 = p.1.2 := by
  have hcol : ∀ v : EuclideanSpace ℝ (Fin r),
      (Matrix.of fun i (_ : Fin (0 + 1)) => v i)ᵀ * (Matrix.of fun i (_ : Fin (0 + 1)) => v i) =
        Matrix.of fun _ _ => ‖v‖ ^ 2 := fun v => by
    ext i i'
    rw [Matrix.mul_apply, Matrix.of_apply, ← dotProduct_self_eq_norm_sq]
    rfl
  have hle : ∀ p : BlockSphere r (k + 1), p.1.2 ∈ 𝔻 k := fun p => by
    rw [mem_closedBall_zero_iff]
    have := p.2
    nlinarith [sq_nonneg ‖p.1.1‖, norm_nonneg p.1.2]
  have h₁ : ∀ p : BlockSphere r (k + 1), (Matrix.of fun i (_ : Fin (0 + 1)) => p.1.1 i)ᵀ *
      (Matrix.of fun i (_ : Fin (0 + 1)) => p.1.1 i) =
        1 - outer (sphereConeMap φ ⟨p.1.2, hle p⟩) := fun p => by
    rw [hcol, outer_fin_one, norm_sphereConeMap]
    ext i i'
    rw [Matrix.of_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      ite_eq_left (Subsingleton.elim (α := Fin 1) i i')]
    have := p.2
    linarith
  have h₂ : ∀ q : DefectSpace r (sphereConeMap φ),
      ‖(WithLp.toLp 2 fun i => q.mat i 0 : EuclideanSpace ℝ (Fin r))‖ ^ 2 +
        ‖q.base.1‖ ^ 2 = 1 := fun q => by
    have h := congrFun (congrFun q.transpose_mat_mul 0) 0
    rw [outer_fin_one, norm_sphereConeMap, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Matrix.mul_apply] at h
    rw [← dotProduct_self_eq_norm_sq]
    change (∑ i, q.mat i 0 * q.mat i 0) + _ = 1
    change (∑ i, q.mat i 0 * q.mat i 0) = _ at h
    linarith
  let e : BlockSphere r (k + 1) ≃ₜ DefectSpace r (sphereConeMap φ) :=
    { toFun := fun p => DefectSpace.mk ⟨p.1.2, hle p⟩ _ (h₁ p)
      invFun := fun q => ⟨(_, q.base.1), h₂ q⟩
      left_inv := fun p => rfl
      right_inv := fun q => DefectSpace.ext rfl (by
        ext i c
        change q.mat i 0 = q.mat i c
        rw [Subsingleton.elim (α := Fin 1) c 0])
      continuous_toFun := DefectSpace.continuous_mk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        (continuous_matrix fun i _ => (PiLp.continuous_apply 2 _ i).comp
          (continuous_fst.comp continuous_subtype_val)) h₁
      continuous_invFun := (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        DefectSpace.continuous_mat.matrix_elem i 0)).prodMk
          (continuous_subtype_val.comp DefectSpace.continuous_base)).subtype_mk _ }
  refine ⟨e, fun g p => DefectSpace.ext rfl ?_, fun p => rfl⟩
  ext i c
  change (g • p.1.1) i = (g.1 * Matrix.of fun i (_ : Fin (0 + 1)) => p.1.1 i) i c
  rw [Matrix.mul_apply]
  rfl

end BlockSphere

/-! ### The second part of Exercise V.8 -/

section Main

variable {k r : ℕ} {W : Type*} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin (r + 2)) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin (r + 2)) ℝ) W]

omit [ContinuousSMul (orthogonalGroup (Fin (r + 2)) ℝ) W] in
/-- **`O(n + 2) ×_{O(n + 1)} X ≅ O(n + 2) ×_{O(n - 1)} S^{n + k - 1}` for `X = X_φ`** (Bredon,
*Introduction to Compact Transformation Groups*, Exercise V.8 (p. 295)); here `n = r + 1`. If `X` is
an `O(n + 1)`-space over `D^{k+1}` equivalent to `X_φ` for some `φ : S^k → S²`, there is an
`O(n + 2)`-equivariant homeomorphism `O(n + 2) ×_{O(n + 1)} X ≅ O(n + 2) ×_{O(n - 1)} S^{n + k - 1}`
over `D^{k+1}`: the class `[g, x]` goes to a class `[g', (v, y)]` with `y` the point of `D^{k+1}`
under `x`. Here `O(n - 1)` acts on `S^{n + k - 1} ⊆ ℝ^{n-1} × ℝ^{k+1}` by the standard
representation plus the trivial representation. -/
theorem exists_twistedProduct_homeomorph_of_equivalent (hr : 1 ≤ r)
    (s : SpaceOver (diskStructure k 2 (r + 2)) W)
    {φ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)}
    (h : s.Equivalent (coneSpaceOver (by omega) φ)) :
    letI := orthogonalSubgroupAction (N := r + 2) (N' := r + 3) (l := 1) rfl W
    letI := orthogonalSubgroupAction (N := r) (N' := r + 3) (l := 3) rfl (BlockSphere r (k + 1))
    ∃ e : TwistedProduct (orthogonalStabilizer (r + 3) 1) W ≃ₜ
        TwistedProduct (orthogonalStabilizer (r + 3) 3) (BlockSphere r (k + 1)),
      (∀ (g : orthogonalGroup (Fin (r + 3)) ℝ) z, e (g • z) = g • e z) ∧
        ∀ g x g' p, e (TwistedProduct.mk g x) = TwistedProduct.mk g' p →
          p.1.2 = (s.proj x).1 := by
  let _ := orthogonalSubgroupAction (N := r + 2) (N' := r + 3) (l := 1) rfl W
  let _ := orthogonalSubgroupAction (N := r) (N' := r + 3) (l := 3) rfl (BlockSphere r (k + 1))
  obtain ⟨θ, hθ⟩ := h
  let c : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    ContinuousMap.const _ ⟨lastVector 0, mem_sphere_zero_iff_norm.2 (norm_lastVector 0)⟩
  let _ := orthogonalSubgroupAction (N := r + 2) (N' := r + 3) (l := 1) rfl
    (DefectSpace (r + 2) (sphereConeMap φ))
  let _ := orthogonalSubgroupAction (N := r) (N' := r + 3) (l := 3) rfl
    (DefectSpace r (sphereConeMap c))
  have hm₁ : 3 + 1 = 2 + 1 + 1 := rfl
  have hm₃ : 3 + 1 = 0 + 1 + 3 := rfl
  obtain ⟨e₁, he₁, hp₁⟩ := exists_twistedProduct_defectSpace (N := r + 2) (N' := r + 3) (l := 1)
    rfl hm₁ (sphereConeMap φ) (sphereConeMap (shiftSphereMap hm₁ φ)) fun x => by
      rw [sphereConeMap_shiftSphereMap, outer_shiftVector]
  obtain ⟨e₃, he₃, hp₃⟩ := exists_twistedProduct_defectSpace (N := r) (N' := r + 3) (l := 3)
    rfl hm₃ (sphereConeMap c) (sphereConeMap (shiftSphereMap hm₃ c)) fun x => by
      rw [sphereConeMap_shiftSphereMap, outer_shiftVector]
  obtain ⟨ψ, hψ⟩ := coneSpaceOver_equivalent_of_homotopic (N := r + 3) (m := 3) (by omega)
    (shiftSphereMap_homotopic hm₁ le_rfl hm₃ (by norm_num) φ c)
  obtain ⟨b, hb, hbp⟩ := exists_blockSphere_homeomorph (r := r) c
  let E₁ := TwistedProduct.mapHomeomorph (H := orthogonalStabilizer (r + 3) 1) θ.toHomeomorph
    fun h x => θ.map_smul (orthogonalStabilizerEquiv (r + 2) 1 rfl h) x
  let E₃ := TwistedProduct.mapHomeomorph (H := orthogonalStabilizer (r + 3) 3) b
    fun h x => hb (orthogonalStabilizerEquiv r 3 rfl h) x
  have hE₁ : ∀ (g : orthogonalGroup (Fin (r + 3)) ℝ) z, E₁ (g • z) = g • E₁ z := fun g z =>
    TwistedProduct.map_smul _ _ g z
  have hE₃ : ∀ (g : orthogonalGroup (Fin (r + 3)) ℝ) z, E₃ (g • z) = g • E₃ z := fun g z =>
    TwistedProduct.map_smul _ _ g z
  have hE₁m : ∀ g x, E₁ (TwistedProduct.mk g x) = TwistedProduct.mk g (θ x) := fun g x =>
    TwistedProduct.mapHomeomorph_mk _ _ g x
  have hE₃m : ∀ g x, E₃ (TwistedProduct.mk g x) = TwistedProduct.mk g (b x) := fun g x =>
    TwistedProduct.mapHomeomorph_mk _ _ g x
  refine ⟨((E₁.trans e₁).trans ψ.toHomeomorph).trans (E₃.trans e₃).symm, fun g z => ?_,
    fun g x g' p hp => ?_⟩
  · change (E₃.trans e₃).symm (ψ (e₁ (E₁ (g • z)))) = g • (E₃.trans e₃).symm (ψ (e₁ (E₁ z)))
    rw [Homeomorph.symm_apply_eq]
    change _ = e₃ (E₃ (g • _))
    rw [hE₃, he₃, hE₁, he₁, ψ.map_smul]
    congr 1
    exact ((E₃.trans e₃).apply_symm_apply _).symm
  · change (E₃.trans e₃).symm (ψ (e₁ (E₁ (TwistedProduct.mk g x)))) = TwistedProduct.mk g' p at hp
    rw [Homeomorph.symm_apply_eq] at hp
    change ψ (e₁ (E₁ _)) = e₃ (E₃ _) at hp
    rw [hE₁m, hE₃m] at hp
    have h1 := congrArg DefectSpace.base hp
    have h2 := hψ (e₁ (TwistedProduct.mk g (θ x)))
    rw [coneSpaceOver_proj, coneSpaceOver_proj, h1, hp₁, hp₃] at h2
    rw [← hbp, h2, ← hθ, coneSpaceOver_proj]

/-- **`O(n + 2) ×_{O(n + 1)} X ≅ O(n + 2) ×_{O(n - 1)} S^{n + k - 1}`** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise V.8 (p. 295)); here `n = r + 1 ≥ 2` and `k ≥ 2`. For every
Hausdorff `O(n + 1)`-space `X` over `D^{k+1}` with orbit type `O(n + 1)/O(n - 1)` over `S^k` and
`O(n + 1)/O(n - 2)` over the interior there is an `O(n + 2)`-equivariant homeomorphism
`O(n + 2) ×_{O(n + 1)} X ≅ O(n + 2) ×_{O(n - 1)} S^{n + k - 1}` over `D^{k+1}`. Here `O(n - 1)` acts
on `S^{n + k - 1} ⊆ ℝ^{n-1} × ℝ^{k+1}` by the standard representation plus the trivial
representation. -/
theorem exists_twistedProduct_homeomorph_sphere [T2Space W] (hk : 2 ≤ k) (hr : 1 ≤ r)
    (s : SpaceOver (diskStructure k 2 (r + 2)) W) :
    letI := orthogonalSubgroupAction (N := r + 2) (N' := r + 3) (l := 1) rfl W
    letI := orthogonalSubgroupAction (N := r) (N' := r + 3) (l := 3) rfl (BlockSphere r (k + 1))
    ∃ e : TwistedProduct (orthogonalStabilizer (r + 3) 1) W ≃ₜ
        TwistedProduct (orthogonalStabilizer (r + 3) 3) (BlockSphere r (k + 1)),
      (∀ (g : orthogonalGroup (Fin (r + 3)) ℝ) z, e (g • z) = g • e z) ∧
        ∀ g x g' p, e (TwistedProduct.mk g x) = TwistedProduct.mk g' p →
          p.1.2 = (s.proj x).1 := by
  obtain ⟨φ, hφ⟩ := exists_coneSpaceOver_equivalent hk (by omega) s
  exact exists_twistedProduct_homeomorph_of_equivalent hr s hφ

end Main

end TopComb
