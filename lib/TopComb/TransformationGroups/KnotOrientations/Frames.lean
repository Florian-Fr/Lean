module

public import TopComb.TransformationGroups.SphereInvolutions.LocalFrames
public import TopComb.TransformationGroups.SmoothKnots.EquivariantFrame
public import TopComb.TransformationGroups.SmoothKnots.GramTheta

/-!
# Frames of `ℂⁿ × ℝᵏ` and `(ℝ₊ × ℂ) × ℝᵏ`

The linear algebra of the orientations of `O(n)`-knot manifolds (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972, p. 337).

* `TopComb.sameSide_append_iff`: frames related by a block triangular matrix;
* `TopComb.complexFrame`: the frame `e₁, i e₁, …, eₙ, i eₙ` of `ℂⁿ`;
* `TopComb.joinFrame`: the frame of a product;
* `TopComb.sameSide_joinFrame_complex_iff`: the map `z ↦ ā z + b z̄` of `ℂⁿ` changes the
  orientation by the sign of `(|a|² - |b|²)ⁿ`;
* `TopComb.sameSide_joinFrame_base_iff`: the corresponding statement for `ℝ₊ × ℂ`.
-/

@[expose] public section

noncomputable section

open Set Matrix Module

open scoped ComplexConjugate

namespace TopComb

section General

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {m k n : ℕ}

/-- **Frames related by a block triangular matrix** `(A B; 0 D)` are on the same side if and only if
`0 < det A · det D`. -/
theorem sameSide_append_iff {u u' : Fin m → E} {c c' : Fin k → E}
    (hli : LinearIndependent ℝ (Fin.append u' c')) {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin k) ℝ} {D : Matrix (Fin k) (Fin k) ℝ}
    (hu : ∀ i, u i = ∑ j, A i j • u' j + ∑ j, B i j • c' j) (hc : ∀ i, c i = ∑ j, D i j • c' j) :
    SameSide (Fin.append u c) (Fin.append u' c') ↔ 0 < A.det * D.det := by
  rw [← Matrix.det_fromBlocks_zero₂₁ A B D,
    ← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm (Matrix.fromBlocks A B 0 D)]
  refine sameSide_iff_det_pos hli fun i ↦ ?_
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  rcases i with i | i <;> simp [hu, hc]

/-- **The frame of a product** given by frames of the factors, the first factor first. -/
def joinFrame (u : Fin m → E) (c : Fin k → F) : Fin (m + k) → E × F :=
  Fin.append (fun i ↦ (u i, 0)) fun i ↦ (0, c i)

theorem linearIndependent_joinFrame {u : Fin m → E} {c : Fin k → F} (hu : LinearIndependent ℝ u)
    (hc : LinearIndependent ℝ c) : LinearIndependent ℝ (joinFrame u c) := by
  have h1 : joinFrame u c ∘ finSumFinEquiv =
      Sum.elim (LinearMap.inl ℝ E F ∘ u) (LinearMap.inr ℝ E F ∘ c) := by
    funext i
    rcases i with i | i <;> simp [joinFrame]
  refine (linearIndependent_equiv finSumFinEquiv).1 ?_
  rw [h1]
  exact linearIndependent_inl_union_inr' hu hc

theorem map_joinFrame {V : Type*} [AddCommGroup V] [Module ℝ V] (L : E × F →ₗ[ℝ] V)
    (u : Fin m → E) (c : Fin k → F) :
    (fun i ↦ L (joinFrame u c i)) = Fin.append (fun i ↦ L (u i, 0)) fun i ↦ L (0, c i) := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [joinFrame]

/-- **Block triangular maps of a product**: if `L (u i, 0) = (∑ A i j u' j, ∑ Q i j c' j)` and
`L (0, c i) = (0, ∑ D i j c' j)`, then `L` maps `(u, c)` to the side of `(u', c')` if and only if
`0 < det A · det D`. -/
theorem sameSide_map_joinFrame_iff {L : E × F →ₗ[ℝ] E × F} {u u' : Fin m → E} {c c' : Fin k → F}
    (hu' : LinearIndependent ℝ u') (hc' : LinearIndependent ℝ c') {A : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin m) (Fin k) ℝ} {D : Matrix (Fin k) (Fin k) ℝ}
    (h1 : ∀ i, (L (u i, 0)).1 = ∑ j, A i j • u' j) (h2 : ∀ i, (L (u i, 0)).2 = ∑ j, Q i j • c' j)
    (h3 : ∀ i, L (0, c i) = (0, ∑ j, D i j • c' j)) :
    SameSide (fun i ↦ L (joinFrame u c i)) (joinFrame u' c') ↔ 0 < A.det * D.det := by
  rw [map_joinFrame]
  have h4 (i : Fin m) : L (u i, 0) =
      ∑ j, A i j • (u' j, (0 : F)) + ∑ j, Q i j • ((0 : E), c' j) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, h1]
    · simp [Prod.snd_sum, h2]
  have h5 (i : Fin k) : L (0, c i) = ∑ j, D i j • ((0 : E), c' j) := by
    rw [h3]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  exact sameSide_append_iff (u := fun i ↦ L (u i, 0)) (u' := fun i ↦ (u' i, 0))
    (c := fun i ↦ L (0, c i)) (c' := fun i ↦ (0, c' i)) (linearIndependent_joinFrame hu' hc') h4 h5

/-- **The orientation of a product** with a given frame of the first factor. -/
theorem sameSide_joinFrame_iff {u : Fin m → E} {c c' : Fin k → F} (hu : LinearIndependent ℝ u)
    (hc' : LinearIndependent ℝ c') (hspan : ∀ i, c i ∈ Submodule.span ℝ (range c')) :
    SameSide (joinFrame u c) (joinFrame u c') ↔ SameSide c c' := by
  obtain ⟨D, hD⟩ := exists_matrix_of_mem_span hspan
  rw [sameSide_iff_det_pos hc' hD]
  refine (sameSide_map_joinFrame_iff (L := .id) (A := 1) (Q := 0) hu hc' (fun i ↦ ?_)
    (fun i ↦ ?_) fun i ↦ ?_).trans (by rw [Matrix.det_one, one_mul])
  · simp [Matrix.one_apply]
  · simp
  · simp [hD]

end General

theorem zero_lt_mul_iff_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < x * y ↔ (0 < x ↔ 0 < y) := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with h' | h' <;>
    simp [mul_pos_iff, h, h', h.not_gt, h'.not_gt]

section Complex

variable {n k : ℕ}

/-- The vectors `eⱼ` (for `s = 0`) and `i eⱼ` (for `s = 1`) of `ℂⁿ`. -/
def complexVec (p : Fin 2 × Fin n) : FramePair n :=
  if p.1 = 0 then (EuclideanSpace.single p.2 1, 0) else (0, EuclideanSpace.single p.2 1)

/-- The order `e₁, i e₁, e₂, i e₂, …` of the vectors `eⱼ`, `i eⱼ`. -/
def complexIndex (n : ℕ) : Fin (2 * n) ≃ Fin 2 × Fin n :=
  (finCongr (mul_comm 2 n)).trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

/-- **The frame `e₁, i e₁, …, eₙ, i eₙ`** of `ℂⁿ`, which gives the orientation of `ℂⁿ` as a complex
vector space. -/
def complexFrame (n : ℕ) : Fin (2 * n) → FramePair n := fun i ↦ complexVec (complexIndex n i)

theorem linearIndependent_complexFrame : LinearIndependent ℝ (complexFrame n) := by
  have h : LinearIndependent ℝ (complexVec : Fin 2 × Fin n → FramePair n) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    rw [Fintype.sum_prod_type, Fin.sum_univ_two] at hg
    simp only [complexVec, ite_true, one_ne_zero, ite_false, Prod.smul_mk, smul_zero] at hg
    have h1 : ∑ j, g (0, j) • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hg
    have h2 : ∑ j, g (1, j) • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hg
    have h3 := Fintype.linearIndependent_iff.1
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent
    obtain ⟨s, j⟩ := p
    fin_cases s
    exacts [h3 _ h1 j, h3 _ h2 j]
  exact h.comp _ (complexIndex n).injective

/-- The matrix of `z ↦ ā z + b z̄` in the basis `1, i`, with the images as rows. -/
def turnMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a.re + b.re, b.im - a.im; a.im + b.im, a.re - b.re]

theorem det_turnMatrix (a b : ℂ) :
    (turnMatrix a b).det = Complex.normSq a - Complex.normSq b := by
  rw [turnMatrix, Matrix.det_fin_two_of, Complex.normSq_apply, Complex.normSq_apply]
  ring

theorem frameRight_complexVec (a b : ℂ) (p : Fin 2 × Fin n) :
    frameRight a b (complexVec p) =
      ∑ q, Matrix.blockDiagonal (fun _ : Fin n ↦ turnMatrix a b) p q • complexVec q := by
  obtain ⟨s, j⟩ := p
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.blockDiagonal_apply, ite_smul, zero_smul]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp), Fin.sum_univ_two]
  fin_cases s <;> simp [frameRight, complexVec, turnMatrix]

/-- The matrix of `z ↦ ā z + b z̄` in the frame `e₁, i e₁, …`. -/
theorem exists_matrix_frameRight (a b : ℂ) : ∃ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
    A.det = (Complex.normSq a - Complex.normSq b) ^ n ∧
      ∀ i, frameRight a b (complexFrame n i) = ∑ j, A i j • complexFrame n j := by
  refine ⟨(Matrix.blockDiagonal fun _ : Fin n ↦ turnMatrix a b).submatrix (complexIndex n)
    (complexIndex n), ?_, fun i ↦ ?_⟩
  · rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
      det_turnMatrix, Finset.card_univ, Fintype.card_fin]
  · exact (frameRight_complexVec a b _).trans ((complexIndex n).sum_comp _).symm

/-- The matrix of an endomorphism in a frame of a space of dimension `k`. -/
theorem exists_matrix_map {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = k) (B : F →ₗ[ℝ] F) (hB : Function.Injective B) {c c' : Fin k → F}
    (hc : LinearIndependent ℝ c) (hc' : LinearIndependent ℝ c') :
    ∃ D : Matrix (Fin k) (Fin k) ℝ, D.det ≠ 0 ∧ (∀ i, B (c i) = ∑ j, D i j • c' j) ∧
      (SameSide (fun i ↦ B (c i)) c' ↔ 0 < D.det) := by
  have h1 : Submodule.span ℝ (range c') = ⊤ := hc'.span_eq_top_of_card_eq_finrank' (by simp [hF])
  obtain ⟨D, hD⟩ := exists_matrix_of_mem_span (b := fun i ↦ B (c i)) (b' := c') fun i ↦
    h1 ▸ Submodule.mem_top
  exact ⟨D, det_ne_zero_of_linearIndependent (hc.map' B (LinearMap.ker_eq_bot.2 hB)) hD, hD,
    sameSide_iff_det_pos hc' hD⟩

/-- **The orientation of `ℂⁿ × ℝᵏ`.** The map `(z, v) ↦ (ā z + b z̄, B v)` maps the frame
`(e₁, i e₁, …, c)` to the side of `(e₁, i e₁, …, c')` if and only if `(|a|² - |b|²)ⁿ` and the sign
of `(B c, c')` agree. -/
theorem sameSide_joinFrame_complex_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = k) {a b : ℂ}
    (hab : Complex.normSq a ≠ Complex.normSq b) (B : F →ₗ[ℝ] F) (hB : Function.Injective B)
    {c c' : Fin k → F} (hc : LinearIndependent ℝ c) (hc' : LinearIndependent ℝ c') :
    SameSide (fun i ↦ ((frameRightLinear a b).prodMap B) (joinFrame (complexFrame n) c i))
      (joinFrame (complexFrame n) c') ↔
      (0 < (Complex.normSq a - Complex.normSq b) ^ n ↔ SameSide (fun i ↦ B (c i)) c') := by
  obtain ⟨A, hA, hA'⟩ := exists_matrix_frameRight (n := n) a b
  obtain ⟨D, hD0, hD, hD'⟩ := exists_matrix_map hF B hB hc hc'
  rw [hD', ← hA]
  have hA0 : A.det ≠ 0 := by
    rw [hA]; exact pow_ne_zero _ (sub_ne_zero.2 hab)
  refine (sameSide_map_joinFrame_iff (Q := 0) linearIndependent_complexFrame hc' (fun i ↦ ?_)
    (fun i ↦ ?_) fun i ↦ ?_).trans (zero_lt_mul_iff_iff hA0 hD0)
  · exact hA' i
  · simp
  · refine Prod.ext ?_ (hD i)
    exact map_zero (frameRightLinear a b)

/-- **The frame of `ℝ × ℂ`**: the normal vector `(1, 0)` of the boundary, followed by `1, i`. -/
def baseVec : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, Complex.I)]

theorem linearIndependent_baseVec : LinearIndependent ℝ baseVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, baseVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Prod.smul_mk, smul_zero, Prod.mk_add_mk, smul_eq_mul, mul_one,
    zero_add, Prod.mk_eq_zero] at hg
  have h1 := congrArg Complex.re hg.2
  have h2 := congrArg Complex.im hg.2
  simp at h1 h2
  exact Fin.forall_fin_succ.2 ⟨by simpa using hg.1, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩

/-- **The orientation of `(ℝ × ℂ) × ℝᵏ`.** Let `R` be a linear map with
`R((0, w), 0) = ((0, α w + β w̄), ·)`, `R((1, 0), 0) = ((d, ·), ·)`, `d > 0`, and
`R(0, v) = (0, B v)`. It maps the frame `((1, 0), 1, i, c)` to the side of `((1, 0), 1, i, c')` if
and only if the signs of `|α|² - |β|²` and of `(B c, c')` agree. -/
theorem sameSide_joinFrame_base_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = k) {α β : ℂ}
    (hab : Complex.normSq α ≠ Complex.normSq β) (B : F →ₗ[ℝ] F) (hB : Function.Injective B)
    {R : (ℝ × ℂ) × F →ₗ[ℝ] (ℝ × ℂ) × F} (hR : ∀ w : ℂ, (R ((0, w), 0)).1 = (0, α * w + β * conj w))
    (hd : 0 < (R ((1, 0), 0)).1.1) (hRB : ∀ v, R (0, v) = (0, B v))
    {c c' : Fin k → F} (hc : LinearIndependent ℝ c) (hc' : LinearIndependent ℝ c') :
    SameSide (fun i ↦ R (joinFrame baseVec c i)) (joinFrame baseVec c') ↔
      (0 < Complex.normSq α - Complex.normSq β ↔ SameSide (fun i ↦ B (c i)) c') := by
  obtain ⟨D, hD0, hD, hD'⟩ := exists_matrix_map hF B hB hc hc'
  have h1 : Submodule.span ℝ (range c') = ⊤ := hc'.span_eq_top_of_card_eq_finrank' (by simp [hF])
  choose Q hQ using fun i : Fin 3 ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (h1 ▸ Submodule.mem_top : (R (baseVec i, 0)).2 ∈ Submodule.span ℝ (range c'))
  set d := (R ((1, 0), 0)).1.1 with hd'
  set z := (R ((1, 0), 0)).1.2 with hz
  -- The matrix of the first component of `R` on `ℝ × ℂ`.
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![d, z.re, z.im; 0, (α + β).re, (α + β).im;
    0, β.im - α.im, α.re - β.re]
  have hA : A.det = d * (Complex.normSq α - Complex.normSq β) := by
    simp only [A, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hA' : ∀ i, (R (baseVec i, 0)).1 = ∑ j, A i j • baseVec j := by
    have h2 : ∀ x y w : ℝ, x • baseVec 0 + y • baseVec 1 + w • baseVec 2 = (x, ⟨y, w⟩) := by
      intro x y w
      refine Prod.ext (by simp [baseVec]) (Complex.ext ?_ ?_) <;> simp [baseVec]
    intro i
    rw [Fin.sum_univ_three, h2]
    fin_cases i
    · rfl
    · refine (hR 1).trans (Prod.ext rfl (Complex.ext ?_ ?_)) <;> simp [A]
    · refine (hR Complex.I).trans (Prod.ext rfl (Complex.ext ?_ ?_)) <;> simp [A] <;> ring
  have hA0 : A.det ≠ 0 := by
    rw [hA]; exact mul_ne_zero hd.ne' (sub_ne_zero.2 hab)
  rw [hD', ← mul_pos_iff_of_pos_left (b := Complex.normSq α - _) hd, ← hA]
  exact (sameSide_map_joinFrame_iff (Q := Matrix.of Q) linearIndependent_baseVec hc' hA'
    (fun i ↦ (hQ i).symm) fun i ↦ by rw [hRB, hD]).trans (zero_lt_mul_iff_iff hA0 hD0)

end Complex

end TopComb
