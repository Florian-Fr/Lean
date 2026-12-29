module

public import TopComb.LinAlg.Rodrigues
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Exponentials of skew-symmetric matrices and logarithms of orthogonal matrices

Every real skew-symmetric matrix `B` is, for a finite set of numbers `θ > 0`, a sum `∑ θ • B_θ` with
skew-symmetric matrices `B_θ ≠ 0` such that `B_θ ^ 3 = - B_θ` and `B_θ B_η = 0` for `θ ≠ η`
(`exists_rodrigues_decomposition`); the numbers `θ` and the matrices `B_θ` are determined by `B`
(`IsRodriguesDecomposition.unique`). Rodrigues' formula `TopComb.matrix_exp_rodrigues` then gives
`exp B`.

Every rotation matrix `R ∈ SO(n)` is the exponential of such a sum with angles `0 < θ ≤ π`
(`exists_rodrigues_log`), so that the exponential maps the skew-symmetric matrices onto `SO(n)`
(`exists_skew_exp_eq`). The block matrices with rows `(R, T)` and `(0, 1)`, that is, the orientation
preserving motions, are exponentials of block matrices with rows `(B, U)` and `(0, 0)`, `B`
skew-symmetric (`exists_exp_fromBlocks_eq`).

Reference: J. Gallier and D. Xu, *Computing exponentials of skew-symmetric matrices and logarithms
of orthogonal matrices*, Internat. J. Robot. Autom. 17 (2002), no. 4.
-/

open Real NormedSpace Matrix

namespace TopComb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral projections of a real symmetric matrix `S`: symmetric idempotents `P c`, indexed by
the elements of the finite set of eigenvalues, with pairwise product zero and sum `1`, that commute
with every matrix that commutes with `S`. -/
theorem exists_spectral_projections {S : Matrix n n ℝ} (hS : Sᵀ = S) :
    ∃ (s : Finset ℝ) (P : ℝ → Matrix n n ℝ), (↑s = spectrum ℝ S) ∧ (∀ c, (P c)ᵀ = P c) ∧
      (∀ c, P c * P c = P c) ∧ (∀ c d, c ≠ d → P c * P d = 0) ∧ ∑ c ∈ s, P c = 1 ∧
      (∀ c, S * P c = c • P c) ∧ (∀ c ∈ s, P c ≠ 0) ∧ ∀ c X, Commute S X → Commute (P c) X := by
  have hsa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hS]
  have hfin : (spectrum ℝ S).Finite := S.finite_real_spectrum
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ S) := fun f => hfin.continuousOn f
  let e : ℝ → ℝ → ℝ := fun c x => if x = c then 1 else 0
  refine ⟨hfin.toFinset, fun c => cfc (e c) S, hfin.coe_toFinset, fun c => ?_, fun c => ?_,
    fun c d hcd => ?_, ?_, fun c => ?_, fun c hcs h => ?_, fun c X hX => hX.cfc_real _⟩
  · have h : IsSelfAdjoint (cfc (e c) S) := cfc_predicate _ _
    rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · rw [← cfc_mul _ _ _ (hc _) (hc _)]
    congr 1
    ext x
    simp [e]
  · rw [← cfc_mul _ _ _ (hc _) (hc _), ← cfc_zero ℝ S]
    congr 1
    ext x
    by_cases h : x = c
    · simp [e, h, hcd]
    · simp [e, h]
  · rw [← cfc_sum _ _ _ fun _ _ => hc _, ← cfc_one ℝ S]
    refine cfc_congr fun x hx => ?_
    simp only [Finset.sum_apply, e, Pi.one_apply]
    rw [Finset.sum_ite_eq, ite_eq_left (hfin.mem_toFinset.2 hx)]
  · have h1 : S = cfc (fun x : ℝ => x) S := (cfc_id' ℝ S).symm
    change S * cfc (e c) S = c • cfc (e c) S
    nth_rewrite 1 [h1]
    rw [← cfc_mul _ _ _ (hc _) (hc _), ← cfc_const_mul _ _ _ (hc _)]
    congr 1
    ext x
    by_cases h : x = c
    · simp [e, h]
    · simp [e, h]
  · have h1 := cfc_map_spectrum (e c) S hsa (hc _)
    simp only at h
    rw [h] at h1
    have h2 : (1 : ℝ) ∈ e c '' spectrum ℝ S := ⟨c, hfin.mem_toFinset.1 hcs, by simp [e]⟩
    rw [← h1, spectrum.mem_iff] at h2
    simp at h2

omit [DecidableEq n] in
/-- `Xᵀ X = c P` with a symmetric idempotent `P` and `c ≤ 0` implies `X = 0`. -/
theorem eq_zero_of_transpose_mul_self_eq_smul {X P : Matrix n n ℝ} {c : ℝ} (hP : Pᵀ = P)
    (hPP : P * P = P) (hc : c ≤ 0) (h : Xᵀ * X = c • P) : X = 0 := by
  have hd : ∀ (Y : Matrix n n ℝ) i, (Yᵀ * Y) i i = ∑ j, Y j i ^ 2 := fun Y i => by
    simp [Matrix.mul_apply, pow_two]
  have h1 : ∀ i, ∑ j, X j i ^ 2 = c * ∑ j, P j i ^ 2 := fun i => by
    rw [← hd, ← hd, h, hP, hPP, Matrix.smul_apply, smul_eq_mul]
  ext j i
  have h2 : ∑ j, X j i ^ 2 = 0 := le_antisymm
    ((h1 i).le.trans (mul_nonpos_of_nonpos_of_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 j (Finset.mem_univ j))

/-- A decomposition of `B` as `∑ θ ∈ t, θ • b θ` with a finite set `t` of positive numbers and
nonzero skew-symmetric matrices `b θ` that satisfy `b θ ^ 3 = - b θ` and have pairwise product zero.
-/
structure IsRodriguesDecomposition (B : Matrix n n ℝ) (t : Finset ℝ) (b : ℝ → Matrix n n ℝ) :
    Prop where
  pos : ∀ θ ∈ t, 0 < θ
  skew : ∀ θ ∈ t, (b θ)ᵀ = -b θ
  ne_zero : ∀ θ ∈ t, b θ ≠ 0
  cube : ∀ θ ∈ t, b θ ^ 3 = -b θ
  mul_eq_zero : ∀ θ ∈ t, ∀ η ∈ t, θ ≠ η → b θ * b η = 0
  sum_eq : ∑ θ ∈ t, θ • b θ = B

namespace IsRodriguesDecomposition

variable {B : Matrix n n ℝ} {t t' : Finset ℝ} {b b' : ℝ → Matrix n n ℝ}

/-- **Rodrigues' formula in dimension `n`**. -/
theorem exp_eq (h : IsRodriguesDecomposition B t b) :
    exp B = 1 + ∑ θ ∈ t, (sin θ • b θ + (1 - cos θ) • b θ ^ 2) := by
  have h1 := matrix_exp_rodrigues (ι := t) (b := fun θ => b θ) (fun θ => h.cube θ θ.2)
    (fun θ η hne => h.mul_eq_zero θ θ.2 η η.2 fun he => hne (Subtype.ext he)) fun θ => θ
  rwa [Finset.sum_coe_sort t fun θ => θ • b θ, h.sum_eq,
    Finset.sum_coe_sort t fun θ => sin θ • b θ + (1 - cos θ) • b θ ^ 2] at h1

/-- The matrix with a Rodrigues decomposition is skew-symmetric. -/
theorem transpose_eq (h : IsRodriguesDecomposition B t b) : Bᵀ = -B := by
  rw [← h.sum_eq, transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun θ hθ => by rw [transpose_smul, h.skew θ hθ, smul_neg]

theorem pow_eq (h : IsRodriguesDecomposition B t b) (k : ℕ) :
    B ^ (2 * k + 1) = ∑ θ ∈ t, (θ * (-θ ^ 2) ^ k) • b θ := by
  have hmul := sum_smul_mul_sum (ι := t) (b := fun θ => b θ) (fun θ => h.cube θ θ.2)
    (fun θ η hne => h.mul_eq_zero θ θ.2 η η.2 fun he => hne (Subtype.ext he))
  have hB : B = ∑ θ : t, ((θ : ℝ) • b θ + (0 : ℝ) • b θ ^ 2) := by
    simp only [zero_smul, add_zero]
    rw [Finset.sum_coe_sort t fun θ => θ • b θ, h.sum_eq]
  rw [← Finset.sum_coe_sort t fun θ => (θ * (-θ ^ 2) ^ k) • b θ]
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    have h1 : B ^ (2 * (k + 1) + 1) = B * (B * B ^ (2 * k + 1)) := by
      rw [← pow_succ', ← pow_succ']
      rfl
    have h2 : ∑ θ : t, ((θ : ℝ) * (-(θ : ℝ) ^ 2) ^ k) • b θ =
        ∑ θ : t, (((θ : ℝ) * (-(θ : ℝ) ^ 2) ^ k) • b θ + (0 : ℝ) • b θ ^ 2) := by simp
    rw [h1, ih, h2]
    nth_rewrite 2 [hB]
    rw [hmul]
    nth_rewrite 1 [hB]
    rw [hmul]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [mul_zero, zero_mul, sub_zero, neg_zero]
    rw [zero_smul, add_zero]
    congr 1
    ring

/-- The numbers `θ` and the matrices `b θ` in a Rodrigues decomposition are determined by `B`. -/
theorem unique (h : IsRodriguesDecomposition B t b) (h' : IsRodriguesDecomposition B t' b') :
    t = t' ∧ ∀ θ ∈ t, b θ = b' θ := by
  let β : ℝ → Matrix n n ℝ := fun θ => if θ ∈ t then b θ else 0
  let β' : ℝ → Matrix n n ℝ := fun θ => if θ ∈ t' then b' θ else 0
  let u := t ∪ t'
  have hsum : ∀ (t₀ : Finset ℝ) (b₀ : ℝ → Matrix n n ℝ), t₀ ⊆ u → ∀ w : ℝ → ℝ,
      ∑ θ ∈ u, w θ • (if θ ∈ t₀ then b₀ θ else 0) = ∑ θ ∈ t₀, w θ • b₀ θ := by
    intro t₀ b₀ ht w
    rw [← Finset.sum_subset ht fun θ _ hθ => by simp [hθ]]
    exact Finset.sum_congr rfl fun θ hθ => by simp [hθ]
  have hk : ∀ k : ℕ, ∑ θ ∈ u, (θ * (-θ ^ 2) ^ k) • (β θ - β' θ) = 0 := fun k => by
    simp only [smul_sub, Finset.sum_sub_distrib, β, β']
    rw [hsum t b Finset.subset_union_left, hsum t' b' Finset.subset_union_right, ← h.pow_eq,
      ← h'.pow_eq, sub_self]
  have hpos : ∀ θ ∈ u, 0 < θ := fun θ hθ =>
    (Finset.mem_union.1 hθ).elim (h.pos θ) (h'.pos θ)
  have hβ : ∀ θ ∈ u, β θ = β' θ := by
    intro θ hθ
    rw [← sub_eq_zero]
    ext i j
    let e := u.equivFin
    have hv := eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun k : Fin u.card => -((e.symm k : ℝ)) ^ 2)
      (v := fun k => (e.symm k : ℝ) * (β (e.symm k) - β' (e.symm k)) i j) (fun k l hkl => by
        have h1 : ((e.symm k : ℝ)) ^ 2 = (e.symm l : ℝ) ^ 2 := neg_injective hkl
        have h2 := (sq_eq_sq₀ (hpos _ (e.symm k).2).le (hpos _ (e.symm l).2).le).1 h1
        exact e.symm.injective (Subtype.ext h2)) (fun k => by
        have h1 := congrFun (congrFun (hk k) i) j
        rw [← Finset.sum_coe_sort u, Matrix.sum_apply, ← e.symm.sum_comp] at h1
        rw [Matrix.zero_apply] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        ring)
    have h1 := congrFun hv (e ⟨θ, hθ⟩)
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h1
    exact (_root_.mul_eq_zero.1 h1).resolve_left (hpos θ hθ).ne'
  have ht : ∀ θ, θ ∈ t ↔ θ ∈ t' := by
    intro θ
    constructor
    · intro hθ
      by_contra hθ'
      have := hβ θ (Finset.mem_union_left _ hθ)
      simp only [β, β', hθ, hθ', ite_true, ite_false] at this
      exact h.ne_zero θ hθ this
    · intro hθ
      by_contra hθ'
      have := hβ θ (Finset.mem_union_right _ hθ)
      simp only [β, β', hθ, hθ', ite_true, ite_false] at this
      exact h'.ne_zero θ hθ this.symm
  refine ⟨Finset.ext ht, fun θ hθ => ?_⟩
  have := hβ θ (Finset.mem_union_left _ hθ)
  simpa only [β, β', hθ, (ht θ).1 hθ, ite_true] using this

end IsRodriguesDecomposition

/-- **Decomposition of a skew-symmetric matrix.** Every real skew-symmetric matrix `B` has a
Rodrigues decomposition; the angles are the numbers `θ > 0` such that `-θ ^ 2` is an eigenvalue of
`B ^ 2`, that is, such that `± i θ` are eigenvalues of `B`. -/
theorem exists_rodrigues_decomposition {B : Matrix n n ℝ} (hB : Bᵀ = -B) :
    ∃ (t : Finset ℝ) (b : ℝ → Matrix n n ℝ), IsRodriguesDecomposition B t b ∧
      ∀ θ, θ ∈ t ↔ 0 < θ ∧ -θ ^ 2 ∈ spectrum ℝ (B ^ 2) := by
  have hS : (B ^ 2)ᵀ = B ^ 2 := by rw [transpose_pow, hB, neg_sq]
  obtain ⟨s, P, hs, hPt, hPP, hPQ, hP1, hSP, hP0, hPc⟩ := exists_spectral_projections hS
  have hcom : ∀ c, P c * B = B * P c := fun c => hPc c B (Commute.pow_left (Commute.refl B) 2)
  have hsq : ∀ c, B * P c * (B * P c) = c • P c := fun c => by
    rw [mul_assoc, ← mul_assoc (P c), hcom, mul_assoc B (P c), hPP, ← mul_assoc, ← pow_two, hSP]
  have hle : ∀ c, 0 ≤ c → B * P c = 0 := fun c hc => by
    refine eq_zero_of_transpose_mul_self_eq_smul (hPt c) (hPP c) (neg_nonpos.2 hc) ?_
    rw [transpose_mul, hB, hPt, mul_neg, neg_mul, hcom, hsq, neg_smul]
  let t : Finset ℝ := (s.filter (· < 0)).image fun c => √(-c)
  have ht : ∀ θ, θ ∈ t ↔ 0 < θ ∧ -θ ^ 2 ∈ s := by
    intro θ
    simp only [t, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨hc, hc0⟩, rfl⟩
      refine ⟨Real.sqrt_pos.2 (neg_pos.2 hc0), ?_⟩
      rwa [Real.sq_sqrt (neg_nonneg.2 hc0.le), neg_neg]
    · rintro ⟨h0, h1⟩
      refine ⟨_, ⟨h1, neg_neg_iff_pos.2 (pow_pos h0 2)⟩, ?_⟩
      rw [neg_neg, Real.sqrt_sq h0.le]
  refine ⟨t, fun θ => θ⁻¹ • (B * P (-θ ^ 2)), ⟨fun θ hθ => ((ht θ).1 hθ).1, fun θ _ => ?_,
    fun θ hθ h => ?_, fun θ hθ => ?_, fun θ _ η _ hne => ?_, ?_⟩, fun θ => ?_⟩
  · rw [transpose_smul, transpose_mul, hB, hPt, mul_neg, hcom, smul_neg]
  · obtain ⟨h0, h1⟩ := (ht θ).1 hθ
    have h2 := (smul_eq_zero.1 h).resolve_left (inv_ne_zero h0.ne')
    have h3 := hsq (-θ ^ 2)
    rw [h2, mul_zero] at h3
    exact hP0 _ h1 ((smul_eq_zero.1 h3.symm).resolve_left (by simpa using h0.ne'))
  · obtain ⟨h0, h1⟩ := (ht θ).1 hθ
    rw [smul_pow, pow_succ (B * P _), pow_two (B * P _), hsq, smul_mul_assoc, ← mul_assoc, hcom,
      mul_assoc, hPP, smul_smul, ← neg_smul]
    congr 1
    field_simp
  · have h1 : -θ ^ 2 ≠ -η ^ 2 := fun h => hne
      ((sq_eq_sq₀ ((ht θ).1 ‹_›).1.le ((ht η).1 ‹_›).1.le).1 (neg_injective h))
    rw [smul_mul_smul_comm, mul_assoc, ← mul_assoc (P _), hcom, mul_assoc B (P _), hPQ _ _ h1]
    simp
  · have hinj : Set.InjOn (fun c : ℝ => √(-c)) (s.filter (· < 0) : Finset ℝ) := by
      intro c hc d hd hcd
      have hc' := (Finset.mem_filter.1 hc).2
      have hd' := (Finset.mem_filter.1 hd).2
      exact neg_injective ((Real.sqrt_inj (neg_nonneg.2 hc'.le) (neg_nonneg.2 hd'.le)).1 hcd)
    rw [Finset.sum_image hinj]
    have h1 : ∀ c ∈ s.filter (· < 0), √(-c) • (√(-c))⁻¹ • (B * P (-√(-c) ^ 2)) = B * P c := by
      intro c hc
      have hc' := (Finset.mem_filter.1 hc).2
      rw [Real.sq_sqrt (neg_nonneg.2 hc'.le), neg_neg,
        smul_inv_smul₀ (Real.sqrt_pos.2 (neg_pos.2 hc')).ne']
    rw [Finset.sum_congr rfl h1, Finset.sum_filter_of_ne fun c _ hc => by
      by_contra! h
      exact hc (hle c h), ← Finset.mul_sum, hP1, mul_one]
  · rw [ht, ← hs, Finset.mem_coe]

/-! ### Logarithms of rotations -/

/-- A real symmetric idempotent matrix `P` with `det (1 - 2 P) = 1` has even rank, so that its range
has a complex structure: `P = - J ^ 2` with a skew-symmetric matrix `J`. -/
theorem exists_skew_mul_self_eq_neg {P : Matrix n n ℝ} (hP : Pᵀ = P) (hPP : P * P = P)
    (hdet : (1 - (2 : ℝ) • P).det = 1) : ∃ J : Matrix n n ℝ, Jᵀ = -J ∧ J * J = -P := by
  have hA : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hP]
  let l := hA.eigenvalues
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
  have hPU : P = U * diagonal l * Uᵀ := by
    have := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
  have hD : diagonal l = Uᵀ * P * U := by
    rw [hPU]
    calc diagonal l = (Uᵀ * U) * diagonal l * (Uᵀ * U) := by rw [hUU, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hl : ∀ i, l i = 0 ∨ l i = 1 := by
    intro i
    have h1 : diagonal l * diagonal l = diagonal l := by
      calc diagonal l * diagonal l = Uᵀ * P * (U * Uᵀ) * P * U := by
            rw [hD]
            simp only [mul_assoc]
        _ = Uᵀ * (P * P) * U := by rw [hUU', mul_one, mul_assoc Uᵀ P P]
        _ = diagonal l := by rw [hPP, hD]
    have h2 := congrFun (congrFun h1 i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h2
    have h3 : l i * (l i - 1) = 0 := by linarith
    exact (mul_eq_zero.1 h3).imp_right sub_eq_zero.1
  let I := {i // l i = 1}
  have hcard : Even (Fintype.card I) := by
    have h1 : (1 - (2 : ℝ) • P) = U * diagonal (fun i => 1 - 2 * l i) * Uᵀ := by
      have h2 : diagonal (fun i => 1 - 2 * l i) = 1 - (2 : ℝ) • diagonal l := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      rw [h2, mul_sub, sub_mul, mul_one, hUU', mul_smul_comm, smul_mul_assoc, ← hPU]
    have h2 : U.det * U.det = 1 := by
      have := congrArg det hUU
      rwa [det_mul, det_transpose, det_one] at this
    rw [h1, det_mul, det_mul, det_transpose, mul_right_comm, h2, one_mul, det_diagonal] at hdet
    have h3 : ∀ i, 1 - 2 * l i = if l i = 1 then -1 else 1 := fun i => by
      rcases hl i with h | h
      · simp [h]
      · rw [h, ite_eq_left rfl]
        norm_num
    simp_rw [h3] at hdet
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      ← Fintype.card_subtype] at hdet
    by_contra hodd
    rw [(Nat.not_even_iff_odd.1 hodd).neg_one_pow] at hdet
    norm_num at hdet
  obtain ⟨m, hm⟩ := hcard
  let e : I ≃ Fin m ⊕ Fin m := Fintype.equivOfCardEq (by simp [hm])
  let w : Matrix I I ℝ := (Matrix.J (Fin m) ℝ).submatrix e e
  have hw : w * w = -1 := by
    rw [submatrix_mul_equiv, J_squared]
    ext i j
    simp [Matrix.one_apply]
  have hwt : wᵀ = -w := by
    rw [transpose_submatrix, J_transpose]
    rfl
  let F : Matrix n I ℝ := U.submatrix id Subtype.val
  have hF : Fᵀ * F = 1 := by
    ext i j
    have := congrFun (congrFun hUU i) j
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply]
    refine this.trans ?_
    by_cases h : i = j
    · rw [h, one_apply_eq, one_apply_eq]
    · rw [one_apply_ne h, one_apply_ne fun h' => h (Subtype.ext h')]
  have hF' : F * Fᵀ = P := by
    rw [hPU]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply]
    have h1 : ∀ k, U i k * l k * U j k = if l k = 1 then U i k * U j k else 0 := fun k => by
      rcases hl k with h | h <;> simp [h]
    simp_rw [h1]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun k => by simp) fun k => U i k * U j k).symm
  refine ⟨F * w * Fᵀ, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hwt]
    simp [Matrix.mul_assoc]
  · calc F * w * Fᵀ * (F * w * Fᵀ) = F * (w * (Fᵀ * F) * w) * Fᵀ := by
          simp only [Matrix.mul_assoc]
      _ = -P := by
          rw [hF, Matrix.mul_one, hw, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hF']

/-- The exponential of a skew-symmetric matrix is orthogonal. -/
theorem exp_transpose_mul_exp {B : Matrix n n ℝ} (hB : Bᵀ = -B) : (exp B)ᵀ * exp B = 1 := by
  rw [← exp_transpose, hB, ← exp_add_of_commute _ _ (Commute.neg_left (Commute.refl B)),
    neg_add_cancel, NormedSpace.exp_zero]

/-- The exponential of a skew-symmetric matrix has determinant one. -/
theorem det_exp_of_skew {B : Matrix n n ℝ} (hB : Bᵀ = -B) : (exp B).det = 1 := by
  have h1 : (exp B).det * (exp B).det = 1 := by
    have := congrArg det (exp_transpose_mul_exp hB)
    rwa [det_mul, det_transpose, det_one] at this
  have h2 : exp B = exp ((2⁻¹ : ℝ) • B) * exp ((2⁻¹ : ℝ) • B) := by
    rw [← exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have h3 : 0 ≤ (exp B).det := by
    rw [h2, det_mul]
    exact mul_self_nonneg _
  nlinarith

/-- **Logarithms of rotation matrices.** Every matrix `R ∈ SO(n)` is the exponential of a
skew-symmetric matrix with a Rodrigues decomposition whose angles are at most `π`. -/
theorem exists_rodrigues_log {R : Matrix n n ℝ} (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ (B : Matrix n n ℝ) (t : Finset ℝ) (b : ℝ → Matrix n n ℝ), IsRodriguesDecomposition B t b ∧
      (∀ θ ∈ t, θ ≤ π) ∧ exp B = R := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  let C : Matrix n n ℝ := (2⁻¹ : ℝ) • (R + Rᵀ)
  let K : Matrix n n ℝ := (2⁻¹ : ℝ) • (R - Rᵀ)
  have hCK : C + K = R := by
    simp only [C, K]
    module
  have hCt : Cᵀ = C := by simp [C, add_comm]
  have hKt : Kᵀ = -K := by
    simp only [K, transpose_smul, transpose_sub, transpose_transpose]
    module
  have hCKc : Commute C K := by
    simp only [C, K, Commute, SemiconjBy, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
      hR, hR']
    module
  have hK2 : K * K = C * C - 1 := by
    simp only [C, K, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, hR, hR']
    module
  obtain ⟨s, P, hs, hPt, hPP, hPQ, hP1, hSP, hP0, hPc⟩ := exists_spectral_projections hCt
  have hPK : ∀ c, P c * K = K * P c := fun c => hPc c K hCKc
  have hsq : ∀ c, K * P c * (K * P c) = (c ^ 2 - 1) • P c := fun c => by
    calc K * P c * (K * P c) = K * K * (P c * P c) := by
          rw [mul_assoc, ← mul_assoc (P c), hPK, mul_assoc K (P c), ← mul_assoc]
      _ = C * (C * P c) - P c := by rw [hPP, hK2, sub_mul, one_mul, mul_assoc]
      _ = _ := by
          rw [hSP, mul_smul_comm, hSP]
          module
  have hKPt : ∀ c, (K * P c)ᵀ * (K * P c) = (1 - c ^ 2) • P c := fun c => by
    rw [transpose_mul, hKt, hPt, mul_neg, neg_mul, hPK, hsq]
    module
  -- the eigenvalues of `C` lie in `[-1, 1]`
  have hs1 : ∀ c ∈ s, c ^ 2 ≤ 1 := by
    intro c hc
    by_contra! h
    have h1 := eq_zero_of_transpose_mul_self_eq_smul (hPt c) (hPP c) (by linarith) (hKPt c)
    have h2 := hKPt c
    rw [h1, mul_zero] at h2
    exact hP0 c hc ((smul_eq_zero.1 h2.symm).resolve_left (by linarith))
  have hKP0 : ∀ c, c ^ 2 = 1 → K * P c = 0 := fun c hc =>
    eq_zero_of_transpose_mul_self_eq_smul (hPt c) (hPP c) (by rw [hc, sub_self]) (hKPt c)
  -- the formula for the exponential
  have key : ∀ (s₀ : Finset ℝ) (j : ℝ → Matrix n n ℝ), s₀ ⊆ s → (∀ c ∈ s₀, (j c)ᵀ = -j c) →
      (∀ c ∈ s₀, j c * j c = -P c) → (∀ c ∈ s₀, √(1 - c ^ 2) • j c = K * P c) →
      (∀ c ∈ s₀, j c ^ 3 = -j c) ∧ (∀ c ∈ s₀, ∀ d ∈ s₀, c ≠ d → j c * j d = 0) ∧
      exp (∑ c ∈ s₀, arccos c • j c) = 1 + ∑ c ∈ s₀, (K * P c + (c - 1) • P c) := by
    intro s₀ j hs₀ hjt hjj hjK
    have hPj : ∀ c ∈ s₀, P c * j c = j c := fun c hc => by
      have h1 : P c * j c = j c * P c := by
        have h2 : P c = -(j c * j c) := by rw [hjj c hc, neg_neg]
        rw [h2]
        noncomm_ring
      have h2 : ((1 - P c) * j c)ᵀ * ((1 - P c) * j c) = (0 : ℝ) • P c := by
        rw [transpose_mul, hjt c hc, transpose_sub, transpose_one, hPt, zero_smul]
        calc -j c * (1 - P c) * ((1 - P c) * j c) =
            -(j c * (1 - P c - P c + P c * P c) * j c) := by noncomm_ring
          _ = -(j c * j c) + P c * (j c * j c) := by
              rw [hPP, ← mul_assoc, h1]
              noncomm_ring
          _ = 0 := by
              rw [hjj c hc, mul_neg, hPP]
              abel
      have h3 := eq_zero_of_transpose_mul_self_eq_smul (hPt c) (hPP c) le_rfl h2
      rw [sub_mul, one_mul, sub_eq_zero] at h3
      exact h3.symm
    have h3 : ∀ c ∈ s₀, j c ^ 3 = -j c := fun c hc => by
      rw [pow_succ, pow_two, hjj c hc, neg_mul, hPj c hc]
    have hjP : ∀ c ∈ s₀, j c * P c = j c := fun c hc => by
      have h4 := congrArg transpose (hPj c hc)
      rw [transpose_mul, hjt c hc, hPt, neg_mul] at h4
      exact neg_injective h4
    have h0 : ∀ c ∈ s₀, ∀ d ∈ s₀, c ≠ d → j c * j d = 0 := fun c hc d hd hcd => by
      rw [← hjP c hc, ← hPj d hd, mul_assoc, ← mul_assoc (P c), hPQ c d hcd, zero_mul, mul_zero]
    refine ⟨h3, h0, ?_⟩
    have h4 := matrix_exp_rodrigues (ι := s₀) (b := fun c => j c) (fun c => h3 c c.2)
      (fun c d hne => h0 c c.2 d d.2 fun he => hne (Subtype.ext he)) fun c => arccos c
    rw [Finset.sum_coe_sort s₀ fun c => arccos c • j c, Finset.sum_coe_sort s₀ fun c =>
      sin (arccos c) • j c + (1 - cos (arccos c)) • j c ^ 2] at h4
    rw [h4]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have h5 := abs_le_one_iff_mul_self_le_one.2 (by simpa [pow_two] using hs1 c (hs₀ hc))
    rw [sin_arccos, cos_arccos (abs_le.1 h5).1 (abs_le.1 h5).2, hjK c hc, pow_two, hjj c hc]
    module
  let j₀ : ℝ → Matrix n n ℝ := fun c => (√(1 - c ^ 2))⁻¹ • (K * P c)
  have hj₀t : ∀ c, (j₀ c)ᵀ = -j₀ c := fun c => by
    simp only [j₀]
    rw [transpose_smul, transpose_mul, hKt, hPt, mul_neg, hPK, smul_neg]
  have hpos : ∀ c ∈ s, c ≠ 1 → c ≠ -1 → 0 < 1 - c ^ 2 := fun c hc h1 h2 => by
    refine lt_of_le_of_ne (by linarith [hs1 c hc]) fun h => ?_
    rcases mul_self_eq_one_iff.1 (by linarith [pow_two c] : c * c = 1) with h | h
    · exact h1 h
    · exact h2 h
  have hj₀ : ∀ c ∈ s, c ≠ 1 → c ≠ -1 → j₀ c * j₀ c = -P c ∧ √(1 - c ^ 2) • j₀ c = K * P c := by
    intro c hc h1 h2
    have h3 := hpos c hc h1 h2
    have h4 := (Real.sqrt_pos.2 h3).ne'
    refine ⟨?_, smul_inv_smul₀ h4 _⟩
    simp only [j₀]
    rw [smul_mul_smul_comm, hsq, smul_smul, ← mul_inv, Real.mul_self_sqrt h3.le, ← neg_one_smul ℝ]
    congr 1
    field_simp
    ring
  have hsumall : ∑ c ∈ s, (K * P c + (c - 1) • P c) = R - 1 := by
    simp only [sub_smul, one_smul, ← hSP]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1,
      mul_one, mul_one, ← hCK]
    abel
  -- the eigenvalue `-1`
  obtain ⟨J, hJt, hJJ⟩ : ∃ J : Matrix n n ℝ, Jᵀ = -J ∧ (-1 ∈ s → J * J = -P (-1)) := by
    by_cases h1 : (-1 : ℝ) ∈ s
    · obtain ⟨J, hJt, hJJ⟩ := exists_skew_mul_self_eq_neg (hPt (-1)) (hPP (-1)) (by
        let s₀ := (s.erase 1).erase (-1)
        have hs₀ : s₀ ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hmem : ∀ c ∈ s₀, c ∈ s ∧ c ≠ 1 ∧ c ≠ -1 := fun c hc => by
          simp only [s₀, Finset.mem_erase] at hc
          exact ⟨hc.2.2, hc.2.1, hc.1⟩
        obtain ⟨-, -, h2⟩ := key s₀ j₀ hs₀ (fun c _ => hj₀t c)
          (fun c hc => (hj₀ c (hmem c hc).1 (hmem c hc).2.1 (hmem c hc).2.2).1)
          (fun c hc => (hj₀ c (hmem c hc).1 (hmem c hc).2.1 (hmem c hc).2.2).2)
        have h3 : ∑ c ∈ s₀, (K * P c + (c - 1) • P c) = R - 1 + (2 : ℝ) • P (-1) := by
          have h4 : ∑ c ∈ s.erase 1, (K * P c + (c - 1) • P c) = R - 1 := by
            rw [← hsumall]
            refine Finset.sum_erase _ ?_
            rw [hKP0 1 (by norm_num), sub_self, zero_smul, add_zero]
          have h5 := Finset.add_sum_erase (s.erase 1) (fun c => K * P c + (c - 1) • P c)
            (Finset.mem_erase.2 ⟨by norm_num, h1⟩ : (-1 : ℝ) ∈ s.erase 1)
          rw [h4] at h5
          simp only [hKP0 (-1) (by norm_num)] at h5
          rw [← h5]
          module
        have h6 : R * P (-1) = -P (-1) := by
          rw [← hCK, add_mul, hSP, hKP0 (-1) (by norm_num)]
          module
        have h7 : exp (∑ c ∈ s₀, arccos c • j₀ c) = R * (1 - (2 : ℝ) • P (-1)) := by
          rw [h2, h3, mul_sub, mul_one, mul_smul_comm, h6]
          module
        have h8 : (exp (∑ c ∈ s₀, arccos c • j₀ c)).det = 1 := det_exp_of_skew (by
          rw [transpose_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun c _ => by rw [transpose_smul, hj₀t, smul_neg])
        rwa [h7, det_mul, hdet, one_mul] at h8)
      exact ⟨J, hJt, fun _ => hJJ⟩
    · exact ⟨0, by simp, fun h => absurd h h1⟩
  let j : ℝ → Matrix n n ℝ := fun c => if c = -1 then J else j₀ c
  have hmem : ∀ c ∈ s.erase 1, c ∈ s ∧ c ≠ 1 := fun c hc =>
    ⟨(Finset.mem_erase.1 hc).2, (Finset.mem_erase.1 hc).1⟩
  have hjt : ∀ c, (j c)ᵀ = -j c := fun c => by
    by_cases h : c = -1
    · simp only [j, h, ite_true, hJt]
    · simp only [j, h, ite_false, hj₀t]
  have hjj : ∀ c ∈ s.erase 1, j c * j c = -P c := fun c hc => by
    by_cases h : c = -1
    · simp only [j, h, ite_true]
      exact hJJ (h ▸ (hmem c hc).1)
    · simp only [j, h, ite_false]
      exact (hj₀ c (hmem c hc).1 (hmem c hc).2 h).1
  obtain ⟨h3, h0, hexp⟩ := key (s.erase 1) j (Finset.erase_subset _ _) (fun c _ => hjt c) hjj
    (fun c hc => by
      by_cases h : c = -1
      · rw [h, hKP0 (-1) (by norm_num)]
        norm_num
      · simp only [j, h, ite_false]
        exact (hj₀ c (hmem c hc).1 (hmem c hc).2 h).2)
  have hcI : ∀ c ∈ s, -1 ≤ c ∧ c ≤ 1 := fun c hc => abs_le.1
    (abs_le_one_iff_mul_self_le_one.2 (by simpa [pow_two] using hs1 c hc))
  have hinj : Set.InjOn arccos (s.erase 1 : Finset ℝ) := fun c hc d hd h =>
    arccos_injOn (hcI c (hmem c hc).1) (hcI d (hmem d hd).1) h
  have hcos : ∀ c ∈ s.erase 1, cos (arccos c) = c := fun c hc =>
    cos_arccos (hcI c (hmem c hc).1).1 (hcI c (hmem c hc).1).2
  refine ⟨∑ c ∈ s.erase 1, arccos c • j c, (s.erase 1).image arccos, fun θ => j (cos θ),
    ⟨?_, fun θ _ => hjt _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro θ hθ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hθ
    exact arccos_pos.2 (lt_of_le_of_ne (hcI c (hmem c hc).1).2 (hmem c hc).2)
  · rintro θ hθ h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hθ
    simp only [hcos c hc] at h
    have h1 := hjj c hc
    rw [h, mul_zero] at h1
    exact hP0 c (hmem c hc).1 (neg_eq_zero.1 h1.symm)
  · rintro θ hθ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hθ
    simp only [hcos c hc]
    exact h3 c hc
  · rintro θ hθ η hη hne
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hθ
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hη
    simp only [hcos c hc, hcos d hd]
    exact h0 c hc d hd fun h => hne (by rw [h])
  · rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun c hc => by rw [hcos c hc]
  · rintro θ hθ
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hθ
    exact arccos_le_pi c
  · rw [hexp, Finset.sum_erase _ (by
      rw [hKP0 1 (by norm_num), sub_self, zero_smul, add_zero]), hsumall]
    abel

/-- The exponential maps the skew-symmetric matrices onto `SO(n)`. -/
theorem exists_skew_exp_eq (R : specialOrthogonalGroup n ℝ) :
    ∃ B : Matrix n n ℝ, Bᵀ = -B ∧ exp B = R := by
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 R.2
  obtain ⟨B, t, b, h, -, hexp⟩ := exists_rodrigues_log ((mem_orthogonalGroup_iff' n ℝ).1 h1) h2
  exact ⟨B, h.transpose_eq, hexp⟩

/-- The exponential maps the block matrices with rows `(B, U)` and `(0, 0)`, `B` skew-symmetric,
onto the block matrices with rows `(R, T)` and `(0, 1)`, `R ∈ SO(n)`; for one column `T` these are
the orientation preserving motions of `ℝⁿ`. -/
theorem exists_exp_fromBlocks_eq {m : Type*} [Fintype m] [DecidableEq m]
    (R : specialOrthogonalGroup n ℝ) (T : Matrix n m ℝ) :
    ∃ (B : Matrix n n ℝ) (U : Matrix n m ℝ), Bᵀ = -B ∧
      exp (fromBlocks B U 0 0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) =
        fromBlocks (R : Matrix n n ℝ) T 0 1 := by
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 R.2
  obtain ⟨B, t, b, h, hπ, hexp⟩ := exists_rodrigues_log ((mem_orthogonalGroup_iff' n ℝ).1 h1) h2
  have h3 : ∀ θ : t, b θ ^ 3 = -b θ := fun θ => h.cube θ θ.2
  have h0 : ∀ θ η : t, θ ≠ η → b θ * b η = 0 := fun θ η hne =>
    h.mul_eq_zero θ θ.2 η η.2 fun he => hne (Subtype.ext he)
  have hθ : ∀ θ : t, (θ : ℝ) ∈ Set.Ioo 0 (2 * π) := fun θ =>
    ⟨h.pos θ θ.2, by linarith [hπ θ θ.2, pi_pos]⟩
  have hB : ∑ θ : t, (θ : ℝ) • b θ = B := by
    rw [Finset.sum_coe_sort t fun θ => θ • b θ, h.sum_eq]
  have h4 := exp_fromBlocks_rodrigues (b := fun θ : t => b θ) h3 h0 (θ := fun θ : t => θ)
    (fun θ => (hθ θ).1.ne') (rodriguesVInv (fun θ : t => (θ : ℝ)) (fun θ : t => b θ) * T)
  rw [← Matrix.mul_assoc, rodriguesV_mul_inv h3 h0 hθ, Matrix.one_mul, hB, hexp] at h4
  exact ⟨B, _, h.transpose_eq, h4⟩

end TopComb
