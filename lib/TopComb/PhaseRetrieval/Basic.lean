module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Real quadratic phase retrieval

The measurement and coordinate index types are arbitrary finite types.  This keeps
the algebra independent of coordinate choices; `PRPSD m r` specializes to the
usual dimensions. In particular the zero-dimensional space is allowed.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`): Proposition 2.1 (Edidin;
Wang–Xu) and equation (2).
-/

@[expose] public section

namespace TopComb.PhaseRetrieval

open Matrix

variable {ι κ ν : Type*} [Fintype κ]

/-- A family of real quadratic measurements determines a vector up to sign. -/
def DoesPR (A : ι → Matrix κ κ ℝ) : Prop :=
  ∀ x y : κ → ℝ,
    (∀ i, x ⬝ᵥ (A i *ᵥ x) = y ⬝ᵥ (A i *ᵥ y)) → y = x ∨ y = -x

/-- The associated bilinear measurements have no common nontrivial zero. -/
def Nonsingular (A : ι → Matrix κ κ ℝ) : Prop :=
  ∀ u v : κ → ℝ, (∀ i, u ⬝ᵥ (A i *ᵥ v) = 0) → u = 0 ∨ v = 0

/-- A symmetric matrix defines a symmetric real bilinear form. -/
theorem dotProduct_mulVec_comm {A : Matrix κ κ ℝ} (hA : A.IsSymm)
    (u v : κ → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  simpa using hH.star_dotProduct_mulVec_comm u v

/-- Polarization identifies phase retrieval with nonsingularity (Proposition 2.1 of
arXiv:2609.26723). -/
theorem doesPR_iff_nonsingular {A : ι → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).IsSymm) : DoesPR A ↔ Nonsingular A := by
  constructor
  · intro h u v huv
    have heq : ∀ i, (u + v) ⬝ᵥ (A i *ᵥ (u + v)) =
        (u - v) ⬝ᵥ (A i *ᵥ (u - v)) := by
      intro i
      have hs := dotProduct_mulVec_comm (hA i) u v
      simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub]
      rw [← hs, huv i]
      ring
    rcases h (u + v) (u - v) heq with heq | heq
    · right
      ext j
      have hj := congrFun heq j
      simp only [Pi.sub_apply, Pi.add_apply] at hj
      change v j = 0
      linarith
    · left
      ext j
      have hj := congrFun heq j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hj
      change u j = 0
      linarith
  · intro h x y hxy
    have hz : ∀ i, (x + y) ⬝ᵥ (A i *ᵥ (x - y)) = 0 := by
      intro i
      have hs := dotProduct_mulVec_comm (hA i) x y
      simp only [mulVec_sub, add_dotProduct, dotProduct_sub]
      rw [hs, hxy i]
      ring
    rcases h (x + y) (x - y) hz with heq | heq
    · right
      ext j
      have hj := congrFun heq j
      simp only [Pi.add_apply, Pi.zero_apply] at hj
      change y j = -x j
      linarith
    · left
      exact (sub_eq_zero.mp heq).symm

theorem DoesPR.nonsingular {A : ι → Matrix κ κ ℝ} (h : DoesPR A)
    (hA : ∀ i, (A i).IsSymm) : Nonsingular A :=
  (doesPR_iff_nonsingular hA).mp h

theorem Nonsingular.doesPR {A : ι → Matrix κ κ ℝ} (h : Nonsingular A)
    (hA : ∀ i, (A i).IsSymm) : DoesPR A :=
  (doesPR_iff_nonsingular hA).mpr h

/-- Failure of phase retrieval supplies two nonzero common bilinear zeros. -/
theorem not_doesPR_iff {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) :
    ¬ DoesPR A ↔ ∃ u v : κ → ℝ,
      u ≠ 0 ∧ v ≠ 0 ∧ ∀ i, u ⬝ᵥ (A i *ᵥ v) = 0 := by
  classical
  rw [doesPR_iff_nonsingular hA]
  simp only [Nonsingular, not_forall, not_or]
  aesop

/-- At a nonzero vector, nonsingularity makes the linear measurement map injective. -/
theorem Nonsingular.mulVec_injective {A : ι → Matrix κ κ ℝ} (h : Nonsingular A)
    (hA : ∀ i, (A i).IsSymm) {u : κ → ℝ} (hu : u ≠ 0) :
    Function.Injective (fun v : κ → ℝ =>
      (fun i => A i *ᵥ u : Matrix ι κ ℝ) *ᵥ v) := by
  let M : Matrix ι κ ℝ := fun i => A i *ᵥ u
  change Function.Injective M.mulVec
  change Function.Injective M.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  apply (h u v ?_).resolve_left hu
  intro i
  have hi := congrFun hv i
  change (A i *ᵥ u) ⬝ᵥ v = 0 at hi
  rw [dotProduct_comm, ← dotProduct_mulVec_comm (hA i) u v] at hi
  exact hi

/-- The spanning formulation of nonsingular symmetric bilinear measurements. -/
theorem nonsingular_iff_span [Fintype ι] {A : ι → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).IsSymm) :
    Nonsingular A ↔ ∀ u ≠ 0,
      Submodule.span ℝ (Set.range fun i => A i *ᵥ u) = ⊤ := by
  constructor
  · intro h u hu
    let M : Matrix ι κ ℝ := fun i => A i *ᵥ u
    have hinj : Function.Injective M.mulVecLin := h.mulVec_injective hA hu
    have hrank : M.rank = Module.finrank ℝ (κ → ℝ) :=
      LinearMap.finrank_range_of_inj hinj
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = _
    rw [← M.rank_eq_finrank_span_row]
    exact hrank
  · intro h u v huv
    by_cases hu : u = 0
    · exact Or.inl hu
    right
    have hker : Submodule.span ℝ (Set.range fun i => A i *ᵥ u) ≤
        LinearMap.ker (dotProductBilin ℝ ℝ v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change v ⬝ᵥ (A i *ᵥ u) = 0
      rw [← dotProduct_mulVec_comm (hA i) u v]
      exact huv i
    rw [h u hu] at hker
    have hv : v ⬝ᵥ v = 0 := hker (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ (κ → ℝ)))
    exact dotProduct_self_eq_zero.mp hv

/-- Reindexing that retains every measurement preserves phase retrieval. -/
theorem DoesPR.comp_surjective {A : ι → Matrix κ κ ℝ} (h : DoesPR A)
    {f : ν → ι} (hf : Function.Surjective f) : DoesPR (A ∘ f) := by
  intro x y hxy
  apply h x y
  intro i
  obtain ⟨j, rfl⟩ := hf i
  exact hxy j

theorem Nonsingular.comp_surjective {A : ι → Matrix κ κ ℝ} (h : Nonsingular A)
    {f : ν → ι} (hf : Function.Surjective f) : Nonsingular (A ∘ f) := by
  intro u v huv
  apply h u v
  intro i
  obtain ⟨j, rfl⟩ := hf i
  exact huv j

/-- Coordinate compression evaluates the original bilinear form on the embedded vectors. -/
theorem dotProduct_compress [Fintype ν] (A : Matrix κ κ ℝ) (B : Matrix κ ν ℝ)
    (u v : ν → ℝ) :
    u ⬝ᵥ ((Bᵀ * A * B) *ᵥ v) = (B *ᵥ u) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := by
  simp only [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, vecMul_vecMul]

/-- Nonsingularity is preserved on any linearly embedded coordinate subspace. -/
theorem Nonsingular.compress [Fintype ν] {A : ι → Matrix κ κ ℝ}
    (h : Nonsingular A) (B : Matrix κ ν ℝ) (hB : Function.Injective B.mulVec) :
    Nonsingular (fun i => Bᵀ * A i * B) := by
  intro u v huv
  have hzero : ∀ i, (B *ᵥ u) ⬝ᵥ (A i *ᵥ (B *ᵥ v)) = 0 := by
    intro i
    rw [← dotProduct_compress]
    exact huv i
  rcases h _ _ hzero with hu | hv
  · left
    apply hB
    simpa using hu
  · right
    apply hB
    simpa using hv

/-- Phase retrieval is preserved on any linearly embedded coordinate subspace. -/
theorem DoesPR.compress [Fintype ν] {A : ι → Matrix κ κ ℝ}
    (h : DoesPR A) (B : Matrix κ ν ℝ) (hB : Function.Injective B.mulVec) :
    DoesPR (fun i => Bᵀ * A i * B) := by
  intro x y hxy
  have heq : ∀ i, (B *ᵥ x) ⬝ᵥ (A i *ᵥ (B *ᵥ x)) =
      (B *ᵥ y) ⬝ᵥ (A i *ᵥ (B *ᵥ y)) := by
    intro i
    simpa only [dotProduct_compress] using hxy i
  rcases h _ _ heq with heq | heq
  · exact Or.inl (hB heq)
  · right
    apply hB
    simpa only [mulVec_neg] using heq

/-- The sum of a positive semidefinite phase retrieval family is positive definite. -/
theorem DoesPR.sum_posDef [Fintype ι] {A : ι → Matrix κ κ ℝ}
    (h : DoesPR A) (hA : ∀ i, (A i).PosSemidef) : (∑ i, A i).PosDef := by
  classical
  have hS : (∑ i, A i).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun i _ => hA i)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hS.isHermitian
  intro x hx
  have hnonneg : ∀ i, 0 ≤ x ⬝ᵥ (A i *ᵥ x) := by
    intro i
    simpa using (hA i).dotProduct_mulVec_nonneg x
  have hsum_nonneg : 0 ≤ x ⬝ᵥ ((∑ i, A i) *ᵥ x) := by
    simpa using hS.dotProduct_mulVec_nonneg x
  simp only [star_trivial]
  apply lt_of_le_of_ne' hsum_nonneg
  intro hzero
  have hzero' : ∑ i, x ⬝ᵥ (A i *ᵥ x) = 0 := by
    simpa only [sum_mulVec, dotProduct_sum] using hzero
  have hzero_i : ∀ i, x ⬝ᵥ (A i *ᵥ x) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp
      hzero' i (Finset.mem_univ i)
  have hx0 : x = 0 := by
    rcases h x 0 (by simpa using hzero_i) with h0 | h0
    · exact h0.symm
    · simpa using h0.symm
  exact hx hx0

/-- Adding the sum to every measurement preserves nonsingularity. -/
theorem Nonsingular.add_sum [Fintype ι] {A : ι → Matrix κ κ ℝ}
    (h : Nonsingular A) : Nonsingular (fun i => (∑ j, A j) + A i) := by
  classical
  intro u v huv
  let S := ∑ i, A i
  have hi : ∀ i, u ⬝ᵥ (S *ᵥ v) + u ⬝ᵥ (A i *ᵥ v) = 0 := by
    intro i
    simpa only [S, add_mulVec, dotProduct_add] using huv i
  have hsum : (Fintype.card ι : ℝ) * (u ⬝ᵥ (S *ᵥ v)) +
      u ⬝ᵥ (S *ᵥ v) = 0 := by
    have ht : ∑ i, (u ⬝ᵥ (S *ᵥ v) + u ⬝ᵥ (A i *ᵥ v)) = 0 :=
      Finset.sum_eq_zero (fun i _ => hi i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← dotProduct_sum, ← sum_mulVec, S] using ht
  have hSzero : u ⬝ᵥ (S *ᵥ v) = 0 := by
    have heq : ((Fintype.card ι : ℝ) + 1) * (u ⬝ᵥ (S *ᵥ v)) = 0 := by
      nlinarith [hsum]
    exact (mul_eq_zero.mp heq).resolve_left (by positivity)
  apply h u v
  intro i
  simpa only [hSzero, zero_add] using hi i

omit [Fintype κ] in
/-- Equation (2): the original measurements can be reconstructed after adding their sum
to each measurement. The formula is valid for every real matrix family. -/
theorem add_sum_reconstruction [Fintype ι] (A : ι → Matrix κ κ ℝ) (i : ι) :
    A i = ((∑ j, A j) + A i) -
      ((Fintype.card ι : ℝ) + 1)⁻¹ • ∑ j, ((∑ k, A k) + A j) := by
  classical
  ext j k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Positive semidefinite phase retrieval admits a positive definite realization
with exactly the same measurement index type. -/
theorem DoesPR.exists_posDef [Fintype ι] {A : ι → Matrix κ κ ℝ}
    (h : DoesPR A) (hA : ∀ i, (A i).PosSemidef) :
    ∃ B : ι → Matrix κ κ ℝ, (∀ i, (B i).PosDef) ∧ DoesPR B := by
  classical
  refine ⟨fun i => (∑ j, A j) + A i, ?_, ?_⟩
  · intro i
    exact (h.sum_posDef hA).add_posSemidef (hA i)
  · apply (h.nonsingular (fun i =>
      Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian)).add_sum.doesPR
    intro i
    exact Matrix.isHermitian_iff_isSymm.mp
      ((h.sum_posDef hA).add_posSemidef (hA i)).isHermitian

/-- The existence of `m` positive semidefinite measurements on `ℝ^r`. -/
def PRPSD (m r : ℕ) : Prop :=
  ∃ A : Fin m → Matrix (Fin r) (Fin r) ℝ,
    (∀ i, (A i).PosSemidef) ∧ DoesPR A

/-- The consequence of Equation (2): positive definite forms give the same possible
measurement counts as positive semidefinite forms. -/
theorem prpsd_iff_exists_posDef {m r : ℕ} : PRPSD m r ↔
    ∃ A : Fin m → Matrix (Fin r) (Fin r) ℝ,
      (∀ i, (A i).PosDef) ∧ DoesPR A := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact h.exists_posDef hA
  · rintro ⟨A, hA, h⟩
    exact ⟨A, fun i => (hA i).posSemidef, h⟩

theorem PRPSD.exists_posDef {m r : ℕ} (h : PRPSD m r) :
    ∃ A : Fin m → Matrix (Fin r) (Fin r) ℝ,
      (∀ i, (A i).PosDef) ∧ DoesPR A := prpsd_iff_exists_posDef.mp h

theorem PRPSD.exists_posDef_nonsingular {m r : ℕ} (h : PRPSD m r) :
    ∃ A : Fin m → Matrix (Fin r) (Fin r) ℝ,
      (∀ i, (A i).PosDef) ∧ Nonsingular A := by
  obtain ⟨A, hA, hPR⟩ := h.exists_posDef
  exact ⟨A, hA, hPR.nonsingular (fun i =>
    Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian)⟩

theorem prpsd_of_posDef_nonsingular {m r : ℕ}
    {A : Fin m → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ i, (A i).PosDef) (h : Nonsingular A) : PRPSD m r :=
  ⟨A, fun i => (hA i).posSemidef, h.doesPR (fun i =>
    Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian)⟩

end TopComb.PhaseRetrieval
