module

public import TopComb.PLTop.PLVocab
public import TopComb.PLTop.Codim
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Intersection orientations (Thm 6.1)

The orientation bookkeeping of the proof of Thm 6.1 (see `docs/routes.tex`). A transverse
multiple point of sheets with linear parts `K₀, …, K_{m-1}` (`Kⱼ : ℝ^{nⱼ} → ℝ^d`) has the sign of
`det [blockdiag(K₀, …, K_{m-1}) | Δ]`, `Δ = (I_d; …; I_d)` (`sheetSign`). The blocks are given
as a list of `Block d = Σ n, ℝ^n →ₗ ℝ^d`, so that blocks can be merged and split without
dependent reindexing.

The proof only compares signs at the two points `X`, `Y` with the same dimensions, so the
statements hold up to a sign `c = ±1` that depends on the dimensions only (it comes from the
fixed identification of columns with rows). This avoids computing permutation signs.

* `sheetSign_comp`: precomposing a block with `T` multiplies the sign by `sign det T`.
* `exists_sheetSign_two`: two blocks of complementary dimensions give the 2-intersection sign
  `sign₂`.
* `exists_sheetSign_merge`: merging the first two blocks `B`, `A` into the block `A α = B β` of
  their intersection multiplies the sign by the intersection orientation `intOr A B α β`.
  Proof: the column change `[(β; α) | Nᵀ]`, `N = [B | -A]`, and the row operation
  `row₁ - row₂` give `det M₁ · det [(β; α) | Nᵀ] = ± det (N Nᵀ) · det M₂`, and `N Nᵀ` is positive
  definite because `N` is onto.
* `intOr_eq_one_or`: the orientation of a frame of the intersection is `±1`.
* `sheetSign_ne_zero_*`: a nonzero sign makes the blocks injective, the first two span `ℝ^d`,
  and the images meet only in `0` (transversality).
* `exists_localSign_eq`: `localSign` is the block sign of the linear parts in edge coordinates
  (`edgeMap`), up to a sign fixed by the cell.
-/

noncomputable section

open Set Finset Module

namespace TopComb

/-! ### Block families and their sign -/

/-- A family of linear blocks `K j : ℝ^{n j} → ℝ^d`, indexed by a finite type. -/
structure Blocks (ι : Type*) (d : ℕ) where
  /-- The dimensions of the blocks. -/
  n : ι → ℕ
  /-- The blocks. -/
  K : ∀ j, (Fin (n j) → ℝ) →ₗ[ℝ] (Fin d → ℝ)

namespace Blocks

variable {ι : Type*} {d : ℕ}

/-- The block matrix `[blockdiag(K) | Δ]`: rows `ι × Fin d`; columns the `l`-th column of
block `j`, then the diagonal columns. -/
def mat [DecidableEq ι] (b : Blocks ι d) :
    Matrix (ι × Fin d) ((Σ j, Fin (b.n j)) ⊕ Fin d) ℝ :=
  Matrix.of fun a c => Sum.elim
    (fun jl : Σ j, Fin (b.n j) => if a.1 = jl.1 then LinearMap.toMatrix' (b.K jl.1) a.2 jl.2 else 0)
    (fun k => if a.2 = k then 1 else 0) c

/-- The sign of `det [blockdiag(K) | Δ]`, the columns identified with the rows by a fixed
bijection (`0` if their numbers differ). -/
def sign [Fintype ι] [DecidableEq ι] (b : Blocks ι d) : ℤ :=
  if h : Fintype.card ((Σ j, Fin (b.n j)) ⊕ Fin d) = Fintype.card (ι × Fin d) then
    ((SignType.sign ((b.mat).submatrix id (Fintype.equivOfCardEq h).symm).det : SignType) : ℤ)
  else 0

end Blocks

variable {d : ℕ}

/-- A linear block `ℝ^n → ℝ^d`, with its dimension `n`. -/
abbrev Block (d : ℕ) := Σ n : ℕ, (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ)

/-- The blocks of a list. -/
def Blocks.ofList (l : List (Block d)) : Blocks (Fin l.length) d :=
  ⟨fun j => (l.get j).1, fun j => (l.get j).2⟩

/-- The sign of a transverse multiple point of sheets with the linear parts of the list `l`:
`sign det [blockdiag(K₀, …, K_{m-1}) | Δ]`, up to the fixed identification of columns with rows
(`0` unless `∑ nⱼ = (m - 1) d`). -/
def sheetSign (l : List (Block d)) : ℤ :=
  (Blocks.ofList l).sign

/-- The sign of the determinant of an endomorphism, as an integer. -/
def sdet {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : ℤ :=
  ((SignType.sign (LinearMap.det T) : SignType) : ℤ)

/-! ### Signs of determinants up to fixed reindexings -/

/-- The sign of the determinant of a matrix whose rows and columns are identified by a fixed
bijection (`0` if their numbers differ). -/
private def gsign {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] (M : Matrix R C ℝ) : ℤ :=
  if h : Fintype.card C = Fintype.card R then
    ((SignType.sign (M.submatrix id (Fintype.equivOfCardEq h).symm).det : SignType) : ℤ)
  else 0

private theorem Blocks.sign_eq_gsign {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Blocks ι d) :
    b.sign = gsign b.mat := rfl

private theorem sign_units_mul (u : ℤˣ) (x : ℝ) :
    ((SignType.sign (((u : ℤ) : ℝ) * x) : SignType) : ℤ) =
      u * ((SignType.sign x : SignType) : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Left.sign_neg]

private theorem sign_mul_int (x y : ℝ) :
    ((SignType.sign (x * y) : SignType) : ℤ) =
      ((SignType.sign x : SignType) : ℤ) * ((SignType.sign y : SignType) : ℤ) := by
  rw [sign_mul, SignType.coe_mul]

section gsign

variable {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
  [DecidableEq R] [DecidableEq R']

private theorem gsign_of_card_ne {M : Matrix R C ℝ} (h : Fintype.card C ≠ Fintype.card R) :
    gsign M = 0 := dite_eq_right h

/-- Reindexing rows and columns by fixed bijections changes `gsign` by a fixed sign. -/
private theorem gsign_submatrix (eR : R' ≃ R) (eC : C' ≃ C) :
    ∃ c : ℤˣ, ∀ M : Matrix R C ℝ, gsign (M.submatrix eR eC) = c * gsign M := by
  by_cases h : Fintype.card C = Fintype.card R
  · have h' : Fintype.card C' = Fintype.card R' := by
      rw [Fintype.card_congr eC, Fintype.card_congr eR, h]
    set f := Fintype.equivOfCardEq h
    set f' := Fintype.equivOfCardEq h'
    refine ⟨Equiv.Perm.sign (eR.symm.trans (f'.symm.trans (eC.trans f))), fun M => ?_⟩
    have key : (M.submatrix eR eC).submatrix id f'.symm =
        ((M.submatrix id f.symm).submatrix id
          (eR.symm.trans (f'.symm.trans (eC.trans f)))).submatrix eR eR := by
      ext i j; simp
    unfold gsign
    rw [dite_eq_left h', dite_eq_left h, key, Matrix.det_submatrix_equiv_self, Matrix.det_permute',
      sign_units_mul]
  · refine ⟨1, fun M => ?_⟩
    have h' : ¬ Fintype.card C' = Fintype.card R' := by
      rwa [Fintype.card_congr eC, Fintype.card_congr eR]
    simp [gsign, h, h']

/-- The sign of the determinant of a square matrix with an explicit bijection. -/
private theorem sign_det_submatrix (e : R ≃ C) :
    ∃ c : ℤˣ, ∀ M : Matrix R C ℝ,
      ((SignType.sign (M.submatrix id e).det : SignType) : ℤ) = c * gsign M := by
  have h : Fintype.card C = Fintype.card R := (Fintype.card_congr e).symm
  set f := Fintype.equivOfCardEq h
  refine ⟨Equiv.Perm.sign (e.trans f), fun M => ?_⟩
  have key : M.submatrix id e = (M.submatrix id f.symm).submatrix id (e.trans f) := by
    ext i j; simp
  unfold gsign
  rw [dite_eq_left h, key, Matrix.det_permute', sign_units_mul]

private theorem gsign_square :
    ∃ c : ℤˣ, ∀ M : Matrix R R ℝ, gsign M = c * ((SignType.sign M.det : SignType) : ℤ) := by
  obtain ⟨c, hc⟩ := sign_det_submatrix (Equiv.refl R)
  refine ⟨c, fun M => ?_⟩
  have := hc M
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at this
  rw [this, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end gsign


section gsign2

open Matrix

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]

private theorem gsign_eq_one_or {M : Matrix R C ℝ} (h : gsign M ≠ 0) :
    gsign M = 1 ∨ gsign M = -1 := by
  unfold gsign at h ⊢
  split_ifs at h ⊢ with hc
  · generalize SignType.sign (M.submatrix id (Fintype.equivOfCardEq hc).symm).det = s at h ⊢
    cases s <;> simp_all
  · exact absurd rfl h

private theorem gsign_eq_zero_of_mulVec {M : Matrix R C ℝ} {v : C → ℝ} (hv : v ≠ 0)
    (h : M *ᵥ v = 0) :
    gsign M = 0 := by
  unfold gsign
  split_ifs with hc
  · set f := Fintype.equivOfCardEq hc
    have hdet : (M.submatrix id f.symm).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v ∘ f.symm, fun h0 => hv ?_, ?_⟩
      · funext c
        have := congrFun h0 (f c)
        simpa using this
      · rw [Matrix.submatrix_mulVec_equiv]
        have : (v ∘ ⇑f.symm) ∘ ⇑f.symm.symm = v := by funext c; simp
        rw [this, h]
        rfl
    rw [hdet, sign_zero, SignType.coe_zero]
  · rfl

private theorem gsign_eq_zero_of_vecMul {M : Matrix R C ℝ} {w : R → ℝ} (hw : w ≠ 0)
    (h : w ᵥ* M = 0) :
    gsign M = 0 := by
  unfold gsign
  split_ifs with hc
  · set f := Fintype.equivOfCardEq hc
    have hdet : (M.submatrix id f.symm).det = 0 := by
      rw [← Matrix.exists_vecMul_eq_zero_iff]
      refine ⟨w, hw, ?_⟩
      funext r
      have := congrFun h (f.symm r)
      simpa [Matrix.vecMul, dotProduct] using this
    rw [hdet, sign_zero, SignType.coe_zero]
  · rfl

private theorem gsign_ne_zero {M : Matrix R C ℝ} (hc : Fintype.card C = Fintype.card R)
    (h : ∀ v, M *ᵥ v = 0 → v = 0) : gsign M ≠ 0 := by
  unfold gsign
  rw [dite_eq_left hc]
  set f := Fintype.equivOfCardEq hc
  have hdet : (M.submatrix id f.symm).det ≠ 0 := by
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv, hMv⟩
    apply hv
    rw [Matrix.submatrix_mulVec_equiv] at hMv
    have := h _ (by simpa using hMv)
    funext r
    have := congrFun this (f.symm r)
    simpa using this
  intro h0
  apply hdet
  rw [← sign_eq_zero_iff]
  revert h0
  generalize SignType.sign (M.submatrix id f.symm).det = s
  cases s <;> simp

end gsign2

section gsign3

private theorem gsign_mul {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] (hXY : Fintype.card Y = Fintype.card X)
    (hYZ : Fintype.card Z = Fintype.card Y) :
    ∃ c : ℤˣ, ∀ (M : Matrix X Y ℝ) (D : Matrix Y Z ℝ),
      gsign (M * D) = c * (gsign M * gsign D) := by
  have hXZ : Fintype.card Z = Fintype.card X := hYZ.trans hXY
  set f₁ := Fintype.equivOfCardEq hXY
  set f₂ := Fintype.equivOfCardEq hXZ
  set g := Fintype.equivOfCardEq hYZ
  refine ⟨Equiv.Perm.sign (f₁.trans (f₂.symm.trans g)), fun M D => ?_⟩
  have key : D.submatrix f₁.symm f₂.symm = ((D.submatrix id g.symm).submatrix id
      (f₁.trans (f₂.symm.trans g))).submatrix f₁.symm f₁.symm := by
    ext; simp
  unfold gsign
  rw [dite_eq_left hXZ, dite_eq_left hXY, dite_eq_left hYZ,
    ← Matrix.submatrix_mul_equiv M D id f₁.symm f₂.symm, key, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self, Matrix.det_permute', sign_mul_int, sign_units_mul]
  ring

variable {R₁ R₂ C₁ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
  [DecidableEq R₁] [DecidableEq R₂]

private theorem gsign_fromBlocks_zero₂₁ (h₁ : Fintype.card C₁ = Fintype.card R₁)
    (h₂ : Fintype.card C₂ = Fintype.card R₂) :
    ∃ c : ℤˣ, ∀ (A : Matrix R₁ C₁ ℝ) (B : Matrix R₁ C₂ ℝ) (D : Matrix R₂ C₂ ℝ),
      gsign (Matrix.fromBlocks A B 0 D) = c * (gsign A * gsign D) := by
  set f₁ := Fintype.equivOfCardEq h₁
  set f₂ := Fintype.equivOfCardEq h₂
  obtain ⟨c, hc⟩ := sign_det_submatrix (Equiv.sumCongr f₁.symm f₂.symm)
  refine ⟨c, fun A B D => ?_⟩
  have key : (Matrix.fromBlocks A B 0 D).submatrix id (Equiv.sumCongr f₁.symm f₂.symm) =
      Matrix.fromBlocks (A.submatrix id f₁.symm) (B.submatrix id f₂.symm) 0
        (D.submatrix id f₂.symm) := by
    ext (i | i) (j | j) <;> simp
  have hA : gsign A = ((SignType.sign (A.submatrix id f₁.symm).det : SignType) : ℤ) :=
    dite_eq_left h₁
  have hD : gsign D = ((SignType.sign (D.submatrix id f₂.symm).det : SignType) : ℤ) :=
    dite_eq_left h₂
  have := hc (Matrix.fromBlocks A B 0 D)
  rw [key, Matrix.det_fromBlocks_zero₂₁, sign_mul_int, ← hA, ← hD] at this
  rw [this, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

private theorem gsign_fromBlocks_zero₁₂ (h₁ : Fintype.card C₁ = Fintype.card R₁)
    (h₂ : Fintype.card C₂ = Fintype.card R₂) :
    ∃ c : ℤˣ, ∀ (A : Matrix R₁ C₁ ℝ) (C : Matrix R₂ C₁ ℝ) (D : Matrix R₂ C₂ ℝ),
      gsign (Matrix.fromBlocks A 0 C D) = c * (gsign A * gsign D) := by
  set f₁ := Fintype.equivOfCardEq h₁
  set f₂ := Fintype.equivOfCardEq h₂
  obtain ⟨c, hc⟩ := sign_det_submatrix (Equiv.sumCongr f₁.symm f₂.symm)
  refine ⟨c, fun A C D => ?_⟩
  have key : (Matrix.fromBlocks A 0 C D).submatrix id (Equiv.sumCongr f₁.symm f₂.symm) =
      Matrix.fromBlocks (A.submatrix id f₁.symm) 0 (C.submatrix id f₁.symm)
        (D.submatrix id f₂.symm) := by
    ext (i | i) (j | j) <;> simp
  have hA : gsign A = ((SignType.sign (A.submatrix id f₁.symm).det : SignType) : ℤ) :=
    dite_eq_left h₁
  have hD : gsign D = ((SignType.sign (D.submatrix id f₂.symm).det : SignType) : ℤ) :=
    dite_eq_left h₂
  have := hc (Matrix.fromBlocks A 0 C D)
  rw [key, Matrix.det_fromBlocks_zero₁₂, sign_mul_int, ← hA, ← hD] at this
  rw [this, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end gsign3


/-! ### Splitting off the first block -/

/-- Rows: the first block row, then the others. -/
private def consRow (m d : ℕ) : Fin d ⊕ (Fin m × Fin d) ≃ Fin (m + 1) × Fin d where
  toFun := Sum.elim (fun a => (0, a)) (fun x => (x.1.succ, x.2))
  invFun x := Fin.cases (motive := fun _ => Fin d ⊕ (Fin m × Fin d)) (Sum.inl x.2)
    (fun j => Sum.inr (j, x.2)) x.1
  left_inv := by rintro (a | ⟨j, a⟩) <;> simp
  right_inv := by
    rintro ⟨j, a⟩
    cases j using Fin.cases <;> simp

/-- Block columns: the first block, then the others. -/
private def consCol {m : ℕ} (n : Fin (m + 1) → ℕ) :
    Fin (n 0) ⊕ (Σ j : Fin m, Fin (n j.succ)) ≃ Σ j : Fin (m + 1), Fin (n j) where
  toFun := Sum.elim (fun l => ⟨0, l⟩) (fun x => ⟨x.1.succ, x.2⟩)
  invFun x := Fin.cases (motive := fun j => Fin (n j) → Fin (n 0) ⊕ (Σ j : Fin m, Fin (n j.succ)))
    Sum.inl (fun j l => Sum.inr ⟨j, l⟩) x.1 x.2
  left_inv := by rintro (l | ⟨j, l⟩) <;> rfl
  right_inv := by
    rintro ⟨j, l⟩
    cases j using Fin.cases <;> rfl

/-- All columns: the first block, then the columns of the remaining blocks and the diagonal. -/
private def consColFull {m : ℕ} (n : Fin (m + 1) → ℕ) (d : ℕ) :
    Fin (n 0) ⊕ ((Σ j : Fin m, Fin (n j.succ)) ⊕ Fin d) ≃ (Σ j : Fin (m + 1), Fin (n j)) ⊕ Fin d :=
  (Equiv.sumAssoc _ _ _).symm.trans ((consCol n).sumCongr (Equiv.refl _))

/-- All blocks but the first. -/
private abbrev Blocks.tail {m : ℕ} (b : Blocks (Fin (m + 1)) d) : Blocks (Fin m) d :=
  ⟨fun j => b.n j.succ, fun j => b.K j.succ⟩

open Matrix in
private theorem Blocks.mat_cons {m : ℕ} (b : Blocks (Fin (m + 1)) d) :
    b.mat.submatrix (consRow m d) (consColFull b.n d) =
      fromBlocks (LinearMap.toMatrix' (b.K 0)) (fromCols 0 1) 0 b.tail.mat := by
  unfold Blocks.tail
  ext (a | ⟨j, a⟩) (l | (⟨j', l⟩ | k)) <;>
    simp [Blocks.mat, consRow, consColFull, consCol, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
      Matrix.one_apply]


open Matrix in
/-- The block matrix of a family with the first two blocks `B`, `A` split off; `U` holds the
diagonal columns, `T` is the block matrix of the remaining blocks. -/
private def nice2 {Q P C R : Type*} (B : Matrix (Fin d) Q ℝ) (A : Matrix (Fin d) P ℝ)
    (U : Matrix (Fin d) C ℝ) (T : Matrix R C ℝ) : Matrix (Fin d ⊕ (Fin d ⊕ R)) (Q ⊕ (P ⊕ C)) ℝ :=
  fromBlocks B (fromCols 0 U) 0 (fromBlocks A U 0 T)

/-- Rows of a family with two blocks split off. -/
private def consRow₂ (m d : ℕ) : Fin d ⊕ (Fin d ⊕ (Fin m × Fin d)) ≃ Fin (m + 2) × Fin d :=
  ((Equiv.refl _).sumCongr (consRow m d)).trans (consRow (m + 1) d)

/-- Columns of a family with two blocks split off. -/
private def consColFull₂ {m : ℕ} (n : Fin (m + 2) → ℕ) (d : ℕ) :
    Fin (n 0) ⊕ (Fin (n (Fin.succ 0)) ⊕ ((Σ j : Fin m, Fin (n j.succ.succ)) ⊕ Fin d)) ≃
      (Σ j : Fin (m + 2), Fin (n j)) ⊕ Fin d :=
  ((Equiv.refl _).sumCongr (consColFull (fun j => n j.succ) d)).trans (consColFull n d)

open Matrix in
private theorem Blocks.mat_cons₂ {m : ℕ} (b : Blocks (Fin (m + 2)) d) :
    b.mat.submatrix (consRow₂ m d) (consColFull₂ b.n d) =
      nice2 (LinearMap.toMatrix' (b.K 0)) (LinearMap.toMatrix' (b.tail.K 0)) (fromCols 0 1)
        b.tail.tail.mat := by
  have h1 := b.mat_cons
  have h2 := b.tail.mat_cons
  have hc : (fromCols (0 : Matrix (Fin d) (Σ j : Fin (m + 1), Fin (b.n j.succ)) ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix id (consColFull b.tail.n d) =
      fromCols 0 (fromCols 0 1) := by
    ext a (l | ⟨j, l⟩ | k) <;> rfl
  rw [consRow₂, consColFull₂, Equiv.coe_trans, Equiv.coe_trans, ← Matrix.submatrix_submatrix,
    h1]
  change (fromBlocks _ _ 0 b.tail.mat).submatrix (Sum.map id (consRow m d))
    (Sum.map id (consColFull b.tail.n d)) = _
  rw [fromBlocks_submatrix_sumMap, h2, hc]
  simp [nice2]


/-- Prepend a block. -/
private def Blocks.cons {m : ℕ} (n₀ : ℕ) (K₀ : (Fin n₀ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (b : Blocks (Fin m) d) :
    Blocks (Fin (m + 1)) d :=
  ⟨Fin.cons n₀ b.n, Fin.cons (α := fun j => (Fin ((Fin.cons n₀ b.n : Fin (m + 1) → ℕ) j) → ℝ) →ₗ[ℝ]
    (Fin d → ℝ)) K₀ b.K⟩

open Matrix in
private theorem Blocks.mat_cons' {m : ℕ} (n₀ : ℕ) (K₀ : (Fin n₀ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (b : Blocks (Fin m) d) :
    (Blocks.cons n₀ K₀ b).mat.submatrix (consRow m d) (consColFull (Blocks.cons n₀ K₀ b).n d) =
      fromBlocks (LinearMap.toMatrix' K₀) (fromCols 0 1) 0 b.mat :=
  (Blocks.cons n₀ K₀ b).mat_cons

open Matrix in
private theorem Blocks.mat_cons₂' {m : ℕ} (n₀ n₁ : ℕ) (K₀ : (Fin n₀ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (K₁ : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (b : Blocks (Fin m) d) :
    (Blocks.cons n₀ K₀ (Blocks.cons n₁ K₁ b)).mat.submatrix (consRow₂ m d)
      (consColFull₂ (Blocks.cons n₀ K₀ (Blocks.cons n₁ K₁ b)).n d) =
      nice2 (LinearMap.toMatrix' K₀) (LinearMap.toMatrix' K₁) (fromCols 0 1) b.mat :=
  (Blocks.cons n₀ K₀ (Blocks.cons n₁ K₁ b)).mat_cons₂


/-! ### Representing the blocks of a list -/

/-- `t` lists the blocks of `l`, with its own dimension function. -/
private def Rep (l : List (Block d)) {m : ℕ} (t : Blocks (Fin m) d) : Prop :=
  ∃ h : m = l.length, ∀ j, l.get (Fin.cast h j) = ⟨t.n j, t.K j⟩

private theorem Rep.sign {l : List (Block d)} {m : ℕ} {t : Blocks (Fin m) d} (h : Rep l t) :
    sheetSign l = t.sign := by
  obtain ⟨h, hl⟩ := h
  subst h
  obtain ⟨n, K⟩ := t
  have hn : (fun j => (l.get j).1) = n := funext fun j => congrArg Sigma.fst (hl j)
  subst hn
  have hK : (fun j => (l.get j).2) = K := funext fun j => eq_of_heq (Sigma.ext_iff.1 (hl j)).2
  subst hK
  rfl

private theorem Rep.cons {l : List (Block d)} {m : ℕ} {t : Blocks (Fin m) d} (h : Rep l t) (n₀ : ℕ)
    (K₀ : (Fin n₀ → ℝ) →ₗ[ℝ] (Fin d → ℝ)) : Rep (⟨n₀, K₀⟩ :: l) (Blocks.cons n₀ K₀ t) := by
  obtain ⟨h, hl⟩ := h
  refine ⟨by simp [h], fun j => ?_⟩
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact hl j

private theorem sigma_eq_cast (x : Block d) {n' : ℕ} (e : x.1 = n') :
    x = ⟨n', x.2 ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.cast e)⟩ := by
  obtain ⟨n, K⟩ := x
  subst e
  rfl

private theorem exists_rep (l : List (Block d)) (ns : List ℕ) (hl : l.map Sigma.fst = ns) :
    ∃ K, Rep l (⟨ns.get, K⟩ : Blocks (Fin ns.length) d) := by
  have h : ns.length = l.length := by rw [← hl, List.length_map]
  have hj : ∀ j : Fin ns.length, (l.get (Fin.cast h j)).1 = ns.get j := by
    intro j; subst hl; simp
  exact ⟨fun j => (l.get (Fin.cast h j)).2 ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.cast (hj j)), h,
    fun j => sigma_eq_cast _ _⟩


/-! ### Row and column operations on `nice2` -/

private theorem units_cancel (u : ℤˣ) {a b : ℤ} (h : (u : ℤ) * a = b) : a = u * b := by
  rw [← h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

section nice2

open Matrix

/-- The row operation `row₁ - row₂` on the first two block rows. -/
private def rowOp (R : Type*) [DecidableEq R] (d : ℕ) :
    Matrix (Fin d ⊕ (Fin d ⊕ R)) (Fin d ⊕ (Fin d ⊕ R)) ℝ :=
  fromBlocks 1 (fromCols (-1) 0) 0 1

variable {R : Type*} [Fintype R] [DecidableEq R]

private theorem det_rowOp : (rowOp R d).det = 1 := by
  simp [rowOp]

private theorem gsign_rowOp {Z : Type*} [Fintype Z] :
    ∃ c : ℤˣ, ∀ M : Matrix (Fin d ⊕ (Fin d ⊕ R)) Z ℝ, gsign (rowOp R d * M) = c * gsign M := by
  by_cases hZ : Fintype.card Z = Fintype.card (Fin d ⊕ (Fin d ⊕ R))
  · obtain ⟨c₁, h₁⟩ := gsign_mul (X := Fin d ⊕ (Fin d ⊕ R)) (Y := Fin d ⊕ (Fin d ⊕ R))
      (Z := Z) rfl hZ
    obtain ⟨c₂, h₂⟩ := gsign_square (R := Fin d ⊕ (Fin d ⊕ R))
    refine ⟨c₁ * c₂, fun M => ?_⟩
    rw [h₁, h₂, det_rowOp]
    simp [mul_assoc]
  · exact ⟨1, fun M => by rw [gsign_of_card_ne hZ, gsign_of_card_ne hZ]; simp⟩

variable {Q P C : Type*} [Fintype Q] [Fintype P] [Fintype C]

omit [Fintype Q] [Fintype P] [Fintype C] in
private theorem rowOp_mul_nice2 (B : Matrix (Fin d) Q ℝ) (A : Matrix (Fin d) P ℝ)
    (U : Matrix (Fin d) C ℝ)
    (T : Matrix R C ℝ) :
    rowOp R d * nice2 B A U T = (fromBlocks (fromCols B (-A)) 0 (fromRows (fromCols 0 A) 0)
      (fromRows U T)).submatrix id (Equiv.sumAssoc Q P C).symm := by
  ext (i | i | i) (j | j | j) <;>
    simp [rowOp, nice2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- **Two blocks** of complementary dimensions, in matrix form. -/
private theorem gsign_nice2_two (hQP : Fintype.card Q + Fintype.card P = d) :
    ∃ c : ℤˣ, ∀ (B : Matrix (Fin d) Q ℝ) (A : Matrix (Fin d) P ℝ) (U : Matrix (Fin d) C ℝ)
      (T : Matrix R C ℝ),
      gsign (nice2 B A U T) = c * (gsign (fromCols B (-A)) * gsign (fromRows U T)) := by
  by_cases hC : Fintype.card C = d + Fintype.card R
  · obtain ⟨c₁, h₁⟩ := gsign_rowOp (R := R) (d := d) (Z := Q ⊕ (P ⊕ C))
    obtain ⟨c₂, h₂⟩ := gsign_submatrix (R := Fin d ⊕ (Fin d ⊕ R)) (C := (Q ⊕ P) ⊕ C)
      (Equiv.refl _) (Equiv.sumAssoc Q P C).symm
    obtain ⟨c₃, h₃⟩ := gsign_fromBlocks_zero₁₂ (R₁ := Fin d) (C₁ := Q ⊕ P) (R₂ := Fin d ⊕ R)
      (C₂ := C) (by simp [hQP]) (by simp [hC])
    refine ⟨c₁ * c₂ * c₃, fun B A U T => ?_⟩
    have k := h₁ (nice2 B A U T)
    rw [rowOp_mul_nice2] at k
    have k2 := h₂ (fromBlocks (fromCols B (-A)) 0 (fromRows (fromCols 0 A) 0) (fromRows U T))
    rw [Equiv.coe_refl, k, h₃] at k2
    rw [units_cancel _ k2]
    push_cast
    ring
  · refine ⟨1, fun B A U T => ?_⟩
    rw [gsign_of_card_ne (M := fromRows U T) (by simpa using hC),
      gsign_of_card_ne (M := nice2 B A U T) (by simp; omega)]
    simp

end nice2


section square

open Matrix

private theorem gsign_mul_square {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y]
    (M : Matrix X Y ℝ) (D : Matrix Y Y ℝ) :
    gsign (M * D) = ((SignType.sign D.det : SignType) : ℤ) * gsign M := by
  unfold gsign
  split_ifs with h
  · rw [← Matrix.submatrix_mul_equiv M D id (Fintype.equivOfCardEq h).symm
      (Fintype.equivOfCardEq h).symm, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
      sign_mul_int, mul_comm]
  · rw [mul_zero]

private theorem sign_neg_one_pow (n : ℕ) :
    ((SignType.sign ((-1 : ℝ) ^ n) : SignType) : ℤ) = (-1) ^ n := by
  simp [sign_pow]

private theorem gsign_fromCols_neg {R P Q : Type*} [Fintype R] [Fintype P] [Fintype Q]
    [DecidableEq R]
    [DecidableEq P] [DecidableEq Q] :
    ∃ c : ℤˣ, ∀ (A : Matrix R P ℝ) (B : Matrix R Q ℝ),
      gsign (fromCols B (-A)) = c * gsign (fromCols A B) := by
  obtain ⟨c₁, h₁⟩ := gsign_submatrix (R := R) (C := P ⊕ Q) (Equiv.refl R) (Equiv.sumComm Q P)
  refine ⟨c₁ * (-1) ^ Fintype.card P, fun A B => ?_⟩
  have key : fromCols B (-A) = (fromCols A B *
      diagonal (Sum.elim (fun _ : P => (-1 : ℝ)) (fun _ : Q => 1))).submatrix (Equiv.refl R)
        (Equiv.sumComm Q P) := by
    ext i (j | j) <;> simp
  rw [key, h₁, gsign_mul_square, det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, one_pow, mul_one,
    sign_neg_one_pow]
  push_cast
  ring

private theorem eq_one_or_of_unit {c : ℤ} (u : ℤˣ) (h : c = u) : c = 1 ∨ c = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [h]

end square

private theorem sign₂_eq {p q : ℕ} (h : p + q = d) (A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    sign₂ A B = ((SignType.sign ((Matrix.fromCols (LinearMap.toMatrix' A)
      (LinearMap.toMatrix' B)).submatrix id ((finCongr h.symm).trans finSumFinEquiv.symm)).det :
        SignType) : ℤ) := by
  unfold sign₂
  rw [dite_eq_left h]
  rfl


open Matrix in
private theorem Blocks.exists_sign_cons {m : ℕ} (n₀ : ℕ) (nf : Fin m → ℕ) :
    ∃ c : ℤˣ, ∀ (K₀ : (Fin n₀ → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (t : Blocks (Fin m) d), t.n = nf →
      (Blocks.cons n₀ K₀ t).sign =
        c * gsign (fromBlocks (LinearMap.toMatrix' K₀) (fromCols 0 1) 0 t.mat) := by
  obtain ⟨c, hc⟩ := gsign_submatrix (consRow m d)
    (consColFull (Fin.cons n₀ nf : Fin (m + 1) → ℕ) d)
  refine ⟨c, fun K₀ ⟨n', K⟩ ht => ?_⟩
  obtain rfl : n' = nf := ht
  exact units_cancel c ((congrArg gsign (Blocks.mat_cons' n₀ K₀ ⟨_, K⟩)).symm.trans
    (hc (Blocks.cons n₀ K₀ ⟨_, K⟩).mat)).symm

open Matrix in
private theorem Blocks.exists_sign_cons₂ {m : ℕ} (n₀ n₁ : ℕ) (nf : Fin m → ℕ) :
    ∃ c : ℤˣ, ∀ (K₀ : (Fin n₀ → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (K₁ : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (t : Blocks (Fin m) d), t.n = nf →
      (Blocks.cons n₀ K₀ (Blocks.cons n₁ K₁ t)).sign =
        c * gsign (nice2 (LinearMap.toMatrix' K₀) (LinearMap.toMatrix' K₁) (fromCols 0 1)
          t.mat) := by
  obtain ⟨c, hc⟩ := gsign_submatrix (consRow₂ m d)
    (consColFull₂ (Fin.cons n₀ (Fin.cons n₁ nf : Fin (m + 1) → ℕ) : Fin (m + 2) → ℕ) d)
  refine ⟨c, fun K₀ K₁ ⟨n', K⟩ ht => ?_⟩
  obtain rfl : n' = nf := ht
  exact units_cancel c ((congrArg gsign (Blocks.mat_cons₂' n₀ n₁ K₀ K₁ ⟨_, K⟩)).symm.trans
    (hc (Blocks.cons n₀ K₀ (Blocks.cons n₁ K₁ ⟨_, K⟩)).mat)).symm

/-- The empty family. -/
private def Blocks.nil : Blocks (Fin 0) d := ⟨fun j => j.elim0, fun j => j.elim0⟩

private theorem Rep.nil : Rep ([] : List (Block d)) (Blocks.nil : Blocks (Fin 0) d) :=
  ⟨rfl, fun j => j.elim0⟩

open Matrix in
private theorem gsign_fromRows_ne_zero {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]
    [IsEmpty S]
    [IsEmpty R] (T : Matrix R (S ⊕ Fin d) ℝ) :
    gsign (fromRows (fromCols (0 : Matrix (Fin d) S ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)) T) ≠ 0 := by
  apply gsign_ne_zero
  · simp
  · intro v hv
    funext x
    rcases x with s | k
    · exact isEmptyElim s
    · have := congrFun hv (Sum.inl k)
      simpa [fromRows_mulVec, fromCols_mulVec] using this

private theorem exists_unit_of_ne_zero {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    {M : Matrix R C ℝ} (h : gsign M ≠ 0) : ∃ u : ℤˣ, (u : ℤ) = gsign M := by
  rcases gsign_eq_one_or h with h1 | h1
  · exact ⟨1, by simp [h1]⟩
  · exact ⟨-1, by simp [h1]⟩

section merge

open Matrix

variable {R : Type*} [Fintype R] [DecidableEq R]
variable {Q P K C : Type*} [Fintype Q] [Fintype P] [Fintype K] [Fintype C]
  [DecidableEq Q] [DecidableEq P] [DecidableEq K] [DecidableEq C]

omit [Fintype K] [DecidableEq Q] [DecidableEq P] [DecidableEq K] in
private theorem merge_mul (B : Matrix (Fin d) Q ℝ) (A : Matrix (Fin d) P ℝ) (α : Matrix P K ℝ)
    (β : Matrix Q K ℝ) (U : Matrix (Fin d) C ℝ) (T : Matrix R C ℝ) :
    rowOp R d * ((nice2 B A U T).submatrix id (Equiv.sumAssoc Q P C) *
      (fromBlocks (fromBlocks β Bᵀ α (-Aᵀ)) 0 0 1 : Matrix ((Q ⊕ P) ⊕ C) ((K ⊕ Fin d) ⊕ C) ℝ)) =
      fromBlocks (fromCols (B * β - A * α) (B * Bᵀ + A * Aᵀ)) 0
        (fromRows (fromCols (A * α) (-(A * Aᵀ))) 0) (fromRows U T) := by
  have h1 : (nice2 B A U T).submatrix id (Equiv.sumAssoc Q P C) =
      fromBlocks (fromCols B 0) U (fromRows (fromCols 0 A) 0) (fromRows U T) := by
    ext (i | i | i) ((j | j) | j) <;> simp [nice2]
  rw [h1, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
  rw [fromCols_mul_fromBlocks, fromRows_mul, fromCols_mul_fromBlocks]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg]
  rw [rowOp, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, fromCols_mul_fromRows,
    Matrix.neg_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  congr 1
  · ext i (j | j) <;> simp [sub_eq_add_neg]
  · ext i j
    simp


omit [Fintype R] [DecidableEq R] [Fintype Q] [Fintype K] [Fintype C] [DecidableEq Q]
  [DecidableEq P] [DecidableEq K] [DecidableEq C] in
private theorem merge_shape (A : Matrix (Fin d) P ℝ) (Y : Matrix (Fin d) K ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) C ℝ) (T : Matrix R C ℝ) :
    fromBlocks (fromCols (0 : Matrix (Fin d) K ℝ) S) 0 (fromRows (fromCols Y (-(A * Aᵀ))) 0)
      (fromRows U T) =
      (fromBlocks S 0 (fromRows (-(A * Aᵀ)) 0) (fromBlocks Y U 0 T)).submatrix id
        (((Equiv.sumComm K (Fin d)).sumCongr (Equiv.refl C)).trans
          (Equiv.sumAssoc (Fin d) K C)) := by
  ext (i | i | i) ((j | j) | j) <;> simp

omit [DecidableEq K] in
private theorem gsign_nice2_merge (hk : Fintype.card K + d = Fintype.card Q + Fintype.card P) :
    ∃ c : ℤˣ, ∀ (B : Matrix (Fin d) Q ℝ) (A : Matrix (Fin d) P ℝ) (α : Matrix P K ℝ)
      (β : Matrix Q K ℝ) (U : Matrix (Fin d) C ℝ) (T : Matrix R C ℝ), B * β = A * α →
      gsign (nice2 B A U T) * gsign (fromBlocks β Bᵀ α (-Aᵀ)) =
        c * (((SignType.sign (B * Bᵀ + A * Aᵀ).det : SignType) : ℤ) *
          gsign (fromBlocks (A * α) U 0 T)) := by
  by_cases hC : Fintype.card K + Fintype.card C = d + Fintype.card R
  · obtain ⟨c₁, h₁⟩ := gsign_rowOp (R := R) (d := d) (Z := (K ⊕ Fin d) ⊕ C)
    obtain ⟨c₂, h₂⟩ := gsign_mul (X := Fin d ⊕ (Fin d ⊕ R)) (Y := (Q ⊕ P) ⊕ C)
      (Z := (K ⊕ Fin d) ⊕ C) (by simp; omega) (by simp; omega)
    obtain ⟨c₃, h₃⟩ := gsign_fromBlocks_zero₂₁ (R₁ := Q ⊕ P) (C₁ := K ⊕ Fin d) (R₂ := C)
      (C₂ := C) (by simp; omega) rfl
    obtain ⟨c₄, h₄⟩ := gsign_square (R := C)
    obtain ⟨c₅, h₅⟩ := gsign_submatrix (R := Fin d ⊕ (Fin d ⊕ R)) (C := Q ⊕ (P ⊕ C))
      (Equiv.refl _) (Equiv.sumAssoc Q P C)
    obtain ⟨c₆, h₆⟩ := gsign_submatrix (R := Fin d ⊕ (Fin d ⊕ R)) (C := Fin d ⊕ (K ⊕ C))
      (Equiv.refl _) (((Equiv.sumComm K (Fin d)).sumCongr (Equiv.refl C)).trans
          (Equiv.sumAssoc (Fin d) K C))
    obtain ⟨c₇, h₇⟩ := gsign_fromBlocks_zero₁₂ (R₁ := Fin d) (C₁ := Fin d) (R₂ := Fin d ⊕ R)
      (C₂ := K ⊕ C) rfl (by simp; omega)
    obtain ⟨c₈, h₈⟩ := gsign_square (R := Fin d)
    refine ⟨c₁ * c₂ * c₃ * c₄ * c₅ * c₆ * c₇ * c₈, fun B A α β U T h => ?_⟩
    have e := merge_mul B A α β U T
    rw [sub_eq_zero.2 h, merge_shape] at e
    have k := congrArg gsign e
    have k5 := h₅ (nice2 B A U T)
    have k6 := h₆ (fromBlocks (B * Bᵀ + A * Aᵀ) 0 (fromRows (-(A * Aᵀ)) 0)
      (fromBlocks (A * α) U 0 T))
    rw [Equiv.coe_refl] at k5 k6
    rw [h₁, h₂, k5, h₃, h₄, k6, h₇, h₈] at k
    simp only [det_one, sign_one, SignType.coe_one, mul_one] at k
    have k' : ((c₁ * c₂ * c₃ * c₄ * c₅ : ℤˣ) : ℤ) *
        (gsign (nice2 B A U T) * gsign (fromBlocks β Bᵀ α (-Aᵀ))) =
        c₆ * c₇ * c₈ * ((SignType.sign (B * Bᵀ + A * Aᵀ).det : SignType) : ℤ) *
          gsign (fromBlocks (A * α) U 0 T) := by
      push_cast
      linear_combination k
    rw [units_cancel _ k']
    push_cast
    ring
  · refine ⟨1, fun B A α β U T _ => ?_⟩
    rw [gsign_of_card_ne (M := nice2 B A U T) (by simp; omega),
      gsign_of_card_ne (M := fromBlocks (A * α) U 0 T) (by simpa using hC)]
    simp

end merge

private theorem sign_det_submatrix₂ {X R C : Type*} [Fintype X] [Fintype R] [Fintype C]
    [DecidableEq X]
    [DecidableEq R] (eR : X ≃ R) (eC : X ≃ C) :
    ∃ c : ℤˣ, ∀ M : Matrix R C ℝ,
      ((SignType.sign (M.submatrix eR eC).det : SignType) : ℤ) = c * gsign M := by
  obtain ⟨c₁, h₁⟩ := gsign_submatrix eR eC
  obtain ⟨c₂, h₂⟩ := gsign_square (R := X)
  refine ⟨c₂ * c₁, fun M => ?_⟩
  rw [units_cancel _ (h₂ _).symm, h₁]
  push_cast
  ring

private theorem intOr_eq {p q k : ℕ} (hk : k + d = q + p) (A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (α : (Fin k → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (β : (Fin k → ℝ) →ₗ[ℝ] (Fin q → ℝ)) :
    intOr A B α β = ((SignType.sign ((Matrix.fromBlocks (LinearMap.toMatrix' β)
      (LinearMap.toMatrix' B).transpose (LinearMap.toMatrix' α)
      (-(LinearMap.toMatrix' A).transpose)).submatrix finSumFinEquiv.symm
      ((finCongr hk.symm).trans finSumFinEquiv.symm)).det : SignType) : ℤ) := by
  unfold intOr
  rw [dite_eq_left hk]
  rfl

private theorem units_sq (u : ℤˣ) : (u : ℤ) * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

section posdef

open Matrix

private theorem sign_det_add_pos {Q P : Type*} [Fintype Q] [Fintype P] (B : Matrix (Fin d) Q ℝ)
    (A : Matrix (Fin d) P ℝ) (h : ∀ w : Fin d → ℝ, w ᵥ* B = 0 → w ᵥ* A = 0 → w = 0) :
    ((SignType.sign (B * Bᵀ + A * Aᵀ).det : SignType) : ℤ) = 1 := by
  have hN : fromCols B A * (fromCols B A)ᴴ = B * Bᵀ + A * Aᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromCols_mul_fromRows]
  have hpd : (fromCols B A * (fromCols B A)ᴴ).PosDef := by
    refine Matrix.PosDef.mul_conjTranspose_self _ fun w₁ w₂ hw => ?_
    have hw' : w₁ ᵥ* fromCols B A = w₂ ᵥ* fromCols B A := hw
    have h0 : (w₁ - w₂) ᵥ* fromCols B A = 0 := by rw [sub_vecMul, hw', sub_self]
    rw [vecMul_fromCols] at h0
    exact sub_eq_zero.1 (h _ (congrArg (fun f => f ∘ Sum.inl) h0 :)
      (congrArg (fun f => f ∘ Sum.inr) h0 :))
  rw [← hN, sign_pos hpd.det_pos]
  rfl

private theorem vecMul_eq_zero_of_sup {p q : ℕ} {A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hAB : LinearMap.range A ⊔ LinearMap.range B = ⊤)
    (w : Fin d → ℝ) (hB : w ᵥ* LinearMap.toMatrix' B = 0) (hA : w ᵥ* LinearMap.toMatrix' A = 0) :
    w = 0 := by
  have hw : w ∈ LinearMap.range A ⊔ LinearMap.range B := hAB ▸ Submodule.mem_top
  obtain ⟨y, ⟨a, rfl⟩, z, ⟨b, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hw
  have h1 : w ⬝ᵥ A a = 0 := by
    rw [← LinearMap.toMatrix'_mulVec, dotProduct_mulVec, hA, zero_dotProduct]
  have h2 : w ⬝ᵥ B b = 0 := by
    rw [← LinearMap.toMatrix'_mulVec, dotProduct_mulVec, hB, zero_dotProduct]
  have : w ⬝ᵥ w = 0 := by
    nth_rewrite 2 [← hyz]
    rw [dotProduct_add, h1, h2, add_zero]
  exact dotProduct_self_eq_zero.1 this

end posdef

open Matrix in
private theorem intOr_eq_one_or_aux {p q k : ℕ} {A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)} {α : (Fin k → ℝ) →ₗ[ℝ] (Fin p → ℝ)}
    {β : (Fin k → ℝ) →ₗ[ℝ] (Fin q → ℝ)} (hαβ : A ∘ₗ α = B ∘ₗ β)
    (hAB : LinearMap.range A ⊔ LinearMap.range B = ⊤) (hk : k + d = q + p)
    (hinj : Function.Injective (A ∘ₗ α)) :
    intOr A B α β = 1 ∨ intOr A B α β = -1 := by
  obtain ⟨c, hc⟩ := sign_det_submatrix₂ (X := Fin (q + p)) (R := Fin q ⊕ Fin p)
    (C := Fin k ⊕ Fin d) finSumFinEquiv.symm ((finCongr hk.symm).trans finSumFinEquiv.symm)
  rw [intOr_eq hk, hc]
  have hm : LinearMap.toMatrix' B * LinearMap.toMatrix' β =
      LinearMap.toMatrix' A * LinearMap.toMatrix' α := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hαβ]
  have hdet : (LinearMap.toMatrix' B * (LinearMap.toMatrix' B)ᵀ +
      LinearMap.toMatrix' A * (LinearMap.toMatrix' A)ᵀ).det ≠ 0 := by
    intro h0
    have := sign_det_add_pos (LinearMap.toMatrix' B) (LinearMap.toMatrix' A)
      (vecMul_eq_zero_of_sup hAB)
    rw [h0] at this
    simp at this
  have hne : gsign (fromBlocks (LinearMap.toMatrix' β) (LinearMap.toMatrix' B)ᵀ
      (LinearMap.toMatrix' α) (-(LinearMap.toMatrix' A)ᵀ)) ≠ 0 := by
    apply gsign_ne_zero
    · simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · intro v hv
      rw [fromBlocks_mulVec] at hv
      have h1 : LinearMap.toMatrix' β *ᵥ (v ∘ Sum.inl) +
          (LinearMap.toMatrix' B)ᵀ *ᵥ (v ∘ Sum.inr) = 0 :=
        funext fun i => by simpa using congrFun hv (Sum.inl i)
      have h2 : LinearMap.toMatrix' α *ᵥ (v ∘ Sum.inl) +
          (-(LinearMap.toMatrix' A)ᵀ) *ᵥ (v ∘ Sum.inr) = 0 :=
        funext fun i => by simpa using congrFun hv (Sum.inr i)
      rw [neg_mulVec, ← sub_eq_add_neg, sub_eq_zero] at h2
      have h1' := eq_neg_of_add_eq_zero_right h1
      have hy : v ∘ Sum.inr = 0 := by
        by_contra hy0
        refine hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hy0, ?_⟩)
        rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1', ← h2, mulVec_neg, mulVec_mulVec,
          mulVec_mulVec, hm, neg_add_cancel]
      have hα : LinearMap.toMatrix' α *ᵥ (v ∘ Sum.inl) = 0 := by
        rw [h2, hy, mulVec_zero]
      have hx : v ∘ Sum.inl = 0 := by
        apply hinj
        rw [map_zero, LinearMap.comp_apply, ← LinearMap.toMatrix'_mulVec α, hα, map_zero]
      funext i
      rcases i with i | i
      · exact congrFun hx i
      · exact congrFun hy i
  rcases gsign_eq_one_or hne with h | h <;> rw [h] <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp


/-! ### Scaling a block -/

open Matrix in
private theorem sheetSign_comp_cons (l : List (Block d)) {n : ℕ}
    (K : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    sheetSign ((⟨n, K ∘ₗ T⟩ : Block d) :: l) = sdet T * sheetSign ((⟨n, K⟩ : Block d) :: l) := by
  obtain ⟨Kf, hK⟩ := exists_rep l (l.map Sigma.fst) rfl
  obtain ⟨c, hc⟩ := Blocks.exists_sign_cons (d := d) n (l.map Sigma.fst).get
  rw [(hK.cons n (K ∘ₗ T)).sign, (hK.cons n K).sign, hc _ _ rfl, hc _ _ rfl,
    LinearMap.toMatrix'_comp]
  have e : fromBlocks (LinearMap.toMatrix' K * LinearMap.toMatrix' T) (fromCols 0 1) 0
      (⟨(l.map Sigma.fst).get, Kf⟩ : Blocks _ d).mat =
      fromBlocks (LinearMap.toMatrix' K) (fromCols 0 1) 0
        (⟨(l.map Sigma.fst).get, Kf⟩ : Blocks _ d).mat *
      (fromBlocks (LinearMap.toMatrix' T) 0 0 1 :
        Matrix (Fin n ⊕ ((Σ j, Fin ((l.map Sigma.fst).get j)) ⊕ Fin d))
          (Fin n ⊕ ((Σ j, Fin ((l.map Sigma.fst).get j)) ⊕ Fin d)) ℝ) := by
    rw [fromBlocks_multiply]
    simp
  rw [e, gsign_mul_square, det_fromBlocks_zero₂₁, det_one, mul_one, LinearMap.det_toMatrix']
  unfold sdet
  ring

/-- Reindex a family. -/
private abbrev Blocks.reindex {ι ι' : Type*} (b : Blocks ι d) (σ : ι' ≃ ι) : Blocks ι' d :=
  ⟨fun j => b.n (σ j), fun j => b.K (σ j)⟩

private theorem Blocks.mat_reindex {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (b : Blocks ι d)
    (σ : ι' ≃ ι) :
    (b.reindex σ).mat = b.mat.submatrix (Equiv.prodCongr σ (Equiv.refl (Fin d)))
      (Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun j => Fin (b.n j)) σ)
        (Equiv.refl (Fin d))) := by
  ext ⟨j, a⟩ (⟨j', l⟩ | k) <;> simp [Blocks.mat]

private theorem Blocks.exists_sign_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (nf : ι → ℕ) (σ : ι' ≃ ι) :
    ∃ c : ℤˣ, ∀ b : Blocks ι d, b.n = nf → (b.reindex σ).sign = c * b.sign := by
  obtain ⟨c, hc⟩ := gsign_submatrix (R := ι × Fin d) (C := (Σ j, Fin (nf j)) ⊕ Fin d)
    (Equiv.prodCongr σ (Equiv.refl (Fin d)))
    (Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun j => Fin (nf j)) σ) (Equiv.refl (Fin d)))
  refine ⟨c, fun ⟨n', K⟩ hn => ?_⟩
  obtain rfl : n' = nf := hn
  rw [Blocks.sign_eq_gsign, Blocks.sign_eq_gsign, Blocks.mat_reindex]
  exact hc _

private theorem exists_sheetSign_perm (ns : List ℕ) {m : ℕ} (σ : Fin m ≃ Fin ns.length) :
    ∃ c : ℤˣ, ∀ L L' : List (Block d), L.map Sigma.fst = ns → L'.length = m →
      (∀ j : Fin m, L'[(j : ℕ)]? = L[((σ j : Fin ns.length) : ℕ)]?) →
        sheetSign L' = c * sheetSign L := by
  obtain ⟨c, hc⟩ := Blocks.exists_sign_reindex (d := d) ns.get σ
  refine ⟨c, fun L L' hL hL' hget => ?_⟩
  obtain ⟨K, hK⟩ := exists_rep L ns hL
  have hrep : Rep L' ((⟨ns.get, K⟩ : Blocks (Fin ns.length) d).reindex σ) := by
    obtain ⟨h, hl⟩ := hK
    refine ⟨hL'.symm, fun j => ?_⟩
    have e := hget j
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by have := (σ j).2; omega)] at e
    exact (Option.some_injective _ e).trans (hl (σ j))
  rw [hrep.sign, hc _ rfl, hK.sign]

private theorem getElem?_cycleRange {α : Type*} (l₁ l₂ : List α) (x : α) {N : ℕ} (i j : Fin N)
    (hi : (i : ℕ) = l₁.length) :
    (l₁ ++ x :: l₂)[(j : ℕ)]? = (x :: (l₁ ++ l₂))[(Fin.cycleRange i j : ℕ)]? := by
  rcases lt_trichotomy j i with h | h | h
  · rw [Fin.coe_cycleRange_of_lt h]
    have hj : (j : ℕ) < l₁.length := by rw [← hi]; exact h
    rw [List.getElem?_cons_succ, List.getElem?_append_left hj, List.getElem?_append_left hj]
  · subst h
    rw [Fin.coe_cycleRange_of_le le_rfl]
    simp [hi]
  · rw [Fin.cycleRange_of_gt h]
    have hj : l₁.length < (j : ℕ) := by rw [← hi]; exact h
    obtain ⟨t, ht⟩ : ∃ t, (j : ℕ) = l₁.length + t + 1 := ⟨j - l₁.length - 1, by omega⟩
    rw [ht, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega),
      show l₁.length + t + 1 - l₁.length = t + 1 by omega,
      show l₁.length + t - l₁.length = t by omega, List.getElem?_cons_succ]

/-! ### Main statements -/

theorem sheetSign_eq_one_or (l : List (Block d)) (h : sheetSign l ≠ 0) :
    sheetSign l = 1 ∨ sheetSign l = -1 := by
  exact gsign_eq_one_or (M := (Blocks.ofList l).mat) h

/-- **Scaling.** Precomposing one block with `T` multiplies the sign by `sign det T`. -/
theorem sheetSign_comp (l₁ l₂ : List (Block d)) {n : ℕ}
    (K : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    sheetSign (l₁ ++ (⟨n, K ∘ₗ T⟩ : Block d) :: l₂) =
      sdet T * sheetSign (l₁ ++ (⟨n, K⟩ : Block d) :: l₂) := by
  have hlen : (((⟨n, K⟩ : Block d) :: (l₁ ++ l₂)).map Sigma.fst).length =
      l₁.length + l₂.length + 1 := by simp
  obtain ⟨c, hc⟩ := exists_sheetSign_perm (d := d) (((⟨n, K⟩ : Block d) :: (l₁ ++ l₂)).map
    Sigma.fst) (Fin.cycleRange ⟨l₁.length, by omega⟩)
  have key : ∀ x : Block d, x.1 = n →
      sheetSign (l₁ ++ x :: l₂) = c * sheetSign (x :: (l₁ ++ l₂)) := by
    intro x hx
    refine hc _ _ (by simp [hx]) (by simp; omega) fun j => ?_
    exact getElem?_cycleRange l₁ l₂ x _ j rfl
  rw [key _ rfl, key _ rfl, sheetSign_comp_cons]
  ring

/-- **Two blocks** of complementary dimensions: the sign is the 2-intersection sign `sign₂`, up
to a factor fixed by the dimensions. -/
theorem exists_sheetSign_two (p q : ℕ) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
      sheetSign [(⟨q, B⟩ : Block d), ⟨p, A⟩] = c * sign₂ A B := by
  by_cases h : p + q = d
  · obtain ⟨c₁, h₁⟩ := Blocks.exists_sign_cons₂ (d := d) q p (fun j : Fin 0 => j.elim0)
    obtain ⟨c₂, h₂⟩ := gsign_nice2_two (d := d) (Q := Fin q) (P := Fin p)
      (C := (Σ j : Fin 0, Fin (Blocks.nil.n j)) ⊕ Fin d) (R := Fin 0 × Fin d) (by simp; omega)
    obtain ⟨c₃, h₃⟩ := gsign_fromCols_neg (R := Fin d) (P := Fin p) (Q := Fin q)
    obtain ⟨c₄, h₄⟩ := sign_det_submatrix (R := Fin d) (C := Fin p ⊕ Fin q)
      ((finCongr h.symm).trans finSumFinEquiv.symm)
    obtain ⟨u₀, hu₀⟩ := exists_unit_of_ne_zero (gsign_fromRows_ne_zero (d := d)
      (S := Σ j : Fin 0, Fin (Blocks.nil.n j)) (Blocks.nil : Blocks (Fin 0) d).mat)
    refine ⟨c₁ * c₂ * c₃ * c₄ * u₀, eq_one_or_of_unit (c₁ * c₂ * c₃ * c₄ * u₀) (by push_cast; rfl),
      fun A B => ?_⟩
    rw [((Rep.nil.cons p A).cons q B).sign, h₁ B A Blocks.nil rfl, h₂, h₃,
      units_cancel _ (h₄ _).symm, ← sign₂_eq h, ← hu₀]
    ring
  · refine ⟨1, Or.inl rfl, fun A B => ?_⟩
    rw [sign₂, dite_eq_right h, sheetSign, Blocks.sign_eq_gsign, gsign_of_card_ne]
    · simp
    · rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod]
      simp only [Fintype.card_fin]
      simp [Blocks.ofList, Fin.sum_univ_two]
      omega

/-- **Merging two blocks.** Let `A : ℝ^p → ℝ^d`, `B : ℝ^q → ℝ^d` span `ℝ^d`, and let
`A α = B β` with `k + d = q + p`. Then, up to a factor fixed by the dimensions, the sign of
`(B, A, l)` times the intersection orientation `intOr A B α β` is the sign of `(A α, l)`. -/
theorem exists_sheetSign_merge (p q k : ℕ) (ns : List ℕ) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (α : (Fin k → ℝ) →ₗ[ℝ] (Fin p → ℝ))
      (β : (Fin k → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (l : List (Block d)),
      l.map Sigma.fst = ns → A ∘ₗ α = B ∘ₗ β →
      LinearMap.range A ⊔ LinearMap.range B = ⊤ → k + d = q + p →
      sheetSign ((⟨q, B⟩ : Block d) :: ⟨p, A⟩ :: l) * intOr A B α β =
        c * sheetSign ((⟨k, A ∘ₗ α⟩ : Block d) :: l) := by
  by_cases hk : k + d = q + p
  · obtain ⟨c₁, h₁⟩ := Blocks.exists_sign_cons₂ (d := d) q p ns.get
    obtain ⟨c₂, h₂⟩ := Blocks.exists_sign_cons (d := d) k ns.get
    obtain ⟨c₃, h₃⟩ := gsign_nice2_merge (d := d) (Q := Fin q) (P := Fin p) (K := Fin k)
      (C := (Σ j : Fin ns.length, Fin (ns.get j)) ⊕ Fin d) (R := Fin ns.length × Fin d)
      (by simp [hk])
    obtain ⟨c₄, h₄⟩ := sign_det_submatrix₂ (X := Fin (q + p)) (R := Fin q ⊕ Fin p)
      (C := Fin k ⊕ Fin d) finSumFinEquiv.symm ((finCongr hk.symm).trans finSumFinEquiv.symm)
    refine ⟨c₁ * c₄ * c₃ * c₂, eq_one_or_of_unit (c₁ * c₄ * c₃ * c₂) (by push_cast; ring),
      fun A B α β l hl hαβ hAB _ => ?_⟩
    obtain ⟨K, hK⟩ := exists_rep l ns hl
    have hm : LinearMap.toMatrix' B * LinearMap.toMatrix' β =
        LinearMap.toMatrix' A * LinearMap.toMatrix' α := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hαβ]
    have e := h₃ (LinearMap.toMatrix' B) (LinearMap.toMatrix' A) (LinearMap.toMatrix' α)
      (LinearMap.toMatrix' β) (Matrix.fromCols 0 1) (⟨ns.get, K⟩ : Blocks _ d).mat hm
    rw [sign_det_add_pos _ _ (vecMul_eq_zero_of_sup hAB), one_mul] at e
    rw [((hK.cons p A).cons q B).sign, (hK.cons k (A ∘ₗ α)).sign, h₁ B A _ rfl, h₂ _ _ rfl,
      intOr_eq hk, h₄, LinearMap.toMatrix'_comp]
    push_cast
    linear_combination (c₁ * c₄ : ℤ) * e -
      ((c₁ * c₄ * c₃ : ℤ) * gsign (Matrix.fromBlocks (LinearMap.toMatrix' A * LinearMap.toMatrix' α)
        (Matrix.fromCols 0 1) 0 (⟨ns.get, K⟩ : Blocks _ d).mat)) * units_sq c₂
  · exact ⟨1, Or.inl rfl, fun A B α β l _ _ _ hk' => absurd hk' hk⟩

/-- The intersection orientation of a frame `A α = B β` of the intersection of transverse
sheets is `±1` when `A α` is injective. -/
theorem intOr_eq_one_or {p q k : ℕ} {A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)} {α : (Fin k → ℝ) →ₗ[ℝ] (Fin p → ℝ)}
    {β : (Fin k → ℝ) →ₗ[ℝ] (Fin q → ℝ)} (hαβ : A ∘ₗ α = B ∘ₗ β)
    (hAB : LinearMap.range A ⊔ LinearMap.range B = ⊤) (hk : k + d = q + p)
    (hinj : Function.Injective (A ∘ₗ α)) :
    intOr A B α β = 1 ∨ intOr A B α β = -1 := by
  exact intOr_eq_one_or_aux hαβ hAB hk hinj

/-! ### Transversality from a nonzero sign -/

open Matrix in
private theorem Blocks.mat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Blocks ι d)
    (u : ∀ j, Fin (b.n j) → ℝ) (w : Fin d → ℝ) :
    b.mat *ᵥ Sum.elim (fun x : Σ j, Fin (b.n j) => u x.1 x.2) w =
      fun ja => b.K ja.1 (u ja.1) ja.2 + w ja.2 := by
  funext ⟨j, a⟩
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, Blocks.mat, of_apply,
    Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
  simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  rw [← LinearMap.toMatrix'_mulVec]
  rfl

open Matrix in
private theorem gsign_surj {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] {M : Matrix R C ℝ}
    (h : gsign M ≠ 0) (z : R → ℝ) : ∃ x, M *ᵥ x = z := by
  by_cases hc : Fintype.card C = Fintype.card R
  · rw [gsign, dite_eq_left hc] at h
    set f := Fintype.equivOfCardEq hc
    have hdet : (M.submatrix id f.symm).det ≠ 0 := by
      intro h0
      apply h
      rw [h0, sign_zero, SignType.coe_zero]
    refine ⟨((M.submatrix id f.symm)⁻¹ *ᵥ z) ∘ f, ?_⟩
    have := mulVec_mulVec z (M.submatrix id f.symm) (M.submatrix id f.symm)⁻¹
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, submatrix_mulVec_equiv] at this
    simpa using this
  · exact absurd (gsign_of_card_ne hc) h

private theorem Blocks.sign_eq_zero_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Blocks ι d)
    (i : ι) (v : Fin (b.n i) → ℝ) (hv : b.K i v = 0) (hv0 : v ≠ 0) : b.sign = 0 := by
  refine gsign_eq_zero_of_mulVec (M := b.mat) ?_
    ((b.mat_mulVec (Function.update 0 i v) 0).trans ?_)
  · intro h0
    apply hv0
    funext a
    simpa using congrFun h0 (Sum.inl ⟨i, a⟩)
  · funext ⟨j, a⟩
    by_cases hj : j = i
    · subst hj
      simp [hv]
    · simp [Function.update_of_ne hj]

private theorem Blocks.sign_eq_zero_of_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Blocks ι d)
    (v : Fin d → ℝ) (hv0 : v ≠ 0) (hv : ∀ j, v ∈ LinearMap.range (b.K j)) : b.sign = 0 := by
  choose u hu using fun j => LinearMap.mem_range.1 (hv j)
  refine gsign_eq_zero_of_mulVec (M := b.mat) ?_ ((b.mat_mulVec u (-v)).trans ?_)
  · intro h0
    apply hv0
    funext a
    simpa using congrFun h0 (Sum.inr a)
  · funext ⟨j, a⟩
    simp [hu]

/-- A nonzero sign makes every block injective. -/
theorem sheetSign_ne_zero_injective {l : List (Block d)} (h : sheetSign l ≠ 0) {b : Block d}
    (hb : b ∈ l) : Function.Injective b.2 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hb
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  exact h ((Blocks.ofList l).sign_eq_zero_of_ker i v hv hv0)

/-- A nonzero sign makes the images of the first two blocks span `ℝ^d`. -/
theorem sheetSign_ne_zero_sup {b₁ b₂ : Block d} {l : List (Block d)}
    (h : sheetSign (b₁ :: b₂ :: l) ≠ 0) :
    LinearMap.range b₁.2 ⊔ LinearMap.range b₂.2 = ⊤ := by
  obtain ⟨n₁, K₁⟩ := b₁
  obtain ⟨n₂, K₂⟩ := b₂
  obtain ⟨Kf, hK⟩ := exists_rep l (l.map Sigma.fst) rfl
  obtain ⟨c, hc⟩ := Blocks.exists_sign_cons₂ (d := d) n₁ n₂ (l.map Sigma.fst).get
  rw [((hK.cons n₂ K₂).cons n₁ K₁).sign, hc _ _ _ rfl] at h
  have hg := right_ne_zero_of_mul h
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨x, hx⟩ := gsign_surj hg (Sum.elim z 0)
  have h1 : ∀ i, z i = K₁ (x ∘ Sum.inl) i - K₂ ((x ∘ Sum.inr) ∘ Sum.inl) i := by
    intro i
    have e1 := congrFun hx (Sum.inl i)
    have e2 := congrFun hx (Sum.inr (Sum.inl i))
    simp [nice2, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec] at e1 e2
    linarith
  refine Submodule.mem_sup.2 ⟨K₁ (x ∘ Sum.inl), LinearMap.mem_range_self _ _,
    K₂ (-((x ∘ Sum.inr) ∘ Sum.inl)), LinearMap.mem_range_self _ _, ?_⟩
  funext i
  rw [h1 i, Pi.add_apply, map_neg, Pi.neg_apply, sub_eq_add_neg]

/-- A nonzero sign makes the images of the blocks meet only in `0`. -/
theorem sheetSign_ne_zero_inter {l : List (Block d)} (h : sheetSign l ≠ 0)
    {v : Fin d → ℝ} (hv : ∀ b ∈ l, v ∈ LinearMap.range b.2) : v = 0 := by
  by_contra hv0
  exact h ((Blocks.ofList l).sign_eq_zero_of_inter v hv0 fun j => hv _ (List.get_mem l j))

/-! ### Edge coordinates of a face, and the local sign -/

variable {N r : ℕ}

/-- The `l`-th edge vertex of `s`: the `l`-th element of `s \ {minV s}` in increasing order. -/
def edgeVert (s : Finset (Fin (N + 1))) (l : Fin (#s - 1)) : Fin (N + 1) :=
  (s.erase (minV s)).orderEmbOfFin (card_erase_minV s) l

/-- Edge coordinates of the face `s`: `u ↦ ∑ₗ uₗ (e_{vₗ} - e_{v₀})`, `v₀ = minV s`. -/
def edgeMap (s : Finset (Fin (N + 1))) : (Fin (#s - 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
  ∑ l, (LinearMap.proj l : (Fin (#s - 1) → ℝ) →ₗ[ℝ] ℝ).smulRight
    (vertVec ((edgeVert s l : Fin (N + 1)) : ℕ) - vertVec ((minV s : Fin (N + 1)) : ℕ))

private theorem vertVec_apply (a w : Fin (N + 1)) : vertVec (a : ℕ) w = if w = a then 1 else 0 := by
  simp [vertVec, Fin.val_inj]

private theorem sum_vertVec (a : Fin (N + 1)) : ∑ w, vertVec (N := N) (a : ℕ) w = 1 := by
  simp [vertVec_apply]

private theorem minV_mem {s : Finset (Fin (N + 1))} (hs : s.Nonempty) : minV s ∈ s := by
  simp only [minV, hs, dite_true]
  exact min'_mem s hs

private theorem edgeVert_mem (s : Finset (Fin (N + 1))) (l : Fin (#s - 1)) :
    edgeVert s l ∈ s.erase (minV s) :=
  orderEmbOfFin_mem _ _ _

private theorem edgeVert_injective (s : Finset (Fin (N + 1))) : Function.Injective (edgeVert s) :=
  ((s.erase (minV s)).orderEmbOfFin (card_erase_minV s)).injective

private theorem edgeMap_apply (s : Finset (Fin (N + 1))) (u : Fin (#s - 1) → ℝ) (w : Fin (N + 1)) :
    edgeMap s u w = ∑ l, u l * (vertVec ((edgeVert s l : Fin (N + 1)) : ℕ) w -
      vertVec ((minV s : Fin (N + 1)) : ℕ) w) := by
  simp [edgeMap]

private theorem edgeMap_edgeVert (s : Finset (Fin (N + 1))) (u : Fin (#s - 1) → ℝ)
    (l₀ : Fin (#s - 1)) :
    edgeMap s u (edgeVert s l₀) = u l₀ := by
  have hne : edgeVert s l₀ ≠ minV s := (mem_erase.1 (edgeVert_mem s l₀)).1
  rw [edgeMap_apply]
  simp only [vertVec_apply, hne, ite_false, sub_zero, (edgeVert_injective s).eq_iff, mul_ite,
    mul_one, mul_zero]
  simp

private theorem edgeMap_minV {s : Finset (Fin (N + 1))} (u : Fin (#s - 1) → ℝ) :
    edgeMap s u (minV s) = -∑ l, u l := by
  rw [edgeMap_apply]
  have hne : ∀ l, minV s ≠ edgeVert s l := fun l => (mem_erase.1 (edgeVert_mem s l)).1.symm
  simp [vertVec_apply, hne]

private theorem edgeMap_of_not_mem {s : Finset (Fin (N + 1))} (hs : s.Nonempty)
    (u : Fin (#s - 1) → ℝ)
    {w : Fin (N + 1)} (hw : w ∉ s) : edgeMap s u w = 0 := by
  rw [edgeMap_apply]
  have h1 : ∀ l, w ≠ edgeVert s l := fun l h => hw (h ▸ (mem_erase.1 (edgeVert_mem s l)).2)
  have h2 : w ≠ minV s := fun h => hw (h ▸ minV_mem hs)
  simp [vertVec_apply, h1, h2]

private theorem sum_edgeMap (s : Finset (Fin (N + 1))) (u : Fin (#s - 1) → ℝ) :
    ∑ w, edgeMap s u w = 0 := by
  simp only [edgeMap_apply]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, Finset.sum_sub_distrib, sum_vertVec]

theorem edgeMap_injective (s : Finset (Fin (N + 1))) : Function.Injective (edgeMap s) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => funext fun l => ?_
  have := congrFun hu (edgeVert s l)
  rwa [edgeMap_edgeVert] at this

/-- The edge coordinates parametrize the directions of the face. -/
theorem range_edgeMap {s : Finset (Fin (N + 1))} (hs : s.Nonempty) :
    LinearMap.range (edgeMap s) = faceDir s := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact mem_faceDir.2 ⟨sum_edgeMap s u, fun w hw => edgeMap_of_not_mem hs u hw⟩
  · intro v hv
    obtain ⟨hsum, hoff⟩ := mem_faceDir.1 hv
    refine ⟨fun l => v (edgeVert s l), funext fun w => ?_⟩
    by_cases hw : w ∈ s
    · by_cases hwm : w = minV s
      · subst hwm
        rw [edgeMap_minV]
        have h1 : ∑ l, v (edgeVert s l) = ∑ w ∈ s.erase (minV s), v w := by
          rw [← image_orderEmbOfFin_univ (s.erase (minV s)) (card_erase_minV s),
            sum_image fun a _ b _ h =>
              ((s.erase (minV s)).orderEmbOfFin (card_erase_minV s)).injective h]
          rfl
        have h2 : ∑ w, v w = ∑ w ∈ s, v w :=
          (Finset.sum_subset (subset_univ s) fun w _ hw => hoff w hw).symm
        have h3 := Finset.add_sum_erase s v (minV_mem hs)
        linarith
      · obtain ⟨l, rfl⟩ : ∃ l, edgeVert s l = w := by
          have : w ∈ ((s.erase (minV s) : Finset (Fin (N + 1))) : Set (Fin (N + 1))) :=
            mem_erase.2 ⟨hwm, hw⟩
          rw [← range_orderEmbOfFin (s.erase (minV s)) (card_erase_minV s)] at this
          exact this
        rw [edgeMap_edgeVert]
    · rw [edgeMap_of_not_mem hs _ hw, hoff w hw]

/-! ### The local sign -/

/-- The column label of a column of the block matrix in edge coordinates. -/
private def labFun (d : ℕ) (σ : Fin r → Finset (Fin (N + 1))) :
    (Σ j, Fin (#(σ j) - 1)) ⊕ Fin d → ColIdx r :=
  Sum.elim (fun y => toLex ((y.1 : WithTop (Fin r)), ((edgeVert (σ y.1) y.2 : Fin (N + 1)) : ℕ)))
    (fun k => toLex ((⊤ : WithTop (Fin r)), (k : ℕ)))

private theorem labFun_mem (σ : Fin r → Finset (Fin (N + 1)))
    (y : (Σ j, Fin (#(σ j) - 1)) ⊕ Fin d) :
    labFun d σ y ∈ colSet d σ := by
  rcases y with ⟨j, l⟩ | k
  · exact mem_colSet.2 (Or.inl ⟨j, edgeVert (σ j) l, edgeVert_mem _ _, rfl⟩)
  · exact mem_colSet.2 (Or.inr ⟨k, rfl⟩)

private theorem labFun_injective (σ : Fin r → Finset (Fin (N + 1))) :
    Function.Injective (labFun d σ) := by
  rintro (⟨j, l⟩ | k) (⟨j', l'⟩ | k') h <;> simp [labFun] at h ⊢
  · obtain ⟨rfl, h2⟩ := h
    simp [(edgeVert_injective _).eq_iff, Fin.val_inj] at h2
    subst h2
    exact ⟨rfl, HEq.rfl⟩
  · exact Fin.ext h

private theorem labFun_surj (σ : Fin r → Finset (Fin (N + 1))) {c : ColIdx r}
    (hc : c ∈ colSet d σ) :
    ∃ y, labFun d σ y = c := by
  rcases mem_colSet.1 hc with ⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨l, rfl⟩ : ∃ l, edgeVert (σ j) l = v := by
      have : v ∈ (((σ j).erase (minV (σ j)) : Finset (Fin (N + 1))) : Set (Fin (N + 1))) := hv
      rw [← range_orderEmbOfFin ((σ j).erase (minV (σ j))) (card_erase_minV (σ j))] at this
      exact this
    exact ⟨Sum.inl ⟨j, l⟩, rfl⟩
  · exact ⟨Sum.inr k, rfl⟩

/-- The column labels of the block matrix in edge coordinates. -/
private def labEquiv (d : ℕ) (σ : Fin r → Finset (Fin (N + 1))) :
    (Σ j, Fin (#(σ j) - 1)) ⊕ Fin d ≃ colSet d σ :=
  Equiv.ofBijective (fun y => ⟨labFun d σ y, labFun_mem σ y⟩)
    ⟨fun _ _ h => labFun_injective σ (congrArg Subtype.val h), fun c =>
      (labFun_surj σ c.2).elim fun y hy => ⟨y, Subtype.ext hy⟩⟩

/-- The columns of the intersection matrix, as columns of the block matrix. -/
private def colEquiv (σ : Fin r → Finset (Fin (N + 1))) (h : #(colSet d σ) = r * d) :
    Fin r × Fin d ≃ (Σ j, Fin (#(σ j) - 1)) ⊕ Fin d :=
  (finProdFinEquiv.trans ((colSet d σ).orderIsoOfFin h).toEquiv).trans (labEquiv d σ).symm

private theorem labFun_colEquiv (σ : Fin r → Finset (Fin (N + 1))) (h : #(colSet d σ) = r * d)
    (b : Fin r × Fin d) :
    labFun d σ (colEquiv σ h b) = (colSet d σ).orderEmbOfFin h (finProdFinEquiv b) := by
  have := congrArg Subtype.val ((labEquiv d σ).apply_symm_apply
    ((colSet d σ).orderIsoOfFin h (finProdFinEquiv b)))
  rw [coe_orderIsoOfFin_apply] at this
  exact this

private theorem edgeMap_single (s : Finset (Fin (N + 1))) (l : Fin (#s - 1)) :
    edgeMap s (Pi.single l 1) =
      vertVec ((edgeVert s l : Fin (N + 1)) : ℕ) - vertVec ((minV s : Fin (N + 1)) : ℕ) := by
  simp [edgeMap, Pi.single_apply]

private theorem interMatrix_eq (σ : Fin r → Finset (Fin (N + 1))) (h : #(colSet d σ) = r * d)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (x : Fin r → Fin (N + 1) → ℝ)
    (A : Fin r → ((Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))) (hx : ∀ j, x j ∈ openFace (σ j))
    (hA : ∀ j, ∃ ε > 0, ∀ z ∈ face (σ j), dist z (x j) < ε → f z = A j z) :
    interMatrix f σ x h = (⟨fun j => #(σ j) - 1, fun j => (A j).linear ∘ₗ edgeMap (σ j)⟩ :
      Blocks (Fin r) d).mat.submatrix id (colEquiv σ h) := by
  ext ⟨i, a⟩ b
  simp only [interMatrix, Matrix.of_apply, Matrix.submatrix_apply, id]
  rw [← labFun_colEquiv σ h b]
  generalize colEquiv σ h b = y
  rcases y with ⟨j, l⟩ | k
  · simp only [labFun, Sum.elim_inl, colVec, ofLex_toLex, WithTop.coe_ne_top, ite_false,
      WithTop.coe_inj, Blocks.mat, Matrix.of_apply]
    by_cases hj : j = i
    · cases hj
      have hne : (σ i).Nonempty := Finset.card_pos.1 (by have := l.2; omega)
      obtain ⟨ε, hε, hfg⟩ := hA i
      rw [lineDeriv_eq_of_isAffineNear (hx i) hε hfg (minV_mem hne)
        (mem_of_mem_erase (edgeVert_mem _ _))]
      simp [LinearMap.toMatrix'_apply, edgeMap_single]
    · simp [hj, Ne.symm hj]
  · simp [labFun, colVec, Blocks.mat, Fin.val_inj]

private theorem Rep.ofFn {m : ℕ} (t : Blocks (Fin m) d) :
    Rep (List.ofFn fun j => (⟨t.n j, t.K j⟩ : Block d)) t :=
  ⟨by simp, fun j => by simp⟩

/-- **The local sign is the block sign** of the linear parts in edge coordinates, up to a
factor fixed by the cell. -/
theorem exists_localSign_eq (σ : Fin r → Finset (Fin (N + 1))) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
      (x : Fin r → Fin (N + 1) → ℝ) (A : Fin r → ((Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))),
      (∀ j, x j ∈ openFace (σ j)) →
      (∀ j, ∃ ε > 0, ∀ z ∈ face (σ j), dist z (x j) < ε → f z = A j z) →
      localSign f σ x = c * sheetSign (List.ofFn fun j =>
        (⟨#(σ j) - 1, (A j).linear ∘ₗ edgeMap (σ j)⟩ : Block d)) := by
  by_cases h : #(colSet d σ) = r * d
  · obtain ⟨c, hc⟩ := sign_det_submatrix (R := Fin r × Fin d)
      (C := (Σ j, Fin (#(σ j) - 1)) ⊕ Fin d) (colEquiv σ h)
    refine ⟨c, eq_one_or_of_unit c rfl, fun f x A hx hA => ?_⟩
    have hrep : Rep (List.ofFn fun j =>
        (⟨#(σ j) - 1, (A j).linear ∘ₗ edgeMap (σ j)⟩ : Block d))
        (⟨fun j => #(σ j) - 1, fun j => (A j).linear ∘ₗ edgeMap (σ j)⟩ : Blocks (Fin r) d) :=
      Rep.ofFn (⟨fun j => #(σ j) - 1, fun j => (A j).linear ∘ₗ edgeMap (σ j)⟩ :
        Blocks (Fin r) d)
    rw [hrep.sign, Blocks.sign_eq_gsign, localSign, dite_eq_left h,
      interMatrix_eq σ h f x A hx hA, hc]
  · refine ⟨1, Or.inl rfl, fun f x A hx hA => ?_⟩
    have hrep : Rep (List.ofFn fun j =>
        (⟨#(σ j) - 1, (A j).linear ∘ₗ edgeMap (σ j)⟩ : Block d))
        (⟨fun j => #(σ j) - 1, fun j => (A j).linear ∘ₗ edgeMap (σ j)⟩ : Blocks (Fin r) d) :=
      Rep.ofFn (⟨fun j => #(σ j) - 1, fun j => (A j).linear ∘ₗ edgeMap (σ j)⟩ :
        Blocks (Fin r) d)
    rw [hrep.sign, Blocks.sign_eq_gsign, localSign, dite_eq_right h, gsign_of_card_ne]
    · simp
    · rw [card_colSet, prodDim] at h
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod]
      simp only [Fintype.card_fin]
      simpa [dims] using h

end TopComb
