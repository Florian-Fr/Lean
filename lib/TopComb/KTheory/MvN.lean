module

public import TopComb.KTheory.Homotopy
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Murray–von Neumann equivalence of families of projections

Two continuous families of projections `p : X → M_ι(ℂ)`, `q : X → M_κ(ℂ)` are Murray–von Neumann
equivalent if `p = vᴴ v` and `q = v vᴴ` for a continuous family of rectangular matrices `v`; the
restriction of `v x` to the range of `p x` is then an isometry onto the range of `q x`, so this is
isomorphism of the range bundles (Atiyah, *K-Theory*, §1.4). It is an equivalence relation,
compatible with block sums and Kronecker products, and invariant under reindexing; block sum is
commutative and associative up to equivalence, and adding zero blocks does not change the class.

The rotation trick: if `p = vᴴ v` and `q = v vᴴ`, then
`t ↦ [[cos² t · p, cos t sin t · vᴴ], [sin t cos t · v, sin² t · q]]` is a homotopy of projections
from `p ⊕ 0` to `0 ⊕ q`.

* `TopComb.KTheory.MvNEquiv`: Murray–von Neumann equivalence;
* `TopComb.KTheory.Proj.blockSum`, `TopComb.KTheory.Proj.kron`: block sum and Kronecker product
  of families of projections;
* `TopComb.KTheory.Proj.mvnEquiv_blockSum_comm`, `TopComb.KTheory.Proj.mvnEquiv_blockSum_assoc`,
  `TopComb.KTheory.Proj.mvnEquiv_blockSum_zero`: the monoid laws up to equivalence;
* `TopComb.KTheory.Proj.mvnEquiv_kron_comm`, `TopComb.KTheory.Proj.mvnEquiv_kron_assoc`,
  `TopComb.KTheory.Proj.mvnEquiv_kron_blockSum`: the semiring laws up to equivalence;
* `TopComb.KTheory.Proj.mvnEquiv_blockSum_compl`: `P ⊕ (1 - P)` is equivalent to the trivial
  family `1`;
* `TopComb.KTheory.Proj.homotopic_blockSum_zero_of_mvnEquiv`: the rotation trick.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix
open scoped Kronecker ComplexOrder

variable {X : Type*} [TopologicalSpace X]
variable {ι κ μ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

/-- Murray–von Neumann equivalence of continuous families of projections: both families are
idempotent, and `p = vᴴ v`, `q = v vᴴ` for a continuous family `v`. -/
def MvNEquiv (p : X → Matrix ι ι ℂ) (q : X → Matrix κ κ ℂ) : Prop :=
  (∀ x, p x * p x = p x) ∧ (∀ x, q x * q x = q x) ∧
    ∃ v : X → Matrix κ ι ℂ, Continuous v ∧ (∀ x, (v x)ᴴ * v x = p x) ∧ ∀ x, v x * (v x)ᴴ = q x

namespace MvNEquiv

variable {p : X → Matrix ι ι ℂ} {q : X → Matrix κ κ ℂ} {r : X → Matrix μ μ ℂ}

theorem refl_of (hc : Continuous p) (hp : ∀ x, p x * p x = p x) (hsa : ∀ x, (p x)ᴴ = p x) :
    MvNEquiv p p :=
  ⟨hp, hp, p, hc, fun x => by rw [hsa, hp], fun x => by rw [hsa, hp]⟩

theorem symm (h : MvNEquiv p q) : MvNEquiv q p := by
  obtain ⟨hp, hq, v, hc, h1, h2⟩ := h
  exact ⟨hq, hp, fun x => (v x)ᴴ, hc.matrix_conjTranspose, fun x => by
    rw [conjTranspose_conjTranspose, h2], fun x => by rw [conjTranspose_conjTranspose, h1]⟩

theorem trans (h : MvNEquiv p q) (h' : MvNEquiv q r) : MvNEquiv p r := by
  obtain ⟨hp, hq, v, hc, h1, h2⟩ := h
  obtain ⟨-, hr, w, hc', h1', h2'⟩ := h'
  refine ⟨hp, hr, fun x => w x * v x, hc'.matrix_mul hc, fun x => ?_, fun x => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (w x)ᴴ, h1', ← h2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h1, hp]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (v x), h2, ← h1',
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2', Matrix.mul_assoc, h2', hr]

theorem idem_left (h : MvNEquiv p q) (x : X) : p x * p x = p x := h.1 x

theorem idem_right (h : MvNEquiv p q) (x : X) : q x * q x = q x := h.2.1 x

theorem continuous_left (h : MvNEquiv p q) : Continuous p := by
  obtain ⟨-, -, v, hc, h1, -⟩ := h
  have : p = fun x => (v x)ᴴ * v x := funext fun x => (h1 x).symm
  rw [this]
  exact hc.matrix_conjTranspose.matrix_mul hc

theorem conjTranspose_left (h : MvNEquiv p q) (x : X) : (p x)ᴴ = p x := by
  obtain ⟨-, -, v, -, h1, -⟩ := h
  rw [← h1, conjTranspose_mul, conjTranspose_conjTranspose]

theorem refl (h : MvNEquiv p q) : MvNEquiv p p := h.trans h.symm

theorem congr_left {p' : X → Matrix ι ι ℂ} (h : MvNEquiv p q) (e : ∀ x, p x = p' x) :
    MvNEquiv p' q := (funext e : p = p') ▸ h

theorem congr_right {q' : X → Matrix κ κ ℂ} (h : MvNEquiv p q) (e : ∀ x, q x = q' x) :
    MvNEquiv p q' := (funext e : q = q') ▸ h

/-- Block sums of equivalent families are equivalent. -/
theorem fromBlocks {p' : X → Matrix ι' ι' ℂ} {q' : X → Matrix κ' κ' ℂ} (h : MvNEquiv p q)
    (h' : MvNEquiv p' q') :
    MvNEquiv (fun x => Matrix.fromBlocks (p x) 0 0 (p' x))
      (fun x => Matrix.fromBlocks (q x) 0 0 (q' x)) := by
  obtain ⟨hp, hq, v, hc, h1, h2⟩ := h
  obtain ⟨hp', hq', w, hc', h1', h2'⟩ := h'
  refine ⟨fun x => ?_, fun x => ?_, fun x => Matrix.fromBlocks (v x) 0 0 (w x),
    Continuous.matrix_fromBlocks hc continuous_const continuous_const hc', fun x => ?_,
    fun x => ?_⟩
  · rw [fromBlocks_multiply]; simp [hp, hp']
  · rw [fromBlocks_multiply]; simp [hq, hq']
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [h1, h1']
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [h2, h2']

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
theorem continuous_kronecker {a : X → Matrix ι ι' ℂ} {b : X → Matrix κ κ' ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => a x ⊗ₖ b x :=
  continuous_pi fun i => continuous_pi fun j =>
    (ha.matrix_elem i.1 j.1).mul (hb.matrix_elem i.2 j.2)

/-- Kronecker products of equivalent families are equivalent. -/
theorem kronecker {p' : X → Matrix ι' ι' ℂ} {q' : X → Matrix κ' κ' ℂ} (h : MvNEquiv p q)
    (h' : MvNEquiv p' q') :
    MvNEquiv (fun x => p x ⊗ₖ p' x) (fun x => q x ⊗ₖ q' x) := by
  obtain ⟨hp, hq, v, hc, h1, h2⟩ := h
  obtain ⟨hp', hq', w, hc', h1', h2'⟩ := h'
  refine ⟨fun x => ?_, fun x => ?_, fun x => v x ⊗ₖ w x, continuous_kronecker hc hc',
    fun x => ?_, fun x => ?_⟩
  · rw [← mul_kronecker_mul, hp, hp']
  · rw [← mul_kronecker_mul, hq, hq']
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, h1, h1']
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, h2, h2']

/-- Reindexing along a bijection. -/
theorem reindex (h : MvNEquiv p q) (e : ι ≃ ι') :
    MvNEquiv p (fun x => Matrix.reindex e e (p x)) := by
  obtain ⟨hp, -, v, hc, h1, -⟩ := h
  have hcp : Continuous p := by
    have : p = fun x => (v x)ᴴ * v x := funext fun x => (h1 x).symm
    rw [this]
    exact hc.matrix_conjTranspose.matrix_mul hc
  have hsa : ∀ x, (p x)ᴴ = p x := fun x => by
    rw [← h1, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨hp, fun x => ?_, fun x => (p x).submatrix e.symm (Equiv.refl ι),
    hcp.matrix_submatrix _ _, fun x => ?_, fun x => ?_⟩
  · simp [reindex_apply, hp]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hsa, hp]
    rfl
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hsa, hp]
    rfl

end MvNEquiv

section Identities

variable {α : Type*} [CommMonoidWithZero α]

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem reindex_fromBlocks_assoc (a : Matrix ι ι α) (b : Matrix κ κ α) (c : Matrix μ μ α) :
    reindex (Equiv.sumAssoc ι κ μ) (Equiv.sumAssoc ι κ μ)
        (Matrix.fromBlocks (Matrix.fromBlocks a 0 0 b) 0 0 c) =
      Matrix.fromBlocks a 0 0 (Matrix.fromBlocks b 0 0 c) := by
  ext (i | i | i) (j | j | j) <;> simp [reindex_apply, Matrix.fromBlocks]

omit [Fintype ι] [Fintype κ] in
theorem reindex_kronecker_comm (a : Matrix ι ι α) (b : Matrix κ κ α) :
    reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) (a ⊗ₖ b) = b ⊗ₖ a := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [reindex_apply, mul_comm]

omit [Fintype ι] in
theorem reindex_one_kronecker (a : Matrix ι ι α) :
    reindex (Equiv.uniqueProd ι (Fin 1)) (Equiv.uniqueProd ι (Fin 1))
      ((1 : Matrix (Fin 1) (Fin 1) α) ⊗ₖ a) = a := by
  ext i j
  simp [reindex_apply]

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem reindex_fromBlocks_kronecker (a : Matrix ι ι α) (a' : Matrix κ κ α) (b : Matrix μ μ α) :
    reindex (Equiv.sumProdDistrib ι κ μ) (Equiv.sumProdDistrib ι κ μ)
        (Matrix.fromBlocks a 0 0 a' ⊗ₖ b) =
      Matrix.fromBlocks (a ⊗ₖ b) 0 0 (a' ⊗ₖ b) := by
  ext (⟨i, k⟩ | ⟨i, k⟩) (⟨j, l⟩ | ⟨j, l⟩) <;> simp [reindex_apply, Matrix.fromBlocks]

end Identities

/-- A continuous family of projections is equivalent to its reindexing along a bijection of the
index sets (conjugation by a permutation matrix). -/
theorem mvnEquiv_reindex {p : X → Matrix ι ι ℂ} (hc : Continuous p) (hp : ∀ x, p x * p x = p x)
    (hsa : ∀ x, (p x)ᴴ = p x) (e : ι ≃ κ) :
    MvNEquiv p (fun x => reindex e e (p x)) := by
  refine ⟨hp, fun x => ?_, fun x => (p x).submatrix e.symm (Equiv.refl ι),
    hc.matrix_submatrix _ _, fun x => ?_, fun x => ?_⟩
  · simp [reindex_apply, hp]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hsa, hp]
    rfl
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hsa, hp]
    rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem continuous_fromCols {a : X → Matrix ι κ ℂ} {b : X → Matrix ι μ ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => Matrix.fromCols (a x) (b x) :=
  continuous_pi fun i => continuous_pi fun j => by
    cases j with
    | inl j => exact ha.matrix_elem i j
    | inr j => exact hb.matrix_elem i j

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem continuous_fromRows {a : X → Matrix κ ι ℂ} {b : X → Matrix μ ι ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => Matrix.fromRows (a x) (b x) :=
  continuous_pi fun i => continuous_pi fun j => by
    cases i with
    | inl i => exact ha.matrix_elem i j
    | inr i => exact hb.matrix_elem i j

/-- Adding a zero block does not change the class. -/
theorem mvnEquiv_fromBlocks_zero {p : X → Matrix ι ι ℂ} (hc : Continuous p)
    (hp : ∀ x, p x * p x = p x) (hsa : ∀ x, (p x)ᴴ = p x) :
    MvNEquiv (fun x => Matrix.fromBlocks (p x) 0 0 (0 : Matrix κ κ ℂ)) p := by
  refine ⟨fun x => ?_, hp, fun x => Matrix.fromCols (p x) (0 : Matrix ι κ ℂ),
    continuous_fromCols hc continuous_const, fun x => ?_, fun x => ?_⟩
  · rw [fromBlocks_multiply]; simp [hp]
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
    simp [hsa, hp, fromBlocks]
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
    simp [hsa, hp]

/-- `p ⊕ (1 - p)` is equivalent to the identity. -/
theorem mvnEquiv_fromBlocks_compl [DecidableEq ι] {p : X → Matrix ι ι ℂ} (hc : Continuous p)
    (hp : ∀ x, p x * p x = p x) (hsa : ∀ x, (p x)ᴴ = p x) :
    MvNEquiv (fun _ => (1 : Matrix ι ι ℂ)) (fun x => Matrix.fromBlocks (p x) 0 0 (1 - p x)) := by
  refine ⟨fun x => by simp, fun x => ?_, fun x => Matrix.fromRows (p x) (1 - p x),
    continuous_fromRows hc (continuous_const.sub hc), fun x => ?_, fun x => ?_⟩
  · rw [fromBlocks_multiply]
    simp [hp, Matrix.mul_sub, Matrix.sub_mul]
  · rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp [hsa, hp, Matrix.mul_sub, Matrix.sub_mul]
  · rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
    simp [hsa, hp, Matrix.mul_sub, Matrix.sub_mul, fromBlocks]

namespace Proj

variable {N M L K : ℕ}

theorem mvnEquiv_refl (P : Proj X N) : MvNEquiv P P :=
  MvNEquiv.refl_of P.continuous P.mul_self P.conjTranspose_eq

/-- A continuous family of projections indexed by `ι`, transported to `Fin N` along `e`. -/
def ofReindex (e : ι ≃ Fin N) (p : X → Matrix ι ι ℂ) (hc : Continuous p)
    (hp : ∀ x, p x * p x = p x) (hsa : ∀ x, (p x)ᴴ = p x) : Proj X N :=
  ⟨⟨fun x => reindex e e (p x), hc.matrix_reindex e e⟩, fun x => by simp [reindex_apply, hp],
    fun x => by simp [hsa]⟩

theorem ofReindex_apply (e : ι ≃ Fin N) (p : X → Matrix ι ι ℂ) (hc : Continuous p)
    (hp : ∀ x, p x * p x = p x) (hsa : ∀ x, (p x)ᴴ = p x) (x : X) :
    ofReindex e p hc hp hsa x = reindex e e (p x) := rfl

theorem mvnEquiv_ofReindex (e : ι ≃ Fin N) (p : X → Matrix ι ι ℂ) (hc : Continuous p)
    (hp : ∀ x, p x * p x = p x) (hsa : ∀ x, (p x)ᴴ = p x) :
    MvNEquiv p (ofReindex e p hc hp hsa) :=
  mvnEquiv_reindex hc hp hsa e

/-- The block sum `P ⊕ Q` of two families of projections. -/
def blockSum (P : Proj X N) (Q : Proj X M) : Proj X (N + M) :=
  ofReindex finSumFinEquiv (fun x => Matrix.fromBlocks (P x) 0 0 (Q x))
    (Continuous.matrix_fromBlocks P.continuous continuous_const continuous_const Q.continuous)
    (fun x => by rw [fromBlocks_multiply]; simp [P.mul_self, Q.mul_self])
    (fun x => by rw [fromBlocks_conjTranspose]; simp [P.conjTranspose_eq, Q.conjTranspose_eq])

theorem blockSum_apply (P : Proj X N) (Q : Proj X M) (x : X) :
    P.blockSum Q x = reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (P x) 0 0 (Q x)) :=
  rfl

theorem mvnEquiv_fromBlocks (P : Proj X N) (Q : Proj X M) :
    MvNEquiv (fun x => Matrix.fromBlocks (P x) 0 0 (Q x)) (P.blockSum Q) :=
  mvnEquiv_ofReindex _ _ _ _ _

/-- The Kronecker product `P ⊗ Q` of two families of projections. -/
def kron (P : Proj X N) (Q : Proj X M) : Proj X (N * M) :=
  ofReindex finProdFinEquiv (fun x => P x ⊗ₖ Q x)
    (MvNEquiv.continuous_kronecker P.continuous Q.continuous)
    (fun x => by rw [← mul_kronecker_mul, P.mul_self, Q.mul_self])
    (fun x => by rw [conjTranspose_kronecker, P.conjTranspose_eq, Q.conjTranspose_eq])

theorem kron_apply (P : Proj X N) (Q : Proj X M) (x : X) :
    P.kron Q x = reindex finProdFinEquiv finProdFinEquiv (P x ⊗ₖ Q x) := rfl

theorem mvnEquiv_kronecker (P : Proj X N) (Q : Proj X M) :
    MvNEquiv (fun x => P x ⊗ₖ Q x) (P.kron Q) :=
  mvnEquiv_ofReindex _ _ _ _ _

/-- The complementary family `1 - P`. -/
def compl (P : Proj X N) : Proj X N :=
  ⟨⟨fun x => 1 - P x, continuous_const.sub P.continuous⟩,
    fun x => by simp [Matrix.mul_sub, Matrix.sub_mul, P.mul_self],
    fun x => by simp [conjTranspose_sub, P.conjTranspose_eq]⟩

@[simp]
theorem compl_apply (P : Proj X N) (x : X) : P.compl x = 1 - P x := rfl

@[simp]
theorem zero_apply (x : X) : Proj.zero X N x = 0 := rfl

@[simp]
theorem one_apply (x : X) : Proj.one X N x = 1 := rfl

theorem mvnEquiv_blockSum {P : Proj X N} {P' : Proj X M} {Q : Proj X L} {Q' : Proj X K}
    (h : MvNEquiv P P') (h' : MvNEquiv Q Q') : MvNEquiv (P.blockSum Q) (P'.blockSum Q') :=
  (mvnEquiv_fromBlocks P Q).symm.trans ((h.fromBlocks h').trans (mvnEquiv_fromBlocks P' Q'))

theorem mvnEquiv_kron {P : Proj X N} {P' : Proj X M} {Q : Proj X L} {Q' : Proj X K}
    (h : MvNEquiv P P') (h' : MvNEquiv Q Q') : MvNEquiv (P.kron Q) (P'.kron Q') :=
  (mvnEquiv_kronecker P Q).symm.trans ((h.kronecker h').trans (mvnEquiv_kronecker P' Q'))

theorem mvnEquiv_blockSum_comm (P : Proj X N) (Q : Proj X M) :
    MvNEquiv (P.blockSum Q) (Q.blockSum P) := by
  refine (mvnEquiv_fromBlocks P Q).symm.trans (MvNEquiv.trans ?_ (mvnEquiv_fromBlocks Q P))
  refine ((mvnEquiv_fromBlocks P Q).refl.reindex (Equiv.sumComm _ _)).congr_right fun x => ?_
  rw [reindex_apply]
  exact fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _

theorem mvnEquiv_blockSum_assoc (P : Proj X N) (Q : Proj X M) (R : Proj X L) :
    MvNEquiv ((P.blockSum Q).blockSum R) (P.blockSum (Q.blockSum R)) := by
  have h1 := (mvnEquiv_fromBlocks (P.blockSum Q) R).symm.trans
    ((mvnEquiv_fromBlocks P Q).symm.fromBlocks R.mvnEquiv_refl)
  have h2 := (P.mvnEquiv_refl.fromBlocks (mvnEquiv_fromBlocks Q R)).trans
    (mvnEquiv_fromBlocks P (Q.blockSum R))
  refine h1.trans (MvNEquiv.trans ?_ h2)
  exact (h1.symm.refl.reindex (Equiv.sumAssoc _ _ _)).congr_right fun x =>
    reindex_fromBlocks_assoc _ _ _

theorem mvnEquiv_blockSum_zero (P : Proj X N) (M : ℕ) :
    MvNEquiv (P.blockSum (Proj.zero X M)) P :=
  (mvnEquiv_fromBlocks P (Proj.zero X M)).symm.trans
    (mvnEquiv_fromBlocks_zero P.continuous P.mul_self P.conjTranspose_eq)

theorem mvnEquiv_zero_blockSum (P : Proj X N) (M : ℕ) :
    MvNEquiv ((Proj.zero X M).blockSum P) P :=
  (mvnEquiv_blockSum_comm _ _).trans (mvnEquiv_blockSum_zero P M)

/-- `P ⊕ (1 - P)` is equivalent to the trivial family. -/
theorem mvnEquiv_blockSum_compl (P : Proj X N) :
    MvNEquiv (Proj.one X N) (P.blockSum P.compl) :=
  (mvnEquiv_fromBlocks_compl P.continuous P.mul_self P.conjTranspose_eq).trans
    (mvnEquiv_fromBlocks P P.compl)

theorem mvnEquiv_kron_comm (P : Proj X N) (Q : Proj X M) :
    MvNEquiv (P.kron Q) (Q.kron P) := by
  refine (mvnEquiv_kronecker P Q).symm.trans (MvNEquiv.trans ?_ (mvnEquiv_kronecker Q P))
  exact ((mvnEquiv_kronecker P Q).refl.reindex (Equiv.prodComm _ _)).congr_right fun x =>
    reindex_kronecker_comm _ _

theorem mvnEquiv_kron_assoc (P : Proj X N) (Q : Proj X M) (R : Proj X L) :
    MvNEquiv ((P.kron Q).kron R) (P.kron (Q.kron R)) := by
  have h1 := (mvnEquiv_kronecker (P.kron Q) R).symm.trans
    ((mvnEquiv_kronecker P Q).symm.kronecker R.mvnEquiv_refl)
  have h2 := (P.mvnEquiv_refl.kronecker (mvnEquiv_kronecker Q R)).trans
    (mvnEquiv_kronecker P (Q.kron R))
  refine h1.trans (MvNEquiv.trans ?_ h2)
  exact (h1.symm.refl.reindex (Equiv.prodAssoc _ _ _)).congr_right fun x =>
    kronecker_assoc _ _ _

theorem mvnEquiv_one_kron (P : Proj X N) : MvNEquiv ((Proj.one X 1).kron P) P := by
  refine (mvnEquiv_kronecker (Proj.one X 1) P).symm.trans ?_
  exact ((mvnEquiv_kronecker (Proj.one X 1) P).refl.reindex
    (Equiv.uniqueProd (Fin N) (Fin 1))).congr_right fun x => reindex_one_kronecker _

theorem mvnEquiv_blockSum_kron (P : Proj X N) (P' : Proj X M) (Q : Proj X L) :
    MvNEquiv ((P.blockSum P').kron Q) ((P.kron Q).blockSum (P'.kron Q)) := by
  have h1 := (mvnEquiv_kronecker (P.blockSum P') Q).symm.trans
    ((mvnEquiv_fromBlocks P P').symm.kronecker Q.mvnEquiv_refl)
  have h2 := ((mvnEquiv_kronecker P Q).fromBlocks (mvnEquiv_kronecker P' Q)).trans
    (mvnEquiv_fromBlocks (P.kron Q) (P'.kron Q))
  refine h1.trans (MvNEquiv.trans ?_ h2)
  exact (h1.symm.refl.reindex (Equiv.sumProdDistrib _ _ _)).congr_right fun x =>
    reindex_fromBlocks_kronecker _ _ _

theorem mvnEquiv_kron_blockSum (P : Proj X N) (Q : Proj X M) (Q' : Proj X L) :
    MvNEquiv (P.kron (Q.blockSum Q')) ((P.kron Q).blockSum (P.kron Q')) :=
  (mvnEquiv_kron_comm _ _).trans ((mvnEquiv_blockSum_kron Q Q' P).trans
    (mvnEquiv_blockSum (mvnEquiv_kron_comm _ _) (mvnEquiv_kron_comm _ _)))

/-- The rotation matrix of the rotation trick. -/
def rotation (p : Mat N) (q : Mat M) (v : Matrix (Fin M) (Fin N) ℂ) (c s : ℂ) :
    Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ :=
  Matrix.fromBlocks ((c * c) • p) ((c * s) • vᴴ) ((s * c) • v) ((s * s) • q)

theorem rotation_mul_self {p : Mat N} {q : Mat M} {v : Matrix (Fin M) (Fin N) ℂ}
    (h1 : vᴴ * v = p) (h2 : v * vᴴ = q) (hp : p * p = p) {c s : ℂ} (hcs : c * c + s * s = 1) :
    rotation p q v c s * rotation p q v c s = rotation p q v c s := by
  have hvp : v * p = v := by
    have h : (v - v * p)ᴴ * (v - v * p) = 0 := by
      have hpsa : pᴴ = p := by rw [← h1, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [conjTranspose_sub, conjTranspose_mul, hpsa, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc, h1]
      rw [← Matrix.mul_assoc vᴴ v p, h1, hp, hp, sub_self]
    have := (conjTranspose_mul_self_eq_zero (A := v - v * p)).mp h
    exact (sub_eq_zero.mp this).symm
  have hqv : q * v = v := by rw [← h2, Matrix.mul_assoc, h1, hvp]
  have hpv : p * vᴴ = vᴴ := by
    have := congrArg conjTranspose hvp
    rwa [conjTranspose_mul, show pᴴ = p by rw [← h1, conjTranspose_mul,
      conjTranspose_conjTranspose]] at this
  have hvq : vᴴ * q = vᴴ := by
    have := congrArg conjTranspose hqv
    rwa [conjTranspose_mul, show qᴴ = q by rw [← h2, conjTranspose_mul,
      conjTranspose_conjTranspose]] at this
  have hq : q * q = q := by rw [← h2, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, h1, hpv]
  unfold rotation
  rw [fromBlocks_multiply]
  congr 1 <;> simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp, hq, h1, h2, hvp, hqv,
    hpv, hvq] <;> match_scalars
  · linear_combination (c * c) * hcs
  · linear_combination (c * s) * hcs
  · linear_combination (s * c) * hcs
  · linear_combination (s * s) * hcs

theorem rotation_conjTranspose {p : Mat N} {q : Mat M} {v : Matrix (Fin M) (Fin N) ℂ}
    (hp : pᴴ = p) (hq : qᴴ = q) {c s : ℂ} (hc : star c = c) (hs : star s = s) :
    (rotation p q v c s)ᴴ = rotation p q v c s := by
  unfold rotation
  rw [fromBlocks_conjTranspose]
  simp only [conjTranspose_smul, star_mul', hc, hs, hp, hq, conjTranspose_conjTranspose]
  rw [mul_comm s c]

/-- The rotation trick: Murray–von Neumann equivalent families `P`, `Q` give homotopic families
`P ⊕ 0` and `0 ⊕ Q`. -/
theorem homotopic_blockSum_zero_of_mvnEquiv {P : Proj X N} {Q : Proj X M} (h : MvNEquiv P Q) :
    (P.blockSum (Proj.zero X M)).Homotopic ((Proj.zero X N).blockSum Q) := by
  obtain ⟨hp, -, v, hv, h1, h2⟩ := h
  let c : unitInterval → ℂ := fun t => ((Real.cos (Real.pi / 2 * t) : ℝ) : ℂ)
  let s : unitInterval → ℂ := fun t => ((Real.sin (Real.pi / 2 * t) : ℝ) : ℂ)
  have hcs : ∀ t, c t * c t + s t * s t = 1 := fun t => by
    simp only [c, s, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hcc : Continuous c := by fun_prop
  have hsc : Continuous s := by fun_prop
  have hrot : Continuous fun y : unitInterval × X =>
      rotation (P y.2) (Q y.2) (v y.2) (c y.1) (s y.1) := by
    refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_
    · exact ((hcc.comp continuous_fst).mul (hcc.comp continuous_fst)).smul
        (P.continuous.comp continuous_snd)
    · exact ((hcc.comp continuous_fst).mul (hsc.comp continuous_fst)).smul
        ((hv.comp continuous_snd).matrix_conjTranspose)
    · exact ((hsc.comp continuous_fst).mul (hcc.comp continuous_fst)).smul
        (hv.comp continuous_snd)
    · exact ((hsc.comp continuous_fst).mul (hsc.comp continuous_fst)).smul
        (Q.continuous.comp continuous_snd)
  refine ⟨ofReindex finSumFinEquiv (fun y => rotation (P y.2) (Q y.2) (v y.2) (c y.1) (s y.1))
    hrot (fun y => rotation_mul_self (h1 y.2) (h2 y.2) (hp y.2) (hcs y.1))
    (fun y => rotation_conjTranspose (P.conjTranspose_eq y.2) (Q.conjTranspose_eq y.2)
      (Complex.conj_ofReal _) (Complex.conj_ofReal _)), fun x => ?_, fun x => ?_⟩
  · simp [ofReindex_apply, blockSum_apply, rotation, c, s]
  · simp [ofReindex_apply, blockSum_apply, rotation, c, s]

end Proj

end TopComb.KTheory
