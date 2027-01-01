module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Finset.Sort

/-!
# Complementary minors of a matrix and of a basis of its kernel

Let `D` be an `r × q` matrix over a field, and let the rows of the `s × q` matrix `H` form a basis
of the kernel of `D`, where `r + s = q`. For a set `σ` of `r` columns, the minor of `D` on `σ` is
not zero if and only if the minor of `H` on the complement of `σ` is not zero. In terms of matroids,
`D` and `H` represent dual matroids.

## Main results

* `TopComb.Matrix.IsKernelBasis D H`: the rows of `H` form a basis of the kernel of `D`.
* `TopComb.Matrix.exists_isKernelBasis`: a matrix of rank `r` with `q` columns has a kernel basis
  with `q - r` rows.
* `TopComb.Matrix.IsKernelBasis.det_ne_zero_iff`: **complementary minors**; Lemma 2.4 of
  arXiv:2610.07631.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
* J. Oxley, *Matroid theory*, second edition, Oxford University Press, 2011, Theorem 2.2.8.
-/

@[expose] public section

open Matrix Module

namespace TopComb.Matrix

variable {F : Type*} [Field F]

/-- The rows of `H` form a basis of the kernel of `D`. -/
structure IsKernelBasis {κ μ ι : Type*} [Fintype ι] (D : Matrix κ ι F) (H : Matrix μ ι F) :
    Prop where
  linearIndependent : LinearIndependent F H.row
  span_eq : Submodule.span F (Set.range H.row) = LinearMap.ker D.mulVecLin

/-- The vectors of the kernel of `D` are the linear combinations of the rows of `H`. -/
theorem IsKernelBasis.mulVec_eq_zero_iff {κ μ ι : Type*} [Fintype ι] [Fintype μ]
    {D : Matrix κ ι F} {H : Matrix μ ι F} (h : IsKernelBasis D H) {x : ι → F} :
    D *ᵥ x = 0 ↔ ∃ y : μ → F, y ᵥ* H = x := by
  have h₁ : D *ᵥ x = 0 ↔ x ∈ LinearMap.ker D.mulVecLin := by simp
  rw [h₁, ← h.span_eq, Submodule.mem_span_range_iff_exists_fun]
  simp only [Matrix.vecMul_eq_sum, Matrix.row]

/-- Distinct linear combinations of the rows of `H` are distinct. -/
theorem IsKernelBasis.eq_zero_of_vecMul_eq_zero {κ μ ι : Type*} [Fintype ι] [Fintype μ]
    {D : Matrix κ ι F} {H : Matrix μ ι F} (h : IsKernelBasis D H) {y : μ → F}
    (hy : y ᵥ* H = 0) : y = 0 := by
  rw [Matrix.vecMul_eq_sum] at hy
  exact funext (Fintype.linearIndependent_iff.mp h.linearIndependent y hy)

/-- A matrix of rank `r` with `r + s` columns has a kernel basis with `s` rows. -/
theorem exists_isKernelBasis {κ ι : Type*} [Fintype ι] {s : ℕ} (D : Matrix κ ι F)
    (hD : D.rank + s = Fintype.card ι) : ∃ H : Matrix (Fin s) ι F, IsKernelBasis D H := by
  have h₁ := D.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h₁
  have h₂ : finrank F (LinearMap.ker D.mulVecLin) = s := by
    change D.rank + _ = _ at h₁
    omega
  let b := Module.finBasisOfFinrankEq F _ h₂
  refine ⟨Matrix.of fun i => (b i : ι → F), ?_, ?_⟩
  · exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  · have h₃ := congrArg (Submodule.map (LinearMap.ker D.mulVecLin).subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h₃
    exact h₃

/-- **Complementary minors**, for enumerations `e` and `f` of two complementary sets of columns. -/
theorem IsKernelBasis.det_ne_zero_iff_of_equiv {r μ ι : Type*} [Fintype ι] [Fintype μ]
    [Fintype r] [DecidableEq r] [DecidableEq μ] {D : Matrix r ι F} {H : Matrix μ ι F}
    (h : IsKernelBasis D H) (e : r ⊕ μ ≃ ι) :
    (D.submatrix id (e ∘ Sum.inl)).det ≠ 0 ↔ (H.submatrix id (e ∘ Sum.inr)).det ≠ 0 := by
  rw [← not_iff_not, not_not, not_not, ← Matrix.exists_mulVec_eq_zero_iff,
    ← Matrix.exists_vecMul_eq_zero_iff]
  have hD : ∀ x : ι → F, (∀ j, x (e (.inr j)) = 0) →
      (D.submatrix id (e ∘ Sum.inl)) *ᵥ (fun i => x (e (.inl i))) = D *ᵥ x := fun x hx => by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Function.comp]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp [hx]
  have hH : ∀ y : μ → F, y ᵥ* (H.submatrix id (e ∘ Sum.inr)) = fun j => (y ᵥ* H) (e (.inr j)) :=
    fun y => rfl
  constructor
  · rintro ⟨x, hx, hDx⟩
    let x' : ι → F := fun i => Sum.elim x 0 (e.symm i)
    have hx' : D *ᵥ x' = 0 := by
      rw [← hD x' fun j => by simp [x'], ← hDx]
      simp [x']
    obtain ⟨y, hy⟩ := h.mulVec_eq_zero_iff.mp hx'
    refine ⟨y, ?_, ?_⟩
    · rintro rfl
      refine hx (funext fun i => ?_)
      have := congrFun hy (e (.inl i))
      simpa [x'] using this.symm
    · rw [hH, hy]
      funext j
      simp [x']
  · rintro ⟨y, hy, hHy⟩
    refine ⟨fun i => (y ᵥ* H) (e (.inl i)), fun h₀ => hy ?_, ?_⟩
    · refine h.eq_zero_of_vecMul_eq_zero (funext fun i => ?_)
      obtain ⟨i | j, rfl⟩ := e.surjective i
      · exact congrFun h₀ i
      · exact congrFun hHy j
    · rw [hD _ fun j => congrFun hHy j]
      exact h.mulVec_eq_zero_iff.mpr ⟨y, rfl⟩

/-- **Complementary minors**, Lemma 2.4 of arXiv:2610.07631. Let `D` be an `r × q` matrix over a
field, and let the rows of the `s × q` matrix `H` form a basis of the kernel of `D`. For every set
`σ` of `r` columns, the minor of `D` on `σ` is not zero if and only if the minor of `H` on the
complement of `σ` is not zero. The columns are in increasing order. The equation `r + s = q` holds
if and only if `D` has rank `r`; the lemma is stated in the article for `r < q`. -/
theorem IsKernelBasis.det_ne_zero_iff {r s q : ℕ} {D : Matrix (Fin r) (Fin q) F}
    {H : Matrix (Fin s) (Fin q) F} (h : IsKernelBasis D H) {σ : Finset (Fin q)}
    (hσ : σ.card = r) (hσ' : σᶜ.card = s) :
    (D.submatrix id (σ.orderEmbOfFin hσ)).det ≠ 0 ↔
      (H.submatrix id (σᶜ.orderEmbOfFin hσ')).det ≠ 0 := by
  let e : Fin r ⊕ Fin s ≃ Fin q :=
    (Equiv.sumCongr (σ.orderIsoOfFin hσ).toEquiv
      ((σᶜ.orderIsoOfFin hσ').toEquiv.trans (Equiv.subtypeEquivRight fun i => by simp))).trans
      (Equiv.sumCompl (· ∈ σ))
  exact h.det_ne_zero_iff_of_equiv e

/-- The rows of `D` are independent if some maximal minor is not zero. -/
theorem rank_eq_of_det_ne_zero {r : ℕ} {ι : Type*} [Fintype ι] {D : Matrix (Fin r) ι F}
    {e : Fin r → ι} (h : (D.submatrix id e).det ≠ 0) : D.rank = r := by
  refine le_antisymm (by simpa using D.rank_le_card_height) ?_
  have h₁ : (D.submatrix id e).rank = r := by
    simpa using Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit)
  refine h₁.symm.trans_le ?_
  classical
  have h₂ : D.submatrix id e = D * (1 : Matrix ι ι F).submatrix id e := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h₂]
  exact Matrix.rank_mul_le_left _ _

end TopComb.Matrix
