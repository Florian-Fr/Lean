module

public import TopComb.OrderedCellComplexes.ModTwoBound
public import TopComb.TensorRank.DeterminantBound
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Nonzero cup products of classes of equal odd degree and the rank of the determinant

Let `α₁, …, αₙ ∈ Hᵈ(X; ℝ)` be classes of the same odd degree `d` with `α₁ ⌣ ⋯ ⌣ αₙ ≠ 0`. Then every
simplicial cell complex homeomorphic to `X` has at least `rank(detₙ)` cells of dimension `nd`, where
`rank(detₙ)` is the least number of products of linear forms in the rows with sum `det`.

The bound holds for all trisps (Δ-complexes) with space homeomorphic to `X`; here two vertices of a
simplex may be equal. The proof expresses the determinant of a matrix `x` as the value of a linear
functional on the product of the classes `∑ⱼ xᵢⱼ αⱼ`. By the formula for cup products this value is
a sum over the simplices of dimension `nd` of products of linear forms in the rows of `x`.

## Main results

* `TopComb.detRank_le_card_cells_of_cupProd_ne_zero`: the bound for simplicial cell complexes;
* `TopComb.pow_le_factorial_mul_card_cells_of_cupProd_ne_zero`: there are at least
  `nⁿ⁻¹ / (n - 1)!` cells of dimension `nd`;
* `TopComb.GluingData.detRank_le_card_simplex_of_cupProd_ne_zero`: the bound for trisps and for all
  fields of characteristic different from two.

## References

* S. Avvakumov, R. Karasev, *Tensor rank of the determinant and periodic triangulations of `ℝⁿ`*,
  arXiv:2509.22333.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet TauCeti MonoidalCategory Finset Module

namespace TopComb

namespace GluingData

variable {S : GluingData.{0}} {k : Type} [Field k]

variable (S k) in
/-- The values of singular cocycles on the simplices of a trisp, as a linear map. -/
def cellValuesLinear (n : ℕ) : (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles n →ₗ[k]
    (S.Simplex n → k) :=
  restrictCochain k k (desc S.toSingular) n ∘ₗ
    ((homCochainsSSet k k (TopCat.toSSet.obj S.Space)).iCycles n).hom

/-- The values of the linear map of values. -/
theorem cellValuesLinear_apply {n : ℕ}
    (z : (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles n) :
    cellValuesLinear S k n z = cellValues z := rfl

/-- **Linear functionals on the cohomology of a trisp** are given by linear functionals on the
values of cocycles on the simplices. -/
theorem exists_functional_cellValues {n : ℕ} (l : RingCohomology S.Space k n →ₗ[k] k) :
    ∃ L : (S.Simplex n → k) →ₗ[k] k, ∀ z, L (cellValues z) = l (cycleClass S k z) := by
  let g : (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles n →ₗ[k] k :=
    l ∘ₗ ((homCochainsSSet k k (TopCat.toSSet.obj S.Space)).homologyπ n).hom
  have h : g ∈ LinearMap.range (cellValuesLinear S k n).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro z hz
    have h1 := homologyπ_eq_zero_of_cellValues z fun s ↦ congrFun (LinearMap.mem_ker.1 hz) s
    exact (congrArg l h1).trans (map_zero l)
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun z ↦ LinearMap.congr_fun hL z⟩

/-- **The determinant as a sum over simplices.** Let `α₁, …, αₙ` be classes of the same odd degree
`d` of the space of a trisp with finitely many simplices of dimension `nd`, with coefficients in a
field of characteristic different from two. If their product is nonzero, then the determinant is a
sum of products of linear forms in the rows with one summand for each simplex of dimension `nd`. -/
theorem exists_det_eq_sum (h2 : (2 : k) ≠ 0) {n d : ℕ} (hd : Odd d)
    [Fintype (S.Simplex (∑ _ : Fin n, d))] (α : Fin n → RingCohomology S.Space k d)
    (hα : cupProd (fun _ ↦ d) α ≠ 0) :
    ∃ (c : S.Simplex (∑ _ : Fin n, d) → k)
      (g : S.Simplex (∑ _ : Fin n, d) → Fin n → (Fin n → k) →ₗ[k] k),
      ∀ A : Matrix (Fin n) (Fin n) k, A.det = ∑ s, c s * ∏ i, g s i (A i) := by
  classical
  have : Invertible (2 : k) := invertibleOfNonzero h2
  choose z hz using fun j ↦ exists_cycleClass_eq S k (α j)
  obtain ⟨φ, hφ⟩ := exists_cocycle_cupProd S k fun _ : Fin n ↦ d
  obtain ⟨l, hl⟩ : ∃ l : RingCohomology S.Space k (∑ _ : Fin n, d) →ₗ[k] k,
      l (cupProd (fun _ ↦ d) α) = 1 := by
    obtain ⟨l, hl⟩ := not_forall.1 fun h ↦ hα ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
    exact ⟨(l (cupProd (fun _ ↦ d) α))⁻¹ • l, inv_mul_cancel₀ hl⟩
  obtain ⟨L, hL⟩ := exists_functional_cellValues l
  let c : S.Simplex (∑ _ : Fin n, d) → k := fun s ↦ L (Pi.single s 1)
  let g : S.Simplex (∑ _ : Fin n, d) → Fin n → (Fin n → k) →ₗ[k] k := fun s i ↦
    Fintype.linearCombination k fun j ↦ cellValues (z j) (φ i s)
  let F : (∀ _ : Fin n, Fin n → k) →ₘₗ[k] k :=
    ∑ s, c s • (MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap (g s)
  have hF (x : Fin n → Fin n → k) : F x = ∑ s, c s * ∏ i, g s i (x i) := by
    simp [F]
  have hprod (x : Fin n → Fin n → k) :
      F x = l (cupProd (fun _ ↦ d) fun i ↦ ∑ j, x i j • α j) := by
    obtain ⟨w, h3, h4⟩ := hφ fun i ↦ ∑ j, x i j • z j
    have h5 (i : Fin n) : cycleClass S k (∑ j, x i j • z j) = ∑ j, x i j • α j := by
      simp only [cycleClass, map_sum, map_smul]
      exact sum_congr rfl fun j _ ↦ congrArg (x i j • ·) (hz j)
    have h6 (i : Fin n) (s : S.Simplex (∑ _ : Fin n, d)) :
        cellValues (∑ j, x i j • z j) (φ i s) = g s i (x i) := by
      rw [← cellValuesLinear_apply, map_sum]
      simp only [map_smul, cellValuesLinear_apply]
      rw [Finset.sum_apply]
      simp only [g, Fintype.linearCombination_apply, Pi.smul_apply]
    rw [← funext h5, ← h3, ← hL, L.pi_apply_eq_sum_univ, hF]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [h4, smul_eq_mul, mul_comm]
    simp only [h6]
    refine congrArg ((∏ i, g s i (x i)) * ·) (congrArg L ?_)
    funext t
    simp [Pi.single_apply, eq_comm]
  let F' : (Fin n → k) [⋀^Fin n]→ₗ[k] k :=
    { F with
      map_eq_zero_of_eq' := fun x i j hx hij ↦ (hprod x).trans <| by
        rw [cupProd_eq_zero_of_eq hd (fun i ↦ ∑ j, x i j • α j) hij (by simp only [hx]), map_zero] }
  refine ⟨c, g, fun A ↦ ?_⟩
  have h7 := congrArg (fun f ↦ f A) (F'.eq_smul_basis_det (Pi.basisFun k (Fin n)))
  have h8 : F' (Pi.basisFun k (Fin n)) = 1 := by
    refine (hprod _).trans ?_
    rw [← hl]
    congr 2
    funext i
    simp [Pi.basisFun_apply, Pi.single_apply]
  rw [h8, one_smul] at h7
  exact (h7.trans (Pi.basisFun_det_apply A)).symm.trans (hF A)

/-- **Nonzero products of classes of equal odd degree and the number of simplices of a trisp.** Let
`α₁, …, αₙ` be classes of the same odd degree `d` of the space of a trisp, with coefficients in a
field of characteristic different from two. If their product is nonzero, then the number of
simplices of dimension `nd` is at least the rank of the determinant of `n × n` matrices. The
vertices of a simplex may coincide. This generalizes Theorem 1.3 of arXiv:2509.22333. -/
theorem detRank_le_card_simplex_of_cupProd_ne_zero (h2 : (2 : k) ≠ 0) {n d : ℕ} (hd : Odd d)
    (α : Fin n → RingCohomology S.Space k d) (hα : cupProd (fun _ ↦ d) α ≠ 0) :
    (detRank k n : ℕ∞) ≤ ENat.card (S.Simplex (n * d)) := by
  have h : ∑ _ : Fin n, d = n * d := by simp
  rw [← h]
  rcases finite_or_infinite (S.Simplex (∑ _ : Fin n, d)) with hfin | hinf
  · have := Fintype.ofFinite (S.Simplex (∑ _ : Fin n, d))
    obtain ⟨c, g, hg⟩ := exists_det_eq_sum h2 hd α hα
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast detRank_le_card c g hg
  · rw [ENat.card_eq_top_of_infinite]
    exact le_top

end GluingData

/-- **Nonzero products of classes of equal odd degree and the number of cells.** Let `X` be a
topological space and let `α₁, …, αₙ ∈ Hᵈ(X; ℝ)` be classes of the same odd degree `d` with nonzero
cup product. Then every simplicial cell complex homeomorphic to `X` has at least `rank(detₙ)` cells
of dimension `nd`, that is, with `nd + 1` vertices. This is Theorem 1.3 of arXiv:2509.22333. -/
theorem detRank_le_card_cells_of_cupProd_ne_zero {X : Type} [TopologicalSpace X] {V : Type}
    (K : GeneralizedComplex V) (e : K.Space ≃ₜ X) {n d : ℕ} (hd : Odd d)
    (α : Fin n → RingCohomology (TopCat.of X) ℝ d) (hα : cupProd (fun _ ↦ d) α ≠ 0) :
    (detRank ℝ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = n * d + 1} := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact GluingData.detRank_le_card_simplex_of_cupProd_ne_zero two_ne_zero hd _
    (cupProd_map_homeomorph_ne_zero ((GeneralizedComplex.spaceHomeomorph K).trans e) hα)

/-- The bound `rank(detₙ) ≥ nⁿ⁻¹ / (n - 1)!` for numbers which may be infinite. -/
theorem pow_le_factorial_mul_of_detRank_le {n : ℕ} {N : ℕ∞} (h : (detRank ℝ n : ℕ∞) ≤ N) :
    (n ^ (n - 1) : ℕ∞) ≤ (n - 1).factorial * N := by
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [mul_comm]
  exact_mod_cast pow_le_detRank_mul_factorial ℝ n

/-- **The explicit bound**: in the situation of `TopComb.detRank_le_card_cells_of_cupProd_ne_zero`
the number of cells of dimension `nd` is at least `nⁿ⁻¹ / (n - 1)!`. This is the second bound of
Theorem 1.3 of arXiv:2509.22333. -/
theorem pow_le_factorial_mul_card_cells_of_cupProd_ne_zero {X : Type} [TopologicalSpace X]
    {V : Type} (K : GeneralizedComplex V) (e : K.Space ≃ₜ X) {n d : ℕ} (hd : Odd d)
    (α : Fin n → RingCohomology (TopCat.of X) ℝ d) (hα : cupProd (fun _ ↦ d) α ≠ 0) :
    (n ^ (n - 1) : ℕ∞) ≤
      (n - 1).factorial * ENat.card {σ : K.Cell // (K.vert σ).card = n * d + 1} :=
  pow_le_factorial_mul_of_detRank_le (detRank_le_card_cells_of_cupProd_ne_zero K e hd α hα)

end TopComb
