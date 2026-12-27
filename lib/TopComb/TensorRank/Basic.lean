module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis

/-!
# The tensor rank of a multilinear form

The *rank* of a multilinear form `f : ∏ᵢ Vᵢ → K` over a field `K` is the least number `r` of
decomposable forms `x ↦ c * ∏ᵢ gᵢ (xᵢ)` (with `c ∈ K` and linear forms `gᵢ` on `Vᵢ`) with sum `f`.
For finite-dimensional spaces this is the rank of the corresponding tensor in `⨂ᵢ Vᵢ*`. If there is
at least one factor, the scalar `c` can be moved into one of the linear forms
(`hasRankLE_iff_exists_sum_prod`); it matters only for forms without variables.

## Main definitions and results

* `MultilinearForm.HasRankLE f r`: `f` is a sum of `r` decomposable forms;
* `MultilinearForm.tensorRank f`: the rank of `f`;
* `MultilinearForm.hasRankLE_card`: over finite-dimensional spaces, `f` is a sum of
  `∏ᵢ dim Vᵢ` decomposable forms, so the rank is attained (`hasRankLE_tensorRank`);
* `MultilinearForm.tensorRank_compLinearMap_le`: the rank does not increase under linear
  substitutions, and it is invariant under linear equivalences (`tensorRank_compLinearEquiv`);
* `MultilinearForm.tensorRank_le_card`: a decomposition with index type `ι` bounds the rank by the
  number of elements of `ι`;
* `detRank K n`: the rank of the determinant, as a form on `n` copies of `Kⁿ`;
* `detRank_le_card_of_basis`: if the determinant with respect to a basis is a sum of `N`
  decomposable forms, then `detRank K n ≤ N`;
* `detRank_le_factorial`: `detRank K n ≤ n!`.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb

namespace MultilinearForm

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- `HasRankLE f r` means that the multilinear form `f` is a sum of `r` decomposable forms
`x ↦ c * ∏ᵢ gᵢ (xᵢ)`. -/
def HasRankLE (f : (∀ i, V i) →ₘₗ[K] K) (r : ℕ) : Prop :=
  ∃ (c : Fin r → K) (g : Fin r → ∀ i, V i →ₗ[K] K), ∀ x, f x = ∑ j, c j * ∏ i, g j i (x i)

/-- The rank of a multilinear form: the least number of decomposable forms with sum `f` (and `0` if
there is no such number, which does not happen for finite-dimensional spaces). -/
def tensorRank (f : (∀ i, V i) →ₘₗ[K] K) : ℕ :=
  sInf {r | HasRankLE f r}

/-- A decomposition into decomposable forms with any finite index type. -/
theorem HasRankLE.of_sum {κ : Type*} [Fintype κ] {f : (∀ i, V i) →ₘₗ[K] K} (c : κ → K)
    (g : κ → ∀ i, V i →ₗ[K] K) (h : ∀ x, f x = ∑ j, c j * ∏ i, g j i (x i)) :
    HasRankLE f (Fintype.card κ) := by
  refine ⟨fun j => c ((Fintype.equivFin κ).symm j), fun j => g ((Fintype.equivFin κ).symm j),
    fun x => ?_⟩
  rw [h x]
  exact ((Fintype.equivFin κ).symm.sum_comp fun j => c j * ∏ i, g j i (x i)).symm

/-- Zero forms can be added to a decomposition. -/
theorem HasRankLE.mono {f : (∀ i, V i) →ₘₗ[K] K} {r s : ℕ} (h : HasRankLE f r) (hrs : r ≤ s) :
    HasRankLE f s := by
  obtain ⟨c, g, h⟩ := h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
  refine ⟨Fin.append c 0, Fin.append g 0, fun x => ?_⟩
  simp [Fin.sum_univ_add, h x]

/-- If the form has at least one variable, the scalars in the decomposition are not needed. -/
theorem hasRankLE_iff_exists_sum_prod [Nonempty ι] {f : (∀ i, V i) →ₘₗ[K] K} {r : ℕ} :
    HasRankLE f r ↔ ∃ g : Fin r → ∀ i, V i →ₗ[K] K, ∀ x, f x = ∑ j, ∏ i, g j i (x i) := by
  classical
  constructor
  · rintro ⟨c, g, h⟩
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨fun j i => (if i = i₀ then c j else 1) • g j i, fun x => ?_⟩
    simp only [h x, LinearMap.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  · rintro ⟨g, h⟩
    exact ⟨1, g, by simpa using h⟩

/-- A decomposition into `r` decomposable forms bounds the rank by `r`. -/
theorem HasRankLE.tensorRank_le {f : (∀ i, V i) →ₘₗ[K] K} {r : ℕ} (h : HasRankLE f r) :
    tensorRank f ≤ r :=
  Nat.sInf_le h

/-- A form that is a sum of decomposable forms is a sum of `tensorRank f` of them. -/
theorem HasRankLE.attained {f : (∀ i, V i) →ₘₗ[K] K} {r : ℕ} (h : HasRankLE f r) :
    HasRankLE f (tensorRank f) :=
  Nat.sInf_mem (s := {r | HasRankLE f r}) ⟨r, h⟩

/-- A decomposition with index type `κ` bounds the rank by the number of elements of `κ`. -/
theorem tensorRank_le_card {κ : Type*} [Fintype κ] {f : (∀ i, V i) →ₘₗ[K] K} (c : κ → K)
    (g : κ → ∀ i, V i →ₗ[K] K) (h : ∀ x, f x = ∑ j, c j * ∏ i, g j i (x i)) :
    tensorRank f ≤ Fintype.card κ :=
  (HasRankLE.of_sum c g h).tensorRank_le

/-- A form on finite-dimensional spaces is a sum of `∏ᵢ dim Vᵢ` decomposable forms. -/
theorem hasRankLE_card [∀ i, FiniteDimensional K (V i)] (f : (∀ i, V i) →ₘₗ[K] K) :
    HasRankLE f (∏ i, finrank K (V i)) := by
  classical
  let b := fun i => finBasis K (V i)
  have h := HasRankLE.of_sum (f := f) (fun s : ∀ i, Fin (finrank K (V i)) => f fun i => b i (s i))
    (fun s i => (b i).coord (s i)) fun x => by
      conv_lhs => rw [show x = fun i => ∑ j, (b i).repr (x i) j • b i j from
        funext fun i => ((b i).sum_repr (x i)).symm]
      rw [f.map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [f.map_smul_univ, smul_eq_mul, mul_comm]
      rfl
  simpa using h

/-- On finite-dimensional spaces the rank is attained. -/
theorem hasRankLE_tensorRank [∀ i, FiniteDimensional K (V i)] (f : (∀ i, V i) →ₘₗ[K] K) :
    HasRankLE f (tensorRank f) :=
  (hasRankLE_card f).attained

/-- On finite-dimensional spaces the rank is at most the product of the dimensions. -/
theorem tensorRank_le_prod_finrank [∀ i, FiniteDimensional K (V i)] (f : (∀ i, V i) →ₘₗ[K] K) :
    tensorRank f ≤ ∏ i, finrank K (V i) :=
  (hasRankLE_card f).tensorRank_le

/-- `f` is a sum of `r` decomposable forms if and only if its rank is at most `r`. -/
theorem tensorRank_le_iff [∀ i, FiniteDimensional K (V i)] {f : (∀ i, V i) →ₘₗ[K] K} {r : ℕ} :
    tensorRank f ≤ r ↔ HasRankLE f r :=
  ⟨(hasRankLE_tensorRank f).mono, HasRankLE.tensorRank_le⟩

/-- Linear substitutions preserve decompositions. -/
theorem HasRankLE.compLinearMap {f : (∀ i, W i) →ₘₗ[K] K} {r : ℕ} (h : HasRankLE f r)
    (φ : ∀ i, V i →ₗ[K] W i) : HasRankLE (f.compLinearMap φ) r := by
  obtain ⟨c, g, h⟩ := h
  exact ⟨c, fun j i => g j i ∘ₗ φ i, fun x => by simp [h]⟩

/-- The rank does not increase under linear substitutions. -/
theorem tensorRank_compLinearMap_le [∀ i, FiniteDimensional K (W i)] (f : (∀ i, W i) →ₘₗ[K] K)
    (φ : ∀ i, V i →ₗ[K] W i) : tensorRank (f.compLinearMap φ) ≤ tensorRank f :=
  ((hasRankLE_tensorRank f).compLinearMap φ).tensorRank_le

/-- The rank is invariant under linear equivalences. -/
theorem tensorRank_compLinearEquiv [∀ i, FiniteDimensional K (W i)] (f : (∀ i, W i) →ₘₗ[K] K)
    (φ : ∀ i, V i ≃ₗ[K] W i) :
    tensorRank (f.compLinearMap fun i => (φ i : V i →ₗ[K] W i)) = tensorRank f := by
  refine (tensorRank_compLinearMap_le f _).antisymm ?_
  have : ∀ i, FiniteDimensional K (V i) := fun i => (φ i).symm.finiteDimensional
  conv_lhs => rw [show f = (f.compLinearMap fun i => (φ i : V i →ₗ[K] W i)).compLinearMap
    fun i => ((φ i).symm : W i →ₗ[K] V i) by ext x; simp]
  exact tensorRank_compLinearMap_le _ _

/-- The rank of a sum is at most the sum of the ranks. -/
theorem HasRankLE.add {f f' : (∀ i, V i) →ₘₗ[K] K} {r s : ℕ} (h : HasRankLE f r)
    (h' : HasRankLE f' s) : HasRankLE (f + f') (r + s) := by
  obtain ⟨c, g, h⟩ := h
  obtain ⟨c', g', h'⟩ := h'
  refine ⟨Fin.append c c', Fin.append g g', fun x => ?_⟩
  simp [Fin.sum_univ_add, h x, h' x]

/-- The zero form has rank `0`. -/
@[simp]
theorem tensorRank_zero : tensorRank (0 : (∀ i, V i) →ₘₗ[K] K) = 0 :=
  Nat.le_zero.1 (HasRankLE.tensorRank_le ⟨0, 0, fun x => by simp⟩)

/-- On finite-dimensional spaces only the zero form has rank `0`. -/
theorem tensorRank_eq_zero_iff [∀ i, FiniteDimensional K (V i)] {f : (∀ i, V i) →ₘₗ[K] K} :
    tensorRank f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ tensorRank_zero⟩
  obtain ⟨c, g, h⟩ := tensorRank_le_iff.1 h.le
  ext x
  simp [h x]

end MultilinearForm

open MultilinearForm

variable (K : Type*) [Field K] (n : ℕ)

/-- The rank of the determinant of `n × n` matrices over `K`, as a multilinear form in the `n` rows:
the least number `r` such that `det (x₁, …, xₙ) = ∑ⱼ cⱼ ∏ᵢ gⱼᵢ (xᵢ)` with `r` summands, scalars
`cⱼ` and linear forms `gⱼᵢ` on `Kⁿ`. This is `rank_K (detₙ)` of Definition 1.2 of
arXiv:2509.22333, where the determinant is considered as a tensor. -/
def detRank : ℕ :=
  tensorRank (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap

variable {K n}

/-- `detRank K n ≤ r` means that `det` is a sum of `r` decomposable forms. -/
theorem detRank_le_iff {r : ℕ} : detRank K n ≤ r ↔
    ∃ (c : Fin r → K) (g : Fin r → Fin n → (Fin n → K) →ₗ[K] K),
      ∀ A : Matrix (Fin n) (Fin n) K, A.det = ∑ j, c j * ∏ i, g j i (A i) :=
  tensorRank_le_iff

/-- A decomposition of the determinant with any finite index type bounds its rank. -/
theorem detRank_le_card {κ : Type*} [Fintype κ] (c : κ → K)
    (g : κ → Fin n → (Fin n → K) →ₗ[K] K)
    (h : ∀ A : Matrix (Fin n) (Fin n) K, A.det = ∑ j, c j * ∏ i, g j i (A i)) :
    detRank K n ≤ Fintype.card κ :=
  tensorRank_le_card c g h

/-- If the determinant with respect to a basis `b` of `V`, as a form on `n` copies of `V`, is a sum
of decomposable forms indexed by `κ`, then `detRank K n ≤ |κ|`. -/
theorem detRank_le_card_of_basis {V : Type*} [AddCommGroup V] [Module K V]
    (b : Basis (Fin n) K V) {κ : Type*} [Fintype κ] (c : κ → K) (g : κ → Fin n → V →ₗ[K] K)
    (h : ∀ x : Fin n → V, (Matrix.of fun i j => b.repr (x i) j).det = ∑ j, c j * ∏ i, g j i (x i)) :
    detRank K n ≤ Fintype.card κ := by
  refine detRank_le_card c (fun j i => g j i ∘ₗ b.equivFun.symm.toLinearMap) fun A => ?_
  have := h fun i => b.equivFun.symm (A i)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← this]
  congr 1
  ext i j
  exact (congrFun (b.equivFun.apply_symm_apply (A i)) j).symm

/-- Leibniz formula: the rank of the determinant is at most `n!`. -/
theorem detRank_le_factorial : detRank K n ≤ n.factorial := by
  have h := detRank_le_card (K := K) (n := n) (κ := Equiv.Perm (Fin n))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : K)) (fun σ i => LinearMap.proj (σ i)) fun A => by
      rw [← A.det_transpose, Matrix.det_apply']
      rfl
  simpa [Fintype.card_perm] using h

end TopComb
