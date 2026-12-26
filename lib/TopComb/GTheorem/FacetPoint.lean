module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The points of the facets for a system of linear equations

Let `Θ` be a matrix with `n` rows over a field `K` whose columns are indexed by a set `ι`, and let
`t` be a vector with `n` entries. For a list `g : Fin n → ι` of `n` different elements for which the
minor of `Θ` is not zero, there is a unique vector `x` in `K ^ ι` with support in the image of `g`
such that `Θ x = t`.

* `TopComb.GTheorem.facetInv Θ g`: the inverse of the submatrix of `Θ` with the columns `g a`,
  extended by zero to the elements outside the image of `g`.
* `TopComb.GTheorem.facetPoint Θ t g`: the vector `x`. For different facets of a complex these are
  the zeros of the `n` functions `∑ v, Θ i v • x_v - t_i` on the union of the coordinate subspaces
  of the facets.
* `TopComb.GTheorem.det_mul_facetPoint`: Cramer's rule in characteristic two. The product of the
  minor of the facet and the coordinate `x_v` depends only on the other elements of the facet.
* `TopComb.GTheorem.derivation_facetInv`, `TopComb.GTheorem.derivation_facetPoint`,
  `TopComb.GTheorem.derivation_facetDet_inv`: the derivatives of the inverse matrix, of the
  coordinates and of the inverse of the minor with respect to the entries of `Θ`, in characteristic
  two.
-/

@[expose] public section

namespace TopComb.GTheorem

variable {ι K : Type*} [DecidableEq ι] [Field K] {n : ℕ}

/-- The submatrix of `Θ` with the columns `g a`. -/
def facetMatrix (Θ : Matrix (Fin n) ι K) (g : Fin n → ι) : Matrix (Fin n) (Fin n) K :=
  Θ.submatrix id g

/-- The inverse of the submatrix of `Θ` with the columns `g a`; the rows of the elements outside the
image of `g` are zero. -/
noncomputable def facetInv (Θ : Matrix (Fin n) ι K) (g : Fin n → ι) (v : ι) (i : Fin n) : K :=
  ∑ a, if g a = v then (facetMatrix Θ g)⁻¹ a i else 0

/-- The solution `x` of `Θ x = t` with support in the image of `g`. -/
noncomputable def facetPoint (Θ : Matrix (Fin n) ι K) (t : Fin n → K) (g : Fin n → ι) (v : ι) : K :=
  ∑ i, facetInv Θ g v i * t i

variable {Θ : Matrix (Fin n) ι K} {t : Fin n → K} {g : Fin n → ι}

theorem facetInv_apply (hg : Function.Injective g) (a i : Fin n) :
    facetInv Θ g (g a) i = (facetMatrix Θ g)⁻¹ a i := by
  rw [facetInv, Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · exact fun b _ hb => ite_eq_right fun h => hb (hg h)
  · exact fun h => absurd (Finset.mem_univ a) h

theorem facetInv_of_notMem {v : ι} (hv : ∀ a, g a ≠ v) (i : Fin n) : facetInv Θ g v i = 0 :=
  Finset.sum_eq_zero fun a _ => ite_eq_right (hv a)

theorem facetPoint_apply (hg : Function.Injective g) (a : Fin n) :
    facetPoint Θ t g (g a) = ((facetMatrix Θ g)⁻¹.mulVec t) a := by
  simp only [facetPoint, facetInv_apply hg]
  rfl

theorem facetPoint_of_notMem {v : ι} (hv : ∀ a, g a ≠ v) : facetPoint Θ t g v = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [facetInv_of_notMem hv, zero_mul]

theorem exists_of_facetPoint_ne_zero {v : ι} (h : facetPoint Θ t g v ≠ 0) : ∃ a, g a = v := by
  by_contra h'
  exact h (facetPoint_of_notMem fun a ha => h' ⟨a, ha⟩)

/-- The rows of the inverse give linear forms that are dual to the elements of the facet. -/
theorem sum_facetInv_mul (hg : Function.Injective g) (hΘ : (facetMatrix Θ g).det ≠ 0)
    (a b : Fin n) : ∑ i, facetInv Θ g (g a) i * Θ i (g b) = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (facetMatrix Θ g) hΘ.isUnit) a) b
  rw [Matrix.one_apply] at h
  simp only [facetInv_apply hg]
  exact h

/-- The vector `facetPoint Θ t g` is a solution of the linear equations. -/
theorem sum_mul_facetPoint [Fintype ι] (hg : Function.Injective g)
    (hΘ : (facetMatrix Θ g).det ≠ 0) (i : Fin n) : ∑ v, Θ i v * facetPoint Θ t g v = t i := by
  classical
  have h1 : ∑ v, Θ i v * facetPoint Θ t g v = ∑ a, Θ i (g a) * facetPoint Θ t g (g a) := by
    rw [← Finset.sum_image (s := Finset.univ) (g := g) (f := fun v => Θ i v * facetPoint Θ t g v)
      fun a _ b _ h => hg h]
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
    rw [facetPoint_of_notMem fun a ha => hv (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩),
      mul_zero]
  rw [h1]
  simp only [facetPoint_apply hg]
  have h2 : (facetMatrix Θ g).mulVec ((facetMatrix Θ g)⁻¹.mulVec t) = t := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΘ.isUnit, Matrix.one_mulVec]
  exact congrFun h2 i

/-! ### Cramer's rule -/

/-- In characteristic two, a maximal minor depends only on the set of its columns. -/
theorem det_submatrix_eq_of_range_eq [CharP K 2] {κ : Type*} (M : Matrix (Fin n) κ K)
    {f f' : Fin n → κ} (hf : Function.Injective f) (hf' : Function.Injective f')
    (h : Set.range f = Set.range f') : (M.submatrix id f).det = (M.submatrix id f').det := by
  let e : Equiv.Perm (Fin n) := (Equiv.ofInjective f hf).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective f' hf').symm)
  have he : f = f' ∘ e := by
    funext a
    have := Equiv.apply_ofInjective_symm hf' (Set.equivOfEq h (Equiv.ofInjective f hf a))
    exact this.symm
  have h1 : M.submatrix id f = (M.submatrix id f').submatrix id e := by rw [he]; rfl
  rw [h1, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;> rw [hs] <;> simp [CharTwo.neg_eq]

variable (Θ t) in
/-- The matrix `Θ` with the additional column `t`. -/
def extendedMatrix : Matrix (Fin n) (Option ι) K := fun i v => v.elim (t i) (Θ i)

/-- Cramer's rule: the product of the minor and the coordinate is the minor in which the column is
replaced by `t`. -/
theorem det_mul_facetPoint_apply (hg : Function.Injective g) (hΘ : (facetMatrix Θ g).det ≠ 0)
    (a : Fin n) : (facetMatrix Θ g).det * facetPoint Θ t g (g a) =
      ((extendedMatrix Θ t).submatrix id fun b => if b = a then none else some (g b)).det := by
  rw [facetPoint_apply hg, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
    Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul, Ring.inverse_eq_inv, ← mul_assoc,
    mul_inv_cancel₀ hΘ, one_mul]
  congr 1
  ext i b
  rw [Matrix.updateCol_apply, Matrix.submatrix_apply]
  split_ifs <;> rfl

/-- **The two facets that contain a face with `n - 1` elements.** In characteristic two, the product
of the minor of the facet and the coordinate of the point at `v` depends only on the other elements
of the facet. -/
theorem det_mul_facetPoint [CharP K 2] {g' : Fin n → ι} (hg : Function.Injective g)
    (hg' : Function.Injective g') (hΘ : (facetMatrix Θ g).det ≠ 0)
    (hΘ' : (facetMatrix Θ g').det ≠ 0) {σ : Finset ι} {u u' : ι} (hu : u ∉ σ) (hu' : u' ∉ σ)
    (h : Finset.univ.image g = insert u σ) (h' : Finset.univ.image g' = insert u' σ) :
    (facetMatrix Θ g).det * facetPoint Θ t g u =
      (facetMatrix Θ g').det * facetPoint Θ t g' u' := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_insert_self u σ)
  obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp (h'.symm ▸ Finset.mem_insert_self u' σ)
  rw [det_mul_facetPoint_apply hg hΘ, det_mul_facetPoint_apply hg' hΘ']
  have key : ∀ {f : Fin n → ι} (_ : Function.Injective f) {b : Fin n} (_ : f b ∉ σ)
      (_ : Finset.univ.image f = insert (f b) σ),
      Function.Injective (fun c => if c = b then none else some (f c)) ∧
      Set.range (fun c => if c = b then none else some (f c)) =
        insert none (some '' (σ : Set ι)) := by
    intro f hf b hb hσ
    constructor
    · intro c c' hcc
      dsimp only at hcc
      split_ifs at hcc with h1 h2 h2
      · rw [h1, h2]
      · exact hf (Option.some_injective _ hcc)
    · ext v
      constructor
      · rintro ⟨c, rfl⟩
        dsimp only
        split_ifs with h1
        · exact Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ ⟨f c, ?_, rfl⟩
          have := hσ ▸ Finset.mem_image_of_mem f (Finset.mem_univ c)
          exact (Finset.mem_insert.mp this).resolve_left fun h => h1 (hf h)
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨b, ite_eq_left rfl⟩
        · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (hσ.symm ▸ Finset.mem_insert_of_mem hw)
          exact ⟨c, ite_eq_right fun h : c = b => hb (h ▸ hw)⟩
  obtain ⟨h1, h2⟩ := key hg hu h
  obtain ⟨h1', h2'⟩ := key hg' hu' h'
  exact det_submatrix_eq_of_range_eq _ h1 h1' (h2.trans h2'.symm)

/-! ### Derivatives -/

section Derivation

variable {D : Derivation ℤ K K} {j : Fin n} {w : ι}

theorem derivation_det_of_forall {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m K}
    (h : ∀ i a, D (A i a) = 0) : D A.det = 0 := by
  rw [Matrix.det_apply', map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Derivation.leibniz, D.map_intCast, smul_zero, add_zero]
  have h1 : ∀ s : Finset m, D (∏ i ∈ s, A (σ i) i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, D.map_one_eq_zero]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Derivation.leibniz, ih, h, smul_zero, smul_zero,
        add_zero]
  rw [h1, smul_zero]

/-- The derivative of a determinant with respect to one entry. -/
theorem derivation_det {A : Matrix (Fin n) (Fin n) K} {b : Fin n}
    (h : ∀ i a, D (A i a) = if i = j ∧ a = b then 1 else 0) : D A.det = A.adjugate b j := by
  have h1 : A.det = ∑ k, A k b * (A.updateCol b (Pi.single k 1)).det := by
    have h2 : A.det = Matrix.cramer A (fun k => A k b) b := by
      rw [Matrix.cramer_apply, Matrix.updateCol_eq_self]
    have h3 : (fun k => A k b) = ∑ k, A k b • (Pi.single k 1 : Fin n → K) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2, h3, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul]
  have h4 : ∀ k, D (A.updateCol b (Pi.single k 1)).det = 0 := fun k => by
    refine derivation_det_of_forall fun i a => ?_
    rw [Matrix.updateCol_apply]
    split_ifs with ha
    · rw [Pi.single_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero D
    · rw [h, ite_eq_right fun h => ha h.2]
  rw [h1, map_sum, Finset.sum_eq_single j]
  · rw [Derivation.leibniz, h4, h, ite_eq_left ⟨rfl, rfl⟩, smul_zero, zero_add,
      smul_eq_mul, mul_one,
      ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single_one]
    rfl
  · intro k _ hk
    rw [Derivation.leibniz, h4, h, ite_eq_right fun h => hk h.1, smul_zero, smul_zero, add_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

variable [CharP K 2]

theorem derivation_facetDet_inv (hg : Function.Injective g)
    (hD : ∀ i v, D (Θ i v) = if i = j ∧ v = w then 1 else 0) :
    D (facetMatrix Θ g).det⁻¹ = (facetMatrix Θ g).det⁻¹ * facetInv Θ g w j := by
  by_cases hw : ∃ b, g b = w
  · obtain ⟨b, rfl⟩ := hw
    have h1 : ∀ i a, D (facetMatrix Θ g i a) = if i = j ∧ a = b then 1 else 0 := fun i a => by
      refine (hD i (g a)).trans (if_congr ?_ rfl rfl)
      rw [hg.eq_iff]
    rw [Derivation.leibniz_inv, derivation_det h1, facetInv_apply hg, Matrix.inv_def,
      Matrix.smul_apply, Ring.inverse_eq_inv, CharTwo.neg_eq, smul_eq_mul, smul_eq_mul]
    ring
  · push Not at hw
    rw [facetInv_of_notMem hw, mul_zero, Derivation.leibniz_inv,
      derivation_det_of_forall, smul_zero]
    exact fun i a => (hD i (g a)).trans (ite_eq_right fun h => hw a h.2)

theorem derivation_facetInv (hg : Function.Injective g) (hΘ : (facetMatrix Θ g).det ≠ 0)
    (hD : ∀ i v, D (Θ i v) = if i = j ∧ v = w then 1 else 0) (v : ι) (i : Fin n) :
    D (facetInv Θ g v i) = facetInv Θ g v j * facetInv Θ g w i := by
  by_cases hv : ∃ a, g a = v
  swap
  · push Not at hv
    rw [facetInv_of_notMem hv, facetInv_of_notMem hv, zero_mul, map_zero]
  obtain ⟨a, rfl⟩ := hv
  -- Derivative of the relations `∑ l, N_{a,l} Θ_{l,b} = δ_{a,b}`.
  have h1 : ∀ b, ∑ l, D (facetInv Θ g (g a) l) * facetMatrix Θ g l b =
      if g b = w then facetInv Θ g (g a) j else 0 := by
    intro b
    have h2 := congrArg D (sum_facetInv_mul hg hΘ a b)
    have h3 : D (if a = b then 1 else 0) = 0 := by
      split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero D
    rw [h3, map_sum] at h2
    simp only [Derivation.leibniz, smul_eq_mul, hD, Finset.sum_add_distrib] at h2
    have h4 : ∑ l, facetInv Θ g (g a) l * (if l = j ∧ g b = w then 1 else 0) =
        if g b = w then facetInv Θ g (g a) j else 0 := by
      by_cases hb : g b = w <;> simp [hb]
    rw [h4, CharTwo.add_eq_zero] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h5 : (fun l => D (facetInv Θ g (g a) l)) = Matrix.vecMul
      (fun b => if g b = w then facetInv Θ g (g a) j else 0) (facetMatrix Θ g)⁻¹ := by
    have h6 : Matrix.vecMul (fun l => D (facetInv Θ g (g a) l)) (facetMatrix Θ g) =
        fun b => if g b = w then facetInv Θ g (g a) j else 0 := funext h1
    rw [← h6, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hΘ.isUnit, Matrix.vecMul_one]
  refine (congrFun h5 i).trans ?_
  rw [facetInv.eq_def Θ g w i, Finset.mul_sum, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (if g b = w then facetInv Θ g (g a) j else 0) * (facetMatrix Θ g)⁻¹ b i = _
  split_ifs
  · rfl
  · rw [zero_mul, mul_zero]

theorem derivation_facetPoint (hg : Function.Injective g) (hΘ : (facetMatrix Θ g).det ≠ 0)
    (hD : ∀ i v, D (Θ i v) = if i = j ∧ v = w then 1 else 0) (ht : ∀ i, D (t i) = 0) (v : ι) :
    D (facetPoint Θ t g v) = facetInv Θ g v j * facetPoint Θ t g w := by
  rw [facetPoint, map_sum, facetPoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, ht, smul_zero, zero_add, derivation_facetInv hg hΘ hD, smul_eq_mul]
  ring

end Derivation

end TopComb.GTheorem
