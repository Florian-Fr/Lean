module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TopComb.KSets.Counting
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import TopComb.LinAlg.LiftedFlats

/-!
# Sides of a hyperplane by determinants

Let `a 0, …, a (d - 1)` be points of `ℝ^d`. The determinant of the matrix with the rows
`(a 0, 1), …, (a (d - 1), 1), (x, 1)` is an affine form in `x` that vanishes at the points `a i`.
For affinely independent points its sign tells on which side of the hyperplane through the points
`a i` the point `x` lies. So the `k`-facets of a family of points in general position are determined
by the signs of these determinants.

## Main definitions

* `TopComb.KSets.orientationForm a`: the affine form
  `x ↦ det ((a 0, 1), …, (a (d - 1), 1), (x, 1))`.

## Main results

* `TopComb.KSets.linear_orientationForm_ne_zero_iff`: the form is not constant if and only if the
  points are affinely independent.
* `TopComb.KSets.isSide_range_iff`: **the two sides of `d` affinely independent points** are given
  by the signs of the determinant.
* `TopComb.KSets.mem_kFacets_iff_orientationForm`: **`k`-facets by signs of determinants**.
* `TopComb.KSets.continuous_orientationForm`: the determinant depends continuously on all points.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
-/

@[expose] public section

noncomputable section

open Module Finset EuclideanSpace

namespace TopComb.KSets

variable {ι : Type*} {d k : ℕ}

/-- The vector `(x, 1)` of `ℝ^(d+1)`. -/
def appendOne (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j => x j) 1

/-- The matrix with the rows `(a i, 1)`, `i < d`, and `y`. -/
def bordered (a : Fin d → EuclideanSpace ℝ (Fin d)) (y : Fin (d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  .of (Fin.snoc (α := fun _ => Fin (d + 1) → ℝ) (fun i => appendOne (a i)) y)

private theorem bordered_eq_updateRow (a : Fin d → EuclideanSpace ℝ (Fin d))
    (y : Fin (d + 1) → ℝ) : bordered a y = (bordered a 0).updateRow (Fin.last d) y := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [bordered]
  · rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    simp [bordered]

/-- **The affine form of the hyperplane through `d` points `a i` of `ℝ^d`**: the determinant of the
matrix with the rows `(a 0, 1), …, (a (d - 1), 1), (x, 1)`. -/
def orientationForm (a : Fin d → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ where
  toFun x := (bordered a (appendOne x)).det
  linear :=
    { toFun := fun v => (bordered a (Fin.snoc (α := fun _ => ℝ) (fun j => v j) 0)).det
      map_add' := fun v w => by
        rw [bordered_eq_updateRow, bordered_eq_updateRow a (Fin.snoc _ _),
          bordered_eq_updateRow a (Fin.snoc (fun j => w j) _), ← Matrix.det_updateRow_add]
        congr 2
        ext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      map_smul' := fun c v => by
        rw [bordered_eq_updateRow, bordered_eq_updateRow a (Fin.snoc (fun j => v j) _),
          RingHom.id_apply, smul_eq_mul, ← Matrix.det_updateRow_smul]
        congr 2
        ext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp }
  map_vadd' x v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add]
    rw [bordered_eq_updateRow, bordered_eq_updateRow a (Fin.snoc _ _),
      bordered_eq_updateRow a (appendOne x), ← Matrix.det_updateRow_add]
    congr 2
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [appendOne]

theorem orientationForm_apply (a : Fin d → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : orientationForm a x = (bordered a (appendOne x)).det := rfl

/-- The form vanishes at the given points. -/
theorem orientationForm_apply_self (a : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    orientationForm a (a i) = 0 := by
  refine Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last i) ?_
  ext j
  simp [bordered]

/-- **The sign of the determinant** is not zero if and only if the `d + 1` points `a i` and `x` are
affinely independent. -/
theorem orientationForm_ne_zero_iff {a : Fin d → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} : orientationForm a x ≠ 0 ↔
      AffineIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x) := by
  let b : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc a x
  let e : EuclideanSpace ℝ (Fin d) × ℝ →ₗ[ℝ] Fin (d + 1) → ℝ :=
    { toFun := fun w => Fin.snoc (α := fun _ => ℝ) (fun j => w.1 j) w.2
      map_add' := fun v w => by
        ext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      map_smul' := fun c v => by
        ext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp }
  have he : LinearMap.ker e = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw => by
    refine Prod.ext ?_ ?_
    · ext j
      simpa [e] using congrFun hw j.castSucc
    · simpa [e] using congrFun hw (Fin.last d)
  have h1 : (bordered a (appendOne x)).row = fun i => e (b i, 1) := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [bordered, b, e, appendOne]
  rw [orientationForm_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit, h1, ← linearIndependent_prod_one_iff]
  exact e.linearIndependent_iff he

/-- The form is not constant if and only if the points `a i` are affinely independent. -/
theorem linear_orientationForm_ne_zero_iff (hd : 0 < d) {a : Fin d → EuclideanSpace ℝ (Fin d)} :
    (orientationForm a).linear ≠ 0 ↔ AffineIndependent ℝ a := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ : ∃ v, (orientationForm a).linear v ≠ 0 := by
      by_contra! h1
      exact h (LinearMap.ext h1)
    have h1 : orientationForm a (v +ᵥ a ⟨0, hd⟩) ≠ 0 := by
      rw [AffineMap.map_vadd, orientationForm_apply_self]
      simpa using hv
    have h2 := (orientationForm_ne_zero_iff.1 h1).comp_embedding Fin.castSuccEmb
    have h3 : (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a (v +ᵥ a ⟨0, hd⟩)) ∘
        Fin.castSuccEmb = a := by
      funext i
      simp
    rwa [h3] at h2
  · intro h h0
    have h1 := h.finrank_vectorSpan (n := d - 1) (by rw [Fintype.card_fin]; omega)
    obtain ⟨x, hx⟩ : ∃ x, x ∉ affineSpan ℝ (Set.range a) := by
      by_contra! h2
      have h3 : affineSpan ℝ (Set.range a) = ⊤ := by
        ext x
        simpa using h2 x
      have h4 := congrArg AffineSubspace.direction h3
      rw [direction_affineSpan, AffineSubspace.direction_top] at h4
      rw [h4, finrank_top, finrank_euclideanSpace_fin] at h1
      omega
    have h2 : AffineIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x) := by
      refine AffineIndependent.affineIndependent_of_notMem_span (i := Fin.last d) ?_ ?_
      · refine (affineIndependent_equiv (finSuccAboveEquiv (Fin.last d))).1 ?_
        have h2 : (fun i : {i // i ≠ Fin.last d} =>
            Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x i) ∘
              finSuccAboveEquiv (Fin.last d) = a := by
          funext i
          simp [finSuccAboveEquiv_apply]
        rwa [h2]
      · have h2 : Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) a x '' {i | i ≠ Fin.last d} =
            Set.range a := by
          ext y
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
            exact ⟨j, by simp⟩
          · rintro ⟨j, rfl⟩
            exact ⟨j.castSucc, Fin.castSucc_ne_last j, by simp⟩
        rwa [h2, Fin.snoc_last]
    refine orientationForm_ne_zero_iff.2 h2 ?_
    have h3 := (orientationForm a).linear_apply_vsub x (a ⟨0, hd⟩)
    rw [h0, orientationForm_apply_self] at h3
    simpa using h3.symm

/-- **The two sides of `d` affinely independent points** of `ℝ^d` are given by the signs of the
determinant. -/
theorem isSide_range_iff (hd : 0 < d) {a : Fin d → EuclideanSpace ℝ (Fin d)}
    (ha : AffineIndependent ℝ a) {H : Set (EuclideanSpace ℝ (Fin d))} : IsSide (Set.range a) H ↔
      H = {x | 0 < orientationForm a x} ∨ H = {x | orientationForm a x < 0} := by
  have hp : InGeneralPosition a := fun s _ => ha.comp_embedding (Function.Embedding.subtype _)
  have h := isSide_iff hp (T := univ) (by simp) ((linear_orientationForm_ne_zero_iff hd).2 ha)
    (fun i _ => orientationForm_apply_self a i) (H := H)
  rwa [coe_univ, Set.image_univ] at h

/-- **The `k`-facets by signs of determinants.** Let the points `p i` be in general position, and
let `t 0, …, t (d - 1)` be the elements of `T`. Then `T` with a side `H` is a `k`-facet if and only
if `H` consists of the points with positive determinant, and `k` of the determinants for the points
`p i` are positive, or the same holds for the negative sign. -/
theorem mem_kFacets_iff_orientationForm (hd : 0 < d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) {t : Fin d → ι} (ht : Function.Injective t)
    {H : Set (EuclideanSpace ℝ (Fin d))} : (univ.map ⟨t, ht⟩, H) ∈ kFacets p k ↔
      (H = {x | 0 < orientationForm (p ∘ t) x} ∧
        {i | 0 < orientationForm (p ∘ t) (p i)}.ncard = k) ∨
      (H = {x | orientationForm (p ∘ t) x < 0} ∧
        {i | orientationForm (p ∘ t) (p i) < 0}.ncard = k) := by
  refine mem_kFacets_iff hp (by simp) ((linear_orientationForm_ne_zero_iff hd).2 ?_) ?_
  · exact (hp.comp_injective ht).affineIndependent_of_card_le (by simp)
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact orientationForm_apply_self (p ∘ t) j

/-- The determinant depends continuously on all points. -/
theorem continuous_orientationForm : Continuous
    fun q : (Fin d → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      orientationForm q.1 q.2 := by
  simp only [orientationForm_apply]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp only [bordered, appendOne, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop

end TopComb.KSets
