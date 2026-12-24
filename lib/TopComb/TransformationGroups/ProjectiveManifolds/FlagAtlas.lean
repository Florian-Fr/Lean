module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TopComb.TransformationGroups.HomogeneousExamples.Flags
public import TopComb.TransformationGroups.ProjectiveManifolds.TranslatedCharts
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The complex structure on the manifold of flags

T. tom Dieck, *Transformation Groups*, I(2.13). The space `F(ℂⁿ)` of the complete flags of `ℂⁿ` is
the homogeneous space `GL(n, ℂ)/B`, where `B` is the group of the invertible upper triangular
matrices. Let `N` be the set of the lower triangular matrices with diagonal entries `1`; it is a
complex vector space of dimension `n (n - 1)/2` with the entries below the diagonal as coordinates.
The map `N → F(ℂⁿ)` which sends `L` to the image under `L` of the standard flag is an open
embedding: `A B` meets `N` exactly if the leading principal minors of `A` do not vanish, and then in
one matrix, whose entries are rational functions of the entries of `A`. The images of this open cell
under the elements of `GL(n, ℂ)` cover `F(ℂⁿ)` and form a holomorphic atlas.

* `TopComb.isManifold_flags`: `F(ℂⁿ)` is a complex manifold.
* `TopComb.contMDiffAt_of_eventually_eq_smul_standardFlag`: a map into `F(ℂⁿ)` which is given near a
  point by an invertible matrix depending holomorphically on the parameter is holomorphic.
* `TopComb.contMDiff_smul_standardFlag`: the projection `GL(n, ℂ) → GL(n, ℂ)/B ≅ F(ℂⁿ)` is
  holomorphic.
* `TopComb.isSubmersion_smul_standardFlag`, `TopComb.maximalAtlas_flags_unique`: this projection is
  a submersion, and the complex structure is determined by this property.
* `TopComb.contMDiffSMul_flags`: the action of `GL(n, ℂ)` on `F(ℂⁿ)` is holomorphic.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix TauCeti Topology TopComb.Geometry

open scoped Manifold ContDiff TopComb.HomogeneousExamples

namespace TopComb

/-! ### The factorization into a lower and an upper triangular matrix -/

section Algebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix whose columns with index at most `j` are those of `A`, and whose other columns are
those of the identity matrix. Its determinant is the leading principal minor of `A` with `j + 1`
rows. -/
def leadingColumns (A : Matrix (Fin n) (Fin n) K) (j : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i l => if l ≤ j then A i l else (1 : Matrix (Fin n) (Fin n) K) i l

/-- The lower triangular matrix with diagonal entries `1` and given entries below the diagonal. -/
def lowerUnitriangular (a : {p : Fin n × Fin n // p.2 < p.1} → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if h : j < i then a ⟨(i, j), h⟩ else (1 : Matrix (Fin n) (Fin n) K) i j

/-- For a matrix `A` whose leading principal minors do not vanish: the entries below the diagonal of
the lower triangular factor of `A` with diagonal entries `1`. -/
def lowerCoords (A : Matrix (Fin n) (Fin n) K) : {p : Fin n × Fin n // p.2 < p.1} → K :=
  fun p => -(leadingColumns A p.1.2)⁻¹ p.1.1 p.1.2

/-- The entries of `leadingColumns A j`. -/
theorem leadingColumns_apply (A : Matrix (Fin n) (Fin n) K) (j i l : Fin n) :
    leadingColumns A j i l = if l ≤ j then A i l else (1 : Matrix (Fin n) (Fin n) K) i l :=
  rfl

/-- The entries of `lowerUnitriangular a` below the diagonal. -/
theorem lowerUnitriangular_of_lt (a : {p : Fin n × Fin n // p.2 < p.1} → K) {i j : Fin n}
    (h : j < i) : lowerUnitriangular a i j = a ⟨(i, j), h⟩ :=
  dite_eq_left h

/-- The entries of `lowerUnitriangular a` on and above the diagonal. -/
theorem lowerUnitriangular_of_le (a : {p : Fin n × Fin n // p.2 < p.1} → K) {i j : Fin n}
    (h : i ≤ j) : lowerUnitriangular a i j = (1 : Matrix (Fin n) (Fin n) K) i j :=
  dite_eq_right (not_lt.2 h)

/-- The leading columns of the identity matrix. -/
theorem leadingColumns_one (j : Fin n) :
    leadingColumns (1 : Matrix (Fin n) (Fin n) K) j = 1 := by
  ext i l
  rw [leadingColumns_apply, ite_self]

/-- If `B` is upper triangular, then the leading columns of `A B` are the products of the leading
columns of `A` and `B`. -/
theorem leadingColumns_mul (A : Matrix (Fin n) (Fin n) K) {B : Matrix (Fin n) (Fin n) K}
    (hB : B.IsUpperTriangular) (j : Fin n) :
    leadingColumns (A * B) j = leadingColumns A j * leadingColumns B j := by
  ext i l
  rw [Matrix.mul_apply, leadingColumns_apply]
  by_cases hl : l ≤ j
  · rw [ite_eq_left hl, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [leadingColumns_apply, leadingColumns_apply, ite_eq_left hl]
    by_cases hm : m ≤ l
    · rw [ite_eq_left (hm.trans hl)]
    · rw [hB (not_le.1 hm), mul_zero, mul_zero]
  · rw [ite_eq_right hl, Finset.sum_eq_single l]
    · simp [leadingColumns_apply, hl]
    · intro m _ hm
      rw [leadingColumns_apply B, ite_eq_right hl, Matrix.one_apply_ne hm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ l) h

/-- A lower triangular matrix with diagonal entries `1` has determinant `1`. -/
theorem det_lowerUnitriangular (a : {p : Fin n × Fin n // p.2 < p.1} → K) :
    (lowerUnitriangular a).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun i _ => by
      rw [lowerUnitriangular_of_le a le_rfl, Matrix.one_apply_eq]
  · intro i j hij
    have h : i < j := hij
    rw [lowerUnitriangular_of_le a h.le, Matrix.one_apply_ne h.ne]

/-- The leading principal minors of a lower triangular matrix with diagonal entries `1` are `1`. -/
theorem det_leadingColumns_lowerUnitriangular (a : {p : Fin n × Fin n // p.2 < p.1} → K)
    (j : Fin n) : (leadingColumns (lowerUnitriangular a) j).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [leadingColumns_apply, lowerUnitriangular_of_le a le_rfl, ite_self, Matrix.one_apply_eq]
  · intro i l hil
    have h : i < l := hil
    rw [leadingColumns_apply, lowerUnitriangular_of_le a h.le, ite_self, Matrix.one_apply_ne h.ne]

/-- If the leading principal minors of `A` do not vanish, then `A B` is, for some upper triangular
matrix `B`, the lower triangular matrix with diagonal entries `1` and the entries `lowerCoords A`
below the diagonal. -/
theorem exists_mul_eq_lowerUnitriangular {A : Matrix (Fin n) (Fin n) K}
    (hA : ∀ j, (leadingColumns A j).det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) K, B.IsUpperTriangular ∧
      A * B = lowerUnitriangular (lowerCoords A) := by
  refine ⟨Matrix.of fun l j => if l ≤ j then (leadingColumns A j)⁻¹ l j else 0, ?_, ?_⟩
  · intro i j hij
    exact ite_eq_right (not_le.2 hij)
  · ext i j
    have h1 : ∑ l, leadingColumns A j i l * (leadingColumns A j)⁻¹ l j =
        (1 : Matrix (Fin n) (Fin n) K) i j := by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hA j))]
    have h2 (l : Fin n) : leadingColumns A j i l * (leadingColumns A j)⁻¹ l j =
        A i l * (if l ≤ j then (leadingColumns A j)⁻¹ l j else 0) +
          (1 : Matrix (Fin n) (Fin n) K) i l *
            (if l ≤ j then 0 else (leadingColumns A j)⁻¹ l j) := by
      rw [leadingColumns_apply]
      split_ifs <;> simp
    simp only [h2, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    by_cases hij : j < i
    · rw [lowerUnitriangular_of_lt _ hij, lowerCoords]
      rw [ite_eq_right (not_le.2 hij), ite_eq_right hij.ne'] at h1
      exact eq_neg_of_add_eq_zero_left h1
    · rw [lowerUnitriangular_of_le _ (not_lt.1 hij), Matrix.one_apply]
      rwa [ite_eq_left (not_lt.1 hij), add_zero] at h1

/-- If `A B` is lower triangular with diagonal entries `1` for an upper triangular matrix `B`, and
the leading principal minors of `A` do not vanish, then the entries of `A B` below the diagonal are
`lowerCoords A`. -/
theorem lowerCoords_eq_of_mul_eq {A B : Matrix (Fin n) (Fin n) K}
    (hA : ∀ j, (leadingColumns A j).det ≠ 0) (hB : B.IsUpperTriangular)
    {a : {p : Fin n × Fin n // p.2 < p.1} → K} (h : A * B = lowerUnitriangular a) :
    lowerCoords A = a := by
  funext ⟨⟨i, j⟩, hij⟩
  have hij' : j < i := hij
  let d : Fin n → K := fun l => if l ≤ j then B l j else -lowerUnitriangular a l j
  have hd : leadingColumns A j *ᵥ d = fun i' => (1 : Matrix (Fin n) (Fin n) K) i' j := by
    funext i'
    have h1 : ∑ l, A i' l * B l j = lowerUnitriangular a i' j := by
      rw [← Matrix.mul_apply, h]
    have h2 (l : Fin n) : leadingColumns A j i' l * d l = A i' l * B l j -
        (1 : Matrix (Fin n) (Fin n) K) i' l * (if l ≤ j then 0 else lowerUnitriangular a l j) := by
      simp only [leadingColumns_apply, d]
      by_cases hl : l ≤ j
      · simp [hl]
      · simp [hl, hB (not_le.1 hl)]
    change ∑ l, leadingColumns A j i' l * d l = _
    simp only [h2, Finset.sum_sub_distrib, h1, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hi : i' ≤ j
    · rw [ite_eq_left hi, sub_zero, lowerUnitriangular_of_le a hi, Matrix.one_apply]
    · rw [ite_eq_right hi, sub_self, ite_eq_right (not_le.1 hi).ne']
  have h3 : d = (leadingColumns A j)⁻¹ *ᵥ fun i' => (1 : Matrix (Fin n) (Fin n) K) i' j := by
    rw [← hd, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hA j)),
      Matrix.one_mulVec]
  have h4 := congrFun h3 i
  have h5 : ((leadingColumns A j)⁻¹ *ᵥ fun i' => (1 : Matrix (Fin n) (Fin n) K) i' j) i =
      (leadingColumns A j)⁻¹ i j := by
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [h5] at h4
  change -(leadingColumns A j)⁻¹ i j = _
  rw [← h4]
  simp only [d]
  rw [ite_eq_right (not_le.2 hij'), neg_neg, lowerUnitriangular_of_lt a hij']

/-- The lower triangular matrix with diagonal entries `1` and given entries below the diagonal, as
an element of the general linear group. -/
def lowerUnitriangularGL (a : {p : Fin n × Fin n // p.2 < p.1} → K) : GL (Fin n) K :=
  GeneralLinearGroup.mkOfDetNeZero (lowerUnitriangular a)
    (by rw [det_lowerUnitriangular]; exact one_ne_zero)

/-- The matrix of `lowerUnitriangularGL a`. -/
theorem coe_lowerUnitriangularGL (a : {p : Fin n × Fin n // p.2 < p.1} → K) :
    (lowerUnitriangularGL a).1 = lowerUnitriangular a :=
  rfl

/-- The entries `0` below the diagonal belong to the identity matrix. -/
theorem lowerUnitriangularGL_zero :
    lowerUnitriangularGL (0 : {p : Fin n × Fin n // p.2 < p.1} → K) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change lowerUnitriangular (0 : {p : Fin n × Fin n // p.2 < p.1} → K) i j = _
  rcases lt_or_ge j i with h | h
  · rw [lowerUnitriangular_of_lt _ h]
    exact (Matrix.one_apply_ne h.ne').symm
  · exact lowerUnitriangular_of_le _ h

end Algebra

/-! ### The open cell -/

section Cell

variable {n : ℕ}

/-- The matrices `A` and `A'` send the standard flag to the same flag exactly if `A' = A B` with an
upper triangular matrix `B`. -/
theorem smul_standardFlag_eq_smul_standardFlag_iff (A A' : GL (Fin n) ℂ) :
    A • standardFlag n = A' • standardFlag n ↔
      ∃ B : GL (Fin n) ℂ, B.1.IsUpperTriangular ∧ A * B = A' := by
  constructor
  · intro h
    refine ⟨A⁻¹ * A', ?_, mul_inv_cancel_left A A'⟩
    rw [← UpperTriangularGroup.mem_iff, ← stabilizer_standardFlag, mem_stabilizer_iff, mul_smul,
      ← h, inv_smul_smul]
  · rintro ⟨B, hB, rfl⟩
    rw [← UpperTriangularGroup.mem_iff, ← stabilizer_standardFlag, mem_stabilizer_iff] at hB
    rw [mul_smul, hB]

/-- The flag with coordinates `a` in the cell translated by `g`: the image of the standard flag
under `g L`, where `L` is lower triangular with diagonal entries `1` and entries `a` below the
diagonal. -/
def flagCell (g : GL (Fin n) ℂ) (a : {p : Fin n × Fin n // p.2 < p.1} → ℂ) : Flags n :=
  (g * lowerUnitriangularGL a) • standardFlag n

/-- The image of the standard flag under `A` is the flag with coordinates `a` in the cell
translated by `g` exactly if the leading principal minors of `g⁻¹ A` do not vanish and the lower
triangular factor of `g⁻¹ A` has the entries `a`. -/
theorem smul_standardFlag_eq_flagCell_iff (g A : GL (Fin n) ℂ)
    (a : {p : Fin n × Fin n // p.2 < p.1} → ℂ) :
    A • standardFlag n = flagCell g a ↔
      (∀ j, (leadingColumns (g⁻¹ * A).1 j).det ≠ 0) ∧ lowerCoords (g⁻¹ * A).1 = a := by
  have h0 : A • standardFlag n = flagCell g a ↔
      (g⁻¹ * A) • standardFlag n = lowerUnitriangularGL a • standardFlag n := by
    rw [flagCell, mul_smul, mul_smul, inv_smul_eq_iff]
  rw [h0]
  generalize g⁻¹ * A = C
  constructor
  · intro h
    obtain ⟨B, hB, h1⟩ := (smul_standardFlag_eq_smul_standardFlag_iff _ _).1 h
    have h2 : C.1 * B.1 = lowerUnitriangular a := congrArg Units.val h1
    have h3 : ∀ j, (leadingColumns C.1 j).det ≠ 0 := fun j h4 => by
      have h5 := det_leadingColumns_lowerUnitriangular a j
      rw [← h2, leadingColumns_mul _ hB, Matrix.det_mul, h4, zero_mul] at h5
      exact zero_ne_one h5
    exact ⟨h3, lowerCoords_eq_of_mul_eq h3 hB h2⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨B, hB, h1⟩ := exists_mul_eq_lowerUnitriangular h
    have h2 : B.det ≠ 0 := fun h3 => by
      have h4 := det_lowerUnitriangular (lowerCoords C.1)
      rw [← h1, Matrix.det_mul, h3, mul_zero] at h4
      exact zero_ne_one h4
    exact (smul_standardFlag_eq_smul_standardFlag_iff _ _).2
      ⟨GeneralLinearGroup.mkOfDetNeZero B h2, hB, Units.ext h1⟩

/-- The coordinates determine the flag in the cell. -/
theorem flagCell_injective (g : GL (Fin n) ℂ) : Function.Injective (flagCell g) := fun a b h => by
  rw [← ((smul_standardFlag_eq_flagCell_iff g _ a).1 rfl).2]
  exact ((smul_standardFlag_eq_flagCell_iff g _ b).1 h).2

/-- The flag with coordinates `0` in the cell translated by `g` is the image of the standard flag
under `g`. -/
theorem flagCell_zero (g : GL (Fin n) ℂ) : flagCell g 0 = g • standardFlag n := by
  rw [flagCell, lowerUnitriangularGL_zero, mul_one]

/-- Every flag lies in one of the translated cells. -/
theorem exists_mem_range_flagCell (F : Flags n) : ∃ g, F ∈ range (flagCell g) := by
  obtain ⟨g, hg⟩ := exists_smul_eq (GL (Fin n) ℂ) (standardFlag n) F
  exact ⟨g, 0, (flagCell_zero g).trans hg⟩

/-- The entries of `lowerUnitriangular a` depend analytically on `a`. -/
theorem contDiff_lowerUnitriangular_apply (r : ℕ∞ω) (i j : Fin n) :
    ContDiff ℂ r fun a : {p : Fin n × Fin n // p.2 < p.1} → ℂ => lowerUnitriangular a i j := by
  by_cases h : j < i
  · simp only [lowerUnitriangular_of_lt _ h]
    exact contDiff_apply ℂ (fun _ => ℂ) _
  · simp only [lowerUnitriangular_of_le _ (not_lt.1 h)]
    exact contDiff_const

/-- The entries of the matrix `leadingColumns A j` are analytic functions of the entries of `A`. -/
theorem contDiff_leadingColumns_apply (r : ℕ∞ω) (j i l : Fin n) :
    ContDiff ℂ r fun f : Fin n → Fin n → ℂ => leadingColumns (Matrix.of f) j i l := by
  simp only [leadingColumns_apply]
  by_cases h : l ≤ j
  · simp only [ite_eq_left h, Matrix.of_apply]
    exact contDiff_apply_apply ℂ i l
  · simp only [ite_eq_right h]
    exact contDiff_const

/-- The entries of the lower triangular factor of `A` are rational functions of the entries of `A`,
and holomorphic where the leading principal minors do not vanish. -/
theorem contDiffAt_lowerCoords (r : ℕ∞ω) {f : Fin n → Fin n → ℂ}
    (hf : ∀ j, (leadingColumns (Matrix.of f) j).det ≠ 0) :
    ContDiffAt ℂ r (fun g : Fin n → Fin n → ℂ => lowerCoords (Matrix.of g)) f := by
  refine contDiffAt_pi.2 fun p => ?_
  have hdet : ContDiff ℂ r fun g : Fin n → Fin n → ℂ =>
      (leadingColumns (Matrix.of g) p.1.2).det :=
    ContDiff.matrix_det fun i l => contDiff_leadingColumns_apply r p.1.2 i l
  have hadj : ContDiff ℂ r fun g : Fin n → Fin n → ℂ =>
      (leadingColumns (Matrix.of g) p.1.2).adjugate p.1.1 p.1.2 := by
    simp only [Matrix.adjugate_apply]
    refine ContDiff.matrix_det fun a b => ?_
    by_cases ha : a = p.1.2
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simp only [Matrix.updateRow_ne ha]
      exact contDiff_leadingColumns_apply r p.1.2 a b
  have h : (fun g : Fin n → Fin n → ℂ => lowerCoords (Matrix.of g) p) = fun g =>
      -(((leadingColumns (Matrix.of g) p.1.2).det)⁻¹ *
        (leadingColumns (Matrix.of g) p.1.2).adjugate p.1.1 p.1.2) := by
    funext g
    simp only [lowerCoords, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [h]
  exact ((hdet.contDiffAt.inv (hf _)).mul hadj.contDiffAt).neg

/-- The set of the matrices whose leading principal minors do not vanish is open. -/
theorem isOpen_det_leadingColumns_ne_zero :
    IsOpen {f : Fin n → Fin n → ℂ | ∀ j, (leadingColumns (Matrix.of f) j).det ≠ 0} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_ne.preimage
    (ContDiff.matrix_det (n := 0) fun i l => contDiff_leadingColumns_apply 0 j i l).continuous

/-- The lower triangular matrix with diagonal entries `1` and entries `a` below the diagonal depends
continuously on `a`, as an element of `GL(n, ℂ)`. -/
theorem continuous_lowerUnitriangularGL :
    Continuous (lowerUnitriangularGL : ({p : Fin n × Fin n // p.2 < p.1} → ℂ) → _) := by
  have h : Continuous (lowerUnitriangular : ({p : Fin n × Fin n // p.2 < p.1} → ℂ) → _) :=
    continuous_pi fun i => continuous_pi fun j =>
      (contDiff_lowerUnitriangular_apply 0 i j).continuous
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  have h' : (fun a : {p : Fin n × Fin n // p.2 < p.1} → ℂ =>
      ((lowerUnitriangularGL a)⁻¹).1) = fun a => (lowerUnitriangular a).adjugate := by
    funext a
    rw [Matrix.coe_units_inv, coe_lowerUnitriangularGL, Matrix.inv_def, det_lowerUnitriangular,
      Ring.inverse_one, one_smul]
  exact h'.symm ▸ h.matrix_adjugate

/-- The map `A ↦ A F₀` from `GL(n, ℂ)` to the space of flags, where `F₀` is the standard flag, is
open. -/
theorem isOpenMap_smul_standardFlag :
    IsOpenMap fun A : GL (Fin n) ℂ => A • standardFlag n := by
  have h := (flagsGLEquivariantHomeomorph n).toHomeomorph.isOpenMap.comp
    (QuotientGroup.isOpenMap_coe (N := upperTriangularGroup (Fin n) ℂ))
  have h' : (fun A : GL (Fin n) ℂ => A • standardFlag n) =
      (flagsGLEquivariantHomeomorph n).toHomeomorph ∘ QuotientGroup.mk :=
    funext fun A => (flagsGLEquivariantHomeomorph_mk A).symm
  rw [h']
  exact h

/-- **The open cell of the space of flags.** The map which sends the entries below the diagonal of a
lower triangular matrix `L` with diagonal entries `1` to the image of the standard flag under `g L`
is an open embedding. -/
theorem isOpenEmbedding_flagCell (g : GL (Fin n) ℂ) : IsOpenEmbedding (flagCell g) := by
  refine .of_continuous_injective_isOpenMap ((continuous_const.mul
    continuous_lowerUnitriangularGL).smul continuous_const) (flagCell_injective g) fun s hs => ?_
  let φ : GL (Fin n) ℂ → Fin n → Fin n → ℂ := fun A i l => (g⁻¹ * A).1 i l
  have hφ : Continuous φ := continuous_pi fun i => continuous_pi fun l =>
    (Units.continuous_val.comp (continuous_const.mul continuous_id)).matrix_elem i l
  let U : Set (Fin n → Fin n → ℂ) := {f | ∀ j, (leadingColumns (Matrix.of f) j).det ≠ 0}
  have hU : IsOpen (U ∩ (fun f => lowerCoords (Matrix.of f)) ⁻¹' s) :=
    ContinuousOn.isOpen_inter_preimage
      (fun f hf => (contDiffAt_lowerCoords 0 hf).continuousAt.continuousWithinAt)
      isOpen_det_leadingColumns_ne_zero hs
  have h : flagCell g '' s = (fun A : GL (Fin n) ℂ => A • standardFlag n) ''
      (φ ⁻¹' (U ∩ (fun f => lowerCoords (Matrix.of f)) ⁻¹' s)) := by
    ext F
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := (smul_standardFlag_eq_flagCell_iff g _ a).1 rfl
      refine ⟨g * lowerUnitriangularGL a, ⟨h1, ?_⟩, rfl⟩
      change lowerCoords (g⁻¹ * (g * lowerUnitriangularGL a)).1 ∈ s
      rwa [h2]
    · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
      exact ⟨_, h2, ((smul_standardFlag_eq_flagCell_iff g A _).2 ⟨h1, rfl⟩).symm⟩
  rw [h]
  exact isOpenMap_smul_standardFlag _ (hU.preimage hφ)

/-- The chart of the space of flags whose inverse sends the coordinates `a` to the flag with
coordinates `a` in the cell translated by `g`. -/
def flagChart (g : GL (Fin n) ℂ) :
    OpenPartialHomeomorph (Flags n) ({p : Fin n × Fin n // p.2 < p.1} → ℂ) :=
  ((isOpenEmbedding_flagCell g).toOpenPartialHomeomorph (flagCell g)).symm

/-- The domain of the chart is the translated cell. -/
theorem flagChart_source (g : GL (Fin n) ℂ) : (flagChart g).source = range (flagCell g) := by
  simp [flagChart]

/-- The chart takes all values. -/
theorem flagChart_target (g : GL (Fin n) ℂ) : (flagChart g).target = univ := by
  simp [flagChart]

/-- The inverse of the chart sends `a` to the flag with coordinates `a`. -/
theorem flagChart_symm_apply (g : GL (Fin n) ℂ) (a : {p : Fin n × Fin n // p.2 < p.1} → ℂ) :
    (flagChart g).symm a = flagCell g a := by
  simp [flagChart]

/-- The chart sends the flag with coordinates `a` to `a`. -/
theorem flagChart_flagCell (g : GL (Fin n) ℂ) (a : {p : Fin n × Fin n // p.2 < p.1} → ℂ) :
    flagChart g (flagCell g a) = a := by
  rw [← flagChart_symm_apply]
  exact (flagChart g).right_inv (by rw [flagChart_target]; exact mem_univ _)

end Cell

/-! ### The complex manifold -/

section Manifold

variable {n : ℕ}

/-- The atlas of the space of flags consists of the charts of the translated cells. -/
instance flagChartedSpace :
    ChartedSpace ({p : Fin n × Fin n // p.2 < p.1} → ℂ) (Flags n) where
  atlas := range flagChart
  chartAt F := flagChart (exists_mem_range_flagCell F).choose
  mem_chart_source F := by
    rw [flagChart_source]
    exact (exists_mem_range_flagCell F).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The entries of `h L`, where `L` is the lower triangular matrix with entries `a`, depend
analytically on `a`. -/
theorem contDiff_mul_lowerUnitriangularGL (r : ℕ∞ω) (h : GL (Fin n) ℂ) :
    ContDiff ℂ r fun a : {p : Fin n × Fin n // p.2 < p.1} → ℂ =>
      (fun i l => (h * lowerUnitriangularGL a).1 i l : Fin n → Fin n → ℂ) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun l => ?_
  have h1 : (fun a : {p : Fin n × Fin n // p.2 < p.1} → ℂ => (h * lowerUnitriangularGL a).1 i l) =
      fun a => ∑ j, h.1 i j * lowerUnitriangular a j l :=
    rfl
  rw [h1]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_lowerUnitriangular_apply r j l)

/-- **The space of the complete flags of `ℂⁿ` is a complex manifold** of dimension `n (n - 1)/2`. -/
instance isManifold_flags (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (Flags n) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩ a ha
  have h1 : flagCell g a ∈ (flagChart g').source := by
    have h : (flagChart g).symm a ∈ (flagChart g').source := ha.1.2
    rwa [flagChart_symm_apply] at h
  rw [flagChart_source] at h1
  obtain ⟨b, hb⟩ := h1
  have h2 := ((smul_standardFlag_eq_flagCell_iff g' _ b).1 hb.symm).1
  rw [← mul_assoc] at h2
  have h3 : ContDiffAt ℂ r (fun c => lowerCoords ((g'⁻¹ * g) * lowerUnitriangularGL c).1) a :=
    ContDiffAt.comp (g := fun f : Fin n → Fin n → ℂ => lowerCoords (Matrix.of f)) a
      (contDiffAt_lowerCoords r h2) (contDiff_mul_lowerUnitriangularGL r _).contDiffAt
  refine (h3.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [((isOpen_det_leadingColumns_ne_zero (n := n)).preimage
    (contDiff_mul_lowerUnitriangularGL 0 (g'⁻¹ * g)).continuous).mem_nhds h2] with c hc
  change flagChart g' ((flagChart g).symm c) = _
  have h4 : flagCell g c = flagCell g' (lowerCoords ((g'⁻¹ * g) * lowerUnitriangularGL c).1) :=
    (smul_standardFlag_eq_flagCell_iff g' _ _).2 (by rw [← mul_assoc]; exact ⟨hc, rfl⟩)
  rw [flagChart_symm_apply, h4, flagChart_flagCell]

/-- The space of the complete flags of `ℂⁿ` is, with the same charts, a real analytic manifold. -/
theorem isManifold_real_flags (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (Flags n) :=
  (isManifold_flags (n := n) r).restrictScalars ℝ

/-- The dimension of the complex manifold of flags is the number of the pairs `j < i`, which is
`n (n - 1)/2`. -/
theorem finrank_flagCoordinates (n : ℕ) :
    Module.finrank ℂ ({p : Fin n × Fin n // p.2 < p.1} → ℂ) = n * (n - 1) / 2 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have h : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      ∑ i : Fin n, (i : ℕ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter, ← Fin.card_Iio i]
    exact congrArg Finset.card (Finset.ext fun j => by simp)
  rw [h, Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id]

/-- The charts of the translated cells belong to the manifold structure. -/
theorem flagChart_mem_maximalAtlas (r : ℕ∞ω) (g : GL (Fin n) ℂ) :
    flagChart g ∈ IsManifold.maximalAtlas 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r
      (Flags n) :=
  IsManifold.subset_maximalAtlas (mem_range_self g)

/-- The map which sends `a` to the flag with coordinates `a` in a translated cell is holomorphic. -/
theorem contMDiff_flagCell (r : ℕ∞ω) (g : GL (Fin n) ℂ) :
    ContMDiff 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ)
      𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (flagCell g) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (flagChart_mem_maximalAtlas r g)
  rw [flagChart_target, contMDiffOn_univ] at h
  exact h.congr fun a => (flagChart_symm_apply g a).symm

section HolomorphicMaps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Let `Φ` be a map into the space of flags. If `Φ(y)` is for `y` near `x` the image of the
standard flag under an invertible matrix `G(y)` whose entries are `C^r` functions of `y`, then `Φ`
is of class `C^r` at `x`. -/
theorem contMDiffAt_of_eventually_eq_smul_standardFlag {Φ : M → Flags n} {G : M → GL (Fin n) ℂ}
    {x : M} {r : ℕ∞ω}
    (hG : ∀ i j, ContMDiffAt I 𝓘(ℂ, ℂ) r (fun y => (G y).1 i j) x)
    (hΦ : ∀ᶠ y in 𝓝 x, Φ y = G y • standardFlag n) :
    ContMDiffAt I 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r Φ x := by
  have h1 : ContMDiffAt I 𝓘(ℂ, Fin n → Fin n → ℂ) r
      (fun y => (fun i l => ((G x)⁻¹ * G y).1 i l : Fin n → Fin n → ℂ)) x := by
    refine contMDiffAt_pi_module_iff.2 fun i => contMDiffAt_pi_module_iff.2 fun l => ?_
    have h : (fun y => ((G x)⁻¹ * G y).1 i l) = fun y => ∑ j, ((G x)⁻¹).1 i j * (G y).1 j l :=
      rfl
    rw [h]
    exact ContMDiffAt.sum fun j _ =>
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp x (hG j l)
  have h2 : ∀ j, (leadingColumns ((G x)⁻¹ * G x).1 j).det ≠ 0 := fun j => by
    rw [inv_mul_cancel, Units.val_one, leadingColumns_one, Matrix.det_one]
    exact one_ne_zero
  have h3 : ContMDiffAt I 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r
      (fun y => lowerCoords ((G x)⁻¹ * G y).1) x :=
    (contDiffAt_lowerCoords r h2).contMDiffAt.comp x h1
  refine (((contMDiff_flagCell r (G x)) _).comp x h3).congr_of_eventuallyEq ?_
  filter_upwards [hΦ, h1.continuousAt.preimage_mem_nhds
    (isOpen_det_leadingColumns_ne_zero.mem_nhds h2)] with y hy hyu
  rw [hy]
  exact (smul_standardFlag_eq_flagCell_iff _ _ _).2 ⟨hyu, rfl⟩

end HolomorphicMaps

/-- Near every flag `F₀` the flags `F` are the images of the standard flag under invertible matrices
whose entries are holomorphic functions of `F`. So the projection `GL(n, ℂ) → GL(n, ℂ)/B` has
holomorphic local sections. -/
theorem exists_contMDiffAt_matrix (r : ℕ∞ω) (F₀ : Flags n) :
    ∃ G : Flags n → GL (Fin n) ℂ,
      (∀ i j, ContMDiffAt 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) 𝓘(ℂ, ℂ) r
        (fun F => (G F).1 i j) F₀) ∧ ∀ᶠ F in 𝓝 F₀, F = G F • standardFlag n := by
  obtain ⟨g, hg⟩ := exists_mem_range_flagCell F₀
  rw [← flagChart_source] at hg
  have hn : (flagChart g).source ∈ 𝓝 F₀ := (flagChart g).open_source.mem_nhds hg
  refine ⟨fun F => g * lowerUnitriangularGL (flagChart g F), fun i j => ?_, ?_⟩
  · have h1 : ContDiff ℂ r fun a : {p : Fin n × Fin n // p.2 < p.1} → ℂ =>
        (g * lowerUnitriangularGL a).1 i j :=
      (contDiff_apply_apply ℂ i j).comp (contDiff_mul_lowerUnitriangularGL r g)
    exact h1.contMDiff.contMDiffAt.comp F₀
      ((contMDiffOn_of_mem_maximalAtlas (flagChart_mem_maximalAtlas r g)).contMDiffAt hn)
  · filter_upwards [hn] with F hF
    have h := (flagChart g).left_inv hF
    rw [flagChart_symm_apply] at h
    exact h.symm

/-- Every element of `GL(n, ℂ)` acts on the space of flags by a holomorphic map. -/
instance contMDiffConstSMul_flags (r : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (GL (Fin n) ℂ) (Flags n) where
  contMDiff_const_smul A F₀ := by
    obtain ⟨G, hG, hG'⟩ := exists_contMDiffAt_matrix r F₀
    refine contMDiffAt_of_eventually_eq_smul_standardFlag (G := fun F => A * G F)
      (fun i l => ?_) ?_
    · have h : (fun F => (A * G F).1 i l) = fun F => ∑ j, A.1 i j * (G F).1 j l :=
        rfl
      rw [h]
      exact ContMDiffAt.sum fun j _ =>
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp F₀ (hG j l)
    · filter_upwards [hG'] with F hF
      conv_lhs => rw [hF]
      exact (mul_smul A (G F) _).symm

/-- Every unitary matrix acts on the space of flags `F(ℂⁿ) ≅ U(n)/T(n)` by a holomorphic map. -/
instance contMDiffConstSMul_unitary_flags (r : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (unitaryGroup (Fin n) ℂ)
      (Flags n) where
  contMDiff_const_smul A :=
    contMDiff_const_smul (M := Flags n) (Unitary.toUnits A : GL (Fin n) ℂ)

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The entries of an invertible matrix are holomorphic functions on `GL(n, ℂ)`. -/
theorem contMDiff_gl_apply (r : ℕ∞ω) (i j : Fin n) :
    ContMDiff 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℂ, ℂ) r fun A : GL (Fin n) ℂ => A.1 i j :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).contMDiff.comp
    Units.contMDiff_val

/-- **The projection `GL(n, ℂ) → GL(n, ℂ)/B ≅ F(ℂⁿ)`, which sends `A` to the image of the standard
flag under `A`, is holomorphic.** -/
theorem contMDiff_smul_standardFlag (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r
      fun A : GL (Fin n) ℂ => A • standardFlag n := fun A =>
  contMDiffAt_of_eventually_eq_smul_standardFlag (G := id)
    (fun i j => (contMDiff_gl_apply r i j) A) (.of_forall fun _ => rfl)

/-- **The projection `GL(n, ℂ) → GL(n, ℂ)/B ≅ F(ℂⁿ)` is a holomorphic submersion.** -/
theorem isSubmersion_smul_standardFlag {r : ℕ∞ω} (hr : 1 ≤ r) :
    Manifold.IsSubmersion 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ)
      r fun A : GL (Fin n) ℂ => A • standardFlag n := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  refine ((contMDiff_smul_standardFlag r).isSubmersionOfComplement_of_surjective_mfderiv hr
    fun A => ?_).isSubmersion
  -- The map `L ↦ A L` on the lower triangular matrices is a lift of the cell translated by `A`.
  let σ : ({p : Fin n × Fin n // p.2 < p.1} → ℂ) → GL (Fin n) ℂ :=
    fun a => A * lowerUnitriangularGL a
  have hσ : ContMDiff 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ)
      𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) r σ :=
    .of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      ((LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap).contMDiff.comp
        (contDiff_mul_lowerUnitriangularGL r A).contMDiff)
  have hσ0 : σ 0 = A := (congrArg (A * ·) lowerUnitriangularGL_zero).trans (mul_one A)
  have h1 : IsLocalDiffeomorphAt 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ)
      𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (flagCell A) 0 := by
    have h2 := (flagChart A).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (flagChart_mem_maximalAtlas r A) (y := 0) (by rw [flagChart_target]; exact mem_univ _)
    rwa [show ⇑(flagChart A).symm = flagCell A from funext (flagChart_symm_apply A)] at h2
  have h3 := mfderiv_comp (I' := 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ))
    (g := fun A : GL (Fin n) ℂ => A • standardFlag n) (f := σ) 0
    (((contMDiff_smul_standardFlag r) _).mdifferentiableAt hr0) ((hσ 0).mdifferentiableAt hr0)
  have h4 : Function.Surjective (mfderiv 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ)
      𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) (flagCell A) 0) :=
    (h1.mfderivToContinuousLinearEquiv hr0).surjective
  have h5 : Function.Surjective (mfderiv 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ)
      𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) (fun A : GL (Fin n) ℂ => A • standardFlag n)
        (σ 0)) := fun v => by
    obtain ⟨w, hw⟩ := h4 v
    exact ⟨_, (DFunLike.congr_fun h3 w).symm.trans hw⟩
  rwa [hσ0] at h5

/-- **The complex structure of `GL(n, ℂ)/B ≅ F(ℂⁿ)` is unique.** Every structure `c` of a complex
manifold on the space of flags, with the same model space, for which the projection
`GL(n, ℂ) → GL(n, ℂ)/B ≅ F(ℂⁿ)` is a holomorphic submersion has the same maximal atlas as the
structure in `TopComb.isManifold_flags`. -/
theorem maximalAtlas_flags_unique {r : ℕ∞ω} (hr : 1 ≤ r) :
    let A := IsManifold.maximalAtlas 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (Flags n)
    ∀ c : ChartedSpace ({p : Fin n × Fin n // p.2 < p.1} → ℂ) (Flags n),
      (letI := c; IsManifold 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (Flags n)) →
      (letI := c; Manifold.IsSubmersion 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ)
        𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r
          fun A : GL (Fin n) ℂ => A • standardFlag n) →
      (letI := c; IsManifold.maximalAtlas 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r
        (Flags n)) = A :=
  have h := isManifold_flags (n := n) r
  fun c h₁ h₂ => maximalAtlas_eq_of_isSubmersion
    (exists_smul_eq (GL (Fin n) ℂ) (standardFlag n)) c _ h₁ h h₂ (isSubmersion_smul_standardFlag hr)

/-- **The action of `GL(n, ℂ)` on the space of the complete flags of `ℂⁿ` is holomorphic.** Here
`GL(n, ℂ)` is an open subset of the vector space of all matrices. -/
theorem contMDiffSMul_flags (r : ℕ∞ω) :
    ContMDiffSMul 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r
      (GL (Fin n) ℂ) (Flags n) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨G, hG, hG'⟩ := exists_contMDiffAt_matrix r p.2
  refine contMDiffAt_of_eventually_eq_smul_standardFlag (G := fun q => q.1 * G q.2)
    (fun i l => ?_) ?_
  · have h : (fun q : GL (Fin n) ℂ × Flags n => (q.1 * G q.2).1 i l) =
        fun q => ∑ j, q.1.1 i j * (G q.2).1 j l :=
      rfl
    rw [h]
    exact ContMDiffAt.sum fun j _ => contDiff_mul.contMDiff.contMDiffAt.comp p
      ((((contMDiff_gl_apply r i j).comp contMDiff_fst) p).prodMk_space
        ((hG j l).comp p contMDiffAt_snd))
  · filter_upwards [continuousAt_snd.eventually hG'] with q hq
    conv_lhs => rw [hq]
    exact (mul_smul q.1 (G q.2) _).symm

end Manifold

end TopComb
