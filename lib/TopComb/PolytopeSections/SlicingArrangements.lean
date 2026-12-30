module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.ChirotopeCovectors
public import TopComb.Arrangement.Zaslavsky.Topology
public import TopComb.PolytopeSections.VertexSigns
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The arrangements of hyperplanes that organize the sections of a polytope

Let `P` be a polytope in a real inner product space of dimension `d`, with the vertices `v₁, …, vₙ`.
Four arrangements are assigned to `P`; each of them is given by a finite family of affine forms.

* `TopComb.PolytopeSections.centralArrangement P t`: the hyperplanes through the origin that are
  orthogonal to the vertices `vᵢ + t ≠ 0` of `P + t`.
* `TopComb.PolytopeSections.parallelArrangement P u`: the points `⟪u, vᵢ⟫` of the real line, for a
  direction `u`.
* `TopComb.PolytopeSections.cocircuitArrangement P`: the hyperplanes `aff(-v_{i₁}, …, -v_{i_d})`
  for affinely independent vertices. The form of this hyperplane is the determinant
  `t ↦ det(v_{i₁} + t, …, v_{i_d} + t)`, see `TopComb.PolytopeSections.shiftedDet`.
* `TopComb.PolytopeSections.sweepArrangement P`: the hyperplanes orthogonal to `vᵢ - vⱼ`, `i ≠ j`.

The cells of an arrangement are the sets of the points with the same sign vector. The open cells are
the connected components of the complement of the hyperplanes:

* `TopComb.PolytopeSections.connectedComponentIn_complement_eq_iff`.

## Main results on the arrangements

* `TopComb.PolytopeSections.shiftedDet_eq_zero_iff`: for affinely independent `v₁, …, v_d` the
  determinant `det(v₁ + t, …, v_d + t)` is zero if and only if `t ∈ aff(-v₁, …, -v_d)`.
* `TopComb.PolytopeSections.shiftedDet_eq_zero_of_not_affineIndependent`: for affinely dependent
  `v₁, …, v_d` it is zero for all `t`.
* `TopComb.PolytopeSections.signVector_sweepArrangement_eq_iff`: two directions lie in the same cell
  of the sweep arrangement if and only if they order the vertices in the same way.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Sections 2 and 3.
-/

@[expose] public section

open Module Set TopComb.AffineArrangement
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

/-! ### Connected components and sign vectors -/

section Components

variable {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : ι → V →ᵃ[ℝ] ℝ} {x y : V}

omit [Finite ι] in
/-- The connected component of a point in the complement of the hyperplanes is the set of the points
with the same signs. -/
theorem connectedComponentIn_complement (hx : x ∈ complement f) :
    connectedComponentIn (complement f) x = faceSet f (signVector f x) := by
  rw [connectedComponentIn_eq_image hx]
  exact image_connectedComponent_eq_faceSet ⟨x, hx⟩

omit [Finite ι] in
/-- **Regions and sign vectors**: two points of the complement of the hyperplanes lie in the same
connected component if and only if all forms have the same signs at the two points. -/
theorem connectedComponentIn_complement_eq_iff (hx : x ∈ complement f) (hy : y ∈ complement f) :
    connectedComponentIn (complement f) x = connectedComponentIn (complement f) y ↔
      signVector f x = signVector f y := by
  rw [connectedComponentIn_complement hx, connectedComponentIn_complement hy]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 : x ∈ faceSet f (signVector f x) := rfl
  rw [h] at h1
  exact h1

end Components

/-! ### Enumerations of finite sets of indices -/

section Enumeration

variable {ι : Type*} {r : ℕ}

theorem range_enumSubset (s : {s : Finset ι // s.card = r}) : range (enumSubset s) = s.1 := by
  ext i
  constructor
  · rintro ⟨k, rfl⟩
    exact Subtype.prop _
  · intro hi
    exact ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe s.1).trans s.2)) ⟨i, hi⟩, by
      rw [enumSubset, Equiv.symm_apply_apply]⟩

theorem enumSubset_injective (s : {s : Finset ι // s.card = r}) :
    Function.Injective (enumSubset s) :=
  Subtype.val_injective.comp (Equiv.injective _)

theorem exists_enumSubset_pair {i j : ι} (h : i ≠ j) : ∃ s : {s : Finset ι // s.card = 2},
    enumSubset s 0 = i ∧ enumSubset s 1 = j ∨ enumSubset s 0 = j ∧ enumSubset s 1 = i := by
  classical
  refine ⟨⟨{i, j}, Finset.card_pair h⟩, ?_⟩
  set s : {s : Finset ι // s.card = 2} := ⟨{i, j}, Finset.card_pair h⟩ with hs
  have h1 : ∀ k, enumSubset s k = i ∨ enumSubset s k = j := fun k => by
    have h2 : enumSubset s k ∈ (s.1 : Set ι) := range_enumSubset s ▸ mem_range_self k
    simpa [hs] using h2
  have h3 : enumSubset s 0 ≠ enumSubset s 1 := (enumSubset_injective s).ne (by decide)
  rcases h1 0 with h4 | h4 <;> rcases h1 1 with h5 | h5
  · exact absurd (h4.trans h5.symm) h3
  · exact Or.inl ⟨h4, h5⟩
  · exact Or.inr ⟨h4, h5⟩
  · exact absurd (h4.trans h5.symm) h3

end Enumeration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vertices in a set of `r` vertices of `P`, in the order of `TopComb.enumSubset`. -/
noncomputable abbrev enumVertex {P : Set E} {r : ℕ}
    (s : {s : Finset (P.extremePoints ℝ) // s.card = r}) (i : Fin r) : E :=
  ((enumSubset s i : P.extremePoints ℝ) : E)

theorem exists_enumVertex_pair {P : Set E} {v w : P.extremePoints ℝ} (h : v ≠ w) :
    ∃ s : {s : Finset (P.extremePoints ℝ) // s.card = 2},
      enumVertex s 0 = v ∧ enumVertex s 1 = w ∨ enumVertex s 0 = w ∧ enumVertex s 1 = v := by
  obtain ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩ := exists_or.1 (exists_enumSubset_pair h)
  · exact ⟨s, Or.inl ⟨congrArg _ h1, congrArg _ h2⟩⟩
  · exact ⟨s, Or.inr ⟨congrArg _ h1, congrArg _ h2⟩⟩

/-! ### The central arrangement and the parallel arrangement -/

/-- **The central arrangement** of `P + t`: the linear forms `u ↦ ⟪v + t, u⟫` for the vertices `v`
of `P` with `v + t ≠ 0`. For `t = 0` this is the arrangement of the hyperplanes orthogonal to the
vertices of `P` that are not the origin. -/
noncomputable def centralArrangement (P : Set E) (t : E) :
    {v : P.extremePoints ℝ // (v : E) + t ≠ 0} → E →ᵃ[ℝ] ℝ :=
  fun v => (innerₗ E ((v : E) + t)).toAffineMap

/-- **The parallel arrangement** of a direction `u`: the forms `β ↦ ⟪u, v⟫ - β` on the real line for
the vertices `v` of `P`. -/
noncomputable def parallelArrangement (P : Set E) (u : E) : P.extremePoints ℝ → ℝ →ᵃ[ℝ] ℝ :=
  fun v => AffineMap.const ℝ ℝ ⟪u, v⟫ - AffineMap.id ℝ ℝ

variable {P : Set E} {t u u' : E} {β β' : ℝ}

@[simp]
theorem centralArrangement_apply (v : {v : P.extremePoints ℝ // (v : E) + t ≠ 0}) :
    centralArrangement P t v u = ⟪(v : E) + t, u⟫ := rfl

@[simp]
theorem parallelArrangement_apply (v : P.extremePoints ℝ) :
    parallelArrangement P u v β = ⟪u, v⟫ - β := rfl

/-- The hyperplanes of the central arrangement. -/
theorem range_hyperplane_centralArrangement :
    range (fun v => (hyperplane (centralArrangement P t v) : Set E)) =
      {A | ∃ v ∈ P.extremePoints ℝ, v + t ≠ 0 ∧ A = {u | ⟪v + t, u⟫ = 0}} := by
  ext A
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, v.1.2, v.2, by ext u; exact mem_hyperplane⟩
  · rintro ⟨v, hv, h, rfl⟩
    exact ⟨⟨⟨v, hv⟩, h⟩, by ext u; exact mem_hyperplane⟩

/-- The points of the parallel arrangement. -/
theorem range_hyperplane_parallelArrangement :
    range (fun v => (hyperplane (parallelArrangement P u v) : Set ℝ)) =
      {A | ∃ v ∈ P.extremePoints ℝ, A = {⟪u, v⟫}} := by
  have h (v : P.extremePoints ℝ) :
      (hyperplane (parallelArrangement P u v) : Set ℝ) = {⟪u, (v : E)⟫} := by
    ext β
    rw [SetLike.mem_coe, mem_hyperplane, parallelArrangement_apply, sub_eq_zero, mem_singleton_iff,
      eq_comm]
  ext A
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, v.2, h v⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, h ⟨v, hv⟩⟩

/-- The signs of the vertices of `P + t` with respect to the hyperplane `{x | ⟪u, x⟫ = 0}` are the
signs of the vertices of `P` with respect to `{x | ⟪u, x⟫ = -⟪u, t⟫}`. -/
theorem vertexSigns_inner_neg (v : P.extremePoints ℝ) :
    vertexSigns P (innerₗ E u) (-⟪u, t⟫) v = SignType.sign ⟪(v : E) + t, u⟫ := by
  rw [vertexSigns_apply, innerₗ_apply_apply, sub_neg_eq_add, ← inner_add_right, real_inner_comm]

/-- Two vectors lie in the same cell of the central arrangement of `P + t` if and only if the
orthogonal hyperplanes give the vertices of `P + t` the same signs. -/
theorem signVector_centralArrangement_eq_iff :
    signVector (centralArrangement P t) u = signVector (centralArrangement P t) u' ↔
      vertexSigns P (innerₗ E u) (-⟪u, t⟫) = vertexSigns P (innerₗ E u') (-⟪u', t⟫) := by
  constructor
  · intro h
    funext v
    rw [vertexSigns_inner_neg, vertexSigns_inner_neg]
    by_cases hv : (v : E) + t = 0
    · rw [hv, inner_zero_left, inner_zero_left]
    · exact congrFun h ⟨v, hv⟩
  · intro h
    funext v
    have h1 := congrFun h v.1
    rwa [vertexSigns_inner_neg, vertexSigns_inner_neg] at h1

/-- The sign vectors of the parallel arrangement are the signs of the vertices. -/
theorem signVector_parallelArrangement :
    signVector (parallelArrangement P u) β = vertexSigns P (innerₗ E u) β := rfl

/-! ### The sweep arrangement -/

/-- **The sweep arrangement** of `P`: the linear forms `u ↦ ⟪v - w, u⟫` for the pairs of distinct
vertices `v`, `w` of `P`, one form for each unordered pair. -/
noncomputable def sweepArrangement (P : Set E) :
    {s : Finset (P.extremePoints ℝ) // s.card = 2} → E →ᵃ[ℝ] ℝ :=
  fun s => (innerₗ E (enumVertex s 0 - enumVertex s 1)).toAffineMap

theorem sweepArrangement_apply (s : {s : Finset (P.extremePoints ℝ) // s.card = 2}) :
    sweepArrangement P s u = ⟪enumVertex s 0 - enumVertex s 1, u⟫ := rfl

/-- The hyperplanes of the sweep arrangement. -/
theorem range_hyperplane_sweepArrangement :
    range (fun s => (hyperplane (sweepArrangement P s) : Set E)) =
      {A | ∃ v ∈ P.extremePoints ℝ, ∃ w ∈ P.extremePoints ℝ, v ≠ w ∧ A = {u | ⟪v - w, u⟫ = 0}} := by
  have h (s) : (hyperplane (sweepArrangement P s) : Set E) =
      {u | ⟪enumVertex s 0 - enumVertex s 1, u⟫ = 0} := by
    ext u
    exact mem_hyperplane
  ext A
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (enumSubset s 0).2, _, (enumSubset s 1).2,
      fun h1 => (enumSubset_injective s).ne (by decide : (0 : Fin 2) ≠ 1) (Subtype.ext h1), h s⟩
  · rintro ⟨v, hv, w, hw, hvw, rfl⟩
    obtain ⟨s, hs⟩ := exists_enumVertex_pair
      (v := (⟨v, hv⟩ : P.extremePoints ℝ)) (w := ⟨w, hw⟩) fun h1 => hvw (congrArg Subtype.val h1)
    refine ⟨s, (h s).trans ?_⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · ext u
      rw [h1, h2, mem_ofPred_eq, mem_ofPred_eq, ← neg_sub v w, inner_neg_left, neg_eq_zero]

/-- A direction lies on no hyperplane of the sweep arrangement if and only if it takes different
values at different vertices. -/
theorem mem_complement_sweepArrangement_iff :
    u ∈ complement (sweepArrangement P) ↔
      Function.Injective fun v : P.extremePoints ℝ => ⟪u, (v : E)⟫ := by
  constructor
  · intro h v w hvw
    by_contra hne
    obtain ⟨s, hs⟩ := exists_enumVertex_pair hne
    refine h s ?_
    rw [sweepArrangement_apply, inner_sub_left, real_inner_comm, real_inner_comm u]
    have hvw : ⟪u, (v : E)⟫ = ⟪u, (w : E)⟫ := hvw
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hvw, sub_self]
  · intro h s hs
    rw [sweepArrangement_apply, inner_sub_left, sub_eq_zero, real_inner_comm,
      real_inner_comm u] at hs
    exact (enumSubset_injective s).ne (by decide : (0 : Fin 2) ≠ 1) (h hs)

/-- **The cells of the sweep arrangement and the orders of the vertices** (compare Lemma 3.7 of
arXiv:2304.14239): two directions `u` and `u'` lie in the same cell of the sweep arrangement if and
only if the functionals `⟪u, ·⟫` and `⟪u', ·⟫` compare the vertices of `P` in the same way. -/
theorem signVector_sweepArrangement_eq_iff :
    signVector (sweepArrangement P) u = signVector (sweepArrangement P) u' ↔
      ∀ v w : P.extremePoints ℝ, ⟪u, (v : E)⟫ < ⟪u, (w : E)⟫ ↔ ⟪u', (v : E)⟫ < ⟪u', (w : E)⟫ := by
  have key (u : E) (s) : sweepArrangement P s u =
      ⟪u, enumVertex s 0⟫ - ⟪u, enumVertex s 1⟫ := by
    rw [sweepArrangement_apply, inner_sub_left, real_inner_comm, real_inner_comm u]
  constructor
  · intro h v w
    rcases eq_or_ne v w with rfl | hvw
    · simp
    obtain ⟨s, hs⟩ := exists_enumVertex_pair hvw
    have h1 : SignType.sign _ = SignType.sign _ := congrFun h s
    rw [key, key] at h1
    rcases hs with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] at h1
    · rw [← sub_neg, ← sign_eq_neg_one_iff, h1, sign_eq_neg_one_iff, sub_neg]
    · rw [← sub_pos, ← sign_eq_one_iff, h1, sign_eq_one_iff, sub_pos]
  · intro h
    funext s
    change SignType.sign _ = SignType.sign _
    rw [key, key]
    have h1 := h (enumSubset s 0) (enumSubset s 1)
    have h2 := h (enumSubset s 1) (enumSubset s 0)
    rcases lt_trichotomy ⟪u, enumVertex s 0⟫ ⟪u, enumVertex s 1⟫ with h3 | h3 | h3
    · rw [sign_neg (sub_neg.2 h3), sign_neg (sub_neg.2 (h1.1 h3))]
    · have h4 : ⟪u', enumVertex s 0⟫ = ⟪u', enumVertex s 1⟫ :=
        le_antisymm (not_lt.1 fun h5 => (h2.2 h5).ne' h3) (not_lt.1 fun h5 => (h1.2 h5).ne h3)
      rw [h3, h4, sub_self, sub_self]
    · rw [sign_pos (sub_pos.2 h3), sign_pos (sub_pos.2 (h2.1 h3))]

/-! ### Determinants of translated vectors -/

section Determinant

variable {d : ℕ}

/-- The matrix with the row `(1, -t)` and the rows `(1, w i)`. -/
private def borderedMatrix (w : Fin d → Fin d → ℝ) (t : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 (-t)) fun i => Fin.cons 1 (w i))

private theorem det_borderedMatrix (w : Fin d → Fin d → ℝ) (t : Fin d → ℝ) :
    (borderedMatrix w t).det = Matrix.det (Matrix.of fun i => w i + t) := by
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of (Fin.cons (Fin.cons 1 (-t)) fun i => Fin.cons 0 (w i + t))
  have h1 : (borderedMatrix w t).det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun _ => 1) 0 rfl ?_
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [borderedMatrix, B]
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [borderedMatrix, B]
  rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have h2 : B.submatrix (Fin.succAbove 0) Fin.succ = Matrix.of fun i => w i + t := by
      ext i j
      simp [B]
    rw [h2]
    simp [B]
  · intro i _
    simp [B]

/-- The determinant of the vectors `w i + t` is an affine function of `t`. -/
theorem exists_affineMap_det (w : Fin d → Fin d → ℝ) :
    ∃ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, ∀ t, g t = Matrix.det (Matrix.of fun i => w i + t) := by
  let m (j : Fin (d + 1)) : ℝ :=
    ((borderedMatrix w 0).submatrix Fin.succ j.succAbove).det
  refine ⟨(∑ j : Fin d, (-((-1) ^ (j.succ : ℕ) * m j.succ)) •
    LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).toAffineMap + AffineMap.const ℝ _ (m 0),
    fun t => ?_⟩
  have h1 (j : Fin (d + 1)) : ((borderedMatrix w t).submatrix Fin.succ j.succAbove).det = m j := by
    congr 1
  rw [← det_borderedMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h1]
  simp [borderedMatrix, add_comm, mul_right_comm]

end Determinant

variable [FiniteDimensional ℝ E]

/-- The coordinates with respect to an orthonormal basis of `E`. -/
noncomputable def coordEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
  (stdOrthonormalBasis ℝ E).toBasis.equivFun

/-- **The determinant of translated vectors** as an affine function of the translation: the function
`t ↦ det(v₁ + t, …, v_d + t)`, where `d` is the dimension of `E` and the determinant is taken in the
coordinates `coordEquiv E`. -/
noncomputable def shiftedDet (v : Fin (finrank ℝ E) → E) : E →ᵃ[ℝ] ℝ :=
  (exists_affineMap_det fun i => coordEquiv E (v i)).choose.comp
    (coordEquiv E).toLinearMap.toAffineMap

theorem shiftedDet_apply (v : Fin (finrank ℝ E) → E) (t : E) :
    shiftedDet v t = Matrix.det (Matrix.of fun i => coordEquiv E (v i + t)) := by
  simp only [map_add]
  exact (exists_affineMap_det fun i => coordEquiv E (v i)).choose_spec _

/-- The determinant of the vectors `v i + t` is zero if and only if they are linearly dependent. -/
theorem shiftedDet_eq_zero_iff_exists {v : Fin (finrank ℝ E) → E} :
    shiftedDet v t = 0 ↔ ∃ a : Fin (finrank ℝ E) → ℝ, a ≠ 0 ∧ ∑ i, a i • (v i + t) = 0 := by
  rw [shiftedDet_apply, ← Matrix.exists_vecMul_eq_zero_iff]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [← (coordEquiv E).map_eq_zero_iff, map_sum]
  simp only [map_smul]
  rw [Matrix.vecMul_eq_sum]
  rfl

/-- **The hyperplanes of the cocircuit arrangement**: for affinely independent points `v₁, …, v_d`
in dimension `d` the determinant `det(v₁ + t, …, v_d + t)` is zero if and only if `t` lies in the
affine hull of `-v₁, …, -v_d`. -/
theorem shiftedDet_eq_zero_iff {v : Fin (finrank ℝ E) → E} (hv : AffineIndependent ℝ v) :
    shiftedDet v t = 0 ↔ t ∈ affineSpan ℝ (range fun i => -v i) := by
  rw [shiftedDet_eq_zero_iff_exists]
  constructor
  · rintro ⟨a, ha, h⟩
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul] at h
    have h1 : ∑ i, a i ≠ 0 := fun h0 => ha (funext fun i => by
      rw [h0, zero_smul, add_zero] at h
      exact affineIndependent_iff.1 hv Finset.univ a h0 h i (Finset.mem_univ i))
    have h2 : ∑ i, (∑ i, a i)⁻¹ * a i = 1 := by rw [← Finset.mul_sum, inv_mul_cancel₀ h1]
    have h3 : t = ∑ i, ((∑ i, a i)⁻¹ * a i) • -v i := by
      simp only [smul_neg, Finset.sum_neg_distrib, mul_smul]
      rw [← Finset.smul_sum, eq_neg_of_add_eq_zero_left h, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ h1, one_smul]
    rw [h3, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 _
  · intro h
    obtain ⟨a, ha, h⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ha] at h
    refine ⟨a, fun h0 => by simp [h0] at ha, ?_⟩
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ha, one_smul]
    simp only [smul_neg, Finset.sum_neg_distrib] at h
    rw [h, add_neg_cancel]

/-- For affinely dependent points `v₁, …, v_d` in dimension `d` the determinant
`det(v₁ + t, …, v_d + t)` is zero for all `t`. -/
theorem shiftedDet_eq_zero_of_not_affineIndependent {v : Fin (finrank ℝ E) → E}
    (hv : ¬AffineIndependent ℝ v) (t : E) : shiftedDet v t = 0 := by
  rw [affineIndependent_iff_of_fintype] at hv
  push Not at hv
  obtain ⟨a, h0, h, i, hi⟩ := hv
  rw [Finset.weightedVSub_eq_linear_combination _ h0] at h
  refine shiftedDet_eq_zero_iff_exists.2 ⟨a, fun h1 => hi (congrFun h1 i), ?_⟩
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h0, zero_smul, add_zero, h]

/-! ### The cocircuit arrangement -/

/-- The sets of `d` affinely independent vertices of `P`, where `d` is the dimension of the
space. -/
abbrev CocircuitIndex (P : Set E) : Type _ :=
  {s : {s : Finset (P.extremePoints ℝ) // s.card = finrank ℝ E} //
    AffineIndependent ℝ fun i => enumVertex s i}

/-- **The cocircuit arrangement** of `P`: for each set of `d` affinely independent vertices
`v₁, …, v_d` the affine form `t ↦ det(v₁ + t, …, v_d + t)`. Its hyperplane is the affine hull of
`-v₁, …, -v_d`, see `range_hyperplane_cocircuitArrangement`. -/
noncomputable def cocircuitArrangement (P : Set E) : CocircuitIndex P → E →ᵃ[ℝ] ℝ :=
  fun s => shiftedDet fun i => enumVertex s.1 i

theorem hyperplane_cocircuitArrangement (s : CocircuitIndex P) :
    hyperplane (cocircuitArrangement P s) =
      affineSpan ℝ (range fun i => -enumVertex s.1 i) := by
  ext t
  rw [mem_hyperplane]
  exact shiftedDet_eq_zero_iff s.2

/-- **The hyperplanes of the cocircuit arrangement** are the affine hulls of `-v₁, …, -v_d` for
affinely independent vertices `v₁, …, v_d` of `P`. -/
theorem range_hyperplane_cocircuitArrangement :
    range (fun s => hyperplane (cocircuitArrangement P s)) =
      {A | ∃ v : Fin (finrank ℝ E) → E, (∀ i, v i ∈ P.extremePoints ℝ) ∧ AffineIndependent ℝ v ∧
        A = affineSpan ℝ (range fun i => -v i)} := by
  classical
  ext A
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨fun i => enumVertex s.1 i, fun i => Subtype.prop _, s.2,
      hyperplane_cocircuitArrangement s⟩
  · rintro ⟨v, hv, hi, rfl⟩
    let w (i : Fin (finrank ℝ E)) : P.extremePoints ℝ := ⟨v i, hv i⟩
    have hw : Function.Injective w := fun i j h => hi.injective (congrArg Subtype.val h)
    let s : {s : Finset (P.extremePoints ℝ) // s.card = finrank ℝ E} :=
      ⟨Finset.univ.image w, by rw [Finset.card_image_of_injective _ hw, Finset.card_univ,
        Fintype.card_fin]⟩
    have h1 : range (enumSubset s) = range w := by
      rw [range_enumSubset, Finset.coe_image, Finset.coe_univ, image_univ]
    have h2 : range (fun i => enumVertex s i) = range v := by
      rw [show (fun i => enumVertex s i) = Subtype.val ∘ enumSubset s from rfl, range_comp,
        h1, ← range_comp]
      rfl
    have h3 : AffineIndependent ℝ fun i => enumVertex s i := by
      have h4 := hi.range
      rw [← h2] at h4
      let e : Fin (finrank ℝ E) ≃ range fun i => enumVertex s i :=
        Equiv.ofInjective _ (Subtype.val_injective.comp (enumSubset_injective s))
      exact h4.comp_embedding e.toEmbedding
    refine ⟨⟨s, h3⟩, (hyperplane_cocircuitArrangement _).trans ?_⟩
    congr 1
    rw [show (fun i => -enumVertex s i) = Neg.neg ∘ fun i => enumVertex s i from rfl,
      show (fun i => -v i) = Neg.neg ∘ v from rfl, range_comp, h2, ← range_comp]

end TopComb.PolytopeSections
