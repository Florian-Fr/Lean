module

public import LecturesOnPolytopes.Lecture7.Zonotopes
public import TopComb.Arrangement.Salvetti.OrientedMatroid
public import TopComb.Polytopes.ZonotopeVertices

/-!
# Lecture 7: the faces of a zonotope and sign vectors

G. M. Ziegler, *Lectures on Polytopes*, Section 7.3, pp. 202–206.

For a sign vector `X` the set `TopComb.Polytopes.zonotopeCell v z X` consists of the points
`z + ∑ i, c i • v i` with `-1 ≤ c i ≤ 1` and with `c i = X i` where `X i` is not zero. The faces of
the zonotope of `v` are the sets with a covector `X` of the vector configuration `v`, that is, with
`X i = sign (φ (v i))` for a linear form `φ`. The order on sign vectors is the componentwise order
with `0 < 1` and `0 < -1`, written `≤ₛ`.
-/

@[expose] public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace LecturesOnPolytopes

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zonotope is the cell of the sign vector zero. -/
theorem centeredZonotope_eq_zonotopeCell (v : ι → E) (z : E) :
    centeredZonotope v z = zonotopeCell v z 0 := (zonotopeCell_zero v z).symm

/-- **The faces of the cube** (p. 202). The nonempty faces of the cube `[-1, 1]^ι` are the sets of
the points `x` of the cube with `x i = σ i` for all `i` with `σ i ≠ 0`, for all sign vectors `σ`.
The larger face has the smaller sign vector. -/
theorem page_202_cube :
    (∀ F : Set (ι → ℝ), F.Nonempty → (IsFace (Icc (-1 : ι → ℝ) 1) F ↔ ∃ σ : ι → SignType,
      F = {x ∈ Icc (-1 : ι → ℝ) 1 | ∀ i, σ i ≠ 0 → x i = σ i})) ∧
    ∀ σ τ : ι → SignType,
      ({x ∈ Icc (-1 : ι → ℝ) 1 | ∀ i, σ i ≠ 0 → x i = σ i} ⊆
        {x ∈ Icc (-1 : ι → ℝ) 1 | ∀ i, τ i ≠ 0 → x i = τ i} ↔ τ ≤ₛ σ) := by
  classical
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  have hsum : ∀ c : ι → ℝ, 0 + ∑ i, c i • e i = c := fun c => by
    rw [zero_add]
    exact (pi_eq_sum_univ' c).symm
  have hcell : ∀ σ : ι → SignType, zonotopeCell e 0 σ =
      {x ∈ Icc (-1 : ι → ℝ) 1 | ∀ i, σ i ≠ 0 → x i = σ i} := by
    intro σ
    ext x
    constructor
    · rintro ⟨c, hc, hσ, rfl⟩
      rw [hsum]
      exact ⟨⟨fun i => (hc i).1, fun i => (hc i).2⟩, hσ⟩
    · rintro ⟨hx, hσ⟩
      exact ⟨x, fun i => ⟨hx.1 i, hx.2 i⟩, hσ, (hsum x).symm⟩
  have h0 : zonotopeCell e 0 0 = Icc (-1 : ι → ℝ) 1 := by
    rw [hcell]
    ext x
    simp
  have hcov : ∀ σ : ι → SignType, σ ∈ (OrientedMatroid.ofVectors ℝ e).covectors := by
    intro σ
    refine ⟨Fintype.linearCombination ℝ fun i => (σ i : ℝ), fun i => ?_⟩
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single i
      (fun j _ hj => by simp [e, hj]) fun h => absurd (Finset.mem_univ i) h]
    rcases SignType.trichotomy (σ i) with h | h | h <;> simp [e, h]
  refine ⟨fun F hF => ?_, fun σ τ => ?_⟩
  · rw [← h0, isFace_zonotope_iff hF]
    constructor
    · rintro ⟨X, -, rfl⟩
      exact ⟨X, by rw [h0, hcell]⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, hcov σ, by rw [h0, hcell]⟩
  · rw [← hcell, ← hcell]
    exact zonotopeCell_subset_iff (hcov τ)

/-- **The sign vector of a face** (p. 203). Let `F` be the face of the zonotope at which the linear
form `φ` is largest. A point `c` of the cube is mapped to `F` if and only if `c i = sign (φ (v i))`
for all `i` for which this sign is not zero. So the preimage of `F` is the face of the cube with the
sign vector `i ↦ sign (φ (v i))`. -/
theorem page_203_preimage (v : ι → E) (z : E) (φ : E →ₗ[ℝ] ℝ) {c : ι → ℝ}
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) :
    z + ∑ i, c i • v i ∈
        {x ∈ centeredZonotope v z | ∀ y ∈ centeredZonotope v z, φ y ≤ φ x} ↔
      ∀ i, SignType.sign (φ (v i)) ≠ 0 → c i = SignType.sign (φ (v i)) := by
  rw [centeredZonotope_eq_zonotopeCell, setOf_isMaxOn_zonotopeCell]
  exact mem_zonotopeCell_iff_of_mem_covectors (signsOf_mem_covectors v φ) hc

/-- **The face of a linear form** (p. 205). The form `φ` is largest on the zonotope at the points
`z + ∑ i, c i • v i` with `c i = 1` if `φ (v i) > 0`, `c i = -1` if `φ (v i) < 0`, and any `c i`
between `-1` and `1` if `φ (v i) = 0`. -/
theorem page_205_face (v : ι → E) (z : E) (φ : E →ₗ[ℝ] ℝ) :
    {x ∈ centeredZonotope v z | ∀ y ∈ centeredZonotope v z, φ y ≤ φ x} =
      {x | ∃ c : ι → ℝ, (∀ i, (-1 ≤ c i ∧ c i ≤ 1) ∧ (0 < φ (v i) → c i = 1) ∧
        (φ (v i) < 0 → c i = -1)) ∧ x = z + ∑ i, c i • v i} := by
  rw [centeredZonotope_eq_zonotopeCell, setOf_isMaxOn_zonotopeCell]
  ext x
  refine exists_congr fun c => ?_
  rw [← and_assoc, ← forall_and]
  refine and_congr_left fun _ => forall_congr' fun i => and_congr_right fun _ => ?_
  rw [signsOf]
  rcases lt_trichotomy (φ (v i)) 0 with h | h | h
  · simp [h, h.not_gt, sign_neg h]
  · simp [h]
  · simp [h, h.not_gt, sign_pos h]

variable [FiniteDimensional ℝ E]

/-- **Corollary 7.17** (p. 205), faces. The nonempty faces of a zonotope, ordered by inclusion,
correspond to the covectors of the vector configuration with the opposite order. The face of the
covector `X` is the set of the points `z + ∑ i, c i • v i` of the zonotope with `c i = X i` for all
`i` with `X i ≠ 0`. -/
theorem corollary_7_17 (v : ι → E) (z : E) :
    ∃ e : {F : FaceLattice (centeredZonotope v z) // F ≠ ⊥} ≃o
        (OrientedMatroid.ofVectors ℝ v).Covectorᵒᵈ,
      ∀ F, (F.1.1 : Set E) = {x | ∃ c : ι → ℝ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧
        (∀ i, (OrderDual.ofDual (e F)).1 i ≠ 0 → c i = (OrderDual.ofDual (e F)).1 i) ∧
        x = z + ∑ i, c i • v i} := by
  rw [centeredZonotope_eq_zonotopeCell]
  exact ⟨zonotopeFaceOrderIso v z, fun F => (zonotopeCell_zonotopeFaceOrderIso F).symm⟩

/-- **The face lattice of a zonotope** (p. 203) is the poset of the covectors with the opposite
order and with one further element at the bottom, which stands for the empty face. -/
theorem page_203_face_lattice (v : ι → E) (z : E) :
    Nonempty (FaceLattice (centeredZonotope v z) ≃o
      WithBot (OrientedMatroid.ofVectors ℝ v).Covectorᵒᵈ) := by
  classical
  obtain ⟨e, -⟩ := corollary_7_17 v z
  exact ⟨WithBot.subtypeOrderIso.symm.trans e.withBotCongr⟩

omit [FiniteDimensional ℝ E] in
/-- **Corollary 7.17** (p. 205), arrangements. The covectors of the configuration are the sign
vectors of the faces of the arrangement of the hyperplanes `{φ | φ (v i) = 0}` in the dual space. -/
theorem corollary_7_17_arrangement (v : ι → E) (X : ι → SignType) :
    X ∈ faces (centralForms fun i => Dual.eval ℝ E (v i)) ↔
      X ∈ (OrientedMatroid.ofVectors ℝ v).covectors :=
  ⟨fun ⟨φ, h⟩ => ⟨φ, fun i => (congrFun h i)⟩, fun ⟨φ, h⟩ => ⟨φ, funext h⟩⟩

/-- **Corollary 7.17** (p. 205), facets. The facets of a zonotope are the faces of the cocircuits of
the configuration, and different cocircuits have different facets. If the vectors span the space,
then the cocircuits are the sign vectors of the one-dimensional rays of the arrangement, that is, of
the forms `φ ≠ 0` such that every form that vanishes at the same vectors `v i` is a multiple of
`φ`. -/
theorem corollary_7_17_facets (v : ι → E) (z : E) :
    BijOn (zonotopeCell v z) (OrientedMatroid.ofVectors ℝ v).cocircuits
      {F | IsFacet (centeredZonotope v z) F} ∧
    (Submodule.span ℝ (range v) = ⊤ → ∀ X, X ∈ (OrientedMatroid.ofVectors ℝ v).cocircuits ↔
      ∃ φ : E →ₗ[ℝ] ℝ, (φ ≠ 0 ∧ ∀ ψ : E →ₗ[ℝ] ℝ, (∀ i, φ (v i) = 0 → ψ (v i) = 0) →
        ∃ c : ℝ, ψ = c • φ) ∧ (fun i => SignType.sign (φ (v i))) = X) := by
  rw [centeredZonotope_eq_zonotopeCell]
  refine ⟨⟨fun X hX => isFacet_zonotope_iff.2 ⟨X, hX, rfl⟩,
    (zonotopeCell_injOn v z).mono fun X hX => hX.1, fun F hF => ?_⟩,
    fun hv X => mem_cocircuits_iff_isRayVector hv⟩
  obtain ⟨X, hX, rfl⟩ := isFacet_zonotope_iff.1 hF
  exact ⟨X, hX, rfl⟩

/-- **Corollary 7.17** (p. 205), vertices. If no vector is zero, then the vertices of the zonotope
are the points `z + ∑ i, σ i • v i` for the sign vectors `σ` of the regions of the arrangement, and
different regions have different vertices. The regions are the covectors without zeros. -/
theorem corollary_7_17_vertices {v : ι → E} (h0 : ∀ i, v i ≠ 0) (z : E) :
    BijOn (fun σ : ι → SignType => z + ∑ i, (σ i : ℝ) • v i)
      {σ | σ ∈ (OrientedMatroid.ofVectors ℝ v).covectors ∧ ∀ i, σ i ≠ 0}
      ((centeredZonotope v z).extremePoints ℝ) := by
  rw [centeredZonotope_eq_zonotopeCell]
  have h : {σ | σ ∈ (OrientedMatroid.ofVectors ℝ v).covectors ∧ ∀ i, σ i ≠ 0} =
      regions (centralForms (evalForms v)) := ext fun σ => mem_regions_evalForms_iff.symm
  rw [h]
  exact bijOn_regions_extremePoints h0 z

end LecturesOnPolytopes
