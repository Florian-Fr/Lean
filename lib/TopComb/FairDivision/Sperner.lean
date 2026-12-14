module

public import TopComb.FairDivision.Interpolation
public import TopComb.FairDivision.Surjectivity

@[expose] public section

/-!
# Sperner labelings and their continuous extensions

A boundary label is one of the positive barycentric coordinates. The
piecewise affine extension consequently preserves every coordinate face.
-/

noncomputable section

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set Geometry
open scoped BigOperators

namespace TopComb.FairDivision

variable {n : ℕ} {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}

/-- The usual boundary condition for a Sperner labeling of the standard simplex. -/
def IsSpernerLabeling (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)) : Prop :=
  ∀ v ∈ T.vertices, 0 < v (ℓ v)

/-- The piecewise affine extension sending a vertex to its label's unit vector. -/
def labelingMap (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (hfin : T.faces.Finite) (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)) :
    VertexInterpolation T (fun v => (Pi.single (ℓ v) (1 : ℝ) : Fin (n + 1) → ℝ)) :=
  vertexInterpolation T hfin (fun v => (Pi.single (ℓ v) (1 : ℝ) : Fin (n + 1) → ℝ))

theorem labelingMap_eq_sum (hfin : T.faces.Finite)
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces)
    {x : Fin (n + 1) → ℝ} {w : (Fin (n + 1) → ℝ) → ℝ}
    (hw0 : ∀ v ∈ s, 0 ≤ w v) (hw1 : ∑ v ∈ s, w v = 1)
    (hwx : ∑ v ∈ s, w v • v = x) :
    labelingMap T hfin ℓ x = ∑ v ∈ s, w v • Pi.single (ℓ v) (1 : ℝ) := by
  rw [← hwx]
  exact (labelingMap T hfin ℓ).combination s hs w hw0 hw1

theorem labelingMap_mem (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1))) :
    labelingMap T hfin ℓ x ∈ stdSimplex ℝ (Fin (n + 1)) := by
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxs
  rw [labelingMap_eq_sum hfin ℓ hs hw0 hw1 hwx]
  exact (convex_stdSimplex ℝ _).sum_mem hw0 hw1
    (fun v _ => single_mem_stdSimplex ℝ (ℓ v))

theorem labelingMap_zero_coordinate (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    {ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)} (hℓ : IsSpernerLabeling T ℓ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (hxi : x i = 0) : labelingMap T hfin ℓ x i = 0 := by
  classical
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxs
  have hvΔ : ∀ v ∈ s, v ∈ stdSimplex ℝ (Fin (n + 1)) :=
    fun v hv => hspace ▸ T.subset_space hs hv
  have hsum : ∑ v ∈ s, w v * v i = 0 := by
    have := congrArg (fun z => z i) hwx
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxi] using this
  rw [labelingMap_eq_sum hfin ℓ hs hw0 hw1 hwx]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro v hv
  by_cases hvi : ℓ v = i
  · have hvpos : 0 < v i := by
      rw [← hvi]
      exact hℓ v (T.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))
    have hterm : w v * v i ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun u hu => mul_nonneg (hw0 u hu) ((hvΔ u hu).1 i)) hv
    have hwv : w v = 0 := by nlinarith [hw0 v hv]
    simp [hwv]
  · simp [hvi]

theorem labelingMap_zero_of_not_mem_image (hfin : T.faces.Finite)
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ convexHull ℝ (s : Set _))
    {i : Fin (n + 1)} (hi : i ∉ s.image ℓ) : labelingMap T hfin ℓ x i = 0 := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  rw [labelingMap_eq_sum hfin ℓ hs hw0 hw1 hwx]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro v hv
  have hvi : ℓ v ≠ i := fun h => hi (Finset.mem_image.mpr ⟨v, hv, h⟩)
  simp [hvi]

/-- Every convex combination of the label maps is a surjection of the simplex. -/
theorem weighted_labelingMap_surjective {m : ℕ} (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hℓ : ∀ j, IsSpernerLabeling T (ℓ j))
    (a : Fin m → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∑ j, a j = 1)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ stdSimplex ℝ (Fin (n + 1))) :
    ∃ x ∈ stdSimplex ℝ (Fin (n + 1)),
      ∑ j, a j • labelingMap T hfin (ℓ j) x = p := by
  apply simplex_surjective (f := fun x => ∑ j, a j • labelingMap T hfin (ℓ j) x)
  · apply continuousOn_finsetSum
    intro j _
    exact (hspace ▸ (labelingMap T hfin (ℓ j)).continuousOn).const_smul (a j)
  · intro x hx
    exact (convex_stdSimplex ℝ _).sum_mem (fun j _ => ha0 j) ha1
      (fun j _ => labelingMap_mem hfin hspace (ℓ j) hx)
  · intro x hx i hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [labelingMap_zero_coordinate hfin hspace (hℓ j) hx i hi, mul_zero]
  · exact hp

/-- Sperner's existence theorem, with a full-dimensional fully labeled facet. -/
theorem sperner (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)) (hℓ : IsSpernerLabeling T ℓ) :
    ∃ s ∈ T.facets, s.card = n + 1 ∧ s.image ℓ = Finset.univ := by
  classical
  obtain ⟨x, hx, heq⟩ := simplex_surjective
    (f := labelingMap T hfin ℓ)
    (hspace ▸ (labelingMap T hfin ℓ).continuousOn)
    (fun _ hx => labelingMap_mem hfin hspace ℓ hx)
    (fun _ hx i hi => labelingMap_zero_coordinate hfin hspace hℓ hx i hi)
    (barycenter_mem (ι := Fin (n + 1)))
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  have himage : s.image ℓ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have hz := labelingMap_zero_of_not_mem_image hfin ℓ hs hxs hi
    rw [heq] at hz
    have hpos : 0 < barycenter (Fin (n + 1)) i := by
      simp only [barycenter, Fintype.card_fin, inv_pos]
      positivity
    linarith
  have hcard : s.card = n + 1 := by
    apply le_antisymm (card_face_le hspace hs)
    have hle := Finset.card_image_le (s := s) (f := ℓ)
    simpa [himage] using hle
  exact ⟨s, mem_facets_of_card_eq hspace hs hcard, hcard, himage⟩

end TopComb.FairDivision
