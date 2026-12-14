module

public import SecretPreferences.Sperner

@[expose] public section

/-!
# Label multiplicities and Theorem 2

The sum of the label maps is onto the scaled simplex. Its image on a face is
the convex hull of the label multiplicity vectors of that face's vertices.
The genericity condition in Theorem 2 then forces a full-dimensional facet.
-/

noncomputable section

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set Geometry
open scoped BigOperators Pointwise

namespace SecretPreferences

variable {n m : ℕ} {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}

/-- The number of labelings assigning each label to a given vertex. -/
def mult (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => (Finset.univ.filter (fun j => ℓ j v = i)).card

/-- A nonnegative integral point in the simplex scaled by `m`. -/
def IsLatticePoint (m : ℕ) (s : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, ∃ k : ℕ, s i = k) ∧ ∑ i, s i = (m : ℝ)

theorem mult_eq_sum (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (v : Fin (n + 1) → ℝ) :
    mult ℓ v = ∑ j, (Pi.single (ℓ j v) (1 : ℝ) : Fin (n + 1) → ℝ) := by
  classical
  ext i
  simp [mult, Finset.sum_apply, Pi.single_apply, eq_comm]

theorem mult_isLatticePoint
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (v : Fin (n + 1) → ℝ) : IsLatticePoint m (mult ℓ v) := by
  classical
  refine ⟨fun i => ⟨_, rfl⟩, ?_⟩
  rw [mult_eq_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  simp

/-- The sum of `m` Sperner label maps is onto `m • Δ`, including `m = 0`. -/
theorem sum_labelingMap_surjective (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hℓ : ∀ j, IsSpernerLabeling T (ℓ j))
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ (m : ℝ) • stdSimplex ℝ (Fin (n + 1))) :
    ∃ x ∈ stdSimplex ℝ (Fin (n + 1)), ∑ j, labelingMap T hfin (ℓ j) x = y := by
  obtain ⟨p, hp, hpy⟩ := Set.mem_smul_set.mp hy
  by_cases hm : m = 0
  · subst m
    refine ⟨p, hp, ?_⟩
    simpa using hpy
  · have hmℝ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    obtain ⟨x, hx, hxp⟩ := weighted_labelingMap_surjective hfin hspace ℓ hℓ
      (fun _ => (m : ℝ)⁻¹) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg m))
      (by simp [hmℝ]) hp
    refine ⟨x, hx, ?_⟩
    have heq : (m : ℝ)⁻¹ • (∑ j, labelingMap T hfin (ℓ j) x) = p := by
      simpa only [Finset.smul_sum] using hxp
    have heq' := congrArg (fun z => (m : ℝ) • z) heq
    simp only [smul_smul, mul_inv_cancel₀ hmℝ, one_smul] at heq'
    exact heq'.trans hpy

/-- The common barycentric coordinates express the sum of the label maps as
a convex combination of the vertex multiplicity vectors. -/
theorem sum_labelingMap_mem_convexHull (hfin : T.faces.Finite)
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ convexHull ℝ (s : Set _)) :
    (∑ j, labelingMap T hfin (ℓ j) x) ∈ convexHull ℝ (mult ℓ '' (s : Set _)) := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  have heq : (∑ j, labelingMap T hfin (ℓ j) x) = ∑ v ∈ s, w v • mult ℓ v := by
    simp_rw [labelingMap_eq_sum hfin _ hs hw0 hw1 hwx, mult_eq_sum, Finset.smul_sum]
    exact Finset.sum_comm
  rw [heq]
  exact (convex_convexHull ℝ _).sum_mem hw0 hw1
    (fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩)

/-- Surjectivity already gives a face whose multiplicity hull contains the
specified point; no genericity is needed for this statement. -/
theorem exists_face_mult_hull (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hℓ : ∀ j, IsSpernerLabeling T (ℓ j))
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ (m : ℝ) • stdSimplex ℝ (Fin (n + 1))) :
    ∃ s ∈ T.faces, y ∈ convexHull ℝ (mult ℓ '' (s : Set _)) := by
  obtain ⟨x, hx, hxy⟩ := sum_labelingMap_surjective hfin hspace ℓ hℓ hy
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  exact ⟨s, hs, hxy ▸ sum_labelingMap_mem_convexHull hfin ℓ hs hxs⟩

/-- **Theorem 2**: a generic point of the scaled simplex belongs to the
multiplicity hull of a full-dimensional triangulation face. -/
theorem thm2 (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hℓ : ∀ j, IsSpernerLabeling T (ℓ j))
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ (m : ℝ) • stdSimplex ℝ (Fin (n + 1)))
    (hgen : ∀ S : Finset (Fin (n + 1) → ℝ), S.card ≤ n →
      (∀ s ∈ S, IsLatticePoint m s) → y ∉ convexHull ℝ (S : Set _)) :
    ∃ s ∈ T.faces, s.card = n + 1 ∧
      y ∈ convexHull ℝ (mult ℓ '' (s : Set _)) := by
  classical
  obtain ⟨s, hs, hyh⟩ := exists_face_mult_hull hfin hspace ℓ hℓ hy
  refine ⟨s, hs, ?_, hyh⟩
  have hle := card_face_le hspace hs
  by_contra hne
  have hsmall : s.card ≤ n := by omega
  apply hgen (s.image (mult ℓ)) (Finset.card_image_le.trans hsmall)
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact mult_isLatticePoint ℓ u
  · simpa only [Finset.coe_image] using hyh

/-- Theorem 2 with the paper's explicit maximal-face conclusion. -/
theorem thm2_facet (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hℓ : ∀ j, IsSpernerLabeling T (ℓ j))
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ (m : ℝ) • stdSimplex ℝ (Fin (n + 1)))
    (hgen : ∀ S : Finset (Fin (n + 1) → ℝ), S.card ≤ n →
      (∀ s ∈ S, IsLatticePoint m s) → y ∉ convexHull ℝ (S : Set _)) :
    ∃ s ∈ T.facets, s.card = n + 1 ∧
      y ∈ convexHull ℝ (mult ℓ '' (s : Set _)) := by
  obtain ⟨s, hs, hc, hyh⟩ := thm2 hfin hspace ℓ hℓ hy hgen
  exact ⟨s, mem_facets_of_card_eq hspace hs hc, hc, hyh⟩

end SecretPreferences
