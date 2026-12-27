module

public import TopComb.Polytopes.ZonotopalTilings
public import TopComb.Polytopes.LowerFaces

/-!
# Regular zonotopal tilings

Let `v` be a finite family of vectors in `E`, and let `h` be a family of real numbers. The zonotope
of the vectors `(v i, h i)` in `E × ℝ` has the zonotope of the vectors `v i` as its projection, and
the projections of its lower faces form a zonotopal tiling. The tilings of this form are the
*regular* ones.

## Main definitions

* `Polytopes.liftVectors v h`: the vectors `(v i, h i)` and the additional vector `(0, -1)`.
* `Polytopes.IsRegularTiling v 𝒪`: the sign vectors of the lower faces of the zonotope of the
  vectors `(v i, h i)`, for some heights `h`, form the set `𝒪`.

## Main results

* `Polytopes.isLift_liftVectors`: the oriented matroid of `liftVectors v h` is a lift of that of
  `v`.
* `Polytopes.isLowerFace_zonotope_iff`: the lower faces of the zonotope of the vectors `(v i, h i)`
  are the cells of the affine covectors of this lift.
* `Polytopes.lowerComplex_zonotope`: **the projections of the lower faces are the tiles of the
  tiling of this lift.**
* `Polytopes.lowerComplex_liftVectors`: the additional vector, which has the direction of the
  projection, does not change this complex.
* `Polytopes.IsRegularTiling.isRealizable`: **if the tiling of a lift is regular, then the lift is
  realizable.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.5.
-/

@[expose] public section

open Set Module Convex TopComb.OrientedMatroid
open scoped TopComb.SignVector

namespace TopComb.Polytopes

variable {ι E : Type*}

section Algebra

variable [AddCommGroup E] [Module ℝ E] {v : ι → E} {h : ι → ℝ} {X : ι → SignType}

/-- The vectors `(v i, h i)` in `E × ℝ`, and the vector `(0, -1)` for the additional element. -/
def liftVectors (v : ι → E) (h : ι → ℝ) : Option ι → E × ℝ :=
  fun o => o.elim (0, -1) fun i => (v i, h i)

omit [Module ℝ E] in
@[simp] theorem liftVectors_none (v : ι → E) (h : ι → ℝ) : liftVectors v h none = (0, -1) := rfl

omit [Module ℝ E] in
@[simp] theorem liftVectors_some (v : ι → E) (h : ι → ℝ) (i : ι) :
    liftVectors v h (some i) = (v i, h i) := rfl

variable [Finite ι]

/-- **The oriented matroid of the lifted vectors is a lift** of the oriented matroid of `v`. -/
theorem isLift_liftVectors (v : ι → E) (h : ι → ℝ) :
    IsLift (ofVectors ℝ v) (ofVectors ℝ (liftVectors v h)) where
  mem_iff := by
    intro X
    constructor
    · rintro ⟨F, hF⟩
      have h0 : F (0, 1) = 0 := by
        have h1 := sign_eq_zero_iff.1 (hF none)
        have h2 : ((0 : E), (-1 : ℝ)) = -(0, 1) := by simp
        rwa [liftVectors_none, h2, map_neg, neg_eq_zero] at h1
      refine ⟨F ∘ₗ LinearMap.inl ℝ E ℝ, fun i => ?_⟩
      have h3 : (v i, h i) = (v i, 0) + h i • ((0 : E), (1 : ℝ)) := by simp
      have h4 := hF (some i)
      rwa [liftVectors_some, h3, map_add, map_smul, h0, smul_zero, add_zero] at h4
    · rintro ⟨φ, hφ⟩
      refine ⟨φ ∘ₗ LinearMap.fst ℝ E ℝ, fun o => ?_⟩
      cases o with
      | none => simp
      | some i => exact hφ i
  exists_ne_zero := ⟨_, ⟨LinearMap.snd ℝ E ℝ, fun _ => rfl⟩, by simp⟩

/-- The affine covectors of the lifted vectors are the sign vectors of the numbers
`φ (v i) - h i`, where `φ` is a linear form. -/
theorem mem_affineCovectors_liftVectors :
    X ∈ (ofVectors ℝ (liftVectors v h)).affineCovectors ↔
      ∃ φ : E →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i := by
  constructor
  · rintro ⟨F, hF⟩
    have h0 : 0 < F (0, -1) := sign_eq_one_iff.1 (hF none)
    refine ⟨(F (0, -1))⁻¹ • F ∘ₗ LinearMap.inl ℝ E ℝ, fun i => ?_⟩
    have h1 : (v i, h i) = (v i, 0) - h i • ((0 : E), (-1 : ℝ)) := by simp
    have h2 := hF (some i)
    rw [liftVectors_some, h1, map_sub, map_smul, smul_eq_mul, withSign_some] at h2
    rw [← h2, ← one_mul (SignType.sign (F (v i, 0) - _)), ← sign_pos (inv_pos.2 h0), ← sign_mul]
    congr 1
    change (F (0, -1))⁻¹ * F (v i, 0) - h i = _
    field_simp
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ∘ₗ LinearMap.fst ℝ E ℝ - LinearMap.snd ℝ E ℝ, fun o => ?_⟩
    cases o with
    | none => simp
    | some i => exact hφ i

/-- A set `𝒪` of sign vectors is a **regular zonotopal tiling** for the vectors `v i` if there are
heights `h i` such that `𝒪` consists of the sign vectors of the numbers `φ (v i) - h i`, for all
linear forms `φ`. These are the sign vectors of the lower faces of the zonotope of the vectors
`(v i, h i)`, see `isLowerFace_zonotope_iff`. -/
def IsRegularTiling (v : ι → E) (𝒪 : Set (ι → SignType)) : Prop :=
  ∃ h : ι → ℝ, 𝒪 = (ofVectors ℝ (liftVectors v h)).affineCovectors

/-- A lift with a regular tiling is the oriented matroid of lifted vectors. -/
theorem IsRegularTiling.exists_eq {L : OrientedMatroid (Option ι)}
    (h : IsRegularTiling v L.affineCovectors) (hL : IsLift (ofVectors ℝ v) L) :
    ∃ h : ι → ℝ, L = ofVectors ℝ (liftVectors v h) :=
  h.imp fun _ hh => hL.eq_of_affineCovectors_eq (isLift_liftVectors v _) hh

/-- **The lift of a regular tiling is realizable** (G. M. Ziegler, *Lectures on Polytopes*,
Lemma 7.30, in every rank). -/
theorem IsRegularTiling.isRealizable {L : OrientedMatroid (Option ι)}
    (h : IsRegularTiling v L.affineCovectors) (hL : IsLift (ofVectors ℝ v) L) :
    L.IsRealizable ℝ := by
  obtain ⟨h, rfl⟩ := h.exists_eq hL
  exact isRealizable_ofVectors _

end Algebra

section Tilings

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E} {h : ι → ℝ}
  {X : ι → SignType}

/-- The projection of a cell of lifted vectors. -/
theorem fst_image_zonotopeCell (v : ι → E) (h : ι → ℝ) (p : E × ℝ) (X : ι → SignType) :
    Prod.fst '' zonotopeCell (fun i => (v i, h i)) p X = zonotopeCell v p.1 X := by
  have h1 : ∀ c : ι → ℝ, (p + ∑ i, c i • (v i, h i)).1 = p.1 + ∑ i, c i • v i := fun c => by
    simp [Prod.fst_sum]
  ext x
  constructor
  · rintro ⟨_, ⟨c, hc, hcX, rfl⟩, rfl⟩
    exact ⟨c, hc, hcX, h1 c⟩
  · rintro ⟨c, hc, hcX, rfl⟩
    exact ⟨_, ⟨c, hc, hcX, rfl⟩, h1 c⟩

variable [FiniteDimensional ℝ E]

/-- **The lower faces of the zonotope of the vectors `(v i, h i)`** are the cells of the affine
covectors of the lifted vectors. -/
theorem isLowerFace_zonotope_iff (v : ι → E) (h : ι → ℝ) (p : E × ℝ) {F : Set (E × ℝ)} :
    IsLowerFace (zonotopeCell (fun i => (v i, h i)) p 0) F ↔
      ∃ X ∈ (ofVectors ℝ (liftVectors v h)).affineCovectors,
        F = zonotopeCell (fun i => (v i, h i)) p X := by
  have hneg : ((0 : E), (-1 : ℝ)) = -(0, 1) := by simp
  rw [isLowerFace_iff_functional (isPolytope_zonotopeCell _ p 0)]
  constructor
  · rintro ⟨⟨q, hq⟩, l, c, hl, hc, rfl⟩
    refine ⟨signsOf (fun i => (v i, h i)) l.toLinearMap, ⟨l.toLinearMap, fun o => ?_⟩, ?_⟩
    · cases o with
      | none =>
        refine sign_pos ?_
        change 0 < l (0, -1)
        rw [hneg, map_neg]
        exact neg_pos.2 hl
      | some i => rfl
    · rw [← setOf_isMaxOn_zonotopeCell]
      ext x
      refine and_congr_right fun hx => ⟨fun h1 y hy => (hc y hy).trans h1.ge, fun h1 => ?_⟩
      exact (hc x hx).antisymm (hq.2.ge.trans (h1 q hq.1))
  · rintro ⟨X, ⟨l, hl⟩, rfl⟩
    refine ⟨zonotopeCell_nonempty _ _ _, LinearMap.toContinuousLinearMap l,
      l p + ∑ i, |l (v i, h i)|, ?_, fun q hq => apply_le_of_mem_zonotope hq, ?_⟩
    · have h1 : 0 < l (0, -1) := sign_eq_one_iff.1 (hl none)
      rw [hneg, map_neg] at h1
      exact neg_pos.1 h1
    · have h1 : X = signsOf (fun i => (v i, h i)) l := funext fun i => (hl (some i)).symm
      ext x
      rw [h1]
      exact mem_zonotopeCell_signsOf

/-- **Regular tilings as projections.** The complex of the projections of the lower faces of the
zonotope of the vectors `(v i, h i)` is the complex of the tiles of the lifted vectors (G. M.
Ziegler, *Lectures on Polytopes*, Definition 7.29). -/
theorem lowerComplex_zonotope (v : ι → E) (h : ι → ℝ) (p : E × ℝ) :
    lowerComplex (isPolytope_zonotopeCell (fun i => (v i, h i)) p 0) =
      (isZonotopalTiling_affineCovectors (isLift_liftVectors v h) p.1).toComplex := by
  refine GeometricPolyhedralComplex.ext_cells fun Q => ?_
  rw [mem_cells_lowerComplex, IsZonotopalTiling.cells_toComplex, mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨X, hX, rfl⟩ := (isLowerFace_zonotope_iff v h p).1 hF
    exact ⟨X, hX, (fst_image_zonotopeCell v h p X).symm⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨_, (isLowerFace_zonotope_iff v h p).2 ⟨X, hX, rfl⟩, fst_image_zonotopeCell v h p X⟩

/-- **A summand in the direction of the projection** does not change the complex of the projections
of the lower faces: the zonotope of all lifted vectors, among them `(0, -1)`, has the same complex
as the zonotope of the vectors `(v i, h i)` (compare G. M. Ziegler, *Lectures on Polytopes*, proof
of Lemma 7.30). -/
theorem lowerComplex_liftVectors (v : ι → E) (h : ι → ℝ) (p : E × ℝ) :
    lowerComplex (isPolytope_zonotopeCell (liftVectors v h) p 0) =
      (isZonotopalTiling_affineCovectors (isLift_liftVectors v h) p.1).toComplex := by
  rw [← lowerComplex_zonotope]
  -- the points of the larger zonotope lie above or below points of the smaller one
  have key : ∀ (x : E) (y : ℝ), (x, y) ∈ zonotopeCell (liftVectors v h) p 0 ↔
      ∃ t : ℝ, (-1 ≤ t ∧ t ≤ 1) ∧ (x, y + t) ∈ zonotopeCell (fun i => (v i, h i)) p 0 := by
    intro x y
    simp only [zonotopeCell_zero]
    constructor
    · rintro ⟨c, hc, hxy⟩
      refine ⟨c none, hc none, fun i => c (some i), fun i => hc (some i), ?_⟩
      rw [Fintype.sum_option] at hxy
      have h1 : ((x, y + c none) : E × ℝ) = (x, y) + c none • ((0 : E), (1 : ℝ)) := by simp
      have h2 : c none • ((0 : E), (-1 : ℝ)) = -(c none • ((0 : E), (1 : ℝ))) := by simp
      rw [h1, hxy, liftVectors_none, h2]
      simp only [liftVectors_some]
      abel
    · rintro ⟨t, ht, c, hc, hxy⟩
      refine ⟨fun o => o.elim t c, fun o => ?_, ?_⟩
      · cases o
        exacts [ht, hc _]
      · rw [Fintype.sum_option]
        have h1 : ((x, y) : E × ℝ) = (x, y + t) + t • ((0 : E), (-1 : ℝ)) := by simp
        rw [h1, hxy, liftVectors_none]
        simp only [liftVectors_some, Option.elim_none, Option.elim_some]
        abel
  refine GeometricPolyhedralComplex.ext_cells fun Q => ?_
  rw [mem_cells_lowerComplex_iff, mem_cells_lowerComplex_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    have h1 : ∀ q ∈ zonotopeCell (fun i => (v i, h i)) p 0, ℓ q.1 + 1 ≤ q.2 := fun q hq => by
      have := hℓ (q.1, q.2 - 1) ((key _ _).2 ⟨1, by norm_num, by simpa using hq⟩)
      linarith
    refine ⟨ℓ + AffineMap.const ℝ E 1, h1, ext fun x => ?_⟩
    change (x, ℓ x) ∈ zonotopeCell (liftVectors v h) p 0 ↔
      (x, ℓ x + 1) ∈ zonotopeCell (fun i => (v i, h i)) p 0
    rw [key]
    refine ⟨fun ⟨t, ht, hx⟩ => ?_, fun hx => ⟨1, by norm_num, hx⟩⟩
    rwa [show (1 : ℝ) = t from le_antisymm (by linarith [h1 _ hx]) ht.2]
  · rintro ⟨ℓ, hℓ, rfl⟩
    refine ⟨ℓ - AffineMap.const ℝ E 1, fun q hq => ?_, ext fun x => ?_⟩
    · obtain ⟨t, ht, hq⟩ := (key q.1 q.2).1 hq
      have := hℓ _ hq
      change ℓ q.1 - 1 ≤ q.2
      dsimp only at this
      linarith [ht.2]
    · change (x, ℓ x) ∈ zonotopeCell (fun i => (v i, h i)) p 0 ↔
        (x, ℓ x - 1) ∈ zonotopeCell (liftVectors v h) p 0
      rw [key]
      refine ⟨fun hx => ⟨1, by norm_num, by rwa [sub_add_cancel]⟩, fun ⟨t, ht, hx⟩ => ?_⟩
      have h1 := hℓ _ hx
      dsimp only at h1
      have h2 : t = 1 := le_antisymm ht.2 (by linarith)
      rwa [h2, sub_add_cancel] at hx

/-- A regular set of sign vectors is a zonotopal tiling. -/
theorem IsRegularTiling.isZonotopalTiling {𝒪 : Set (ι → SignType)} (h : IsRegularTiling v 𝒪)
    (z : E) : IsZonotopalTiling v z 𝒪 := by
  obtain ⟨h, rfl⟩ := h
  exact isZonotopalTiling_affineCovectors (isLift_liftVectors v h) z

end Tilings

end TopComb.Polytopes
