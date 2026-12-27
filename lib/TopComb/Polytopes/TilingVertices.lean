module

public import TopComb.Polytopes.RegularZonotopalTilings
public import TopComb.Polytopes.ZonotopeVertices

/-!
# Simple vertices of zonotopal tilings

A vertex of a zonotopal tiling of an `r`-dimensional zonotope `Z` is *simple* if it lies on exactly
`r` edges and is a vertex of `Z`, or if it lies on exactly `r + 1` edges and is not a vertex of `Z`.
For the tiling of a lift by one element, the vertices are the affine covectors `σ` without zeros,
the edges at the vertex are the elements `i` such that `σ` with the sign at `i` replaced by zero is
an affine covector, and the vertex is a vertex of `Z` if and only if `σ` is a covector of the
vectors.

## Main definitions

* `Polytopes.edgesAt Γ x`: the edges of the complex `Γ` that contain the point `x`.
* `Polytopes.IsSimpleTilingVertex Γ x`: simple vertices.
* `Polytopes.simpleSigns L M`: the sign vectors of the simple vertices of the tiling of a lift.

## Main results

* `Polytopes.ncard_edgesAt`: the degree of a vertex in the tiling of a lift.
* `Polytopes.mem_extremePoints_iff_mem_covectors`: the vertices of the tiling that are vertices of
  the zonotope.
* `Polytopes.isSimpleTilingVertex_iff`: the simple vertices of the tiling of a lift.
* `Polytopes.mem_simpleSigns_liftVectors_iff`: the simple vertices of a regular tiling correspond to
  the simplicial regions on one side of the additional hyperplane.
* `Polytopes.rank_add_one_le_ncard_simple`: **a regular tiling of an `r`-dimensional zonotope has at
  least `r + 1` simple vertices that are vertices of the zonotope.**
* `Polytopes.card_sub_rank_le_ncard_simple`: **if the tiling has `m` zones and the zonotope is not
  itself a tile, then at least `m - r` simple vertices are not vertices of the zonotope.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.5.
-/

@[expose] public section

open Set Module Convex TopComb.OrientedMatroid TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace TopComb.Polytopes

variable {ι E : Type*}

section Definitions

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The edges of a polyhedral complex that contain the point `x`. -/
def edgesAt (Γ : GeometricPolyhedralComplex E) (x : E) : Set (Set E) :=
  {F ∈ Γ.cells | affineDim F = 1 ∧ x ∈ F}

/-- **Simple vertices of a tiling.** A vertex `x` of the complex `Γ` with the underlying set `Z` is
simple if it lies on `dim Z` edges and is a vertex of `Z`, or if it lies on `dim Z + 1` edges and is
not a vertex of `Z` (G. M. Ziegler, *Lectures on Polytopes*, Definition 7.33; the rank of the tiling
is `dim Z + 1`). -/
def IsSimpleTilingVertex (Γ : GeometricPolyhedralComplex E) (x : E) : Prop :=
  {x} ∈ Γ.cells ∧
    (x ∈ (⋃₀ Γ.cells).extremePoints ℝ ∧ (edgesAt Γ x).ncard = affineDim (⋃₀ Γ.cells) ∨
      x ∉ (⋃₀ Γ.cells).extremePoints ℝ ∧ (edgesAt Γ x).ncard = affineDim (⋃₀ Γ.cells) + 1)

end Definitions

section Signs

variable [DecidableEq ι]

/-- The sign vectors `σ` without zeros such that `(σ, +)` is a covector of `L` and the number of the
elements at which `σ` can be replaced by zero is the rank of `M` if `σ` is a covector of `M`, and
the rank of `M` plus one otherwise. For a lift `L` of the oriented matroid `M` of a configuration
they are the simple vertices of the tiling, see `isSimpleTilingVertex_iff`. -/
def simpleSigns [Finite ι] (L : OrientedMatroid (Option ι)) (M : OrientedMatroid ι) :
    Set (ι → SignType) :=
  {σ | σ ∈ L.affineCovectors ∧ (∀ i, σ i ≠ 0) ∧
    (σ ∈ M.covectors ∧ {i | Function.update σ i 0 ∈ L.affineCovectors}.ncard = M.rank ∨
      σ ∉ M.covectors ∧ {i | Function.update σ i 0 ∈ L.affineCovectors}.ncard = M.rank + 1)}

/-- A sign vector with the single zero `i` that conforms to `σ` is `σ` with the entry at `i`
replaced by zero. -/
theorem eq_update_of_conforms {X σ : ι → SignType} {i : ι} (hX : ∀ j, X j = 0 ↔ j = i)
    (h : X ≤ₛ σ) : X = Function.update σ i 0 := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, (hX j).2 rfl]
  · rw [Function.update_of_ne hj, h j (mt (hX j).1 hj)]

theorem update_eq_zero_iff {σ : ι → SignType} (hσ : ∀ i, σ i ≠ 0) (i j : ι) :
    Function.update σ i 0 j = 0 ↔ j = i := by
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hσ j, hj]

theorem update_conforms (σ : ι → SignType) (i : ι) : Function.update σ i 0 ≤ₛ σ := fun j hj => by
  rcases eq_or_ne j i with rfl | hji
  · exact absurd (Function.update_self ..) hj
  · rw [Function.update_of_ne hji]

end Signs

section Vertices

variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E} {z : E}
  {σ X : ι → SignType} {L : OrientedMatroid (Option ι)}

omit [DecidableEq ι] in
/-- A sign vector without zeros has a point as its cell. -/
theorem zonotopeCell_eq_signedSum (hσ : ∀ i, σ i ≠ 0) :
    zonotopeCell v z σ = {signedSum v z σ} :=
  zonotopeCell_eq_singleton_iff.2 fun i hi => absurd hi (hσ i)

omit [DecidableEq ι] in
/-- If no vector is zero, then only the sign vector zero has the whole zonotope as its cell. -/
theorem zonotopeCell_eq_zonotope_iff (hv : ∀ i, v i ≠ 0) :
    zonotopeCell v z X = zonotopeCell v z 0 ↔ X = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
  by_contra hi
  -- the cell of a linear form that is not zero at `v i` contains a point of the cell of `X`
  have key : ∀ φ : E →ₗ[ℝ] ℝ, φ (v i) ≠ 0 → (X i : ℝ) = (signsOf v φ i : ℝ) := fun φ hφ => by
    have h1 := center_mem_zonotopeCell v z (signsOf v φ)
    have h2 := h.ge (zonotopeCell_subset_zonotope v z _ h1)
    obtain ⟨c, hc, hcX, h3⟩ := h2
    rw [h3, mem_zonotopeCell_iff_of_mem_covectors (signsOf_mem_covectors v φ) hc] at h1
    rw [← hcX i hi]
    exact h1 i (sign_ne_zero.2 hφ)
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (hv i)
  have h1 := key φ.toLinearMap hφ
  have h2 := key (-φ.toLinearMap) (neg_ne_zero.2 hφ)
  rw [h1] at h2
  have h3 : signsOf v (-φ.toLinearMap) i = -signsOf v φ.toLinearMap i := by
    simp [signsOf, Left.sign_neg]
  rw [h3] at h2
  have h4 : signsOf v φ.toLinearMap i ≠ 0 := sign_ne_zero.2 hφ
  revert h2 h4
  rcases SignType.trichotomy (signsOf v φ.toLinearMap i) with h' | h' | h' <;> rw [h'] <;> norm_num

variable [FiniteDimensional ℝ E]

omit [DecidableEq ι] in
theorem signedSum_injOn (hL : IsLift (ofVectors ℝ v) L) (z : E) :
    InjOn (signedSum v z) {σ | σ ∈ L.affineCovectors ∧ ∀ i, σ i ≠ 0} := by
  rintro σ ⟨hσ, h1⟩ τ ⟨hτ, h2⟩ h
  refine (isZonotopalTiling_affineCovectors hL z).injOn hσ hτ ?_
  rw [zonotopeCell_eq_signedSum h1, zonotopeCell_eq_signedSum h2, h]

/-- **The degree of a vertex.** Suppose that no vector is zero and that every affine covector of the
lift whose zeros have rank one has a single zero. Then the edges at the vertex with the sign vector
`σ` correspond to the elements at which `σ` can be replaced by zero. -/
theorem ncard_edgesAt (hL : IsLift (ofVectors ℝ v) L) (hv : ∀ i, v i ≠ 0)
    (h1 : ∀ X ∈ L.affineCovectors, (ofVectors ℝ v).rk (SignVector.zeros X) = 1 →
      ∃ g, ∀ i, X i = 0 ↔ i = g) (hσ : σ ∈ L.affineCovectors) (h0 : ∀ i, σ i ≠ 0) :
    (edgesAt (isZonotopalTiling_affineCovectors hL z).toComplex (signedSum v z σ)).ncard =
      {i | Function.update σ i 0 ∈ L.affineCovectors}.ncard := by
  have hcell := zonotopeCell_eq_signedSum (v := v) (z := z) h0
  have h2 : edgesAt (isZonotopalTiling_affineCovectors hL z).toComplex (signedSum v z σ) =
      (fun i => zonotopeCell v z (Function.update σ i 0)) ''
        {i | Function.update σ i 0 ∈ L.affineCovectors} := by
    ext F
    constructor
    · rintro ⟨⟨X, hX, rfl⟩, hd, hx⟩
      rw [affineDim_zonotopeCell] at hd
      obtain ⟨i, hi⟩ := h1 X hX hd
      have h3 : X = Function.update σ i 0 := eq_update_of_conforms hi <|
        (zonotopeCell_subset_iff_of_isLift (z := z) hL hX hσ).1
          (hcell ▸ singleton_subset_iff.2 hx)
      subst h3
      exact ⟨i, hX, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨_, hi, rfl⟩, ?_, ?_⟩
      · rw [affineDim_zonotopeCell]
        exact rk_zeros_eq_one (hv i) fun j => update_eq_zero_iff h0 i j
      · have h3 := zonotopeCell_anti v z (update_conforms σ i)
        rw [hcell] at h3
        exact singleton_subset_iff.1 h3
  rw [h2, InjOn.ncard_image]
  intro i hi j hj hij
  have h3 := (isZonotopalTiling_affineCovectors hL z).injOn hi hj hij
  exact (update_eq_zero_iff h0 j i).1 (h3 ▸ (update_eq_zero_iff h0 i i).2 rfl)

omit [DecidableEq ι] in
/-- A vertex of the tiling is a vertex of the zonotope if and only if its sign vector is a covector
of the vectors. -/
theorem mem_extremePoints_iff_mem_covectors (hv : ∀ i, v i ≠ 0) (h0 : ∀ i, σ i ≠ 0) :
    signedSum v z σ ∈ (zonotopeCell v z 0).extremePoints ℝ ↔
      σ ∈ (ofVectors ℝ v).covectors := by
  rw [mem_extremePoints_zonotope_iff]
  constructor
  · rintro ⟨Y, hY, h⟩
    have h1 : signedSum v z σ ∈ zonotopeCell v z Y := h ▸ mem_singleton _
    have h2 := (mem_zonotopeCell_iff_of_mem_covectors hY.1 fun i => coe_signType_mem (σ i)).1 h1
    have h3 : ∀ i, Y i ≠ 0 := fun i hi => by
      have h4 : zonotopeCell v z Y = {z + ∑ i, (Y i : ℝ) • v i} := by
        have h5 := center_mem_zonotopeCell v z Y
        rw [h] at h5 ⊢
        rw [mem_singleton_iff.1 h5]
      exact hv i (zonotopeCell_eq_singleton_iff.1 h4 i hi)
    have h4 : Y = σ := funext fun i => by
      have h5 := h2 i (h3 i)
      revert h5
      rcases SignType.trichotomy (Y i) with h' | h' | h' <;>
        rcases SignType.trichotomy (σ i) with h'' | h'' | h'' <;> rw [h', h''] <;> norm_num
    exact h4 ▸ hY.1
  · intro h
    refine ⟨σ, ⟨h, fun Y _ i hi => absurd hi (h0 i)⟩, zonotopeCell_eq_signedSum h0⟩

omit [DecidableEq ι] in
/-- The vertices of the tiling of a lift. -/
theorem singleton_mem_cells_iff (hL : IsLift (ofVectors ℝ v) L) (hv : ∀ i, v i ≠ 0) {x : E} :
    {x} ∈ (isZonotopalTiling_affineCovectors hL z).toComplex.cells ↔
      ∃ σ ∈ L.affineCovectors, (∀ i, σ i ≠ 0) ∧ signedSum v z σ = x := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have h1 : zonotopeCell v z σ = {z + ∑ i, (σ i : ℝ) • v i} := by
      have h2 := center_mem_zonotopeCell v z σ
      rw [h] at h2 ⊢
      rw [mem_singleton_iff.1 h2]
    refine ⟨σ, hσ, fun i hi => hv i (zonotopeCell_eq_singleton_iff.1 h1 i hi), ?_⟩
    exact singleton_injective (h1.symm.trans h)
  · rintro ⟨σ, hσ, h0, rfl⟩
    exact ⟨σ, hσ, zonotopeCell_eq_signedSum h0⟩

/-- **The simple vertices of the tiling of a lift** in terms of the sign vectors. -/
theorem isSimpleTilingVertex_iff (hL : IsLift (ofVectors ℝ v) L) (hv : ∀ i, v i ≠ 0)
    (h1 : ∀ X ∈ L.affineCovectors, (ofVectors ℝ v).rk (SignVector.zeros X) = 1 →
      ∃ g, ∀ i, X i = 0 ↔ i = g) {x : E} :
    IsSimpleTilingVertex (isZonotopalTiling_affineCovectors hL z).toComplex x ↔
      ∃ σ ∈ simpleSigns L (ofVectors ℝ v), signedSum v z σ = x := by
  have key : ∀ σ ∈ L.affineCovectors, (∀ i, σ i ≠ 0) →
      (IsSimpleTilingVertex (isZonotopalTiling_affineCovectors hL z).toComplex (signedSum v z σ) ↔
        σ ∈ simpleSigns L (ofVectors ℝ v)) := fun σ hσ h0 => by
    rw [IsSimpleTilingVertex, IsZonotopalTiling.sUnion_cells_toComplex, affineDim_zonotope,
      ncard_edgesAt hL hv h1 hσ h0, mem_extremePoints_iff_mem_covectors hv h0,
      and_iff_right ((singleton_mem_cells_iff hL hv).2 ⟨σ, hσ, h0, rfl⟩)]
    exact ⟨fun h => ⟨hσ, h0, h⟩, fun h => h.2.2⟩
  constructor
  · intro h
    obtain ⟨σ, hσ, h0, rfl⟩ := (singleton_mem_cells_iff hL hv).1 h.1
    exact ⟨σ, (key σ hσ h0).1 h, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact (key σ hσ.1 hσ.2.1).2 hσ

/-- **Counting simple vertices** of the tiling of a lift: those that are vertices of the zonotope
have covectors of the vectors as sign vectors. -/
theorem ncard_isSimpleTilingVertex (hL : IsLift (ofVectors ℝ v) L) (hv : ∀ i, v i ≠ 0)
    (h1 : ∀ X ∈ L.affineCovectors, (ofVectors ℝ v).rk (SignVector.zeros X) = 1 →
      ∃ g, ∀ i, X i = 0 ↔ i = g) (z : E) (p : E → Prop) (q : (ι → SignType) → Prop)
    (hpq : ∀ σ ∈ simpleSigns L (ofVectors ℝ v), p (signedSum v z σ) ↔ q σ) :
    {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors hL z).toComplex x ∧ p x}.ncard =
      {σ | σ ∈ simpleSigns L (ofVectors ℝ v) ∧ q σ}.ncard := by
  have h2 : {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors hL z).toComplex x ∧ p x} =
      signedSum v z '' {σ | σ ∈ simpleSigns L (ofVectors ℝ v) ∧ q σ} := by
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      obtain ⟨σ, hσ, rfl⟩ := (isSimpleTilingVertex_iff hL hv h1).1 hx
      exact ⟨σ, ⟨hσ, (hpq σ hσ).1 hp⟩, rfl⟩
    · rintro ⟨σ, ⟨hσ, hq⟩, rfl⟩
      exact ⟨(isSimpleTilingVertex_iff hL hv h1).2 ⟨σ, hσ, rfl⟩, (hpq σ hσ).2 hq⟩
  have h3 : {σ | σ ∈ simpleSigns L (ofVectors ℝ v) ∧ q σ} ⊆
      {σ | σ ∈ L.affineCovectors ∧ ∀ i, σ i ≠ 0} := fun σ hσ => ⟨hσ.1.1, hσ.1.2.1⟩
  rw [h2, ((signedSum_injOn hL z).mono h3).ncard_image]

end Vertices

section Regular

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E} {h : ι → ℝ} {z : E}
  {σ X : ι → SignType}

omit [Fintype ι] in
/-- If the lifted vectors contain no parallel vectors, then the vectors `v i` are not zero. -/
theorem ne_zero_of_liftVectors (hu : IsSimpleFamily ℝ (liftVectors v h)) (i : ι) : v i ≠ 0 := by
  intro h0
  refine (hu none).2 (some i) (by simp) (Submodule.mem_span_singleton.2 ⟨-h i, ?_⟩)
  simp [h0]

omit [Fintype ι] in
/-- If the lifted vectors contain no parallel vectors, then the affine covectors whose zeros have
rank one have a single zero. -/
theorem exists_single_zero_liftVectors [Finite ι] (hu : IsSimpleFamily ℝ (liftVectors v h))
    (hX : X ∈ (ofVectors ℝ (liftVectors v h)).affineCovectors)
    (h1 : (ofVectors ℝ v).rk (SignVector.zeros X) = 1) : ∃ g, ∀ i, X i = 0 ↔ i = g := by
  obtain ⟨φ, hφ⟩ := mem_affineCovectors_liftVectors.1 hX
  rw [rk_ofVectors] at h1
  obtain ⟨g, hg⟩ : ∃ g, X g = 0 := by
    by_contra! h0
    rw [show SignVector.zeros X = ∅ from eq_empty_of_forall_notMem h0, image_empty,
      Submodule.span_empty, finrank_bot] at h1
    exact zero_ne_one h1
  refine ⟨g, fun i => ⟨fun hi => ?_, fun hi => hi ▸ hg⟩⟩
  have := FiniteDimensional.span_of_finite ℝ (toFinite (v '' SignVector.zeros X))
  have h2 : Submodule.span ℝ {v g} ≤ Submodule.span ℝ (v '' SignVector.zeros X) :=
    Submodule.span_mono (singleton_subset_iff.2 ⟨g, hg, rfl⟩)
  have h3 := Submodule.eq_of_le_of_finrank_eq h2
    (by rw [finrank_span_singleton (ne_zero_of_liftVectors hu g), h1])
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h3 ▸ Submodule.subset_span ⟨i, hi, rfl⟩ :
    v i ∈ Submodule.span ℝ {v g})
  have h4 : ∀ j, X j = 0 → φ (v j) = h j := fun j hj =>
    sub_eq_zero.1 (sign_eq_zero_iff.1 ((hφ j).trans hj))
  have h5 : a * h g = h i := by rw [← h4 g hg, ← h4 i hi, ← ha, map_smul, smul_eq_mul]
  refine Option.some_injective ι (hu.eq_of_mem_span (Submodule.mem_span_singleton.2 ⟨a, ?_⟩))
  rw [liftVectors_some, liftVectors_some, Prod.smul_mk, ha, smul_eq_mul, h5]

variable [DecidableEq ι]

omit [DecidableEq ι] in
private theorem ncard_walls {S : Set ι} {p : Prop} {W : Set (Option ι)} (hn : none ∈ W ↔ p)
    (hs : ∀ i, some i ∈ W ↔ i ∈ S) (r : ℕ) :
    W.ncard = r + 1 ↔ p ∧ S.ncard = r ∨ ¬p ∧ S.ncard = r + 1 := by
  have h1 : (some '' S).ncard = S.ncard := ncard_image_of_injective _ (Option.some_injective ι)
  by_cases hp : p
  · have h2 : W = insert none (some '' S) := by
      ext o
      cases o <;> simp [hn, hs, hp]
    rw [h2, ncard_insert_of_notMem (by simp) (toFinite _), h1]
    simp [hp]
  · have h2 : W = some '' S := by
      ext o
      cases o <;> simp [hn, hs, hp]
    rw [h2, h1]
    simp [hp]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The walls of a region on the positive side of the additional hyperplane. -/
theorem isWall_liftVectors_iff (hu : IsSimpleFamily ℝ (liftVectors v h))
    (hτ : withSign σ 1 ∈ regions (centralForms (evalForms (liftVectors v h)))) :
    (IsWall (evalForms (liftVectors v h)) (withSign σ 1) none ↔ σ ∈ (ofVectors ℝ v).covectors) ∧
      ∀ i, IsWall (evalForms (liftVectors v h)) (withSign σ 1) (some i) ↔
        Function.update σ i 0 ∈ (ofVectors ℝ (liftVectors v h)).affineCovectors := by
  have hL := isLift_liftVectors v h
  have h0 : ∀ i, σ i ≠ 0 := fun i => ne_zero_of_mem_regions hτ (some i)
  constructor
  · rw [isWall_evalForms_iff hu hτ, ← hL.mem_iff]
    constructor
    · rintro ⟨X, hX, h1, h2⟩
      have h3 : X = withSign σ 0 := funext fun o => by
        cases o with
        | none => exact (h1 none).2 rfl
        | some i => exact h2 (some i) (mt (h1 _).1 (by simp))
      exact h3 ▸ hX
    · refine fun h1 => ⟨_, h1, fun o => ?_, fun o ho => ?_⟩
      · cases o <;> simp [h0]
      · cases o with
        | none => exact absurd rfl ho
        | some i => rfl
  · intro i
    rw [isWall_evalForms_iff hu hτ]
    constructor
    · rintro ⟨X, hX, h1, h2⟩
      have h3 : X = withSign (Function.update σ i 0) 1 := by
        rw [← withSign_comp_some X, h2 none (mt (h1 _).1 (by simp)), withSign_none,
          eq_update_of_conforms (X := X ∘ some) (σ := σ) (i := i) (fun j => by simp [h1])
            fun j hj => h2 (some j) hj]
      rw [h3] at hX
      exact hX
    · refine fun h1 => ⟨_, h1, fun o => ?_, fun o ho => ?_⟩
      · cases o with
        | none => simp
        | some j =>
          rw [withSign_some, update_eq_zero_iff h0, Option.some_inj]
      · cases o with
        | none => rfl
        | some j => exact update_conforms σ i j ho

/-- **The simple vertices of a regular tiling** correspond to the simplicial regions of the
arrangement of the lifted vectors on the positive side of the additional hyperplane. -/
theorem mem_simpleSigns_liftVectors_iff (hu : IsSimpleFamily ℝ (liftVectors v h)) :
    σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ↔
      IsSimplicialRegion (evalForms (liftVectors v h)) (withSign σ 1) := by
  have key : withSign σ 1 ∈ regions (centralForms (evalForms (liftVectors v h))) →
      (σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ↔
        IsSimplicialRegion (evalForms (liftVectors v h)) (withSign σ 1)) := by
    intro hτ
    obtain ⟨h1, h2⟩ := isWall_liftVectors_iff hu hτ
    have h3 := mem_regions_evalForms_iff.1 hτ
    have h4 := (bijOn_regions_extremePoints (fun i => (hu i).1) (0 : E × ℝ)).mapsTo hτ
    rw [← isSimpleVertex_zonotope_iff (z := 0) hu hτ, IsSimpleVertex, and_iff_right h4,
      ncard_neighbors_zonotope hu hτ, affineDim_zonotope, (isLift_liftVectors v h).rank_eq,
      ncard_walls (S := {i | Function.update σ i 0 ∈
        (ofVectors ℝ (liftVectors v h)).affineCovectors}) h1 h2]
    exact ⟨fun h => h.2.2, fun h => ⟨h3.1, fun i => h3.2 (some i), h⟩⟩
  constructor
  · intro hσ
    refine (key (mem_regions_evalForms_iff.2 ⟨hσ.1, fun o => ?_⟩)).1 hσ
    cases o with
    | none => exact one_ne_zero
    | some i => exact hσ.2.1 i
  · exact fun hσ => (key hσ.1).2 hσ

/-- Half of the simplicial regions with a symmetric property lie on the positive side of the
additional hyperplane. -/
private theorem two_mul_ncard_eq (hu : IsSimpleFamily ℝ (liftVectors v h))
    (q : (Option ι → SignType) → Prop) (hq : ∀ τ, q τ → q (-τ)) :
    {τ | IsSimplicialRegion (evalForms (liftVectors v h)) τ ∧ q τ}.ncard =
      2 * {σ | σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ∧
        q (withSign σ 1)}.ncard := by
  rw [ncard_eq_two_mul (g := none)
    (S := {τ | IsSimplicialRegion (evalForms (liftVectors v h)) τ ∧ q τ})
    (fun τ hτ => ⟨hτ.1.neg, hq τ hτ.2⟩) fun τ hτ => ne_zero_of_mem_regions hτ.1.1 none,
    ← ncard_image_of_injective (f := fun σ : ι → SignType => withSign σ 1) _ withSign_injective]
  congr 2
  ext τ
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : withSign (τ ∘ some) 1 = τ := by rw [← h3, withSign_comp_some]
    exact ⟨τ ∘ some, ⟨(mem_simpleSigns_liftVectors_iff hu).2 (h4.symm ▸ h1), h4.symm ▸ h2⟩, h4⟩
  · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨(mem_simpleSigns_liftVectors_iff hu).1 h1, h2⟩, rfl⟩

/-- The vertices of a zonotope with a property of their regions are not more than the regions. -/
private theorem ncard_vertices_le {κ F : Type*} [Fintype κ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {u : κ → F} (hu : IsSimpleFamily ℝ u) {p : F → Prop}
    {q : (κ → SignType) → Prop}
    (hpq : ∀ τ ∈ regions (centralForms (evalForms u)), p (signedSum u 0 τ) → q τ) :
    {x | IsSimpleVertex (zonotopeCell u 0 0) x ∧ p x}.ncard ≤
      {τ | IsSimplicialRegion (evalForms u) τ ∧ q τ}.ncard := by
  refine (ncard_le_ncard (t := signedSum u 0 '' {τ | IsSimplicialRegion (evalForms u) τ ∧ q τ})
    ?_ (toFinite _)).trans (ncard_image_le (toFinite _))
  rintro x ⟨hx, hp⟩
  obtain ⟨τ, hτ, rfl⟩ := (bijOn_regions_extremePoints (fun i => (hu i).1) 0).surjOn hx.1
  exact ⟨τ, ⟨(isSimpleVertex_zonotope_iff hu hτ).1 hx, hpq τ hτ hp⟩, rfl⟩

/-- The simple vertices of a regular tiling with a property in terms of sign vectors. -/
theorem ncard_simple_liftVectors (hu : IsSimpleFamily ℝ (liftVectors v h)) (z : E) :
    {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors (isLift_liftVectors v h)
        z).toComplex x ∧ x ∈ (zonotopeCell v z 0).extremePoints ℝ}.ncard =
      {σ | σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ∧
        σ ∈ (ofVectors ℝ v).covectors}.ncard ∧
    {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors (isLift_liftVectors v h)
        z).toComplex x ∧ x ∉ (zonotopeCell v z 0).extremePoints ℝ}.ncard =
      {σ | σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ∧
        σ ∉ (ofVectors ℝ v).covectors}.ncard := by
  have hv := ne_zero_of_liftVectors hu
  exact ⟨ncard_isSimpleTilingVertex (isLift_liftVectors v h) hv
      (fun X hX => exists_single_zero_liftVectors hu hX) z _ _
      fun σ hσ => mem_extremePoints_iff_mem_covectors hv hσ.2.1,
    ncard_isSimpleTilingVertex (isLift_liftVectors v h) hv
      (fun X hX => exists_single_zero_liftVectors hu hX) z _ _
      fun σ hσ => not_congr (mem_extremePoints_iff_mem_covectors hv hσ.2.1)⟩

/-- **Simple vertices of regular tilings at vertices of the zonotope.** If the vectors `(v i, h i)`
and `(0, -1)` contain no two parallel vectors, then the regular tiling with the heights `h i` of an
`r`-dimensional zonotope has at least `r + 1` simple vertices that are vertices of the zonotope
(G. M. Ziegler, *Lectures on Polytopes*, Corollary 7.34). -/
theorem rank_add_one_le_ncard_simple (hu : IsSimpleFamily ℝ (liftVectors v h)) (z : E) :
    affineDim (zonotopeCell v z 0) + 1 ≤
      {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors (isLift_liftVectors v h)
        z).toComplex x ∧ x ∈ (zonotopeCell v z 0).extremePoints ℝ}.ncard := by
  have h1 := (two_mul_affineDim_le_ncard_isSimpleVertex hu 0 none).trans
    (ncard_vertices_le hu fun τ hτ => (exists_isEdge_isInZone_iff hu hτ).1)
  rw [two_mul_ncard_eq hu (fun τ => IsWall (evalForms (liftVectors v h)) τ none)
    fun τ hτ => hτ.neg, affineDim_zonotope, (isLift_liftVectors v h).rank_eq] at h1
  rw [(ncard_simple_liftVectors hu z).1, affineDim_zonotope]
  have h2 : {σ | σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ∧
      IsWall (evalForms (liftVectors v h)) (withSign σ 1) none} =
      {σ | σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ∧
        σ ∈ (ofVectors ℝ v).covectors} := ext fun σ => and_congr_right fun hσ =>
    (isWall_liftVectors_iff hu ((mem_simpleSigns_liftVectors_iff hu).1 hσ).1).1
  rw [h2] at h1
  omega

/-- **Simple vertices of regular tilings that are not vertices of the zonotope.** Suppose that the
vectors `(v i, h i)` and `(0, -1)` contain no two parallel vectors and that the zonotope is not
itself a tile. Then the regular tiling with the heights `h i` of an `r`-dimensional zonotope with
`m` vectors has at least `m - r` simple vertices that are not vertices of the zonotope (G. M.
Ziegler, *Lectures on Polytopes*, Corollary 7.34). -/
theorem card_sub_rank_le_ncard_simple (hu : IsSimpleFamily ℝ (liftVectors v h)) (z : E)
    (h0 : 0 ∉ (ofVectors ℝ (liftVectors v h)).affineCovectors) :
    Fintype.card ι - affineDim (zonotopeCell v z 0) ≤
      {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors (isLift_liftVectors v h)
        z).toComplex x ∧ x ∉ (zonotopeCell v z 0).extremePoints ℝ}.ncard := by
  have hspan : liftVectors v h none ∈
      Submodule.span ℝ (liftVectors v h '' {o | o ≠ none}) := by
    by_contra hcon
    obtain ⟨F, hF, hF'⟩ := Submodule.exists_le_ker_of_notMem hcon
    have hFi : ∀ i, F (v i, h i) = 0 := fun i =>
      hF' (Submodule.subset_span ⟨some i, by simp, rfl⟩)
    refine h0 ⟨(F (0, -1))⁻¹ • F, fun o => ?_⟩
    cases o with
    | none =>
      refine sign_pos ?_
      rw [liftVectors_none] at hF ⊢
      rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hF]
      exact one_pos
    | some i => simp [hFi i]
  have h1 := (two_mul_sub_le_ncard_isSimpleVertex hu 0 hspan).trans
    (ncard_vertices_le hu fun τ hτ => mt (exists_isEdge_isInZone_iff hu hτ).2)
  rw [two_mul_ncard_eq hu (fun τ => ¬IsWall (evalForms (liftVectors v h)) τ none)
    fun τ hτ h' => hτ (isWall_neg_iff.1 h'), affineDim_zonotope,
    (isLift_liftVectors v h).rank_eq, Fintype.card_option] at h1
  rw [(ncard_simple_liftVectors hu z).2, affineDim_zonotope]
  have h2 : {σ | σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ∧
      ¬IsWall (evalForms (liftVectors v h)) (withSign σ 1) none} =
      {σ | σ ∈ simpleSigns (ofVectors ℝ (liftVectors v h)) (ofVectors ℝ v) ∧
        σ ∉ (ofVectors ℝ v).covectors} := ext fun σ => and_congr_right fun hσ =>
    not_congr (isWall_liftVectors_iff hu ((mem_simpleSigns_liftVectors_iff hu).1 hσ).1).1
  rw [h2] at h1
  omega

end Regular

end TopComb.Polytopes
