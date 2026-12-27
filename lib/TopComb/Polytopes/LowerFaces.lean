module

public import TopComb.Polytopes.CellwiseAffineMaps
public import TopComb.Subdivisions.Representation

/-!
# Lower faces of a polytope and their projections

Let `P` be a polytope in `E × ℝ`, where the last coordinate is the height.

* `TopComb.Polytopes.IsLowerFace P F`: **a lower face** is a nonempty face `F` of `P` such that no
  point of `P` lies below a point of `F`.
* `TopComb.Polytopes.isLowerFace_iff`, `TopComb.Polytopes.isLowerFace_iff_functional`:
  **equivalently**, `F` consists of the points of `P` on a hyperplane that is the graph of an affine
  function below `P`; or `F` is given by a valid inequality `l x ≤ c` with a negative coefficient of
  the last coordinate.
* `TopComb.Polytopes.lowerComplex`: **the projections of the lower faces form a polyhedral complex**
  whose underlying set is the projection of `P`
  (`TopComb.Polytopes.sUnion_cells_lowerComplex`). The lower faces of `P` are isomorphic to the
  cells (`TopComb.Polytopes.lowerFaceOrderIso`).
* `TopComb.Polytopes.lowerEnvelope P`: the function `x ↦ min {y | (x, y) ∈ P}`. It is convex on the
  projection of `P` (`TopComb.Polytopes.convexOn_lowerEnvelope`), and the cells of the complex are
  the sets on which it agrees with an affine function below it
  (`TopComb.Polytopes.mem_cells_lowerComplex_iff_lowerEnvelope`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Definition 5.3.
-/

@[expose] public section

open Set Convex TopComb.Subdivisions

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G : Set (E × ℝ)}

/-- **A lower face** of a set `P` in `E × ℝ`: a nonempty face `F` such that no point of `P` lies
below a point of `F`. -/
def IsLowerFace (P F : Set (E × ℝ)) : Prop :=
  IsFace P F ∧ F.Nonempty ∧ ∀ p ∈ F, ∀ t : ℝ, 0 < t → (p.1, p.2 - t) ∉ P

/-- The height of a point of a lower face is the least height of a point of `P` over the same point.
-/
theorem IsLowerFace.snd_le (h : IsLowerFace P F) {p : E × ℝ} (hp : p ∈ F) {y : ℝ}
    (hy : (p.1, y) ∈ P) : p.2 ≤ y := by
  by_contra hlt
  exact h.2.2 p hp (p.2 - y) (by linarith) (by rwa [sub_sub_cancel])

/-- **Supporting affine functions**: over every point `x` of the projection of a polytope there is a
point `(x, ℓ x)` of the polytope, where `ℓ` is an affine function below the polytope. -/
theorem exists_affineMap_le (hP : IsPolytope P) {x : E} (hx : x ∈ Prod.fst '' P) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ p ∈ P, ℓ p.1 ≤ p.2) ∧ (x, ℓ x) ∈ P := by
  have := hP.extremePoints_finite.fintype
  have hconv := hP.convexHull_extremePoints
  let a : P.extremePoints ℝ → E := fun v => v.1.1
  let h : P.extremePoints ℝ → ℝ := fun v => v.1.2
  have hx' : x ∈ convexHull ℝ (range a) := by
    have h1 : range a = LinearMap.fst ℝ E ℝ '' P.extremePoints ℝ := by
      ext y
      simp [a]
    rw [h1, ← LinearMap.image_convexHull, ← hconv]
    exact hx
  obtain ⟨ℓ, w, hℓ, hw, htight⟩ := exists_isRep_tight h hx'
  refine ⟨ℓ, fun p hp => ?_, ?_⟩
  · have h1 : convexHull ℝ (P.extremePoints ℝ) ⊆ {p : E × ℝ | ℓ p.1 ≤ p.2} := by
      refine convexHull_min (fun v hv => hℓ ⟨v, hv⟩) fun p hp q hq s t hs ht hst => ?_
      change ℓ (s • p.1 + t • q.1) ≤ s * p.2 + t * q.2
      rw [Convex.combo_affine_apply hst]
      exact add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)
    exact h1 (hconv ▸ hp)
  · have h1 : ∑ v, w v • (v : E × ℝ) = (x, ℓ x) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact hw.sum_smul
      · rw [Prod.snd_sum, hw.affineMap_eq ℓ]
        refine Finset.sum_congr rfl fun v _ => ?_
        change w v * h v = _
        by_cases hv : w v = 0
        · rw [hv, zero_mul, zero_mul]
        · rw [htight v hv]
    rw [← h1]
    exact hP.convex.sum_mem (fun v _ => hw.nonneg v) hw.sum_eq fun v _ => extremePoints_subset v.2

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The points of `P` on the graph of an affine function below `P` form a face. -/
theorem isFace_setOf_snd_eq {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ p ∈ P, ℓ p.1 ≤ p.2) :
    IsFace P {p ∈ P | p.2 = ℓ p.1} := by
  have h := isFace_setOf_affineMap_eq_zero (P := P)
    (ℓ.comp (LinearMap.fst ℝ E ℝ).toAffineMap - (LinearMap.snd ℝ E ℝ).toAffineMap)
    fun p hp => sub_nonpos.2 (hℓ p hp)
  convert h using 1
  ext p
  exact and_congr_right fun _ => ⟨fun h => sub_eq_zero.2 h.symm, fun h => (sub_eq_zero.1 h).symm⟩

/-- **The two descriptions of lower faces**: a nonempty set `F` is a lower face of `P` if and only
if it consists of the points of `P` on the graph of an affine function below `P`. -/
theorem isLowerFace_iff (hP : IsPolytope P) :
    IsLowerFace P F ↔ F.Nonempty ∧
      ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ p ∈ P, ℓ p.1 ≤ p.2) ∧ F = {p ∈ P | p.2 = ℓ p.1} := by
  constructor
  · intro h
    refine ⟨h.2.1, ?_⟩
    obtain ⟨x, hx⟩ := h.2.1.intrinsicInterior (hP.of_isFace h.1).convex
    have hxF := intrinsicInterior_subset hx
    obtain ⟨ℓ, hℓ, hxℓ⟩ := exists_affineMap_le hP ⟨x, h.1.subset hxF, rfl⟩
    have hx2 : x.2 = ℓ x.1 := (h.snd_le hxF hxℓ).antisymm (hℓ x (h.1.subset hxF))
    -- the graph of `ℓ` contains `F`
    have hFℓ : ∀ p ∈ F, p.2 = ℓ p.1 := by
      have h1 : IsFace F (F ∩ {p ∈ P | p.2 = ℓ p.1}) :=
        isFace_of_subset (h.1.inter (isFace_setOf_snd_eq hℓ)) h.1 inter_subset_left
      have h2 := (mem_intrinsicInterior_iff (hP.of_isFace h.1) hxF).1 hx _ h1
        ⟨hxF, h.1.subset hxF, hx2⟩
      exact fun p hp => (h2.symm.subset hp).2.2
    -- add a multiple of `ℓ p.1 - p.2` to a functional that defines `F`
    obtain ⟨g, hg, hFg⟩ := exists_affineMap_of_isFace h.1
    set s : ℝ := g.linear (0, 1) with hs
    have hg' : ∀ p : E × ℝ, g p = g (p.1, 0) + p.2 * s := fun p => by
      have h1 : p = p.2 • ((0 : E), (1 : ℝ)) +ᵥ (p.1, (0 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [h1, g.map_vadd, map_smul]
      rw [vadd_eq_add, smul_eq_mul, add_comm]
    set K : ℝ := |s| + 1 with hK
    have hKs : 0 < K - s := by linarith [le_abs_self s]
    have hK0 : 0 < K := by positivity
    let g₀ : E →ᵃ[ℝ] ℝ := g.comp ((LinearMap.inl ℝ E ℝ).toAffineMap)
    refine ⟨(K - s)⁻¹ • (g₀ + K • ℓ), ?_, ?_⟩
    · intro p hp
      change (K - s)⁻¹ * (g (p.1, 0) + K * ℓ p.1) ≤ p.2
      rw [inv_mul_le_iff₀ hKs]
      have h1 := hg p hp
      rw [hg' p] at h1
      have h2 := mul_le_mul_of_nonneg_left (hℓ p hp) hK0.le
      linarith
    · ext p
      have h3 : p.2 = ((K - s)⁻¹ • (g₀ + K • ℓ) : E →ᵃ[ℝ] ℝ) p.1 ↔
          g p + K * (ℓ p.1 - p.2) = 0 := by
        change p.2 = (K - s)⁻¹ * (g (p.1, 0) + K * ℓ p.1) ↔ _
        rw [eq_inv_mul_iff_mul_eq₀ hKs.ne', hg' p]
        constructor <;> intro h <;> linarith
      refine Iff.trans ?_ (and_congr_right fun _ => h3).symm
      constructor
      · intro hp
        have h1 : g p = 0 := (hFg.subset hp).2
        exact ⟨h.1.subset hp, by rw [h1, hFℓ p hp, sub_self, mul_zero, add_zero]⟩
      · rintro ⟨hp, h0⟩
        rw [hFg]
        have h1 := hg p hp
        have h2 := mul_nonpos_of_nonneg_of_nonpos hK0.le (sub_nonpos.2 (hℓ p hp))
        exact ⟨hp, by linarith⟩
  · rintro ⟨hne, ℓ, hℓ, rfl⟩
    refine ⟨isFace_setOf_snd_eq hℓ, hne, fun p hp t ht h => ?_⟩
    have h1 := hℓ _ h
    have h2 : p.2 = ℓ p.1 := hp.2
    simp only at h1
    linarith

/-- **Lower faces are given by valid inequalities with a negative last coefficient**: a nonempty set
`F` is a lower face of `P` if and only if `F = {p ∈ P | l p = c}` for an inequality `l p ≤ c` that
is valid for `P` with `l (0, 1) < 0`. -/
theorem isLowerFace_iff_functional (hP : IsPolytope P) :
    IsLowerFace P F ↔ F.Nonempty ∧ ∃ (l : StrongDual ℝ (E × ℝ)) (c : ℝ), l (0, 1) < 0 ∧
      (∀ p ∈ P, l p ≤ c) ∧ F = {p ∈ P | l p = c} := by
  rw [isLowerFace_iff hP]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    have h1 : ∀ x, ℓ x = ℓ.linear x + ℓ 0 := fun x => by
      have := ℓ.map_vadd 0 x
      simpa using this
    let l : StrongDual ℝ (E × ℝ) :=
      LinearMap.toContinuousLinearMap (ℓ.linear ∘ₗ LinearMap.fst ℝ E ℝ - LinearMap.snd ℝ E ℝ)
    have hl : ∀ p, l p = ℓ.linear p.1 - p.2 := fun _ => rfl
    refine ⟨l, -ℓ 0, ?_, fun p hp => ?_, ?_⟩
    · rw [hl, map_zero]
      norm_num
    · have := hℓ p hp
      rw [h1] at this
      rw [hl]
      linarith
    · ext p
      refine and_congr_right fun _ => ?_
      rw [hl, h1 p.1]
      constructor <;> intro h <;> linarith
  · rintro ⟨l, c, hneg, hl, rfl⟩
    set s := l (0, 1)
    have h1 : ∀ p : E × ℝ, l p = l (p.1, 0) + p.2 * s := fun p => by
      have h2 : p = (p.1, 0) + p.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [h2, map_add, map_smul, smul_eq_mul]
    let l₀ : E →ᵃ[ℝ] ℝ := (l.toLinearMap ∘ₗ LinearMap.inl ℝ E ℝ).toAffineMap
    have h3 : ∀ x, ((-s)⁻¹ • (l₀ - AffineMap.const ℝ E c) : E →ᵃ[ℝ] ℝ) x =
        (-s)⁻¹ * (l (x, 0) - c) := fun _ => rfl
    have hs : 0 < -s := neg_pos.2 hneg
    refine ⟨(-s)⁻¹ • (l₀ - AffineMap.const ℝ E c), fun p hp => ?_, ?_⟩
    · have h4 := hl p hp
      rw [h1] at h4
      rw [h3, inv_mul_le_iff₀ hs]
      linarith
    · ext p
      refine and_congr_right fun _ => ?_
      rw [h3, eq_inv_mul_iff_mul_eq₀ hs.ne', h1 p]
      constructor <;> intro h <;> linarith

/-- A nonempty face of a lower face is a lower face. -/
theorem IsLowerFace.of_isFace (hP : IsPolytope P) (h : IsLowerFace P F) (hG : IsFace F G)
    (hne : G.Nonempty) : IsLowerFace P G :=
  ⟨h.1.trans hP hG, hne, fun p hp => h.2.2 p (hG.subset hp)⟩

/-- For a facet `{p ∈ P | l p = c}` of a polytope with interior points, given by a valid inequality
`l p ≤ c`, the facet is a lower face if and only if `l (0, 1) < 0`. -/
theorem isLowerFace_facet_iff (hP : IsPolytope P) (hint : (interior P).Nonempty)
    {l : StrongDual ℝ (E × ℝ)} {c : ℝ} (hl : ∀ p ∈ P, l p ≤ c) (hF : IsFacet P F)
    (hFl : F = {p ∈ P | l p = c}) : IsLowerFace P F ↔ l (0, 1) < 0 := by
  refine ⟨fun h => ?_, fun h => (isLowerFace_iff_functional hP).2 ⟨hF.2.1, l, c, h, hl, hFl⟩⟩
  obtain ⟨-, l', c', hneg, hl', hFl'⟩ := (isLowerFace_iff_functional hP).1 h
  obtain ⟨t, ht, h1⟩ := eq_smul_of_isFacet hF (h := functionalSub l' c') (h' := functionalSub l c)
    (fun p hp => sub_nonpos.2 (hl' p hp)) (fun p hp => sub_nonpos.2 (hl p hp))
    (by simpa [sub_eq_zero] using hFl') (by simpa [sub_eq_zero] using hFl)
  have htop : affineSpan ℝ P = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hint.mono (interior_mono (subset_convexHull ℝ P)))
  have h2 := h1 0 (htop ▸ AffineSubspace.mem_top ℝ _ _)
  have h3 := h1 (0, 1) (htop ▸ AffineSubspace.mem_top ℝ _ _)
  simp only [functionalSub_apply, map_zero] at h2 h3
  have h4 : l (0, 1) = t * l' (0, 1) := by linarith
  rw [h4]
  exact mul_neg_of_pos_of_neg ht hneg

/-! ### The complex of the projections -/

/-- The lower faces of a polytope form a subcomplex of the complex of its faces. -/
noncomputable def lowerFaceComplex (hP : IsPolytope P) : GeometricPolyhedralComplex (E × ℝ) :=
  (faceComplex hP).restrict {F | IsLowerFace P F} (fun _ h => ⟨h.1, h.2.1⟩)
    fun _ h _ hG hne => h.of_isFace hP hG hne

theorem mem_cells_lowerFaceComplex (hP : IsPolytope P) :
    F ∈ (lowerFaceComplex hP).cells ↔ IsLowerFace P F := Iff.rfl

/-- The projection is injective on the union of the lower faces. -/
theorem injOn_fst_lowerFaceComplex (hP : IsPolytope P) :
    InjOn (LinearMap.fst ℝ E ℝ).toAffineMap (⋃₀ (lowerFaceComplex hP).cells) := by
  rintro p ⟨F, hF, hp⟩ q ⟨G, hG, hq⟩ (h : p.1 = q.1)
  rw [mem_cells_lowerFaceComplex] at hF hG
  refine Prod.ext h ((hF.snd_le hp ?_).antisymm (hG.snd_le hq ?_))
  · exact h ▸ hG.1.subset hq
  · exact h ▸ hF.1.subset hp

theorem preservesFaces_fst (hP : IsPolytope P) :
    (lowerFaceComplex hP).PreservesFaces (LinearMap.fst ℝ E ℝ).toAffineMap :=
  ((lowerFaceComplex hP).isCellwiseAffine_affineMap _).preservesFaces
    (injOn_fst_lowerFaceComplex hP)

/-- **The complex of the projections of the lower faces** of a polytope in `E × ℝ`. -/
noncomputable def lowerComplex (hP : IsPolytope P) : GeometricPolyhedralComplex E :=
  (lowerFaceComplex hP).map _ (preservesFaces_fst hP)

theorem mem_cells_lowerComplex (hP : IsPolytope P) {Q : Set E} :
    Q ∈ (lowerComplex hP).cells ↔ ∃ F, IsLowerFace P F ∧ Prod.fst '' F = Q := Iff.rfl

theorem finite_cells_lowerComplex (hP : IsPolytope P) : (lowerComplex hP).cells.Finite :=
  GeometricPolyhedralComplex.finite_cells_map _
    ((finite_cells_faceComplex hP).subset fun _ h => ⟨h.1, h.2.1⟩)

/-- Every point of the projection has a preimage in a lower face. -/
theorem exists_isLowerFace_of_mem (hP : IsPolytope P) {x : E} (hx : x ∈ Prod.fst '' P) :
    ∃ F, IsLowerFace P F ∧ x ∈ Prod.fst '' F := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_affineMap_le hP hx
  exact ⟨{p ∈ P | p.2 = ℓ p.1}, (isLowerFace_iff hP).2 ⟨⟨_, h, rfl⟩, ℓ, hℓ, rfl⟩, _, ⟨h, rfl⟩, rfl⟩

/-- **The projections of the lower faces cover the projection of the polytope.** -/
theorem sUnion_cells_lowerComplex (hP : IsPolytope P) :
    ⋃₀ (lowerComplex hP).cells = Prod.fst '' P := by
  ext x
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨F, hF, rfl⟩ := (mem_cells_lowerComplex hP).1 hQ
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, hF.1.subset hp, rfl⟩
  · intro hx
    obtain ⟨F, hF, hx⟩ := exists_isLowerFace_of_mem hP hx
    exact ⟨_, ⟨F, hF, rfl⟩, hx⟩

/-- **The lower faces of `P` are isomorphic to the cells of the projected complex.** -/
noncomputable def lowerFaceOrderIso (hP : IsPolytope P) :
    {F : Set (E × ℝ) // IsLowerFace P F} ≃o (lowerComplex hP).cells :=
  GeometricPolyhedralComplex.mapOrderIso (preservesFaces_fst hP)

@[simp] theorem coe_lowerFaceOrderIso (hP : IsPolytope P)
    (F : {F : Set (E × ℝ) // IsLowerFace P F}) :
    (lowerFaceOrderIso hP F).1 = Prod.fst '' F.1 := rfl

/-- **The cells in terms of affine functions below the polytope.** -/
theorem mem_cells_lowerComplex_iff (hP : IsPolytope P) {Q : Set E} :
    Q ∈ (lowerComplex hP).cells ↔ Q.Nonempty ∧
      ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ p ∈ P, ℓ p.1 ≤ p.2) ∧ Q = {x | (x, ℓ x) ∈ P} := by
  have key : ∀ ℓ : E →ᵃ[ℝ] ℝ, Prod.fst '' {p ∈ P | p.2 = ℓ p.1} = {x | (x, ℓ x) ∈ P} := fun ℓ => by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      change (p.1, ℓ p.1) ∈ P
      rwa [← h]
    · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩
  rw [mem_cells_lowerComplex]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨hne, ℓ, hℓ, rfl⟩ := (isLowerFace_iff hP).1 hF
    exact ⟨hne.image _, ℓ, hℓ, key ℓ⟩
  · rintro ⟨hne, ℓ, hℓ, rfl⟩
    rw [← key, image_nonempty] at hne
    exact ⟨_, (isLowerFace_iff hP).2 ⟨hne, ℓ, hℓ, rfl⟩, key ℓ⟩

/-! ### The lower envelope -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The lower envelope** of a set `P` in `E × ℝ`: the function `x ↦ min {y | (x, y) ∈ P}`. -/
noncomputable def lowerEnvelope (P : Set (E × ℝ)) (x : E) : ℝ := sInf {y | (x, y) ∈ P}

omit [FiniteDimensional ℝ E] in
/-- **The minimum in the definition of the lower envelope is attained** over the points of the
projection of a polytope. -/
theorem isLeast_lowerEnvelope (hP : IsPolytope P) {x : E} (hx : x ∈ Prod.fst '' P) :
    IsLeast {y | (x, y) ∈ P} (lowerEnvelope P x) := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_affineMap_le hP hx
  have h1 : IsLeast {y | (x, y) ∈ P} (ℓ x) := ⟨h, fun y hy => hℓ _ hy⟩
  rwa [lowerEnvelope, h1.csInf_eq]

omit [FiniteDimensional ℝ E] in
/-- An affine function is below the polytope if and only if it is below the lower envelope. -/
theorem le_lowerEnvelope_iff (hP : IsPolytope P) {ℓ : E →ᵃ[ℝ] ℝ} :
    (∀ x ∈ Prod.fst '' P, ℓ x ≤ lowerEnvelope P x) ↔ ∀ p ∈ P, ℓ p.1 ≤ p.2 := by
  constructor
  · intro h p hp
    exact (h p.1 ⟨p, hp, rfl⟩).trans ((isLeast_lowerEnvelope hP ⟨p, hp, rfl⟩).2 hp)
  · exact fun h x hx => h _ (isLeast_lowerEnvelope hP hx).1

omit [FiniteDimensional ℝ E] in
/-- **The lower envelope of a polytope is convex** on the projection of the polytope. -/
theorem convexOn_lowerEnvelope (hP : IsPolytope P) :
    ConvexOn ℝ (Prod.fst '' P) (lowerEnvelope P) := by
  have hconv : Convex ℝ (Prod.fst '' P) := hP.convex.linear_image (LinearMap.fst ℝ E ℝ)
  refine ⟨hconv, fun x hx y hy s t hs ht hst => ?_⟩
  exact (isLeast_lowerEnvelope hP (hconv hx hy hs ht hst)).2
    (hP.convex (isLeast_lowerEnvelope hP hx).1 (isLeast_lowerEnvelope hP hy).1 hs ht hst)

/-- **The cells of the projected complex are the domains of linearity of the lower envelope**: the
nonempty sets on which it agrees with an affine function below it. -/
theorem mem_cells_lowerComplex_iff_lowerEnvelope (hP : IsPolytope P) {Q : Set E} :
    Q ∈ (lowerComplex hP).cells ↔ Q.Nonempty ∧
      ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ Prod.fst '' P, ℓ x ≤ lowerEnvelope P x) ∧
        Q = {x ∈ Prod.fst '' P | ℓ x = lowerEnvelope P x} := by
  rw [mem_cells_lowerComplex_iff hP]
  refine and_congr_right fun _ => exists_congr fun ℓ => ?_
  rw [le_lowerEnvelope_iff hP]
  refine and_congr_right fun hℓ => ?_
  have h1 : {x | (x, ℓ x) ∈ P} = {x ∈ Prod.fst '' P | ℓ x = lowerEnvelope P x} := by
    ext x
    constructor
    · intro hx
      have h2 : x ∈ Prod.fst '' P := ⟨_, hx, rfl⟩
      exact ⟨h2, (hℓ _ (isLeast_lowerEnvelope hP h2).1).antisymm
        ((isLeast_lowerEnvelope hP h2).2 hx)⟩
    · rintro ⟨hx, h⟩
      change (x, ℓ x) ∈ P
      rw [h]
      exact (isLeast_lowerEnvelope hP hx).1
  rw [h1]

end FiniteDimensional

end TopComb.Polytopes
