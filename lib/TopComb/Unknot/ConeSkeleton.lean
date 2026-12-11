module

public import TopComb.Unknot.Lemma23
public import TopComb.PLMfd.Polyhedron
public import TauCeti.Analysis.Convex.SimplicialComplex.Cone
public import TauCeti.Analysis.Convex.Polyhedron.Simplex

@[expose] public section

/-!
# The double points lie in the cone on a skeleton (step S1 of Lemma 23)

This replaces Zeeman's Lemma 21 (conical subdivisions) by a direct argument. Let
`C = v * K` be a geometric cone and let the set `L` of (pulled-back) double points be covered by
affine subspaces `A k` of dimension `≤ d k` missing the apex. Then there is a subdivision `K′` of
the base `K` such that every point of `L` lies in a simplex `v * s` of the cone `v * K′` with
`#s ≤ d k + 1` (`TopComb.exists_subdivision_cone_skeleton`). In Zeeman's stage `i`, where
`d k ≤ n − 1` and `K` has dimension `n`, this says `L ⊆ C₀ = v * K′^{(n−1)}`, and even
`L ⊆ v * K′^{(n−2)}`.

**Proof.** A point `x ≠ v` of `A ∩ v σ` is `x ∈ [v, y]` with `y ∈ σ`; then `y` lies in
`Q = σ ∩ aff(v, A)`, a convex polyhedron (`TopComb.isConvexPolyhedron_affineSubspace`) of dimension
`≤ dim A`, because `v ∉ aff σ` (`TopComb.card_le_of_subset_affineSpan_insert`). Subdivide `K` so
that every simplex whose open simplex meets some `Q` lies in it
(`TopComb.exists_isSubdivision_adapted`); the carrier `s` of `y` then lies in `Q`. This uses no
radial projection of polytopes: `Q` is an intersection, not an image.
-/

noncomputable section

open Set Geometry Module TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An affine subspace of a finite-dimensional space is a convex polyhedron.** -/
theorem isConvexPolyhedron_affineSubspace [FiniteDimensional ℝ E] (S : AffineSubspace ℝ E) :
    IsConvexPolyhedron (S : Set E) := by
  rcases (S : Set E).eq_empty_or_nonempty with h | ⟨s₀, hs₀⟩
  · rw [h]
    have : (∅ : Set E) = {x | ∀ _ : Unit, (ContinuousAffineMap.const ℝ E (1 : ℝ)) x ≤ 0} := by
      ext x; simp
    rw [this]
    exact isConvexPolyhedron_setOf_forall _
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl S.direction
  set P := Submodule.projectionOnto p S.direction hp.symm
  set b := Module.finBasis ℝ p
  let L : Fin (finrank ℝ p) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap ((b.coord i).comp P)
  let g : Fin (finrank ℝ p) ⊕ Fin (finrank ℝ p) → E →ᴬ[ℝ] ℝ := fun j =>
    match j with
    | .inl i => (L i).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (L i s₀)
    | .inr i => ContinuousAffineMap.const ℝ E (L i s₀) - (L i).toContinuousAffineMap
  have hiff : ∀ x : E, x ∈ S ↔ ∀ i, L i x = L i s₀ := by
    intro x
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hs₀, vsub_eq_sub,
      ← Submodule.projectionOnto_apply_eq_zero_iff hp.symm, ← b.forall_coord_eq_zero_iff]
    refine forall_congr' fun i => ?_
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      map_sub, sub_eq_zero, P]
  have hS : (S : Set E) = {x | ∀ j, g j x ≤ 0} := by
    ext x
    simp only [SetLike.mem_coe, hiff, mem_ofPred_eq]
    constructor
    · rintro h (i | i) <;> simp [g, h i]
    · intro h i
      have h1 := h (.inl i)
      have h2 := h (.inr i)
      simp only [g, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
        Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap] at h1 h2
      linarith
  rw [hS]
  exact isConvexPolyhedron_setOf_forall g

/-- **The dimension count.** If `v ∉ aff σ`, an affinely independent finset inside
`aff(v, S) ∩ aff σ` has at most `dim S + 1` points. -/
theorem card_le_of_subset_affineSpan_insert [FiniteDimensional ℝ E] {v : E} {σ : Set E}
    (hvσ : v ∉ affineSpan ℝ σ) {S : AffineSubspace ℝ E} {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E))
    (hsub : (s : Set E) ⊆ affineSpan ℝ (insert v (S : Set E)) ⊓ affineSpan ℝ σ) :
    s.card ≤ finrank ℝ S.direction + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  set W := affineSpan ℝ (insert v (S : Set E))
  set Wσ := W ⊓ affineSpan ℝ σ
  have hyW : y ∈ Wσ := hsub hy
  -- `S` is nonempty, otherwise `W = {v}` and `v ∈ aff σ`
  rcases (S : Set E).eq_empty_or_nonempty with hS | ⟨s₁, hs₁⟩
  · exfalso
    have : W = affineSpan ℝ {v} := by simp [W, hS]
    have hyv : y = v := by
      have := (show y ∈ W from (inf_le_left : Wσ ≤ W) hyW)
      rw [‹W = _›, AffineSubspace.mem_affineSpan_singleton] at this
      exact this
    exact hvσ (hyv ▸ (inf_le_right : Wσ ≤ affineSpan ℝ σ) hyW)
  have hlt : Wσ < W := by
    refine lt_of_le_of_ne inf_le_left fun h => hvσ ?_
    have hvW : v ∈ W := subset_affineSpan ℝ _ (mem_insert v _)
    rw [← h] at hvW
    exact (inf_le_right : Wσ ≤ affineSpan ℝ σ) hvW
  have hdir := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hlt ⟨y, hyW⟩)
  have hWdir : finrank ℝ W.direction ≤ finrank ℝ S.direction + 1 := by
    rw [AffineSubspace.direction_affineSpan_insert hs₁]
    calc finrank ℝ ↥(Submodule.span ℝ {v -ᵥ s₁} ⊔ S.direction)
        ≤ finrank ℝ (Submodule.span ℝ {v -ᵥ s₁}) + finrank ℝ S.direction :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ 1 + finrank ℝ S.direction := by
          gcongr; exact (finrank_span_le_card ({v -ᵥ s₁} : Set E)).trans (by simp)
      _ = finrank ℝ S.direction + 1 := add_comm _ _
  have hspan : vectorSpan ℝ (s : Set E) ≤ Wσ.direction := by
    rw [AffineSubspace.direction_eq_vectorSpan]
    exact vectorSpan_mono ℝ hsub
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by have := Finset.card_pos.2 ⟨y, hy⟩; omega⟩
  have hfr : finrank ℝ (vectorSpan ℝ (range ((↑) : s → E))) = k :=
    hs.finrank_vectorSpan (by simpa using hk)
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at hfr
  have := Submodule.finrank_mono hspan
  omega

/-- A point of a segment `[v, y]` other than `v` determines `y` on the line through `v`. -/
theorem mem_affineSpan_pair_of_mem_segment {v x y : E} (hx : x ∈ segment ℝ v y) (hxv : x ≠ v) :
    y ∈ affineSpan ℝ ({v, x} : Set E) := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, -, rfl⟩ := hx
  change AffineMap.lineMap v y t ≠ v at hxv
  have ht : t ≠ 0 := by rintro rfl; simp at hxv
  have : y = AffineMap.lineMap (k := ℝ) v (AffineMap.lineMap (k := ℝ) v y t) t⁻¹ := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ ht, one_smul, sub_add_cancel]
  have hmem := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t⁻¹ v (AffineMap.lineMap v y t)
  rwa [← this] at hmem

/-- **The double points lie in the cone on a skeleton.** Let `v` be a cone apex
for a finite complex `K`, and let `A k` be finitely many affine subspaces missing `v`. Then `K`
has a finite subdivision `K′` such that every point of `A k ∩ |v * K|` lies in a simplex
`v * s` with `s ∈ K′` and `#s ≤ dim (A k) + 1`. -/
theorem exists_subdivision_cone_skeleton [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {v : E} (hv : K.IsConeApex v) {n : ℕ} (A : Fin n → AffineSubspace ℝ E)
    (hvA : ∀ k, v ∉ A k) :
    ∃ K' : SimplicialComplex ℝ E, K'.IsSubdivision K ∧ K'.faces.Finite ∧
      ∀ k, ∀ x ∈ (A k : Set E) ∩ (K.cone v hv).space, ∃ s ∈ K'.faces,
        s.card ≤ finrank ℝ (A k).direction + 1 ∧ x ∈ convexHull ℝ (insert v (s : Set E)) := by
  classical
  have : Finite K.faces := hK.to_subtype
  set D : Fin n × K.faces → Set E := fun p =>
    convexHull ℝ ((p.2 : Finset E) : Set E) ∩ affineSpan ℝ (insert v (A p.1 : Set E))
  have hD : ∀ p, IsConvexPolyhedron (D p) := fun p =>
    (AffineIndependent.isConvexPolyhedron_convexHull (K.indep p.2.2)).inter
      (isConvexPolyhedron_affineSubspace _)
  obtain ⟨K', hK'K, hK'f, hadapt, -⟩ := exists_isSubdivision_adapted (F := E) hK hD
    (X := ∅) (f := fun (m : Empty) => (id : E → E)) (fun m => m.elim)
  refine ⟨K', hK'K, hK'f, fun k x ⟨hxA, hxC⟩ => ?_⟩
  have hxv : x ≠ v := fun h => hvA k (h ▸ hxA)
  rw [SimplicialComplex.space_cone, mem_insert_iff] at hxC
  obtain ⟨w, hw, y, hyK, hxy⟩ := mem_convexJoin.1 (hxC.resolve_left hxv)
  rw [mem_singleton_iff] at hw
  subst w
  obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hyK
  have hyaff : y ∈ affineSpan ℝ (insert v (A k : Set E)) := by
    refine affineSpan_mono ℝ ?_ (mem_affineSpan_pair_of_mem_segment hxy hxv)
    rintro z (rfl | rfl)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ hxA
  have hyD : y ∈ D (k, ⟨σ, hσ⟩) := ⟨hyσ, hyaff⟩
  rw [← hK'K.space_eq] at hyK
  obtain ⟨s, ⟨hs, hys⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hyK
  have hsD := hadapt s hs (k, ⟨σ, hσ⟩) ⟨y, hys, hyD⟩
  refine ⟨s, hs, card_le_of_subset_affineSpan_insert (hv.notMem_affineSpan hσ)
    (K'.indep hs) fun z hz => ?_, ?_⟩
  · have hzD := hsD (subset_convexHull ℝ _ hz)
    exact ⟨hzD.2, convexHull_subset_affineSpan _ hzD.1⟩
  · have hyconv : y ∈ convexHull ℝ (insert v (s : Set E)) :=
      convexHull_mono (subset_insert _ _) (intrinsicInterior_subset hys)
    have hvconv : v ∈ convexHull ℝ (insert v (s : Set E)) := subset_convexHull ℝ _ (mem_insert _ _)
    exact (convex_convexHull ℝ _).segment_subset hvconv hyconv hxy

end TopComb
