module

public import TopComb.HW.SBFill
public import TopComb.HW.PWZ
public import TopComb.HW.SBGenPosDouble
public import TopComb.HW.FKTTrace
public import TopComb.Unknot.BallLocal
public import TopComb.Unknot.SignedCutInduct
public import TopComb.Unknot.SignedCutBase

@[expose] public section

/-!
# The injective filling: statements (single-ball proof of Step B)

For the single-ball proof of Step B of the PL Haefliger–Weber theorem.
In the cube model, with the straight disk
`W = wDisk d q`, a proper PL map `F : [-1,1]^p → [-1,1]^d`, injective on the boundary sphere and
meeting `W` only on it, is replaced rel the boundary by a proper PL embedding meeting `W` in the
same points (`InjFillStmt`, proved in `HW/SBInjFillMain.lean`).

The proof uses Lemma 1 for balls (`SignedCutBallStmt`) and two facts, stated here and taken as
explicit hypotheses:
* `SignedPullbackStmt`: the pullback of a signed function along a map that is simplicial and
  injective on simplices is the signed function of the preimages, which are full;
* `SimplicialTriStmt`: a map affine and injective on the simplices of a finite complex is
  simplicial and injective on simplices for suitable subdivisions of the source and of a
  target polyhedron, with given target subpolyhedra full or subcomplexes and given source
  subcomplexes kept.

This file also has small tools: the dimension of `W`, straight cones as embedded cones, a
derived subdivision making subcomplexes full, and a dimension bound for preimages under a map
injective on a simplex.
-/

noncomputable section

open Set Finset Metric Module Geometry

namespace TopComb.HW

open MW.R2 (Cube CubeBd)

/-! ### The statements -/

/-- **Lemma 4, second half, of the single-ball proof** : in the cube model
with the straight disk `W = wDisk d q`, a proper PL map of `[-1,1]^p`, injective on the boundary
sphere and meeting `W` only on that sphere, is replaced rel the boundary by a proper PL embedding
meeting `W` in the same points. -/
def InjFillStmt : Prop :=
  ∀ (p q d : ℕ), 1 ≤ p → p + 3 ≤ d → q + 3 ≤ d → 3 * p + 3 ≤ 2 * d → 2 * p + q + 3 ≤ 2 * d →
  ∀ F : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F (Cube p) →
    MW.R2.IsProperMap F → InjOn F (CubeBd p) →
    (∀ u ∈ Cube p, F u ∈ wDisk d q → u ∈ CubeBd p) →
    ∃ F' : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F' (Cube p) ∧
      InjOn F' (Cube p) ∧ EqOn F' F (CubeBd p) ∧ MW.R2.IsProperMap F' ∧
      ∀ u ∈ Cube p, F' u ∈ wDisk d q ↔ F u ∈ wDisk d q

/-- **The pullback of a signed function** . For a
map `F` that is simplicial from a finite complex `T₁` to `T₂` and injective and affine on the
simplices of `T₁`, the composite `h ∘ F` of the signed function of `(C, A)` on `T₂` is the signed
function of the preimages on `T₁`, and the preimages are full. -/
def SignedPullbackStmt : Prop :=
  ∀ (s t : ℕ) (T₁ : SimplicialComplex ℝ (Fin s → ℝ)) (T₂ : SimplicialComplex ℝ (Fin t → ℝ))
    (F : (Fin s → ℝ) → Fin t → ℝ) (C A : Set (Fin t → ℝ)) (h : (Fin t → ℝ) → ℝ),
    T₁.faces.Finite →
    (∀ a ∈ T₁.faces, Finset.image F a ∈ T₂.faces ∧ InjOn F (a : Set (Fin s → ℝ)) ∧
      ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (a : Set (Fin s → ℝ)))) →
    IsSignedFn T₂ C A h → IsFullSub C T₂ → IsFullSub A T₂ →
    IsSignedFn T₁ (F ⁻¹' C ∩ T₁.space) (F ⁻¹' A ∩ T₁.space) (h ∘ F) ∧
      IsFullSub (F ⁻¹' C ∩ T₁.space) T₁ ∧ IsFullSub (F ⁻¹' A ∩ T₁.space) T₁

/-- **Simplicial pullback triangulations** . Let `F` be affine and
injective on the simplices of a finite complex `L`, with values in a compact polyhedron `M`. Then
there are a triangulation `T₁` of `|L|` keeping the subcomplexes `Z k` of `L`, and a triangulation
`T₂` of `M` in which the compact subpolyhedra `X i` are full and the `Y j` are subcomplexes, such
that `F` is simplicial from `T₁` to `T₂` and injective and affine on the simplices of `T₁`. -/
def SimplicialTriStmt : Prop :=
  ∀ (s t : ℕ) (L : SimplicialComplex ℝ (Fin s → ℝ)) (F : (Fin s → ℝ) → Fin t → ℝ)
    (M : Set (Fin t → ℝ)) (a b c : ℕ) (X : Fin a → Set (Fin t → ℝ)) (Y : Fin b → Set (Fin t → ℝ))
    (Z : Fin c → Set (Fin s → ℝ)),
    L.faces.Finite →
    (∀ α ∈ L.faces, InjOn F (convexHull ℝ (α : Set (Fin s → ℝ))) ∧
      ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (α : Set (Fin s → ℝ)))) →
    IsCompactPolyhedron M → F '' L.space ⊆ M →
    (∀ i, IsCompactPolyhedron (X i) ∧ X i ⊆ M) → (∀ j, IsCompactPolyhedron (Y j) ∧ Y j ⊆ M) →
    (∀ k, ∃ J ≤ L, Triangulates J (Z k)) →
    ∃ (T₁ : SimplicialComplex ℝ (Fin s → ℝ)) (T₂ : SimplicialComplex ℝ (Fin t → ℝ)),
      Triangulates T₁ L.space ∧ Triangulates T₂ M ∧
      (∀ α ∈ T₁.faces, Finset.image F α ∈ T₂.faces ∧ InjOn F (α : Set (Fin s → ℝ)) ∧
        ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (α : Set (Fin s → ℝ)))) ∧
      (∀ i, IsFullSub (X i) T₂) ∧ (∀ j, ∃ J ≤ T₂, Triangulates J (Y j)) ∧
      ∀ k, ∃ J ≤ T₁, Triangulates J (Z k)

/-! ### The straight disk -/

section Disk

variable {p q d : ℕ}

theorem isCompactPolyhedron_wDisk (d q : ℕ) : IsCompactPolyhedron (wDisk d q) :=
  ((isCell_closedBall d).inter (isConvexPolyhedron_coordSub d q)).isCompactPolyhedron

theorem convex_wDisk (d q : ℕ) : Convex ℝ (wDisk d q) :=
  (convex_closedBall _ _).inter (isConvexPolyhedron_coordSub d q).convex

/-- The straight disk lies in a linear subspace of dimension `q`. -/
theorem dimLE_wDisk (h : q ≤ d) : DimLE (wDisk d q) q := by
  let e : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (zeroExt h : (Fin q → ℝ) →L[ℝ] (Fin d → ℝ))
  refine dimLE_of_subset (P := (LinearMap.range e).toAffineSubspace) (fun y hy => ?_) ?_
  · rw [← zeroExt_restrictFirst h hy.2]
    exact ⟨_, rfl⟩
  · rw [Submodule.toAffineSubspace_direction]
    have := LinearMap.finrank_range_le e
    rw [Module.finrank_fin_fun] at this
    exact_mod_cast this

end Disk

/-! ### Straight cones -/

section Cone

variable {s : ℕ}

/-- A straight injective cone on a nonempty compact polyhedron is an embedded cone. -/
theorem isPLCone_coneSet_of_isConeInjective {a : Fin s → ℝ} {X : Set (Fin s → ℝ)}
    (hX : IsCompactPolyhedron X) (hne : X.Nonempty) (hi : IsConeInjective a X) :
    IsPLCone (coneSet a X) X := by
  refine ⟨subset_coneSet a X, s, a, X, hX, ConeSetCollapse.notMem_of_isConeInjective hi, hi, ?_⟩
  rw [insert_eq_of_mem (apex_mem_coneSet hne)]
  exact PairPLHomeomorphic.refl _ _

end Cone

/-! ### Convex combinations in the cube -/

/-- A convex combination of points of the closed unit ball with positive weight on a point of
the open ball lies in the open ball. -/
theorem norm_sum_lt_one {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι}
    {w : ι → ℝ} {z : ι → E} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (hw₀ : 0 < w i₀) (hz₀ : ‖z i₀‖ < 1) :
    ‖∑ i ∈ s, w i • z i‖ < 1 := by
  calc ‖∑ i ∈ s, w i • z i‖ ≤ ∑ i ∈ s, ‖w i • z i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, w i * ‖z i‖ := Finset.sum_congr rfl fun i hi => by
        rw [norm_smul, Real.norm_of_nonneg (hw0 i hi)]
    _ < ∑ i ∈ s, w i * 1 := Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hz i hi)
        (hw0 i hi)) ⟨i₀, hi₀, mul_lt_mul_of_pos_left hz₀ hw₀⟩
    _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]

/-! ### Preimages under a map injective on a simplex -/

section Preimage

/-- For a linear map injective on `U`, the dimension of `U ∩ f⁻¹(Y)` is at most that of `Y`. -/
theorem finrank_inf_comap_le {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (f : V →ₗ[ℝ] W) {U : Submodule ℝ V}
    (hU : ∀ v ∈ U, f v = 0 → v = 0) (Y : Submodule ℝ W) :
    finrank ℝ ↥(U ⊓ Y.comap f) ≤ finrank ℝ Y := by
  let φ : ↥(U ⊓ Y.comap f) →ₗ[ℝ] Y :=
    (f.domRestrict (U ⊓ Y.comap f)).codRestrict Y fun x => x.2.2
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun x y hxy => ?_
  have h1 : f ((x : V) - y) = 0 := by
    have := congrArg Subtype.val hxy
    simp only [φ] at this
    rw [map_sub]
    exact sub_eq_zero.2 this
  have h2 := hU _ (U.sub_mem x.2.1 y.2.1) h1
  exact Subtype.ext (sub_eq_zero.1 h2)

/-- **Preimages under a map injective on a simplex.** If the affine map `G` is injective on the
simplex `α`, the points of `α` sent into an affine subspace `P` lie in an affine subspace of
dimension at most that of `P`. -/
theorem dimLE_convexHull_inter_preimage {s d : ℕ} {α : Finset (Fin s → ℝ)}
    {G : (Fin s → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} (hG : InjOn G (convexHull ℝ (α : Set (Fin s → ℝ))))
    (P : AffineSubspace ℝ (Fin d → ℝ)) :
    DimLE (convexHull ℝ (α : Set (Fin s → ℝ)) ∩ G ⁻¹' P) (finrank ℝ P.direction) := by
  rcases (convexHull ℝ (α : Set (Fin s → ℝ)) ∩ G ⁻¹' P).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]; exact dimLE_empty _
  refine dimLE_of_subset (P := AffineSubspace.mk' x₀
    (vectorSpan ℝ (α : Set (Fin s → ℝ)) ⊓ P.direction.comap G.linear)) (fun x hx => ?_) ?_
  · rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    refine ⟨?_, ?_⟩
    · exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (convexHull_subset_affineSpan _ hx.1) (convexHull_subset_affineSpan _ hx₀.1)
    · show G.linear (x -ᵥ x₀) ∈ P.direction
      rw [AffineMap.linear_apply_vsub]
      exact AffineSubspace.vsub_mem_direction hx.2 hx₀.2
  · rw [AffineSubspace.direction_mk']
    exact_mod_cast finrank_inf_comap_le G.linear
      (fun v hv h0 => eq_zero_of_injOn_convexHull hG hv h0) P.direction

end Preimage

/-! ### A derived subdivision making subcomplexes full -/

section Derived

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open UKCollar in
/-- **One derived subdivision makes subcomplexes full** (`TopComb.UKCollar.exists_derived_full`),
recording that it subdivides the given complex. -/
theorem exists_derived_full_subdiv [DecidableEq E] {K' : SimplicialComplex ℝ E}
    (hK' : K'.faces.Finite) {ι : Type*} {J' : ι → SimplicialComplex ℝ E}
    (hJ'K' : ∀ i, J' i ≤ K') :
    ∃ Kd : SimplicialComplex ℝ E, Triangulates Kd K'.space ∧ Kd.IsSubdivision K' ∧
      ∀ i, Triangulates (subcomplexIn Kd (J' i).space) (J' i).space ∧
        IsFullIn (subcomplexIn Kd (J' i).space) Kd := by
  classical
  set Fs := hK'.toFinset
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ K'.faces := fun s => hK'.mem_toFinset
  set b : Finset E → E := fun s => s.centroid ℝ id
  have hb : ∀ s ∈ K'.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  set Kd := derived hFs hb
  have hKd : Kd.IsSubdivision K' := isSubdivision_derived hFs hb
  refine ⟨Kd, ⟨finite_faces_derived hFs hb, hKd.space_eq⟩, hKd, fun i => ?_⟩
  set Jd := subcomplexIn Kd (J' i).space
  have hpart : ∀ c, IsChainIn Fs c → ∀ y ∈ convexHull ℝ ((c.image b : Finset E) : Set E),
      y ∈ (J' i).space → (c.filter fun s => s ∈ (J' i).faces).image b ∈ Jd.faces ∧
        y ∈ convexHull ℝ (((c.filter fun s => s ∈ (J' i).faces).image b : Finset E) : Set E) := by
    intro c hc y hy hyD
    have hy' := derived_full hFs hb (hJ'K' i) hc hy hyD
    have hne : (c.filter fun s => s ∈ (J' i).faces).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hy'
    obtain ⟨t, ht, htop⟩ := (hc.mono (Finset.filter_subset _ _) hne).exists_top
    refine ⟨⟨image_mem_derived_faces hFs hb (hc.mono (Finset.filter_subset _ _) hne), ?_⟩, hy'⟩
    exact (convexHull_image_subset_top hFs hb (hc.mono (Finset.filter_subset _ _) hne) htop).trans
      ((J' i).convexHull_subset_space (Finset.mem_filter.1 ht).2)
  have hJd : Jd.space = (J' i).space := by
    refine space_subcomplexIn_eq fun z hz => ?_
    have hzK : z ∈ Kd.space := by
      rw [hKd.space_eq]; exact SimplicialComplex.space_mono (hJ'K' i) hz
    obtain ⟨σ, ⟨c, hc, rfl⟩, hzσ⟩ := SimplicialComplex.mem_space_iff.1 hzK
    obtain ⟨h1, h2⟩ := hpart c hc z hzσ hz
    exact ⟨_, h1.1, h2, h1.2⟩
  refine ⟨⟨finite_faces_subcomplexIn (finite_faces_derived hFs hb) _, hJd⟩,
    ⟨subcomplexIn_le Kd _, ?_⟩⟩
  rintro σ ⟨c, hc, rfl⟩ y hy hyJ
  obtain ⟨h1, h2⟩ := hpart c hc y hy (hJd ▸ hyJ)
  refine ⟨_, h1, Finset.image_subset_image (Finset.filter_subset _ _), h2, fun v hv hvJ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
  have hsK : s ∈ K'.faces := (hFs s).1 (hc.2.1 hs)
  have : b s ∈ (J' i).space := hJd ▸ hvJ
  exact Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨hs,
    (derivedPoint_mem_space_iff hb (hJ'K' i) hsK).1 this⟩)

end Derived

end TopComb.HW
