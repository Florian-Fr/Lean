module

public import LecturesOnPolytopes.Lecture7.Fans
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.CubeFans

/-!
# Lecture 7: normal fans, projections and Minkowski sums

G. M. Ziegler, *Lectures on Polytopes*, Sections 7.1 and 7.2, pp. 195–198, and Exercise 7.1: the
normal fan of a product, of the cube, of a projection and of a Minkowski sum; polarity between
normal fans and face fans.

A row vector is an element of `StrongDual ℝ E`, a continuous linear functional. The dual map `π^*`
of a linear map `π` is `TopComb.Polytopes.dualPullback π`, `c ↦ c ∘ π`.
-/

@[expose] public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.AffineArrangement TopComb.Polytope
open scoped TopComb.SignVector Pointwise

namespace LecturesOnPolytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Exercise 7.1** (p. 225). Let `P` be a polytope with `0` in its interior. Its polar is a
polytope with `0` in its interior; the normal fan of `P` is the face fan of the polar, and the face
fan of `P` is the normal fan of the polar, if the space is identified with its double dual. -/
theorem exercise_7_1 {P : Set E} (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    ∃ (hQ : IsPolytope (StrongDual.oneSidedPolar P))
      (h0Q : 0 ∈ interior (StrongDual.oneSidedPolar P)),
      normalFan hP = faceFan hQ (interior_subset_intrinsicInterior h0Q) ∧
      faceFan hP (interior_subset_intrinsicInterior h0) =
        .comap (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap (normalFan hQ) :=
  ⟨StrongDual.isPolytope_oneSidedPolar hP h0,
    StrongDual.zero_mem_interior_oneSidedPolar hP.isBounded, normalFan_eq_faceFan hP h0 _ _,
    faceFan_eq_comap_normalFan hP h0 _ _⟩

/-- **Lemma 7.7** (p. 195): the normal fan of a product of two polytopes is the direct sum of their
normal fans. A pair `(c, d)` of functionals is identified with the functional
`(x, y) ↦ c x + d y`. -/
theorem lemma_7_7 {P : Set E} {Q : Set E'} (hP : IsPolytope P) (hQ : IsPolytope Q) :
    ∃ hPQ : IsPolytope (P ×ˢ Q),
      .comap (ContinuousLinearMap.coprodEquiv (R := ℝ) (S := ℝ) (M := ℝ)).toLinearMap
        (normalFan hPQ) = (normalFan hP).prod (normalFan hQ) :=
  ⟨isPolytope_prod hP hQ, normalFan_prod hP hQ _⟩

/-- **Example 7.8** (p. 195). A vector `y` is identified with the functional `x ↦ ∑ i, x i * y i`.
Then the normal fan of the cube `[-1, 1]^d` is the face fan of the crosspolytope, and it is the fan
of the arrangement of the coordinate hyperplanes. -/
theorem example_7_8 (d : ℕ) :
    ∃ h0 : 0 ∈ intrinsicInterior ℝ (crosspolytope d),
      .comap (pairingEquiv (dotProductBilin ℝ ℝ : (Fin d → ℝ) →ₗ[ℝ] _)).toLinearMap
        (normalFan (isPolytope_cube d)) = faceFan (isPolytope_crosspolytope d) h0 ∧
      faceFan (isPolytope_crosspolytope d) h0 = fan fun i => LinearMap.proj i :=
  ⟨interior_subset_intrinsicInterior (zero_mem_interior_crosspolytope d),
    (comap_normalFan_cube _).trans (faceFan_crosspolytope _ _).symm, faceFan_crosspolytope _ _⟩

/-- **Example 7.8** (p. 195), the cones. The fan of the coordinate hyperplanes is the direct sum of
fans in the line: its cones are the products of cones `{0}`, `[0, ∞)`, `(-∞, 0]`. -/
theorem example_7_8_sum (d : ℕ) (C : PointedCone ℝ (Fin d → ℝ)) :
    C ∈ (coordinateFan d).cones ↔ ∃ D : Fin d → PointedCone ℝ ℝ,
      (∀ i, (D i : Set ℝ) = {0} ∨ (D i : Set ℝ) = Ici 0 ∨ (D i : Set ℝ) = Iic 0) ∧
        Submodule.pi univ D = C := by
  simp only [mem_cones_coordinateFan_iff_pi, mem_cones_lineFan]

/-- **Example 7.8** (p. 195), the sign vectors. The cones of the fan of the coordinate hyperplanes
correspond to the sign vectors `σ` in `{+, -, 0}^d`; the cone of `σ` consists of the points `x` with
`x i = 0` or `sign (x i) = σ i` for all `i`. The maximal cones, the orthants, are the cones of the
sign vectors without zeros. -/
theorem example_7_8_signs (d : ℕ) :
    ∃ O : (Fin d → SignType) → PointedCone ℝ (Fin d → ℝ),
      (∀ C, C ∈ (coordinateFan d).cones ↔ ∃ σ, O σ = C) ∧
      (∀ σ x, x ∈ O σ ↔ ∀ i, x i = 0 ∨ SignType.sign (x i) = σ i) ∧
      (∀ σ τ, O σ ≤ O τ ↔ σ ≤ₛ τ) ∧
      ∀ σ, (∀ i, σ i ≠ 0) ↔ ∀ τ, O σ ≤ O τ → O τ = O σ := by
  refine ⟨signCone fun i => LinearMap.proj i, fun C => mem_cones_coordinateFan, fun σ x => ?_,
    fun σ τ => signCone_proj_le_iff, fun σ => ⟨fun h τ hτ => ?_, fun h i hi => ?_⟩⟩
  · refine forall_congr' fun i => ?_
    change (SignType.sign (x i) ≠ 0 → SignType.sign (x i) = σ i) ↔ _
    rw [← sign_eq_zero_iff (a := x i)]
    exact or_iff_not_imp_left.symm
  · rw [signCone_proj_le_iff] at hτ
    rw [(funext fun i => hτ i (h i) : σ = τ)]
  · classical
    have h1 : σ ≤ₛ Function.update σ i 1 := fun j hj => by
      rw [Function.update_of_ne]
      rintro rfl
      exact hj hi
    have h2 := signCone_proj_le_iff.1 (h _ (signCone_proj_le_iff.2 h1)).le i
    rw [Function.update_self, hi] at h2
    exact absurd (h2 one_ne_zero) one_ne_zero

omit [FiniteDimensional ℝ E'] in
/-- **Lemma 7.10** (p. 196). Let `π` be an affine map and `Q = π(P)`. For every face `F` of `Q` the
set of the points of `P` that are mapped to `F` is a face of `P`, and this correspondence preserves
and reflects inclusions. Here `P` is any set, and `F` may be empty. -/
theorem lemma_7_10 {P : Set E} {Q : Set E'} (π : E →ᵃ[ℝ] E') (hπ : π '' P = Q) :
    (∀ F, IsFace Q F → IsFace P {y ∈ P | π y ∈ F}) ∧
      ∀ F G, IsFace Q F → IsFace Q G →
        (F ⊆ G ↔ {y ∈ P | π y ∈ F} ⊆ {y ∈ P | π y ∈ G}) := by
  subst hπ
  refine ⟨fun F hF => isFace_preimage_of_image hF, fun F G hF _ =>
    ⟨fun h y hy => ⟨hy.1, h hy.2⟩, fun h z hz => ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := hF.subset hz
  exact (h ⟨hy, hz⟩).2

/-- **Lemma 7.11** (p. 197). Let `Q = π(P)` for an affine map `π` with surjective linear part. The
dual map `π^*` is injective, the cones of the normal fan of `Q` are the preimages of the cones of
the normal fan of `P` under `π^*`, and `π^*` maps the cones of the normal fan of `Q` to the cones of
the restriction of the normal fan of `P` to the image of `π^*`. -/
theorem lemma_7_11 {P : Set E} {Q : Set E'} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (π : E →ᵃ[ℝ] E') (hπ : π '' P = Q) (hs : Function.Surjective π.linear) :
    Function.Injective (dualPullback π.linear) ∧
    normalFan hQ = .comap (dualPullback π.linear) (normalFan hP) ∧
    (fun K => PointedCone.map (dualPullback π.linear) K) '' (normalFan hQ).cones =
      (normalFan hP ⊓ .ofSubmodule (LinearMap.range (dualPullback π.linear))).cones := by
  subst hπ
  have h1 := normalFan_image hP π hQ
  have h2 : ∀ C : PointedCone ℝ (StrongDual ℝ E),
      PointedCone.map (dualPullback π.linear) (C.comap (dualPullback π.linear)) =
        C ⊓ PointedCone.ofSubmodule (LinearMap.range (dualPullback π.linear)) := fun C => by
    ext c
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hd, d, rfl⟩
    · rintro ⟨hc, d, rfl⟩
      exact ⟨d, hc, rfl⟩
  refine ⟨injective_dualPullback hs, h1, ?_⟩
  ext K
  rw [h1, PolyhedralFan.mem_cones_inf_ofSubmodule]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, (h2 C).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, h2 C⟩

omit [FiniteDimensional ℝ E'] in
/-- **Polarity between projections and sections** (p. 197): the dual map of a surjective linear map
`π` maps the polar of `π(P)` bijectively onto the section of the polar of `P` with the image of the
dual map. -/
theorem page_197_polar (P : Set E) (π : E →ₗ[ℝ] E') (hs : Function.Surjective π) :
    Function.Injective (dualPullback π) ∧
    dualPullback π '' StrongDual.oneSidedPolar (π '' P) =
      StrongDual.oneSidedPolar P ∩ LinearMap.range (dualPullback π) := by
  refine ⟨injective_dualPullback hs, ?_⟩
  ext c
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨StrongDual.mem_oneSidedPolar.2 fun x hx => ?_, d, rfl⟩
    exact StrongDual.mem_oneSidedPolar.1 hd _ ⟨x, hx, rfl⟩
  · rintro ⟨hc, d, rfl⟩
    refine ⟨d, StrongDual.mem_oneSidedPolar.2 ?_, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact StrongDual.mem_oneSidedPolar.1 hc x hx

/-- **The face fan of a section** (p. 197): if `0` lies in the relative interior of `P`, then the
face fan of the section of `P` with a linear subspace `V` is the restriction of the face fan of `P`
to `V`. -/
theorem page_197_section {P : Set E} (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P)
    (V : Submodule ℝ E) :
    ∃ (hPV : IsPolytope (P ∩ V)) (h0V : (0 : E) ∈ intrinsicInterior ℝ (P ∩ V)),
      faceFan hPV h0V = faceFan hP h0 ⊓ .ofSubmodule V :=
  ⟨hP.inter_affineSubspace V.toAffineSubspace,
    zero_mem_intrinsicInterior_inter hP.convex h0 V, faceFan_inter hP h0 V _ _⟩

/-- **Proposition 7.12** (p. 198): the normal fan of a Minkowski sum is the common refinement of the
normal fans of the summands. -/
theorem proposition_7_12 {P P' : Set E} (hP : IsPolytope P) (hP' : IsPolytope P') :
    ∃ h : IsPolytope (P + P'), normalFan h = normalFan hP ⊓ normalFan hP' :=
  ⟨hP.add hP', normalFan_add hP hP' _⟩

/-- **Proposition 7.12** (p. 198), finitely many summands. -/
theorem proposition_7_12_sum {ι : Type*} (s : Finset ι) {P : ι → Set E}
    (hP : ∀ i, IsPolytope (P i)) (h : IsPolytope (∑ i ∈ s, P i)) :
    normalFan h = s.inf fun i => normalFan (hP i) := normalFan_sum s hP h

omit [FiniteDimensional ℝ E] in
/-- **Minkowski sums as projections** (p. 198): the sum `P + P'` is the image of the product under
the map `(x, x') ↦ x + x'`, whose dual map is `c ↦ (c, c)`. -/
theorem page_198_projection (P P' : Set E) :
    P + P' = (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) '' (P ×ˢ P') ∧
      ∀ (c : StrongDual ℝ E) (x x' : E),
        c ((LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) (x, x')) = c.coprod c (x, x') := by
  refine ⟨?_, fun c x x' => map_add c x x'⟩
  rw [← Set.add_image_prod]
  rfl

end LecturesOnPolytopes
