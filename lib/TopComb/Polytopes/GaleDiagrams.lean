module

public import TopComb.Polytopes.GaleConvexPosition
public import TopComb.Subdivisions.Representation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gale diagrams

Let `x i`, `i ∈ ι`, be a finite family of points in a real vector space, for example the vertices of
a polytope. The *Gale transform* of `x` is the dual configuration of the vectors `(1, x i)`: the
family of the coordinate functionals on the space of the affine dependences. A *Gale diagram* of `x`
is a family `g i` of vectors that is obtained from a configuration with the same values by positive
factors. The oriented matroid of `g` is the dual of the oriented matroid of `x`. So the faces of the
convex hull of the points can be read off from `g`.

The definition does not contain the condition that the vectors `g i` span the space; it is stated
where it is needed.

## Main definitions

* `galeTransform x`: the coordinate functionals on the affine dependences of `x`.
* `IsGaleDiagram x g`: `g` is a Gale diagram of `x`.

## Main results

* `IsGaleDiagram.ofVectors_eq`: the oriented matroid of `g` is the dual of that of `x`.
* `IsGaleDiagram.exists_linearEquiv`: a spanning Gale diagram is unique up to linear isomorphisms
  and positive factors.
* `IsGaleDiagram.isFaceSet_iff_mem_intrinsicInterior`: **the face criterion**: the points `x i`,
  `i ∈ J`, are the points on a face if and only if `J` is the set of all indices or `0` is in the
  relative interior of the convex hull of the vectors `g i`, `i ∉ J`.
* `IsGaleDiagram.convexIndependent_iff`: the points are the vertices of a polytope if and only if
  every cocircuit of `g` has at least two positive elements.
* `exists_isGaleDiagram_iff`: **the characterization of Gale diagrams of polytopes**.
* `IsGaleDiagram.labelledEquivalent`: if the Gale diagrams have the same oriented matroid, then the
  configurations are combinatorially equivalent.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.4.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.SignVector TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι]

/-! ### Definitions and first properties -/

section Algebra

variable {E E' W W' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] {x : ι → E} {y : ι → E'} {g : ι → W}
  {h : ι → W'}

/-- **The Gale transform** of a family of points: the coordinate functionals on the space of the
affine dependences. This is the dual configuration of the vectors `(1, x i)`. -/
def galeTransform (x : ι → E) : ι → Dual ℝ (dependences ℝ fun i => ((1 : ℝ), x i)) :=
  dualConfiguration ℝ fun i => ((1 : ℝ), x i)

/-- **Gale diagrams** (G. M. Ziegler, *Lectures on Polytopes*, Definition 6.17): a family of vectors
`g i` is a Gale diagram of the points `x i` if for some positive factors `c i` the values of the
linear functionals on the vectors `c i • g i` are the affine dependences of the points. -/
def IsGaleDiagram (x : ι → E) (g : ι → W) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
    values ℝ (fun i => c i • g i) = dependences ℝ fun i => ((1 : ℝ), x i)

/-- A configuration whose values are the affine dependences of `x` is a Gale diagram of `x`. -/
theorem isGaleDiagram_of_values_eq (hg : values ℝ g = dependences ℝ fun i => ((1 : ℝ), x i)) :
    IsGaleDiagram x g := ⟨1, fun _ => one_pos, by simpa using hg⟩

/-- A configuration whose linear dependences are the values of the affine functions on `x` is a Gale
diagram of `x`. -/
theorem isGaleDiagram_of_dependences_eq
    (hg : dependences ℝ g = values ℝ fun i => ((1 : ℝ), x i)) : IsGaleDiagram x g :=
  isGaleDiagram_of_values_eq (dependences_eq_values_iff.1 hg)

omit [Fintype ι] in
/-- Positive factors do not change the span. -/
theorem span_smul_eq (g : ι → W) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    Submodule.span ℝ (range fun i => c i • g i) = Submodule.span ℝ (range g) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have := Submodule.smul_mem _ (c i)⁻¹ (Submodule.subset_span ⟨i, rfl⟩ :
      c i • g i ∈ Submodule.span ℝ (range fun i => c i • g i))
    rwa [smul_smul, inv_mul_cancel₀ (hc i).ne', one_smul] at this

/-- The Gale transform is a Gale diagram. -/
theorem isGaleDiagram_galeTransform (x : ι → E) : IsGaleDiagram x (galeTransform x) :=
  isGaleDiagram_of_values_eq (values_dualConfiguration _)

theorem span_galeTransform (x : ι → E) : Submodule.span ℝ (range (galeTransform x)) = ⊤ :=
  span_dualConfiguration _

/-- Positive factors do not matter for Gale diagrams. -/
theorem isGaleDiagram_smul_iff {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    IsGaleDiagram x (fun i => a i • g i) ↔ IsGaleDiagram x g := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨fun i => c i * a i, fun i => mul_pos (hc i) (ha i), by simpa only [mul_smul] using h⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨fun i => c i / a i, fun i => div_pos (hc i) (ha i), ?_⟩
    simpa only [smul_smul, div_mul_cancel₀ _ (ha _).ne'] using h

/-- An injective linear map carries Gale diagrams to Gale diagrams. -/
theorem isGaleDiagram_comp_iff {L : W →ₗ[ℝ] W'} (hL : Function.Injective L) :
    IsGaleDiagram x (L ∘ g) ↔ IsGaleDiagram x g := by
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [← values_comp (fun i => c i • g i) hL]
  simp only [Function.comp_def, map_smul]

/-- Injective affine maps of the points do not change the Gale diagrams. -/
theorem isGaleDiagram_affineMap_comp_iff {φ : E →ᵃ[ℝ] E'} (hφ : Function.Injective φ) :
    IsGaleDiagram (φ ∘ x) g ↔ IsGaleDiagram x g := by
  have h1 : (dependences ℝ fun i => ((1 : ℝ), (φ ∘ x) i)) =
      dependences ℝ fun i => ((1 : ℝ), x i) := by
    ext c
    rw [mem_dependences_one_prod, mem_dependences_one_prod]
    refine and_congr_right fun hc => ?_
    have hlin : ∀ y, φ y = φ.linear y + φ 0 := fun y => by
      have := φ.map_vadd 0 y
      simpa using this
    have h2 : ∑ i, c i • (φ ∘ x) i = φ.linear (∑ i, c i • x i) := by
      simp only [Function.comp_apply, hlin (x _), smul_add, Finset.sum_add_distrib,
        ← Finset.sum_smul, hc, zero_smul, add_zero, map_sum, map_smul]
    rw [h2, map_eq_zero_iff _ ((AffineMap.linear_injective_iff φ).2 hφ)]
  simp only [IsGaleDiagram, h1]

namespace IsGaleDiagram

/-- The oriented matroid of a Gale diagram is the dual of the oriented matroid of the points. -/
theorem ofVectors_eq (hg : IsGaleDiagram x g) : ofVectors ℝ g = (pointMatroid x).dual := by
  obtain ⟨c, hc, h⟩ := hg
  rw [pointMatroid, dual_ofVectors_eq h, ofVectors_smul _ hc]

theorem pointMatroid_eq (hg : IsGaleDiagram x g) : pointMatroid x = (ofVectors ℝ g).dual := by
  rw [hg.ofVectors_eq, dual_dual]

/-- Configurations whose Gale diagrams have the same oriented matroid have the same oriented
matroid. -/
theorem pointMatroid_eq_iff (hg : IsGaleDiagram x g) (hh : IsGaleDiagram y h) :
    pointMatroid x = pointMatroid y ↔ ofVectors ℝ g = ofVectors ℝ h := by
  constructor
  · exact fun h1 => by rw [hg.ofVectors_eq, hh.ofVectors_eq, h1]
  · exact fun h1 => by rw [hg.pointMatroid_eq, hh.pointMatroid_eq, h1]

/-- **Uniqueness of Gale diagrams**: two spanning Gale diagrams of the same points differ by a
linear isomorphism and positive factors. -/
theorem exists_linearEquiv (hg : IsGaleDiagram x g) (hh : IsGaleDiagram x h)
    (hs : Submodule.span ℝ (range g) = ⊤) (hs' : Submodule.span ℝ (range h) = ⊤) :
    ∃ (L : W ≃ₗ[ℝ] W') (a : ι → ℝ), (∀ i, 0 < a i) ∧ ∀ i, h i = a i • L (g i) := by
  obtain ⟨c, hc, h1⟩ := hg
  obtain ⟨b, hb, h2⟩ := hh
  obtain ⟨L, hL, -⟩ := existsUnique_linearEquiv ((span_smul_eq g hc).trans hs)
    ((span_smul_eq h hb).trans hs') (h1.trans h2.symm)
  refine ⟨L, fun i => (b i)⁻¹ * c i, fun i => mul_pos (inv_pos.2 (hb i)) (hc i), fun i => ?_⟩
  rw [mul_smul, ← map_smul, hL, smul_smul, inv_mul_cancel₀ (hb i).ne', one_smul]

/-- **The dimension of a Gale diagram**: for `n` points whose convex hull has the dimension `d` it
is `n - d - 1`. -/
theorem finrank_span_add [Nonempty ι] (hg : IsGaleDiagram x g) :
    finrank ℝ (Submodule.span ℝ (range g)) + affineDim (convexHull ℝ (range x)) + 1 =
      Fintype.card ι := by
  rw [← rank_ofVectors, hg.ofVectors_eq, add_assoc, ← rank_pointMatroid, add_comm,
    rank_add_rank_dual, Nat.card_eq_fintype_card]

/-- The oriented matroid of a Gale diagram is totally cyclic. -/
theorem isTotallyCyclic (hg : IsGaleDiagram x g) : (ofVectors ℝ g).IsTotallyCyclic := by
  rw [hg.ofVectors_eq, isTotallyCyclic_dual_iff]
  exact isAcyclic_pointMatroid x

/-! ### Faces -/

/-- **The face criterion** with coefficients: `J` is the index set of a face if and only if the
vectors `g i`, `i ∉ J`, have a linear dependence with positive coefficients. -/
theorem isFaceSet_iff_exists_pos (hg : IsGaleDiagram x g) {J : Set ι} :
    (pointMatroid x).IsFaceSet J ↔
      ∃ c : ι → ℝ, (∀ i ∈ J, c i = 0) ∧ (∀ i ∉ J, 0 < c i) ∧ ∑ i, c i • g i = 0 := by
  classical
  rw [isFaceSet_iff_indicator, hg.pointMatroid_eq, covectors_dual, mem_vectors_ofVectors]
  refine exists_congr fun c => ?_
  rw [and_comm, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h i => ?_⟩
  · have := h i
    rwa [ite_eq_left hi, sign_eq_zero_iff] at this
  · have := h i
    rwa [ite_eq_right hi, sign_eq_one_iff] at this
  · by_cases hi : i ∈ J
    · rw [ite_eq_left hi, h.1 i hi, sign_zero]
    · rw [ite_eq_right hi, sign_pos (h.2 i hi)]

/-- The maximal proper face sets are the complements of the supports of the nonnegative circuits of
the Gale diagram. -/
theorem maximal_isFaceSet_iff (hg : IsGaleDiagram x g) {J : Set ι} :
    Maximal (fun J => (pointMatroid x).IsFaceSet J ∧ J ≠ univ) J ↔
      ∃ C ∈ (ofVectors ℝ g).circuits, (∀ i, 0 ≤ C i) ∧ zeros C = J := by
  rw [OrientedMatroid.maximal_isFaceSet_iff, hg.pointMatroid_eq, cocircuits_dual]

end IsGaleDiagram

/-- Injective affine maps of the points do not change the oriented matroid. -/
theorem pointMatroid_affineMap_comp {φ : E →ᵃ[ℝ] E'} (hφ : Function.Injective φ) :
    pointMatroid (φ ∘ x) = pointMatroid x := by
  rw [(isGaleDiagram_galeTransform x).pointMatroid_eq,
    ((isGaleDiagram_affineMap_comp_iff hφ).2 (isGaleDiagram_galeTransform x)).pointMatroid_eq]

end Algebra

/-! ### Polytopes -/

section Normed

variable {E E' W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {x : ι → E} {y : ι → E'}

namespace IsGaleDiagram

/-- **The face criterion** (G. M. Ziegler, *Lectures on Polytopes*, Section 6.4). Let `g` be a Gale
diagram of the points `x i`. A proper set `J` of indices is the index set of the points on a face of
the convex hull if and only if `0` is in the relative interior of the convex hull of the vectors
`g i`, `i ∉ J`. -/
theorem isFaceSet_iff_mem_intrinsicInterior [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {g : ι → W} (hg : IsGaleDiagram x g) {J : Set ι} :
    (pointMatroid x).IsFaceSet J ↔
      J = univ ∨ (0 : W) ∈ intrinsicInterior ℝ (convexHull ℝ (g '' Jᶜ)) := by
  classical
  have h1 := Subdivisions.mem_intrinsicInterior_convexHull_iff (a := g) (x := 0)
    (C := (Jᶜ).toFinset)
  rw [coe_toFinset] at h1
  rw [h1, hg.isFaceSet_iff_exists_pos]
  constructor
  · rintro ⟨c, hJ, hJ', h0⟩
    refine or_iff_not_imp_left.2 fun hne => ?_
    obtain ⟨j, hj⟩ := (ne_univ_iff_exists_notMem J).1 hne
    have hnn : ∀ i, 0 ≤ c i := fun i => by
      by_cases hi : i ∈ J
      · exact (hJ i hi).ge
      · exact (hJ' i hi).le
    have hs : 0 < ∑ i, c i := Finset.sum_pos' (fun i _ => hnn i) ⟨j, Finset.mem_univ j, hJ' j hj⟩
    refine ⟨fun i => (∑ i, c i)⁻¹ * c i,
      ⟨fun i => mul_nonneg (inv_nonneg.2 hs.le) (hnn i), ?_, ?_⟩, fun i => ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    · simp only [mul_smul, ← Finset.smul_sum, h0, smul_zero]
    · rw [mem_toFinset, mem_compl_iff, mul_ne_zero_iff, and_iff_right (inv_pos.2 hs).ne']
      exact ⟨fun h hi => h (hJ i hi), fun hi => (hJ' i hi).ne'⟩
  · rintro (rfl | ⟨w, hw, hwJ⟩)
    · exact ⟨0, by simp, by simp, by simp⟩
    · refine ⟨w, fun i hi => ?_, fun i hi => (hw.nonneg i).lt_of_ne ?_, hw.sum_smul⟩
      · by_contra h0
        exact mem_toFinset.1 ((hwJ i).1 h0) hi
      · exact ((hwJ i).2 (mem_toFinset.2 hi)).symm

variable [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] {g : ι → W} {h : ι → W'}

/-- **Convex position in the Gale diagram**: the points `x i` are the pairwise different vertices of
their convex hull if and only if every cocircuit of `g` has at least two positive elements. -/
theorem convexIndependent_iff (hg : IsGaleDiagram x g) : ConvexIndependent ℝ x ↔
    ∀ C ∈ (ofVectors ℝ g).cocircuits, 2 ≤ {i | C i = 1}.ncard := by
  rw [convexIndependent_iff_circuits, hg.pointMatroid_eq, circuits_dual]

/-- **Combinatorial equivalence from Gale diagrams**: if the Gale diagrams of two configurations
have the same oriented matroid, then the configurations are combinatorially equivalent. -/
theorem labelledEquivalent [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hg : IsGaleDiagram x g) (hh : IsGaleDiagram y h) (h1 : ofVectors ℝ g = ofVectors ℝ h) :
    LabelledEquivalent x y :=
  labelledEquivalent_of_pointMatroid_eq ((hg.pointMatroid_eq_iff hh).2 h1)

/-- If `g` spans a space of dimension `n - d - 1`, then the points span the space of dimension
`d`. -/
theorem affineSpan_eq_top [Nonempty ι] [FiniteDimensional ℝ E] (hg : IsGaleDiagram x g)
    (hd : finrank ℝ (Submodule.span ℝ (range g)) + finrank ℝ E + 1 = Fintype.card ι) :
    affineSpan ℝ (range x) = ⊤ := by
  have h1 := hg.finrank_span_add
  have h2 : affineDim (convexHull ℝ (range x)) = finrank ℝ E := by omega
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (range_nonempty x)]
  rw [affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull, direction_affineSpan] at h2
  exact Submodule.eq_top_of_finrank_eq h2

end IsGaleDiagram

/-! ### Which configurations are Gale diagrams -/

variable [AddCommGroup W] [Module ℝ W] {g : ι → W}

/-- **Totally cyclic configurations are Gale diagrams of points.** If `n` vectors `g i` span a space
of dimension `n - d - 1` and have a linear dependence with positive coefficients, then they are a
Gale diagram of points in `ℝ ^ d`. -/
theorem exists_isGaleDiagram_of_pos {d : ℕ}
    (hd : finrank ℝ (Submodule.span ℝ (range g)) + d + 1 = Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (h0 : ∑ i, c i • g i = 0) :
    ∃ x : ι → EuclideanSpace ℝ (Fin d), affineSpan ℝ (range x) = ⊤ ∧ IsGaleDiagram x g := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := hne
  -- the dual configuration of the vectors `c i • g i` is in the affine hyperplane `φ = 1`
  let g' : ι → W := fun i => c i • g i
  let D := dependences ℝ g'
  let L₀ : Dual ℝ D ≃ₗ[ℝ] (Fin (finrank ℝ D) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq, finrank_fin_fun])
  let v : ι → Fin (finrank ℝ D) → ℝ := L₀ ∘ dualConfiguration ℝ g'
  have hv : dependences ℝ v = values ℝ g' :=
    (dependences_comp _ (L := L₀.toLinearMap) L₀.injective).trans (dependences_dualConfiguration g')
  have h1 : (1 : ι → ℝ) ∈ D := mem_dependences.2 (by simpa only [Pi.one_apply, one_smul] using h0)
  let φ : (Fin (finrank ℝ D) → ℝ) →ₗ[ℝ] ℝ := Dual.eval ℝ D ⟨1, h1⟩ ∘ₗ L₀.symm.toLinearMap
  have hφ : ∀ i, φ (v i) = 1 := fun i => by
    change Dual.eval ℝ D ⟨1, h1⟩ (L₀.symm (L₀ (dualConfiguration ℝ g' i))) = 1
    rw [L₀.symm_apply_apply]
    rfl
  have hspan : Submodule.span ℝ (range g') = Submodule.span ℝ (range g) := span_smul_eq g hc
  have hfin : finrank ℝ (LinearMap.ker φ) = d := by
    have h2 := φ.finrank_range_add_finrank_ker
    have h3 : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro a
      exact ⟨a • v i₀, by rw [map_smul, hφ, smul_eq_mul, mul_one]⟩
    have h4 := finrank_dependences_add (K := ℝ) g'
    rw [h3, finrank_top, finrank_self, finrank_fin_fun] at h2
    rw [hspan] at h4
    change finrank ℝ D + _ = _ at h4
    omega
  let L : LinearMap.ker φ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hfin, finrank_euclideanSpace_fin])
  let x : ι → EuclideanSpace ℝ (Fin d) := fun i =>
    L ⟨v i - v i₀, by rw [LinearMap.mem_ker, map_sub, hφ, hφ, sub_self]⟩
  have hx : IsGaleDiagram x g := by
    refine ⟨c, hc, ?_⟩
    change values ℝ g' = _
    rw [← hv]
    ext a
    rw [mem_dependences_one_prod, mem_dependences]
    have h2 : ∑ i, a i • x i = L ⟨∑ i, a i • (v i - v i₀), Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (by rw [LinearMap.mem_ker, map_sub, hφ, hφ, sub_self])⟩ := by
      simp only [x, ← map_smul, ← map_sum]
      congr 1
      ext1
      simp
    rw [h2, map_eq_zero_iff _ L.injective, Subtype.ext_iff, ZeroMemClass.coe_zero]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change ∑ i, a i • v i = 0 ↔ _
    constructor
    · intro h
      have h3 := congrArg φ h
      simp only [map_sum, map_smul, hφ, smul_eq_mul, mul_one, map_zero] at h3
      exact ⟨h3, by rw [h, h3, zero_smul, sub_zero]⟩
    · rintro ⟨h3, h4⟩
      rwa [h3, zero_smul, sub_zero] at h4
  have : Nonempty ι := ⟨i₀⟩
  exact ⟨x, hx.affineSpan_eq_top (by rwa [finrank_euclideanSpace_fin]), hx⟩

/-- **Gale diagrams of point configurations**: `n` vectors that span a space of dimension
`n - d - 1` are a Gale diagram of points in `ℝ ^ d` if and only if they have a linear dependence
with positive coefficients. -/
theorem exists_isGaleDiagram_iff_exists_pos {d : ℕ}
    (hd : finrank ℝ (Submodule.span ℝ (range g)) + d + 1 = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), affineSpan ℝ (range x) = ⊤ ∧ IsGaleDiagram x g) ↔
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • g i = 0 := by
  constructor
  · rintro ⟨x, -, hx⟩
    obtain ⟨c, hc, h⟩ := mem_vectors_ofVectors.1 hx.isTotallyCyclic
    exact ⟨c, fun i => sign_eq_one_iff.1 (h i), hc⟩
  · rintro ⟨c, hc, h0⟩
    exact exists_isGaleDiagram_of_pos hd hc h0

/-- **The characterization of Gale diagrams of polytopes** (G. M. Ziegler, *Lectures on Polytopes*,
Theorem 6.19). Let `n` vectors `g i` span a space of dimension `n - d - 1`. They are a Gale diagram
of a `d`-dimensional polytope with `n` vertices if and only if every cocircuit of the vectors has at
least two positive elements. -/
theorem exists_isGaleDiagram_iff {d : ℕ}
    (hd : finrank ℝ (Submodule.span ℝ (range g)) + d + 1 = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsGaleDiagram x g) ↔ ∀ C ∈ (ofVectors ℝ g).cocircuits, 2 ≤ {i | C i = 1}.ncard := by
  constructor
  · rintro ⟨x, hx, -, hg⟩
    exact hg.convexIndependent_iff.1 hx
  · intro h
    have h1 : (ofVectors ℝ g).IsTotallyCyclic := by
      rw [← isAcyclic_dual_iff]
      exact (isAcyclic_and_isFaceSet_singleton_iff.2 (by rwa [circuits_dual])).1
    obtain ⟨c, hc, h2⟩ := mem_vectors_ofVectors.1 h1
    obtain ⟨x, hx, hg⟩ := exists_isGaleDiagram_of_pos hd (fun i => sign_eq_one_iff.1 (h2 i)) hc
    exact ⟨x, hg.convexIndependent_iff.2 h, hx, hg⟩

end Normed

end TopComb.Polytopes
