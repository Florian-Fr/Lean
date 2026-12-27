module

public import TopComb.Polytopes.FewVerticesDimensionThree
public import TopComb.Polytopes.GaleVertexFigures
public import TopComb.Polytopes.PascalRealizations
public import TopComb.Polytopes.SkewOctahedra

/-!
# A vertex figure whose shape cannot be prescribed

The polytope `B` is a bipyramid over a square pyramid, with the vertices `0, 1, 2, 3` of the square,
the apex `4` of the pyramid and the apexes `5, 6` of the bipyramid. It has dimension four and seven
vertices, and it is combinatorially polar to the prism over the square pyramid.

* `TopComb.Polytopes.isGaleDiagram_pyramidBipyramid`: a Gale diagram of `B` in the plane.
* `TopComb.Polytopes.exists_pos_smul_of_labelledEquivalent`: **in every Gale diagram of a
  configuration equivalent to `B` the vectors `5` and `6` have the same direction**, and the same
  holds for the Gale diagrams of the vertex figures at the vertex `4`
  (`exists_pos_smul_vertexFigurePoint`).
* `TopComb.Polytopes.not_affineIndependent_vertexFigure`: four vertices of the vertex figure at `4`
  lie in a plane, for each polytope that is combinatorially equivalent to `B`.
* `TopComb.Polytopes.image_projectiveMap_skewOctahedron_ne`: **the vertex figures at this vertex are
  combinatorially octahedra, but in no polytope that is combinatorially equivalent to `B` one of
  them is the image of `skewOctahedron` under an admissible injective projective map**. No four
  vertices of the skew octahedron lie in a plane.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 6.22.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.Polytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### The bipyramid over a square pyramid -/

/-- The vertices of a bipyramid over a square pyramid. -/
noncomputable def pyramidBipyramidPoints : Fin 7 → EuclideanSpace ℝ (Fin 4) :=
  ![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[-1, 0, 0, 0], !₂[0, -1, 0, 0], !₂[0, 0, 1, 0],
    !₂[0, 0, 1, 1], !₂[0, 0, 0, -1]]

/-- **The bipyramid over a square pyramid.** -/
noncomputable def pyramidBipyramid : Set (EuclideanSpace ℝ (Fin 4)) :=
  convexHull ℝ (range pyramidBipyramidPoints)

/-- The vectors of a Gale diagram of the bipyramid. -/
def pyramidBipyramidGale : Fin 7 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![2, 2], ![-2, -2], ![-2, -2]]

/-- **The Gale diagram** (G. M. Ziegler, *Lectures on Polytopes*, Example 6.22). -/
theorem isGaleDiagram_pyramidBipyramid :
    IsGaleDiagram pyramidBipyramidPoints pyramidBipyramidGale := by
  refine isGaleDiagram_of_values_eq (Submodule.ext fun c => ?_)
  rw [mem_dependences_one_prod, mem_values]
  constructor
  · rintro ⟨f, hf⟩
    have h : ∀ v : Fin 2 → ℝ, f v = v 0 * f ![1, 0] + v 1 * f ![0, 1] := fun v => by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp
    obtain rfl : (fun i => f (pyramidBipyramidGale i)) = c := funext hf
    refine ⟨?_, ?_⟩
    · simp only [h (pyramidBipyramidGale _)]
      simp [Fin.sum_univ_succ, pyramidBipyramidGale]
      ring
    · simp only [h (pyramidBipyramidGale _)]
      ext i
      fin_cases i <;> simp [Fin.sum_univ_succ, pyramidBipyramidGale, pyramidBipyramidPoints]
      ring
  · rintro ⟨h0, h1⟩
    have k0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h1
    have k1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h1
    have k2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h1
    have k3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h1
    simp [Fin.sum_univ_succ, pyramidBipyramidPoints] at h0 k0 k1 k2 k3
    refine ⟨c 0 • LinearMap.proj 0 + c 1 • LinearMap.proj 1, fun i => ?_⟩
    fin_cases i <;> simp [pyramidBipyramidGale] <;> linarith

/-- Nonnegative dependences of the Gale diagram give face sets of the points. -/
private theorem isFaceSet_of_dependence {J : Set (Fin 7)} (c : Fin 7 → ℝ) (h0 : ∀ i, 0 ≤ c i)
    (h1 : ∀ i, i ∈ J ↔ c i = 0) (h2 : ∑ i, c i • pyramidBipyramidGale i = 0) :
    (pointMatroid pyramidBipyramidPoints).IsFaceSet J :=
  isGaleDiagram_pyramidBipyramid.isFaceSet_iff_exists_pos.2
    ⟨c, fun i hi => (h1 i).1 hi, fun i hi => (h0 i).lt_of_ne' (mt (h1 i).2 hi), h2⟩

/-- The facets opposite to the edges between `4` and an apex of the bipyramid, and the square. -/
theorem isFaceSet_pyramidBipyramid :
    (pointMatroid pyramidBipyramidPoints).IsFaceSet {0, 1, 2, 3, 6} ∧
      (pointMatroid pyramidBipyramidPoints).IsFaceSet {0, 1, 2, 3, 5} ∧
        (pointMatroid pyramidBipyramidPoints).IsFaceSet {0, 1, 2, 3} := by
  refine ⟨isFaceSet_of_dependence ![0, 0, 0, 0, 1, 1, 0] ?_ ?_ ?_,
    isFaceSet_of_dependence ![0, 0, 0, 0, 1, 0, 1] ?_ ?_ ?_,
    isFaceSet_of_dependence ![0, 0, 0, 0, 2, 1, 1] ?_ ?_ ?_⟩
  all_goals first
    | (intro i; fin_cases i <;> simp)
    | (ext i; fin_cases i <;> norm_num [Fin.sum_univ_succ, pyramidBipyramidGale])

/-- The seven points are the vertices of the bipyramid. -/
theorem convexIndependent_pyramidBipyramid : ConvexIndependent ℝ pyramidBipyramidPoints := by
  rw [convexIndependent_iff_isFaceSet_singleton]
  intro i
  let c : Fin 7 → Fin 7 → ℝ := ![![0, 1, 2, 1, 1, 1, 1], ![1, 0, 1, 2, 1, 1, 1],
    ![2, 1, 0, 1, 1, 1, 1], ![1, 2, 1, 0, 1, 1, 1], ![1, 1, 3, 3, 0, 1, 1],
    ![1, 1, 1, 1, 1, 0, 2], ![1, 1, 1, 1, 1, 2, 0]]
  refine isFaceSet_of_dependence (c i) (fun j => ?_) (fun j => ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp [c]
  · fin_cases i <;> fin_cases j <;> simp [c]
  · ext k
    fin_cases i <;> fin_cases k <;>
      norm_num [c, Fin.sum_univ_succ, pyramidBipyramidGale]

/-- The vertex `4` is adjacent to all other vertices. -/
private theorem isFaceSet_pair (j : ↥({4}ᶜ : Set (Fin 7))) :
    (pointMatroid pyramidBipyramidPoints).IsFaceSet {4, (j : Fin 7)} := by
  obtain ⟨j, hj⟩ := j
  let c : Fin 7 → Fin 7 → ℝ := ![![0, 2, 4, 2, 0, 1, 1], ![2, 0, 2, 4, 0, 1, 1],
    ![4, 2, 0, 2, 0, 1, 1], ![2, 4, 2, 0, 0, 1, 1], 0, ![1, 1, 1, 1, 0, 0, 1],
    ![1, 1, 1, 1, 0, 1, 0]]
  refine isFaceSet_of_dependence (c j) (fun i => ?_) (fun i => ?_) ?_
  · fin_cases j <;> fin_cases i <;> simp [c]
  · fin_cases j <;> first | exact absurd rfl hj | fin_cases i <;> simp [c]
  · ext k
    fin_cases j <;> fin_cases k <;>
      norm_num [c, Fin.sum_univ_succ, pyramidBipyramidGale]

/-- The embedding of the square pyramid. -/
noncomputable def pyramidEmbedding : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := !₂[(p 0 + p 1) / 2, (p 1 - p 0) / 2, p 2, 0]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t p := by ext i; fin_cases i <;> simp <;> ring

theorem pyramidEmbedding_injective : Function.Injective pyramidEmbedding := by
  intro p q h
  have k0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have k1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have k2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  simp [pyramidEmbedding] at k0 k1 k2
  ext i
  fin_cases i
  · change p 0 = q 0
    linarith
  · change p 1 = q 1
    linarith
  · exact k2

private theorem pyramidEmbedding_latticePoint (i : Fin 5) :
    pyramidEmbedding (latticePoint squarePyramidCoords i) =
      pyramidBipyramidPoints (i.castLE (by norm_num)) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [pyramidEmbedding, squarePyramidCoords, pyramidBipyramidPoints, Fin.castLE]

private theorem image_pyramidEmbedding : pyramidEmbedding '' squarePyramid =
    convexHull ℝ (range fun i : Fin 5 => pyramidBipyramidPoints (i.castLE (by norm_num))) := by
  rw [squarePyramid, latticeHull, pyramidEmbedding.image_convexHull]
  congr 1
  ext p
  simp [pyramidEmbedding_latticePoint]

theorem pyramidBipyramid_eq : pyramidBipyramid = bipyramid (pyramidEmbedding '' squarePyramid)
    (pyramidBipyramidPoints 5) (pyramidBipyramidPoints 6) := by
  rw [pyramidBipyramid, bipyramid, image_pyramidEmbedding, convexHull_convexHull_union_left]
  congr 1
  ext p
  simp only [mem_range, mem_union, mem_insert_iff, mem_singleton_iff, Fin.exists_fin_succ]
  simp [Fin.castLE, eq_comm, or_assoc]

/-- The polytope is a bipyramid over the square pyramid. -/
theorem isBipyramidPair_pyramidBipyramid : IsBipyramidPair (pyramidEmbedding '' squarePyramid)
    (pyramidBipyramidPoints 5) (pyramidBipyramidPoints 6) := by
  have h3 : ∀ p ∈ affineSpan ℝ (pyramidEmbedding '' squarePyramid), p 3 = 0 := by
    intro p hp
    let f := (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).toLinearMap
    have h : affineSpan ℝ (pyramidEmbedding '' squarePyramid) ≤
        (LinearMap.ker f).toAffineSubspace := affineSpan_le.2 fun q hq => by
      obtain ⟨p, -, rfl⟩ := hq
      change (pyramidEmbedding p) 3 = 0
      simp [pyramidEmbedding]
    exact h hp
  refine ⟨fun h => ?_, fun h => ?_, ⟨!₂[0, 0, 1 / 2, 0],
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩⟩
  · simpa [pyramidBipyramidPoints] using h3 _ h
  · simpa [pyramidBipyramidPoints] using h3 _ h
  · ext i
    fin_cases i <;> norm_num [pyramidBipyramidPoints]
  · rw [image_pyramidEmbedding]
    have h := sum_smul_mem_intrinsicInterior (isPolytope_convexHull_range _)
      (x := fun i : Fin 5 => pyramidBipyramidPoints (i.castLE (by norm_num)))
      (w := ![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 2]) (fun i => subset_convexHull ℝ _ ⟨i, rfl⟩)
      (affineSpan_convexHull _).symm (fun i => by fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_succ])
    have h' : ∑ i : Fin 5, (![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 2] : Fin 5 → ℝ) i •
        pyramidBipyramidPoints (i.castLE (by norm_num)) = !₂[0, 0, 1 / 2, 0] := by
      ext i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, pyramidBipyramidPoints, Fin.castLE]
    rwa [h'] at h

/-- **The bipyramid over a square pyramid is combinatorially polar to the prism over it.** It has
dimension four and seven vertices. -/
theorem pyramidBipyramid_numbers : affineDim pyramidBipyramid = 4 ∧
    (pyramidBipyramid.extremePoints ℝ).ncard = 7 ∧
      IsCombinatoriallyPolar pyramidBipyramid squarePyramidPrism := by
  rw [pyramidBipyramid_eq]
  let f := pyramidEmbedding.toAffineMap
  have hf : Function.Injective f := pyramidEmbedding_injective
  have hP : IsPolytope (f '' squarePyramid) :=
    AffinelyIsomorphic.isPolytope isPolytope_squarePyramid ⟨f, hf.injOn.bijOn_image⟩
  exact isBipyramidPair_pyramidBipyramid.isCombinatoriallyPolar_squarePyramidPrism hP
    (imageFaceOrderIso hf.injOn).symm

/-! ### Gale diagrams of equivalent configurations -/

private theorem image_square {V : Type*} (p : Fin 7 → V) :
    (fun i => ((1 : ℝ), p i)) '' {0, 1, 2, 3} =
      range fun a : Fin 4 => ((1 : ℝ), p (a.castLE (by norm_num))) := by
  ext q
  simp [Fin.exists_fin_succ, eq_comm, Fin.castLE]

section Labelled

variable [FiniteDimensional ℝ E] {y : Fin 7 → E} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- **Two vectors of the Gale diagram have the same direction** in every configuration that is
combinatorially equivalent to the bipyramid. -/
theorem exists_pos_smul_of_labelledEquivalent (h : LabelledEquivalent pyramidBipyramidPoints y)
    {g : Fin 7 → W} (hg : IsGaleDiagram y g) : ∃ r : ℝ, 0 < r ∧ g 6 = r • g 5 := by
  obtain ⟨h1, h2, -⟩ := isFaceSet_pyramidBipyramid
  obtain ⟨c, hc0, hc1, hc⟩ := hg.isFaceSet_iff_exists_pos.1 ((labelledEquivalent_iff.1 h _).1 h1)
  obtain ⟨d, hd0, hd1, hd⟩ := hg.isFaceSet_iff_exists_pos.1 ((labelledEquivalent_iff.1 h _).1 h2)
  have c4 := hc1 4 (by simp)
  have c5 := hc1 5 (by simp)
  have d4 := hd1 4 (by simp)
  have d6 := hd1 6 (by simp)
  simp [Fin.sum_univ_succ, hc0 0 (by simp), hc0 1 (by simp), hc0 2 (by simp), hc0 3 (by simp),
    hc0 6 (by simp)] at hc
  simp [Fin.sum_univ_succ, hd0 0 (by simp), hd0 1 (by simp), hd0 2 (by simp), hd0 3 (by simp),
    hd0 5 (by simp)] at hd
  refine ⟨(d 6)⁻¹ * (d 4 * (c 4)⁻¹ * c 5), by positivity, ?_⟩
  have h4 : g 4 = -((c 4)⁻¹ * c 5) • g 5 := by
    rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hc, smul_smul,
      inv_mul_cancel₀ c4.ne', one_smul]
  rw [mul_smul, eq_inv_smul_iff₀ d6.ne', eq_neg_of_add_eq_zero_right hd, h4, smul_smul, ← neg_smul]
  congr 1
  ring

variable {l : E →ᵃ[ℝ] ℝ} {c : ℝ} (h0 : c < l (y 4)) (hj : ∀ j, j ≠ 4 → l (y j) < c)

include h0 hj

omit [FiniteDimensional ℝ E] in
private theorem coeff_pos (j : Fin 7) (h : j ≠ 4) : 0 < (l (y 4) - c) / (l (y 4) - l (y j)) :=
  div_pos (sub_pos.2 h0) (sub_pos.2 ((hj j h).trans h0))

/-- **The Gale diagram of the vertex figure**: in every Gale diagram of the vertex figure at the
vertex `4` of a configuration that is combinatorially equivalent to the bipyramid, the vectors of
the vertices `5` and `6` have the same direction. So an octahedron with labelled vertices for which
these vectors have different directions is not the vertex figure. -/
theorem exists_pos_smul_vertexFigurePoint (h : LabelledEquivalent pyramidBipyramidPoints y)
    {g : ↥({4}ᶜ : Set (Fin 7)) → W} (hg : IsGaleDiagram (vertexFigurePoint y 4 l c) g) :
    ∃ r : ℝ, 0 < r ∧ g ⟨6, by simp⟩ = r • g ⟨5, by simp⟩ := by
  classical
  obtain ⟨h1, h2, -⟩ := isFaceSet_pyramidBipyramid
  obtain ⟨f, hf⟩ := mem_covectors_pointMatroid.1
    (isFaceSet_iff_indicator.1 ((labelledEquivalent_iff.1 h _).1 h1))
  obtain ⟨k, hk⟩ := mem_covectors_pointMatroid.1
    (isFaceSet_iff_indicator.1 ((labelledEquivalent_iff.1 h _).1 h2))
  have f4 : 0 < f (y 4) := sign_eq_one_iff.1 ((hf 4).trans (by simp))
  have f5 : 0 < f (y 5) := sign_eq_one_iff.1 ((hf 5).trans (by simp))
  have k4 : 0 < k (y 4) := sign_eq_one_iff.1 ((hk 4).trans (by simp))
  have k6 : 0 < k (y 6) := sign_eq_one_iff.1 ((hk 6).trans (by simp))
  have k5 : k (y 5) = 0 := sign_eq_zero_iff.1 ((hk 5).trans (by simp))
  have f6 : f (y 6) = 0 := sign_eq_zero_iff.1 ((hf 6).trans (by simp))
  -- an affine function that vanishes at the vertex `4` and at the vertices of the square
  let m : E →ᵃ[ℝ] ℝ := k (y 4) • f - f (y 4) • k
  have hm : ∀ p, m p = k (y 4) * f p - f (y 4) * k p := fun p => rfl
  have m4 : m (y 4) = 0 := by rw [hm]; ring
  have hz : ∀ j : ↥({4}ᶜ : Set (Fin 7)), m (vertexFigurePoint y 4 l c j) =
      (l (y 4) - c) / (l (y 4) - l (y j)) * m (y j) := fun j => by
    rw [vertexFigurePoint, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring', m4]
    ring
  let X : ↥({4}ᶜ : Set (Fin 7)) → SignType :=
    fun j => SignType.sign (m (vertexFigurePoint y 4 l c j))
  have hX : X ∈ (ofVectors ℝ g).vectors := by
    rw [hg.ofVectors_eq, vectors_dual]
    exact mem_covectors_pointMatroid.2 ⟨m, fun _ => rfl⟩
  obtain ⟨a, ha, hs⟩ := mem_vectors_ofVectors.1 hX
  have a5 : 0 < a ⟨5, by simp⟩ := by
    rw [← sign_eq_one_iff, hs, sign_eq_one_iff, hz]
    refine mul_pos (coeff_pos h0 hj 5 (by decide)) ?_
    rw [hm, k5, mul_zero, sub_zero]
    exact mul_pos k4 f5
  have a6 : a ⟨6, by simp⟩ < 0 := by
    rw [← sign_eq_neg_one_iff, hs, sign_eq_neg_one_iff, hz]
    refine mul_neg_of_pos_of_neg (coeff_pos h0 hj 6 (by decide)) ?_
    rw [hm, f6, mul_zero, zero_sub]
    exact neg_lt_zero.2 (mul_pos f4 k6)
  have a0 : ∀ j : ↥({4}ᶜ : Set (Fin 7)), j ≠ ⟨5, by simp⟩ → j ≠ ⟨6, by simp⟩ → a j = 0 := by
    rintro ⟨j, hj4⟩ h5 h6
    have hj4' : j ≠ 4 := hj4
    have h5' : j ≠ 5 := fun h => h5 (Subtype.ext h)
    have h6' : j ≠ 6 := fun h => h6 (Subtype.ext h)
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rw [← sign_eq_zero_iff, hs, sign_eq_zero_iff, hz, hm,
      sign_eq_zero_iff.1 ((hf j).trans (ite_eq_left (by simpa using by tauto))),
      sign_eq_zero_iff.1 ((hk j).trans (ite_eq_left (by simpa using by tauto)))]
    ring
  have h56 : (⟨5, by simp⟩ : ↥({4}ᶜ : Set (Fin 7))) ≠ ⟨6, by simp⟩ := by simp
  rw [← Finset.sum_subset (Finset.subset_univ {⟨5, by simp⟩, ⟨6, by simp⟩}) fun j _ hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [a0 j hj.1 hj.2, zero_smul], Finset.sum_pair h56] at ha
  refine ⟨(-a ⟨6, by simp⟩)⁻¹ * a ⟨5, by simp⟩, mul_pos (inv_pos.2 (neg_pos.2 a6)) a5, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (neg_pos.2 a6).ne', neg_smul]
  exact (eq_neg_of_add_eq_zero_left ha).symm

/-- **Four vertices of the vertex figure lie in a plane**: the points of the vertex figure on the
edges from the vertex `4` to the vertices of the square are not affinely independent. -/
theorem not_affineIndependent_vertexFigure (h : LabelledEquivalent pyramidBipyramidPoints y) :
    ¬ AffineIndependent ℝ fun a : Fin 4 =>
      vertexFigurePoint y 4 l c ⟨a.castLE (by norm_num), by
        simpa [Fin.ext_iff] using a.2.ne⟩ := by
  classical
  -- the vertices of the square are affinely dependent in all equivalent configurations
  have hy : ¬ LinearIndependent ℝ fun a : Fin 4 => ((1 : ℝ), y (a.castLE (by norm_num))) := by
    intro hi
    have h1 := linearIndependent_iff_card_eq_finrank_span.1 hi
    rw [Set.finrank, ← image_square, h.finrank_span_image isFaceSet_pyramidBipyramid.2.2,
      image_square] at h1
    have h2 := Fintype.linearIndependent_iff.1 (linearIndependent_iff_card_eq_finrank_span.2 h1)
      ![1, -1, 1, -1] (by
        refine Prod.ext (by simp [Fin.sum_univ_succ]) ?_
        ext i
        fin_cases i <;> simp [Fin.sum_univ_succ, pyramidBipyramidPoints, Fin.castLE]) 0
    simp at h2
  obtain ⟨k, hk, a₀, ha₀⟩ := Fintype.not_linearIndependent_iff.1 hy
  have hk1 : ∑ a, k a = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hk
  have hk2 : ∑ a : Fin 4, k a • y (a.castLE (by norm_num)) = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hk
  rw [Simplicial.affineIndependent_iff_linearIndependent_prod_one, Fintype.linearIndependent_iff]
  intro hi
  let t : Fin 4 → ℝ := fun a => (l (y 4) - c) / (l (y 4) - l (y (a.castLE (by norm_num))))
  have h4 : ∀ a : Fin 4, a.castLE (by norm_num : 4 ≤ 7) ≠ 4 := fun a => by
    simpa [Fin.ext_iff] using a.2.ne
  have ht : ∀ a, t a ≠ 0 := fun a => (coeff_pos h0 hj _ (h4 a)).ne'
  let z : Fin 4 → E := fun a => vertexFigurePoint y 4 l c ⟨a.castLE (by norm_num), h4 a⟩
  have hz : ∀ a, z a = (1 - t a) • y 4 + t a • y (a.castLE (by norm_num)) := fun a =>
    AffineMap.lineMap_apply_module _ _ _
  let S : ℝ := ∑ a, k a / t a
  have hS1 : ∑ a, (k a / t a) • z a = S • y 4 := by
    have h1 : ∀ a, (k a / t a) • z a = (k a / t a) • y 4 - k a • y 4 +
        k a • y (a.castLE (by norm_num)) := fun a => by
      rw [hz, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ (ht a), mul_sub, mul_one,
        div_mul_cancel₀ _ (ht a), sub_smul]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul, hk1,
      hk2, zero_smul, sub_zero, add_zero]
  have hl : ∀ p, l p = l.linear p + l 0 := fun p => by simpa using l.map_vadd 0 p
  have hS0 : S = 0 := by
    have h1 := congrArg l.linear hS1
    rw [map_sum, map_smul] at h1
    have h2 : ∀ a, l.linear (z a) = c - l 0 := fun a => by
      rw [← apply_vertexFigurePoint h0 hj ⟨a.castLE (by norm_num), h4 a⟩, hl]
      exact (add_sub_cancel_right _ _).symm
    simp_rw [map_smul, h2] at h1
    rw [← Finset.sum_smul, smul_eq_mul, smul_eq_mul] at h1
    have h3 : S * (l (y 4) - c) = 0 := by
      rw [hl (y 4)]
      change S * (c - l 0) = _ at h1
      linear_combination -h1
    exact (mul_eq_zero.1 h3).resolve_right (sub_pos.2 h0).ne'
  have h5 := hi (fun a => k a / t a) (by
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum] using hS0
    · rw [hS0, zero_smul] at hS1
      simpa [Prod.snd_sum] using hS1) a₀
  exact ha₀ ((div_eq_zero_iff.1 h5).resolve_right (ht a₀))

/-- The vertices of the vertex figure. -/
theorem convexIndependent_vertexFigurePoint (h : LabelledEquivalent pyramidBipyramidPoints y) :
    ConvexIndependent ℝ (vertexFigurePoint y 4 l c) := by
  rw [convexIndependent_iff_isFaceSet_singleton]
  intro j
  rw [isFaceSet_vertexFigurePoint_iff h0 hj, image_singleton]
  exact (labelledEquivalent_iff.1 h _).1 (isFaceSet_pair j)

end Labelled

/-! ### The shape of the vertex figure -/

/-- The vertex `4` of the bipyramid as a face. -/
noncomputable def pyramidBipyramidApex : FaceLattice pyramidBipyramid :=
  ⟨{pyramidBipyramidPoints 4}, (isFace_singleton_iff (isPolytope_convexHull_range _)).2
    ((convexIndependent_iff_extremePoints.1 convexIndependent_pyramidBipyramid).2.ge ⟨4, rfl⟩)⟩

/-- The hyperplane of a vertex figure at the vertex `4`. -/
private noncomputable def figureForm : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
  EuclideanSpace.proj 2 - (1 / 2 : ℝ) • EuclideanSpace.proj 3

/-- The embedding of the regular octahedron as a vertex figure. -/
private noncomputable def octahedronEmbedding :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ({ toFun := fun p => !₂[p 0 / 4, p 1 / 4, p 2 / 4, p 2 / 2]
     map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun t p => by ext i; fin_cases i <;> simp <;> ring } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toAffineMap +
      AffineMap.const ℝ _ !₂[0, 0, 3 / 4, 0]

private theorem octahedronEmbedding_apply (p : EuclideanSpace ℝ (Fin 3)) :
    octahedronEmbedding p = !₂[p 0 / 4, p 1 / 4, p 2 / 4 + 3 / 4, p 2 / 2] := by
  ext i
  fin_cases i <;> simp [octahedronEmbedding]

private theorem octahedronEmbedding_injective : Function.Injective octahedronEmbedding := by
  intro p q h
  rw [octahedronEmbedding_apply, octahedronEmbedding_apply] at h
  have k0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have k1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have k3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp at k0 k1 k3
  ext i
  fin_cases i
  exacts [k0, k1, k3]

/-- The regular octahedron is a vertex figure of the bipyramid at the vertex `4`, up to an affine
isomorphism. -/
theorem exists_isVertexFigure_regularOctahedron :
    ∃ Q, IsVertexFigure pyramidBipyramid (pyramidBipyramidPoints 4) Q ∧
      Nonempty (FaceLattice regularOctahedron ≃o FaceLattice Q) := by
  let l := figureForm.toLinearMap.toAffineMap
  have hl : ∀ p, l p = p 2 - 1 / 2 * p 3 := fun p => by simp [l, figureForm]
  have h0 : 3 / 4 < l (pyramidBipyramidPoints 4) := by
    rw [hl]
    norm_num [pyramidBipyramidPoints]
  have hj : ∀ j, j ≠ 4 → l (pyramidBipyramidPoints j) < 3 / 4 := by
    intro j h
    rw [hl]
    fin_cases j <;> first | exact absurd rfl h | norm_num [pyramidBipyramidPoints]
  have hvert := (convexIndependent_iff_extremePoints.1 convexIndependent_pyramidBipyramid).2
  let s : Fin 6 → ↥({4}ᶜ : Set (Fin 7)) :=
    ![⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩, ⟨5, by simp⟩, ⟨6, by simp⟩]
  have hs : Function.Surjective s := by
    rintro ⟨j, hj⟩
    fin_cases j
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, absurd rfl hj, ⟨4, rfl⟩, ⟨5, rfl⟩]
  have hz : ∀ i, vertexFigurePoint pyramidBipyramidPoints 4 l (3 / 4) (s i) =
      octahedronEmbedding (latticePoint regularOctahedronCoords i) := by
    intro i
    rw [vertexFigurePoint, AffineMap.lineMap_apply_module, hl, hl, octahedronEmbedding_apply]
    ext k
    fin_cases i <;> fin_cases k <;>
      norm_num [s, pyramidBipyramidPoints, regularOctahedronCoords]
  have h1 := convexHull_range_vertexFigurePoint h0 hj
  have h2 : octahedronEmbedding '' regularOctahedron =
      convexHull ℝ (range (vertexFigurePoint pyramidBipyramidPoints 4 l (3 / 4))) := by
    rw [regularOctahedron, latticeHull, octahedronEmbedding.image_convexHull, ← hs.range_comp]
    congr 1
    ext p
    simp [hz]
  refine ⟨pyramidBipyramid ∩ {p | l p = 3 / 4}, ⟨hvert.ge ⟨4, rfl⟩, figureForm, 3 / 4, h0, ?_, rfl⟩,
    ⟨(imageFaceOrderIso octahedronEmbedding_injective.injOn).trans
      (FaceLattice.congr (h2.trans h1))⟩⟩
  rintro w hw hne
  obtain ⟨j, rfl⟩ := hvert.le hw
  exact hj j fun h => hne (h ▸ rfl)

variable [FiniteDimensional ℝ F] {P' : Set F} (hP' : IsPolytope P')
  (e : FaceLattice pyramidBipyramid ≃o FaceLattice P') {v : F} {Q : Set F}
  (hv : (e pyramidBipyramidApex).1 = {v}) (hQ : IsVertexFigure P' v Q)

include hP' hv hQ

/-- **The vertex figure is combinatorially an octahedron**, for every polytope that is
combinatorially equivalent to the bipyramid. -/
theorem nonempty_orderIso_vertexFigure :
    Nonempty (FaceLattice Q ≃o FaceLattice skewOctahedron) := by
  have hB : IsPolytope pyramidBipyramid := isPolytope_convexHull_range _
  obtain ⟨Q₀, hQ₀, ⟨e₀⟩⟩ := exists_isVertexFigure_regularOctahedron
  obtain ⟨e₁⟩ := nonempty_orderIso_regularOctahedron_skewOctahedron
  have h1 : IsFaceFigure P' (e pyramidBipyramidApex).1 Q :=
    hv.symm ▸ (isFaceFigure_singleton_iff hP').2 hQ
  have h2 : IsFaceFigure pyramidBipyramid pyramidBipyramidApex.1 Q₀ :=
    (isFaceFigure_singleton_iff hB).2 hQ₀
  exact ⟨(IsFaceFigure.orderIso hP' h1).symm.trans ((orderIsoIci e _).symm.trans
    ((IsFaceFigure.orderIso hB h2).trans (e₀.symm.trans e₁)))⟩

/-- **Four vertices of the vertex figure lie in a plane.** -/
theorem exists_vertices_not_affineIndependent : ∃ q : Fin 4 → F, Function.Injective q ∧
    (∀ a, q a ∈ Q.extremePoints ℝ) ∧ ¬ AffineIndependent ℝ q := by
  obtain ⟨y, hy, rfl, hF⟩ := exists_labelling_of_orderIso convexIndependent_pyramidBipyramid hP' e
  have h : LabelledEquivalent pyramidBipyramidPoints y := ⟨e, fun F => Set.ext fun i => hF F i⟩
  obtain rfl : y 4 = v := hv.le ((hF pyramidBipyramidApex 4).2 rfl)
  obtain ⟨-, l, c, h0, h1, rfl⟩ := hQ
  obtain ⟨hinj, hvert⟩ := convexIndependent_iff_extremePoints.1 hy
  let l' := l.toLinearMap.toAffineMap
  have hj : ∀ j, j ≠ 4 → l' (y j) < c := fun j hj =>
    h1 _ (hvert.ge ⟨j, rfl⟩) fun h' => hj (hinj h')
  obtain ⟨hzinj, hz⟩ := convexIndependent_iff_extremePoints.1
    (convexIndependent_vertexFigurePoint (l := l') h0 hj h)
  rw [convexHull_range_vertexFigurePoint (l := l') h0 hj] at hz
  refine ⟨_, fun a b hab => ?_, fun a => hz.ge ⟨_, rfl⟩,
    not_affineIndependent_vertexFigure (l := l') h0 hj h⟩
  have h2 : a.castLE (by norm_num : 4 ≤ 7) = b.castLE (by norm_num) :=
    congrArg Subtype.val (hzinj hab)
  exact Fin.castLE_injective _ h2

/-- **The shape of a vertex figure cannot be prescribed** (G. M. Ziegler, *Lectures on Polytopes*,
Example 6.22): in no polytope `P'` that is combinatorially equivalent to the bipyramid over a square
pyramid a vertex figure at the vertex that corresponds to the apex of the square pyramid is the
image of the skew octahedron under an admissible projective map that is injective on it. -/
theorem image_projectiveMap_skewOctahedron_ne {T : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] F × ℝ}
    (hT : skewOctahedron ⊆ projectiveDomain T) (hinj : InjOn (projectiveMap T) skewOctahedron) :
    projectiveMap T '' skewOctahedron ≠ Q := by
  rintro rfl
  obtain ⟨q, hq, hqv, hqa⟩ := exists_vertices_not_affineIndependent hP' e hv hQ
  rw [← image_extremePoints_projectiveMap isPolytope_skewOctahedron hT hinj,
    extremePoints_skewOctahedron] at hqv
  choose w hw hwq using hqv
  choose σ hσ using hw
  obtain rfl : (fun a => projectiveMap T (latticePoint skewOctahedronCoords (σ a))) = q :=
    funext fun a => by rw [hσ, hwq]
  refine hqa (affineIndependent_projectiveMap
    (injective_of_injOn_projectiveMap hinj interior_skewOctahedron_nonempty hT)
    (affineIndependent_skewOctahedron fun a b hab => hq ?_) fun a =>
      hT (latticePoint_mem (Finset.mem_univ _)))
  exact congrArg (fun i => projectiveMap T (latticePoint skewOctahedronCoords i)) hab

end TopComb.Polytopes
