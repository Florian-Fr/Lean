module

public import SmallCoverColoring.MainTheorem
public import TopComb.QuasitoricManifolds.Resolution.IntegralResolutions

/-!
# The quasitoric case

This file contains Lemma 10, Theorem 11 and Corollary 12 of arXiv:2611.31219. A characteristic map
over `ℤ` is a labelling of the facets by integral vectors such that the vectors at every vertex form
a basis of the lattice `ℤⁿ`, that is, `IsNonsingularLabelling ℤ P Λ`. `HasQuasitoricSpace P Λ` means
that the space defined by `Λ` is a compact Hausdorff manifold with a locally standard action of the
torus whose orbit space is homeomorphic to `P`, by a homeomorphism that respects the facets, with
the isotropy groups given by `Λ`.

## Main results

* `SmallCoverColoring.lemma_10`, `SmallCoverColoring.lemma_10_saturated`: Lemma 10.
* `SmallCoverColoring.theorem_11`, `SmallCoverColoring.theorem_11_exists`,
  `SmallCoverColoring.theorem_11_quasitoric`: Theorem 11.
* `SmallCoverColoring.corollary_12`, `SmallCoverColoring.corollary_12_preservesFacetIntersections`:
  Corollary 12, for refinements by truncations and for arbitrary refinements.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex Relation Module TopComb.Polytopes TopComb.Polytope TopComb.QuasitoricManifolds

namespace SmallCoverColoring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Lemma 10 of arXiv:2611.31219.** Two different nonzero vectors with coordinates `0` and `1` can
be extended to a basis of `ℤⁿ`. -/
theorem lemma_10 {a b : Fin n → ℤ} (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    ∃ (B : Basis (Fin n) ℤ (Fin n → ℤ)) (i j : Fin n), i ≠ j ∧ B i = a ∧ B j = b :=
  exists_basis_of_zero_one ha hb ha0 hb0 hab

/-- **Lemma 10 of arXiv:2611.31219, second part**: `(ℚa + ℚb) ∩ ℤⁿ = ℤa + ℤb` for two different
nonzero vectors `a`, `b` with coordinates `0` and `1`. -/
theorem lemma_10_saturated {a b : Fin n → ℤ} (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hb : ∀ i, b i = 0 ∨ b i = 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (x : Fin n → ℤ) :
    (∃ p q : ℚ, ∀ i, (x i : ℚ) = p * a i + q * b i) ↔ ∃ p q : ℤ, x = p • a + q • b := by
  obtain ⟨B, i, j, hij, hi, hj⟩ := lemma_10 ha hb ha0 hb0 hab
  constructor
  · rintro ⟨p, q, h⟩
    -- clear the denominators
    have hp : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.den_nz
    have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have h1 : ((p.den : ℤ) * q.den) • x = (p.num * q.den) • a + (q.num * p.den) • b := by
      funext l
      have h2 := h l
      rw [← p.num_div_den, ← q.num_div_den] at h2
      field_simp at h2
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have h3 : ((p.den * q.den * x l : ℤ) : ℚ) =
          ((p.num * q.den * a l + q.num * p.den * b l : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h3
    have h4 := dvd_of_basis hij hi hj h1
    have h5 := dvd_of_basis hij.symm hj hi (h1.trans (add_comm _ _))
    obtain ⟨r, hr⟩ := h4
    obtain ⟨s, hs⟩ := h5
    refine ⟨r, s, ?_⟩
    have h6 : (p.den : ℤ) * q.den ≠ 0 := by
      have := p.den_nz
      have := q.den_nz
      positivity
    rw [hr, hs, mul_smul _ r, mul_smul _ s, ← smul_add] at h1
    exact smul_right_injective _ h6 h1
  · rintro ⟨p, q, rfl⟩
    exact ⟨p, q, fun l => by simp⟩

/-- A nonzero vector with coordinates `0` and `1` is primitive. -/
theorem isPrimitiveVector_of_zero_one {a : Fin n → ℤ} (ha : ∀ i, a i = 0 ∨ a i = 1) (ha0 : a ≠ 0) :
    IsPrimitiveVector a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
  intro k u h
  refine IsUnit.of_mul_eq_one (u i) ?_
  rw [← (ha i).resolve_left hi, h]
  rfl

/-- **Theorem 11 of arXiv:2611.31219, first part.** Let `P₀` be a simple polytope of dimension `n`
and let `V` assign to the facets of `P₀` nonzero vectors with coordinates `0` and `1`, such that
intersecting facets get different vectors. Then there is a polytope `P`, obtained from `P₀` by
truncations of faces of codimension at least `2`, and a characteristic map `Λ` over `ℤ` on `P` that
extends `V`, such that two facets of `P₀` intersect in `P` if and only if they intersect in
`P₀`. -/
theorem theorem_11 {P₀ : Set E} (hP₀ : IsPolytope P₀) (hs : IsSimple P₀) (hd : affineDim P₀ = n)
    {V : Set E → Fin n → ℤ} (hV : ∀ F, IsFacet P₀ F → V F ≠ 0 ∧ ∀ i, V F i = 0 ∨ V F i = 1)
    (hV2 : ∀ F G, IsFacet P₀ F → IsFacet P₀ G → F ≠ G → (F ∩ G).Nonempty → V F ≠ V G) :
    ∃ (P : Set E) (Λ : Set E → Fin n → ℤ), ReflTransGen (TruncationStep 2) P₀ P ∧
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling ℤ P Λ ∧
      (∀ F, IsFacet P₀ F → Λ (F ∩ P) = V F) ∧ PreservesFacetIntersections P₀ P := by
  obtain ⟨P, Λ, h1, h2, h3, h4⟩ := exists_truncationSteps_isNonsingularLabelling_int hP₀ hs hd
    (fun F hF => isPrimitiveVector_of_zero_one (hV F hF).2 (hV F hF).1)
    fun F G hF hG hFG hne => lemma_10 (hV F hF).2 (hV G hG).2 (hV F hF).1 (hV G hG).1
      (hV2 F G hF hG hFG hne)
  obtain ⟨hP, hsP, hdP, -⟩ := truncationSteps_isSimple h1 hP₀ hs
  exact ⟨P, Λ, h1, hP, hsP, hdP.trans hd, h3, h4, h2⟩

/-- The vector of zeros and ones in `ℤⁿ` that lifts a vector over `ℤ/2`. -/
def zeroOneLift (x : Fin n → ZMod 2) : Fin n → ℤ := fun i => (x i).val

theorem zeroOneLift_eq (x : Fin n → ZMod 2) (i : Fin n) :
    zeroOneLift x i = 0 ∨ zeroOneLift x i = 1 := by
  have h : ∀ a : ZMod 2, (a.val : ℤ) = 0 ∨ (a.val : ℤ) = 1 := by decide
  exact h _

theorem zeroOneLift_injective : Function.Injective (zeroOneLift (n := n)) := fun x y h => by
  funext i
  exact ZMod.val_injective 2 (Nat.cast_injective (R := ℤ) (congrFun h i))

theorem zeroOneLift_zero : zeroOneLift (0 : Fin n → ZMod 2) = 0 := by
  funext i
  simp [zeroOneLift]

/-- The vector of zeros and ones reduces to the given vector. -/
theorem intCast_zeroOneLift (x : Fin n → ZMod 2) (i : Fin n) :
    (zeroOneLift x i : ZMod 2) = x i := by
  simp [zeroOneLift]

/-- The reduction modulo `2` of a characteristic map over `ℤ` is a characteristic map over
`ℤ/2`. -/
theorem isNonsingularLabelling_mod_two {P : Set E} (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = n) {Λ : Set E → Fin n → ℤ} (hΛ : IsNonsingularLabelling ℤ P Λ) :
    IsNonsingularLabelling (ZMod 2) P fun F i => (Λ F i : ZMod 2) :=
  hΛ.map (Int.castRingHom (ZMod 2)) hP hs hd

/-- **Corollary 12 of arXiv:2611.31219.** A simple polytope `Q` of dimension `n` has a refinement
`P` with a characteristic map over `ℤ`, in which two original facets intersect if and only if they
intersect in `Q`, if and only if `χ(Q) ≤ 2ⁿ - 1`. A refinement is a polytope that is obtained by
truncations of faces of codimension at least `2`. -/
theorem corollary_12 {Q : Set E} (hQ : IsPolytope Q) (hs : IsSimple Q) (hd : affineDim Q = n) :
    (∃ P : Set E, ReflTransGen (TruncationStep 2) Q P ∧ PreservesFacetIntersections Q P ∧
      ∃ Λ : Set E → Fin n → ℤ, IsNonsingularLabelling ℤ P Λ) ↔
    (facetIntersectionGraph Q).chromaticNumber ≤ (2 ^ n - 1 : ℕ) := by
  classical
  constructor
  · rintro ⟨P, h1, h2, Λ, hΛ⟩
    obtain ⟨hP, hsP, hdP, -⟩ := truncationSteps_isSimple h1 hQ hs
    exact h2.chromaticNumber_le.trans (chromaticNumber_le hP hsP (hdP.trans hd)
      (isNonsingularLabelling_mod_two hP hsP (hdP.trans hd) hΛ)).2
  · intro h
    have h1 := SimpleGraph.chromaticNumber_le_iff_colorable.1 h
    have h2 : Nat.card (Fin (2 ^ n - 1)) = Nat.card {x : Fin n → ZMod 2 // x ≠ 0} := by
      rw [Nat.card_fin, ← ncard_ne_zero n]
      exact (Nat.card_coe_set_eq {x : Fin n → ZMod 2 | x ≠ 0}).symm
    let e : Fin (2 ^ n - 1) ≃ {x : Fin n → ZMod 2 // x ≠ 0} := (Finite.card_eq.1 h2).some
    obtain ⟨c⟩ := h1
    let V : Set E → Fin n → ℤ := fun F =>
      if h : IsFacet Q F then zeroOneLift (e (c ⟨F, h⟩)).1 else 0
    have hV {F : Set E} (hF : IsFacet Q F) : V F = zeroOneLift (e (c ⟨F, hF⟩)).1 := dite_eq_left hF
    obtain ⟨P, Λ, h3, -, -, -, h4, -, h5⟩ := theorem_11 (V := V) hQ hs hd
      (fun F hF => by
        rw [hV hF]
        refine ⟨fun h => (e (c ⟨F, hF⟩)).2 (zeroOneLift_injective (h.trans zeroOneLift_zero.symm)),
          zeroOneLift_eq _⟩)
      fun F G hF hG hFG hne h => by
        rw [hV hF, hV hG] at h
        exact c.valid (show (facetIntersectionGraph Q).Adj ⟨F, hF⟩ ⟨G, hG⟩ from
          ⟨fun h => hFG (congrArg Subtype.val h), hne⟩)
          (e.injective (Subtype.ext (zeroOneLift_injective h)))
    exact ⟨P, h3, h5, Λ, h4⟩

/-- **Corollary 12 of arXiv:2611.31219, for arbitrary refinements.** A simple polytope `Q` of
dimension `n` has a refinement `P` with a characteristic map over `ℤ`, in which two original facets
intersect if and only if they intersect in `Q`, if and only if `χ(Q) ≤ 2ⁿ - 1`. Here a refinement is
any simple polytope `P` of dimension `n` such that every facet `F` of `Q` gives a facet `F ∩ P` of
`P`, different facets give different facets, and two of them intersect in `P` if and only if they
intersect in `Q`. -/
theorem corollary_12_preservesFacetIntersections {Q : Set E} (hQ : IsPolytope Q)
    (hs : IsSimple Q) (hd : affineDim Q = n) :
    (∃ P : Set E, IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ PreservesFacetIntersections Q P ∧
      ∃ Λ : Set E → Fin n → ℤ, IsNonsingularLabelling ℤ P Λ) ↔
    (facetIntersectionGraph Q).chromaticNumber ≤ (2 ^ n - 1 : ℕ) := by
  constructor
  · rintro ⟨P, hP, hsP, hdP, h2, Λ, hΛ⟩
    exact h2.chromaticNumber_le.trans
      (chromaticNumber_le hP hsP hdP (isNonsingularLabelling_mod_two hP hsP hdP hΛ)).2
  · intro h
    obtain ⟨P, h1, h2, Λ, hΛ⟩ := (corollary_12 hQ hs hd).2 h
    obtain ⟨hP, hsP, hdP, -⟩ := truncationSteps_isSimple h1 hQ hs
    exact ⟨P, hP, hsP, hdP.trans hd, h2, Λ, hΛ⟩

/-- **Theorem 11 of arXiv:2611.31219, second part.** For every `n ≥ 4` there is a simple polytope
`P` of dimension `n` with `χ(P) = 2ⁿ - 1` that has a characteristic map over `ℤ`, and the reduction
of this map modulo `2` is a characteristic map over `ℤ/2`. -/
theorem theorem_11_exists (hn : 4 ≤ n) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ℤ),
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling ℤ P Λ ∧
      IsNonsingularLabelling (ZMod 2) P (fun F i => (Λ F i : ZMod 2)) ∧
      (facetIntersectionGraph P).chromaticNumber = (2 ^ n - 1 : ℕ) := by
  obtain ⟨Q, hQ, hs, hd, -, hχ⟩ := theorem_1_exists hn
  obtain ⟨P, h1, h2, Λ, hΛ⟩ := (corollary_12 hQ hs hd).2 hχ.le
  obtain ⟨hP, hsP, hdP, -⟩ := truncationSteps_isSimple h1 hQ hs
  have h3 := isNonsingularLabelling_mod_two hP hsP (hdP.trans hd) hΛ
  exact ⟨P, Λ, hP, hsP, hdP.trans hd, hΛ, h3,
    le_antisymm (chromaticNumber_le hP hsP (hdP.trans hd) h3).2 (hχ ▸ h2.chromaticNumber_le)⟩

/-- **The manifolds of Theorem 11.** For every `n ≥ 4` there is a simple polytope `P` of dimension
`n` with `χ(P) = 2ⁿ - 1` that is the orbit space of a quasitoric manifold, with a characteristic map
`Λ` over `ℤ`, and of a small cover, with the reduction of `Λ` modulo `2` as its characteristic map;
second part of Theorem 11 of arXiv:2611.31219. -/
theorem theorem_11_quasitoric (hn : 4 ≤ n) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ℤ),
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling ℤ P Λ ∧
      HasQuasitoricSpace P Λ ∧ HasSmallCover P (fun F i => (Λ F i : ZMod 2)) ∧
      (facetIntersectionGraph P).chromaticNumber = (2 ^ n - 1 : ℕ) := by
  obtain ⟨P, Λ, hP, hs, hd, hΛ, hΛ2, hχ⟩ := theorem_11_exists hn
  exact ⟨P, Λ, hP, hs, hd, hΛ, hΛ.hasQuasitoricSpace (by omega) hP hs hd,
    hΛ2.hasSmallCover (by omega) hP hs hd, hχ⟩

end SmallCoverColoring
