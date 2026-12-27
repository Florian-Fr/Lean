module

public import TopComb.Polytopes.GaleConvexPosition
public import TopComb.Polytopes.FacetInequalities

/-!
# A polytope of dimension five from Pascal's theorem

The polytope `pascalPolytope` in dimension `5` is the convex hull of a hexagon in a plane and of
three segments parallel to the three pairs of opposite sides of the hexagon, each in an additional
direction. It has `12` vertices and `10` facets, and the hexagon is one of its faces of dimension
two. The polytope arises by three Lawrence extensions from the configuration of Pascal's theorem: a
hexagon together with the three points where the lines of opposite sides meet (here these three
points are at infinity).

The points have the numbers `0, …, 5` (hexagon, in cyclic order) and `6, …, 11` (segments). The
numbers `0, …, 9` of the inequalities are such that a Gale diagram of the vertices of the polar
polytope is the configuration of G. M. Ziegler, *Lectures on Polytopes*, p. 175: the vertices of a
triangular prism as positive points, and the centers of the three quadrilaterals and of the prism as
negative points.

## Main definitions

* `pascalPoints`, `pascalPolytope`: the points and their convex hull.
* `pascalNormal`, `pascalBound`: the inequalities.

## Main results

* `pascalPolytope_eq`: the description by ten inequalities; `affineDim_pascalPolytope`,
  `ncard_facets_pascalPolytope`, `convexIndependent_pascalPoints`: dimension, facets and vertices.
* `isFaceSet_pascalPoints`: the sets of the points on which some of the inequalities are equalities
  are the sets of the points on faces.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 6.23 and Exercise 6.27.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.VectorConfiguration TopComb.OrientedMatroid Module
open scoped RealInnerProductSpace

namespace TopComb.Polytopes

/-! ### The points and the inequalities -/

/-- The integer coordinates of the points: a hexagon and three segments. -/
def pascalCoord : Fin 12 → Fin 5 → ℤ :=
  ![![4, 0, -1, -1, -1], ![4, 4, -1, -1, -1], ![0, 4, -1, -1, -1], ![-4, 0, -1, -1, -1],
    ![-4, -4, -1, -1, -1], ![0, -4, -1, -1, -1], ![0, 4, 3, -1, -1], ![0, -4, 3, -1, -1],
    ![4, 0, -1, 3, -1], ![-4, 0, -1, 3, -1], ![4, 4, -1, -1, 3], ![-4, -4, -1, -1, 3]]

/-- The points in the Euclidean space of dimension five. -/
def pascalPoints (a : Fin 12) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i => (pascalCoord a i : ℝ)

/-- The coefficients of the ten inequalities. -/
def pascalNormal : Fin 10 → Fin 5 → ℤ :=
  ![![0, 0, 1, 1, 1], ![0, -1, 0, 1, 0], ![-1, 1, 0, 0, 1], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0],
    ![1, -1, 0, 0, 1], ![-1, 0, 1, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, -1, 0], ![0, 0, 0, 0, -1]]

/-- The right-hand sides of the ten inequalities. -/
def pascalBound : Fin 10 → ℤ := ![1, 3, 3, 3, 3, 3, 3, 1, 1, 1]

/-- The difference of the two sides of the inequality `j` at the point `a`. -/
def pascalSlack (j : Fin 10) (a : Fin 12) : ℤ :=
  pascalBound j - ∑ i, pascalNormal j i * pascalCoord a i

/-- **The polytope**: the convex hull of the twelve points. -/
def pascalPolytope : Set (EuclideanSpace ℝ (Fin 5)) := convexHull ℝ (range pascalPoints)

/-- The normal vectors of the inequalities. -/
def pascalNormalVector (j : Fin 10) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i => (pascalNormal j i : ℝ)

theorem inner_pascalNormalVector (j : Fin 10) (x : EuclideanSpace ℝ (Fin 5)) :
    ⟪pascalNormalVector j, x⟫ = ∑ i, (pascalNormal j i : ℝ) * x i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem inner_pascalPoints (j : Fin 10) (a : Fin 12) :
    ⟪pascalNormalVector j, pascalPoints a⟫ = pascalBound j - pascalSlack j a := by
  rw [inner_pascalNormalVector, pascalSlack]
  push_cast
  rw [sub_sub_cancel]
  rfl

theorem pascalSlack_nonneg : ∀ j a, 0 ≤ pascalSlack j a := by decide +kernel

/-! ### The description by inequalities -/

private theorem mem_of_abs_le {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) {p d : E} {l m : ℝ} (h1 : p + l • d ∈ K) (h2 : p + (-l) • d ∈ K)
    (hm : |m| ≤ l) : p + m • d ∈ K := by
  obtain ⟨h3, h4⟩ := abs_le.1 hm
  rcases (abs_nonneg m |>.trans hm).eq_or_lt with h0 | h0
  · have : m = l := by linarith
    rwa [this]
  · have h5 := hK h1 h2 (a := (l + m) / (2 * l)) (b := (l - m) / (2 * l))
      (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
      (by field_simp; ring)
    convert h5 using 1
    have h6 : m = (l + m) / (2 * l) * l + (l - m) / (2 * l) * (-l) := by field_simp; ring
    have h7 : (l + m) / (2 * l) + (l - m) / (2 * l) = 1 := by field_simp; ring
    linear_combination (norm := module) h6 • d - h7 • p

private theorem combination_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) {p : Fin 4 → E} (hp : ∀ i, p i ∈ K) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : w 0 + w 1 + w 2 + w 3 = 1) : w 0 • p 0 + w 1 • p 1 + w 2 • p 2 + w 3 • p 3 ∈ K := by
  have := hK.sum_mem (t := Finset.univ) (fun i _ => hw i)
    (by rw [Fin.sum_univ_four]; exact h1) fun i _ => hp i
  rwa [Fin.sum_univ_four] at this

/-- **The description by inequalities.** -/
theorem pascalPolytope_eq :
    pascalPolytope = {x | ∀ j, ⟪pascalNormalVector j, x⟫ ≤ pascalBound j} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨a, rfl⟩ j
      rw [inner_pascalPoints]
      have : (0 : ℝ) ≤ pascalSlack j a := by exact_mod_cast pascalSlack_nonneg j a
      linarith
    · simp only [ofPred_forall]
      exact convex_iInter fun j => convex_halfSpace_le
        ⟨inner_add_right _, fun c x => inner_smul_right _ x c⟩ _
  · intro x hx
    simp only [mem_ofPred_eq, inner_pascalNormalVector, Fin.sum_univ_five] at hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    have h6 := hx 6
    have h7 := hx 7
    have h8 := hx 8
    have h9 := hx 9
    simp [pascalNormal, pascalBound] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hK : Convex ℝ pascalPolytope := convex_convexHull ℝ _
    have hp : ∀ a, pascalPoints a ∈ pascalPolytope := fun a => subset_convexHull ℝ _ ⟨a, rfl⟩
    -- the center of the hexagon
    let o : EuclideanSpace ℝ (Fin 5) := !₂[0, 0, -1, -1, -1]
    have ho : o ∈ pascalPolytope := by
      convert hK (hp 1) (hp 4) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        using 1
      ext i
      fin_cases i <;> simp [o, pascalPoints, pascalCoord] <;> norm_num
    -- the directions of the segments and the weights
    let d₁ : EuclideanSpace ℝ (Fin 5) := !₂[0, 1, 0, 0, 0]
    let d₂ : EuclideanSpace ℝ (Fin 5) := !₂[1, 0, 0, 0, 0]
    let d₃ : EuclideanSpace ℝ (Fin 5) := !₂[1, 1, 0, 0, 0]
    let c : EuclideanSpace ℝ (Fin 5) := !₂[0, 0, x 2, x 3, x 4]
    let w : Fin 4 → ℝ :=
      ![1 - (x 2 + 1) / 4 - (x 3 + 1) / 4 - (x 4 + 1) / 4, (x 2 + 1) / 4, (x 3 + 1) / 4,
        (x 4 + 1) / 4]
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i <;> simp [w] <;> linarith
    have hw1 : w 0 + w 1 + w 2 + w 3 = 1 := by
      simp [w]
      ring
    have key : ∀ q₀ q₁ q₂ q₃, q₀ ∈ pascalPolytope → q₁ ∈ pascalPolytope → q₂ ∈ pascalPolytope →
        q₃ ∈ pascalPolytope → w 0 • q₀ + w 1 • q₁ + w 2 • q₂ + w 3 • q₃ ∈ pascalPolytope :=
      fun q₀ q₁ q₂ q₃ h0 h1 h2 h3 => combination_mem hK (p := ![q₀, q₁, q₂, q₃])
        (fun i => by fin_cases i <;> assumption) hw hw1
    let l₁ : ℝ := 2 * w 0 + 4 * w 1
    let l₂ : ℝ := 2 * w 0 + 4 * w 2
    let l₃ : ℝ := 2 * w 0 + 4 * w 3
    -- the eight choices of signs
    have hppp : c + l₃ • d₃ + l₂ • d₂ + l₁ • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ (hp 1) (hp 6) (hp 8) (hp 10) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, pascalPoints, pascalCoord] <;> ring
    have hppm : c + l₃ • d₃ + l₂ • d₂ + (-l₁) • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ (hp 0) (hp 7) (hp 8) (hp 10) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, pascalPoints, pascalCoord] <;> ring
    have hpmp : c + l₃ • d₃ + (-l₂) • d₂ + l₁ • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ (hp 2) (hp 6) (hp 9) (hp 10) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, pascalPoints, pascalCoord] <;> ring
    have hpmm : c + l₃ • d₃ + (-l₂) • d₂ + (-l₁) • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ ho (hp 7) (hp 9) (hp 10) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, o, pascalPoints, pascalCoord] <;> ring
    have hmpp : c + (-l₃) • d₃ + l₂ • d₂ + l₁ • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ ho (hp 6) (hp 8) (hp 11) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, o, pascalPoints, pascalCoord] <;> ring
    have hmpm : c + (-l₃) • d₃ + l₂ • d₂ + (-l₁) • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ (hp 5) (hp 7) (hp 8) (hp 11) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, pascalPoints, pascalCoord] <;> ring
    have hmmp : c + (-l₃) • d₃ + (-l₂) • d₂ + l₁ • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ (hp 3) (hp 6) (hp 9) (hp 11) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, pascalPoints, pascalCoord] <;> ring
    have hmmm : c + (-l₃) • d₃ + (-l₂) • d₂ + (-l₁) • d₁ ∈ pascalPolytope := by
      convert key _ _ _ _ (hp 4) (hp 7) (hp 9) (hp 11) using 1
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃, l₁, l₂, l₃, w, pascalPoints, pascalCoord] <;> ring
    -- the coefficients of the directions
    have e1 : l₁ = (3 - (x 3 + x 4) + x 2) / 2 := by simp [l₁, w]; ring
    have e2 : l₂ = (3 - (x 2 + x 4) + x 3) / 2 := by simp [l₂, w]; ring
    have e3 : l₃ = (3 - (x 2 + x 3) + x 4) / 2 := by simp [l₃, w]; ring
    obtain ⟨m, m1, m2, m3⟩ : ∃ m, |x 1 - m| ≤ l₁ ∧ |x 0 - m| ≤ l₂ ∧ |m| ≤ l₃ := by
      refine ⟨max (-l₃) (max (x 0 - l₂) (x 1 - l₁)), ?_⟩
      rw [e1, e2, e3]
      simp only [abs_le]
      rcases max_cases (x 0 - (3 - (x 2 + x 4) + x 3) / 2) (x 1 - (3 - (x 3 + x 4) + x 2) / 2)
        with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · rcases max_cases (-((3 - (x 2 + x 3) + x 4) / 2)) (x 0 - (3 - (x 2 + x 4) + x 3) / 2)
          with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
      · rcases max_cases (-((3 - (x 2 + x 3) + x 4) / 2)) (x 1 - (3 - (x 3 + x 4) + x 2) / 2)
          with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    have hx' : x = c + m • d₃ + (x 0 - m) • d₂ + (x 1 - m) • d₁ := by
      ext i
      fin_cases i <;> simp [c, d₁, d₂, d₃]
    rw [hx']
    have key₂ : ∀ s : ℝ, c + s • d₃ + l₂ • d₂ + l₁ • d₁ ∈ pascalPolytope →
        c + s • d₃ + l₂ • d₂ + (-l₁) • d₁ ∈ pascalPolytope →
        c + s • d₃ + (-l₂) • d₂ + l₁ • d₁ ∈ pascalPolytope →
        c + s • d₃ + (-l₂) • d₂ + (-l₁) • d₁ ∈ pascalPolytope →
        c + s • d₃ + (x 0 - m) • d₂ + (x 1 - m) • d₁ ∈ pascalPolytope := by
      intro s k1 k2 k3 k4
      have k5 := mem_of_abs_le hK k1 k2 m1
      have k6 := mem_of_abs_le hK k3 k4 m1
      rw [add_right_comm] at k5 k6 ⊢
      exact mem_of_abs_le hK k5 k6 m2
    have k1 := key₂ _ hppp hppm hpmp hpmm
    have k2 := key₂ _ hmpp hmpm hmmp hmmm
    rw [add_assoc, add_right_comm] at k1 k2 ⊢
    exact mem_of_abs_le hK k1 k2 m3

/-! ### Dimension, facets and vertices -/

/-- Twice the coordinates of a point in the relative interior of the facet `j`. -/
def pascalFacetCoord : Fin 10 → Fin 5 → ℤ :=
  ![![0, 0, 2, 0, 0], ![-3, -6, -1, 0, -1], ![-3, 3, -1, -1, 0], ![6, 3, 0, -1, -1],
    ![3, 6, -1, 0, -1], ![3, -3, -1, -1, 0], ![-6, -3, 0, -1, -1], ![0, 0, -2, 0, 0],
    ![0, 0, 0, -2, 0], ![0, 0, 0, 0, -2]]

/-- A point in the relative interior of the facet `j`. -/
def pascalFacetPoint (j : Fin 10) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i => (pascalFacetCoord j i : ℝ) / 2

private theorem pascalFacetCoord_check : ∀ j k,
    ∑ i, pascalNormal k i * pascalFacetCoord j i ≤ 2 * pascalBound k ∧
      (∑ i, pascalNormal k i * pascalFacetCoord j i = 2 * pascalBound k ↔ k = j) := by
  decide +kernel

private theorem inner_pascalFacetPoint (j k : Fin 10) :
    2 * ⟪pascalNormalVector k, pascalFacetPoint j⟫ =
      ((∑ i, pascalNormal k i * pascalFacetCoord j i : ℤ) : ℝ) := by
  rw [inner_pascalNormalVector, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [pascalFacetPoint]; ring

/-- The point of the facet `j` satisfies all inequalities. -/
theorem inner_pascalFacetPoint_le (j k : Fin 10) :
    ⟪pascalNormalVector k, pascalFacetPoint j⟫ ≤ pascalBound k := by
  have h1 := inner_pascalFacetPoint j k
  have h2 : ((∑ i, pascalNormal k i * pascalFacetCoord j i : ℤ) : ℝ) ≤ 2 * pascalBound k := by
    exact_mod_cast (pascalFacetCoord_check j k).1
  linarith

/-- Of the inequalities only the one with number `j` is an equality at the point of the facet `j`.
-/
theorem inner_pascalFacetPoint_eq_iff (j k : Fin 10) :
    ⟪pascalNormalVector k, pascalFacetPoint j⟫ = pascalBound k ↔ k = j := by
  rw [← (pascalFacetCoord_check j k).2, ← @Int.cast_inj ℝ, ← inner_pascalFacetPoint]
  push_cast
  constructor <;> intro h <;> linarith

private def pascalFunctional (j : Fin 10) : EuclideanSpace ℝ (Fin 5) →ᴬ[ℝ] ℝ :=
  functionalSub (innerSL ℝ (pascalNormalVector j)) (pascalBound j)

private theorem pascalFunctional_apply (j : Fin 10) (x : EuclideanSpace ℝ (Fin 5)) :
    pascalFunctional j x = ⟪pascalNormalVector j, x⟫ - pascalBound j := rfl

private theorem pascalBound_pos' : ∀ j, 0 < pascalBound j := by decide

theorem pascalBound_pos (j : Fin 10) : (0 : ℝ) < pascalBound j := by
  exact_mod_cast pascalBound_pos' j

private theorem pascalPolytope_eq_top : pascalPolytope =
    {x | x ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 5))) ∧
      ∀ j, pascalFunctional j x ≤ 0} := by
  rw [pascalPolytope_eq]
  ext x
  simp [pascalFunctional_apply]

theorem isPolytope_pascalPolytope : IsPolytope pascalPolytope := isPolytope_convexHull_range _

/-- The polytope has dimension five. -/
theorem affineSpan_pascalPolytope : affineSpan ℝ pascalPolytope = ⊤ :=
  affineSpan_eq_of_strict pascalPolytope_eq_top
    ⟨0, AffineSubspace.mem_top _ _ _, fun j => by simp [pascalFunctional_apply, pascalBound_pos']⟩

theorem affineDim_pascalPolytope : affineDim pascalPolytope = 5 := by
  rw [affineDim, ← direction_affineSpan, affineSpan_pascalPolytope, AffineSubspace.direction_top,
    finrank_top, finrank_euclideanSpace_fin]

/-- The polytope has ten facets. -/
theorem ncard_facets_pascalPolytope : {H | IsFacet pascalPolytope H}.ncard = 10 := by
  rw [ncard_facets_of_strict pascalPolytope_eq_top
    ⟨0, AffineSubspace.mem_top _ _ _, fun j => by simp [pascalFunctional_apply, pascalBound_pos']⟩
    fun j => ⟨pascalFacetPoint j, AffineSubspace.mem_top _ _ _, ?_, fun k hk => ?_⟩, Nat.card_fin]
  · rw [pascalFunctional_apply, sub_eq_zero, inner_pascalFacetPoint_eq_iff]
  · rw [pascalFunctional_apply, sub_neg]
    exact (inner_pascalFacetPoint_le j k).lt_of_ne fun h =>
      hk ((inner_pascalFacetPoint_eq_iff j k).1 h)

/-- **Faces of the polytope**: for every set `K` of inequalities the points on which these are
equalities are the points on a face. -/
theorem isFaceSet_pascalPoints (K : Finset (Fin 10)) :
    (pointMatroid pascalPoints).IsFaceSet {a | ∀ j ∈ K, pascalSlack j a = 0} := by
  let f : EuclideanSpace ℝ (Fin 5) →ᵃ[ℝ] ℝ :=
    -(functionalSub (innerSL ℝ (∑ j ∈ K, pascalNormalVector j)) (∑ j ∈ K, (pascalBound j : ℝ)) :
      EuclideanSpace ℝ (Fin 5) →ᵃ[ℝ] ℝ)
  have hf : ∀ a, f (pascalPoints a) = ((∑ j ∈ K, pascalSlack j a : ℤ) : ℝ) := by
    intro a
    have h1 : f (pascalPoints a) =
        -(⟪∑ j ∈ K, pascalNormalVector j, pascalPoints a⟫ - ∑ j ∈ K, (pascalBound j : ℝ)) := rfl
    rw [h1, sum_inner, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by
      rw [inner_pascalPoints]
      ring
  refine ⟨fun a => SignType.sign (f (pascalPoints a)),
    mem_covectors_pointMatroid.2 ⟨f, fun _ => rfl⟩, fun a => ?_, Set.ext fun a => ?_⟩
  · rw [sign_nonneg_iff, hf]
    exact_mod_cast Finset.sum_nonneg fun j _ => pascalSlack_nonneg j a
  · rw [SignVector.mem_zeros, sign_eq_zero_iff, hf, Int.cast_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ => pascalSlack_nonneg j a]
    rfl

private theorem vertex_check : ∀ a b, (∀ j ∈ Finset.univ.filter (pascalSlack · a = 0),
    pascalSlack j b = 0) ↔ b = a := by decide +kernel

/-- The twelve points are the vertices of the polytope. -/
theorem convexIndependent_pascalPoints : ConvexIndependent ℝ pascalPoints := by
  refine (convexIndependent_iff_isFaceSet_singleton (x := pascalPoints)).2 fun a => ?_
  convert isFaceSet_pascalPoints (Finset.univ.filter (pascalSlack · a = 0)) using 1
  ext b
  exact (vertex_check a b).symm

theorem ncard_extremePoints_pascalPolytope : (pascalPolytope.extremePoints ℝ).ncard = 12 := by
  obtain ⟨h1, h2⟩ := convexIndependent_iff_extremePoints.1 convexIndependent_pascalPoints
  rw [pascalPolytope, h2, ← image_univ, ncard_image_of_injective _ h1, ncard_univ, Nat.card_fin]

theorem zero_mem_interior_pascalPolytope : 0 ∈ interior pascalPolytope := by
  refine mem_interior.2 ⟨{x | ∀ j, ⟪pascalNormalVector j, x⟫ < pascalBound j}, ?_, ?_, ?_⟩
  · rw [pascalPolytope_eq]
    exact fun x hx j => (hx j).le
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  · intro j
    simp [pascalBound_pos']

end TopComb.Polytopes
