module

public import LecturesOnPolytopes.Lecture0.Permutahedra
public import TopComb.Polytope.Image
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Lecture 7: projections and zonotopes

G. M. Ziegler, *Lectures on Polytopes*, Sections 7.2 and 7.3, pp. 196–200.

`Convex.zonotope s v` is the sum of the segments `[0, v i]`, `i ∈ s`. The zonotopes of the book are
sums of the centered segments `[-v i, v i]` and of a point `z`; here they are the sets
`centeredZonotope v z`. The two forms agree up to a translation and the factor `2`, see
`image_zonotope_eq`.
-/

@[expose] public section

open Module Set Convex TopComb.Polytope
open scoped Pointwise

namespace LecturesOnPolytopes

section Projections

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- **Definition 7.9** (p. 196). The image of a polytope under an affine map is a polytope. If the
polytope has the dimension of the whole space, then the dimension of its image is the rank of the
linear part of the map. -/
theorem definition_7_9 {P : Set E} (hP : IsPolytope P) (π : E →ᵃ[ℝ] E') :
    IsPolytope (π '' P) ∧ (vectorSpan ℝ P = ⊤ →
      affineDim (π '' P) = finrank ℝ (LinearMap.range π.linear)) := by
  refine ⟨isPolytope_image_affineMap hP π, fun h => ?_⟩
  rw [affineDim_def, ← AffineMap.map_vectorSpan, h, Submodule.map_top]

end Projections

section Zonotopes

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 7.13** (p. 199). The zonotope of the finite family `v` of vectors with the center
`z`: the set of the points `z + ∑ i, c i • v i` with coefficients between `-1` and `1`. -/
def centeredZonotope (v : ι → E) (z : E) : Set E :=
  {x | ∃ c : ι → ℝ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ x = z + ∑ i, c i • v i}

/-- The two normalizations of zonotopes: a translate of the sum of the segments `[0, 2 • v i]`,
`i ∈ s`, is the zonotope of the vectors `v i`, `i ∈ s`, with center `a + ∑ i ∈ s, v i`. -/
theorem image_zonotope_eq {ι : Type*} (s : Finset ι) (v : ι → E) (a : E) :
    (fun x => x + a) '' zonotope s (fun i => (2 : ℝ) • v i) =
      centeredZonotope (fun i : s => v i) (a + ∑ i ∈ s, v i) := by
  classical
  have key : ∀ c d : ι → ℝ, (∀ i ∈ s, d i = 2 * c i - 1) →
      ∑ i ∈ s, c i • (2 : ℝ) • v i + a = a + ∑ i ∈ s, v i + ∑ i : s, d i • v i := by
    intro c d h
    rw [Finset.sum_coe_sort s fun i => d i • v i, add_comm, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i hi]
    module
  ext x
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun i => 2 * c i - 1, fun i => ?_, key c (fun i => 2 * c i - 1) fun i _ => rfl⟩
    have := hc i i.2
    constructor <;> linarith
  · rintro ⟨d, hd, rfl⟩
    let d' : ι → ℝ := fun i => if h : i ∈ s then d ⟨i, h⟩ else 0
    have hd' : ∀ i : s, d' i = d i := fun i => by simp [d']
    refine ⟨_, ⟨fun i => (d' i + 1) / 2, fun i hi => ?_, rfl⟩, ?_⟩
    · have := hd ⟨i, hi⟩
      rw [← hd' ⟨i, hi⟩] at this
      constructor <;> dsimp only <;> linarith
    · refine (key _ d' fun i _ => by ring).trans ?_
      simp only [hd']

/-- The zonotope of the book as a translate of a sum of segments `[0, 2 • v i]`. -/
theorem centeredZonotope_eq_image (v : ι → E) (z : E) :
    centeredZonotope v z =
      (fun x => x + (z - ∑ i, v i)) '' zonotope Finset.univ fun i => (2 : ℝ) • v i := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨_, ⟨fun i => (c i + 1) / 2, fun i _ => ?_, rfl⟩, ?_⟩
    · have := hc i
      constructor <;> linarith
    · have h : ∑ i, ((c i + 1) / 2) • (2 : ℝ) • v i = ∑ i, c i • v i + ∑ i, v i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by module
      dsimp only
      rw [h, add_add_sub_cancel, add_comm]
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun i => 2 * c i - 1, fun i => ?_, ?_⟩
    · have := hc i (Finset.mem_univ i)
      constructor <;> linarith
    · have h : ∑ i, (2 * c i - 1) • v i = ∑ i, c i • (2 : ℝ) • v i - ∑ i, v i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by module
      dsimp only
      rw [h]
      module

/-- **Zonotopes** (Definition 7.13, p. 199). A zonotope is a polytope, it is the image of a cube
under an affine map, and it is the Minkowski sum of a point and of centered segments. -/
theorem definition_7_13 (v : ι → E) (z : E) :
    IsPolytope (centeredZonotope v z) ∧
      centeredZonotope v z =
        (fun y : ι → ℝ => z + Fintype.linearCombination ℝ v y) '' Icc (-1) 1 ∧
      centeredZonotope v z = {z} + ∑ i, segment ℝ (-v i) (v i) := by
  have himage : centeredZonotope v z =
      (fun y : ι → ℝ => z + Fintype.linearCombination ℝ v y) '' Icc (-1) 1 := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, ⟨fun i => (hc i).1, fun i => (hc i).2⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, fun i => ⟨hc.1 i, hc.2 i⟩, rfl⟩
  refine ⟨?_, himage, ?_⟩
  · rw [centeredZonotope_eq_image]
    exact isPolytope_image_affineMap (isPolytope_zonotope _ _)
      (AffineEquiv.vaddConst ℝ (z - ∑ i, v i)).toAffineMap
  · have hseg : ∀ (w x : E), x ∈ segment ℝ (-w) w ↔ ∃ c : ℝ, (-1 ≤ c ∧ c ≤ 1) ∧ x = c • w := by
      intro w x
      rw [segment_eq_image']
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by module⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨(c + 1) / 2, ⟨by linarith [hc.1], by linarith [hc.2]⟩, by module⟩
    ext x
    rw [singleton_add, mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, (mem_fintype_sum _ _).2 ⟨fun i => c i • v i,
        fun i => (hseg _ _).2 ⟨c i, hc i, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (mem_fintype_sum _ _).1 hy
      choose c hc hgc using fun i => (hseg _ _).1 (hg i)
      exact ⟨c, hc, by simp only [hgc]⟩

/-- **Zonotopes are centrally symmetric** (p. 200), with respect to their center. -/
theorem page_200_symmetric (v : ι → E) (z x : E) (hx : x ∈ centeredZonotope v z) :
    (2 : ℝ) • z - x ∈ centeredZonotope v z := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨-c, fun i => ⟨neg_le_neg (hc i).2, neg_le.1 (hc i).1⟩, ?_⟩
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  module

/-- **Faces of zonotopes** (p. 200). Every nonempty face of a zonotope is a zonotope, hence
centrally symmetric. It is generated by some of the given vectors. -/
theorem page_200_faces [FiniteDimensional ℝ E] (v : ι → E) (z : E) {F : Set E}
    (hF : IsFace (centeredZonotope v z) F)
    (hne : F.Nonempty) :
    ∃ (s : Finset ι) (w : E), F = centeredZonotope (fun i : s => v i) w ∧
      ∀ x ∈ F, (2 : ℝ) • w - x ∈ F := by
  classical
  suffices h : ∃ (s : Finset ι) (w : E), F = centeredZonotope (fun i : s => v i) w by
    obtain ⟨s, w, rfl⟩ := h
    exact ⟨s, w, rfl, page_200_symmetric _ _⟩
  let τ : E →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ (z - ∑ i, v i)).toAffineMap
  have hτ : centeredZonotope v z = τ '' zonotope Finset.univ fun i => (2 : ℝ) • v i :=
    centeredZonotope_eq_image v z
  rw [hτ] at hF
  have hF' := isFace_inter_preimage (isPolytope_zonotope _ _) τ hF
  have himage : τ '' ((zonotope Finset.univ fun i => (2 : ℝ) • v i) ∩ τ ⁻¹' F) = F := by
    rw [image_inter_preimage]
    exact inter_eq_right.2 (IsExposed.subset hF)
  obtain ⟨φ, hφ⟩ := exists_eq_translate_zonotope_of_isExposed hF'
    (Set.Nonempty.of_image (himage.symm ▸ hne))
  refine ⟨zonotopeZeroIndices Finset.univ (fun i => (2 : ℝ) • v i) φ,
    ∑ i ∈ zonotopePosIndices Finset.univ (fun i => (2 : ℝ) • v i) φ, (2 : ℝ) • v i +
      (z - ∑ i, v i) + ∑ i ∈ zonotopeZeroIndices Finset.univ (fun i => (2 : ℝ) • v i) φ, v i, ?_⟩
  rw [← himage, hφ, image_image, ← image_zonotope_eq]
  exact image_congr fun x _ => add_assoc _ _ _

/-- **Example 7.15** (p. 200). The permutahedron of the permutations of `1, …, d` is the zonotope
with the center `((d + 1) / 2, …, (d + 1) / 2)` that is generated by the vectors `(e_j - e_i) / 2`
for `i < j`. -/
theorem example_7_15 (d : ℕ) :
    permutahedron d = centeredZonotope
      (fun p : {p : Fin d × Fin d // p.1 < p.2} =>
        (2⁻¹ : ℝ) • (Pi.single p.1.2 1 - Pi.single p.1.1 1 : Fin d → ℝ))
      (fun _ => ((d : ℝ) + 1) / 2) := by
  have hcenter : ∀ k : Fin d, ∑ p : {p : Fin d × Fin d // p.1 < p.2},
      (Pi.single p.1.1 1 - Pi.single p.1.2 1 : Fin d → ℝ) k = (d : ℝ) - 1 - 2 * k := by
    intro k
    have h1 : ∀ i j : Fin d, (Pi.single i 1 - Pi.single j 1 : Fin d → ℝ) k =
        (if i = k then 1 else 0) - if j = k then 1 else 0 := fun i j => by
      simp [Pi.single_apply, eq_comm]
    simp only [h1]
    rw [Finset.sum_sub_distrib]
    have h2 : ∑ p : {p : Fin d × Fin d // p.1 < p.2}, (if p.1.1 = k then (1 : ℝ) else 0) =
        ((Finset.Ioi k).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun p _ => p.1.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_Ioi.2 (hp ▸ p.2)
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        exact Subtype.ext (Prod.ext (hp.trans hq.symm) h)
      · intro j hj
        exact ⟨⟨(k, j), Finset.mem_Ioi.1 hj⟩, by simp, rfl⟩
    have h3 : ∑ p : {p : Fin d × Fin d // p.1 < p.2}, (if p.1.2 = k then (1 : ℝ) else 0) =
        ((Finset.Iio k).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun p _ => p.1.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_Iio.2 (hp ▸ p.2)
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        exact Subtype.ext (Prod.ext h (hp.trans hq.symm))
      · intro j hj
        exact ⟨⟨(j, k), Finset.mem_Iio.1 hj⟩, by simp, rfl⟩
    rw [h2, h3, Fin.card_Ioi, Fin.card_Iio, Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsum : permutahedronVertex 1 + ∑ p : {p : Fin d × Fin d // p.1 < p.2},
      (2⁻¹ : ℝ) • (Pi.single p.1.1 1 - Pi.single p.1.2 1 : Fin d → ℝ) =
        fun _ => ((d : ℝ) + 1) / 2 := by
    funext k
    rw [← Finset.smul_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hcenter, smul_eq_mul]
    simp only [permutahedronVertex, Equiv.Perm.one_apply]
    ring
  rw [example_0_10_zonotope, ← hsum]
  ext x
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun p => 1 - 2 * c p, fun p => ⟨by linarith [(hc p).2], by linarith [(hc p).1]⟩, ?_⟩
    rw [translation_apply, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by module
  · rintro ⟨c, hc, rfl⟩
    refine ⟨_, ⟨fun p => (1 - c p) / 2, fun p =>
      ⟨by linarith [(hc p).2], by linarith [(hc p).1]⟩, rfl⟩, ?_⟩
    rw [translation_apply, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by module

end Zonotopes

end LecturesOnPolytopes
