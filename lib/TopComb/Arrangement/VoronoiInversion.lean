module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Voronoi diagrams and convex hulls

Let `H` be a hyperplane in a Euclidean space, `p i ∈ H` a family of sites, and `c` a point outside
`H`. The inversion with centre `c` maps `H` to a sphere through `c`, and it relates the balls of `H`
to the half-spaces that do not contain `c`: a point of `H` is in the open ball if and only if its
image is in the open half-space. The Voronoi diagram of the sites can therefore be read off from the
convex hull of the images of the sites. The nearest-site diagram corresponds to the supporting
hyperplanes that have the images and `c` on the same side, and the farthest-site diagram to those
that separate the images from `c`.

## Main results

* `inversionNormal`: the normal vector of the hyperplane that belongs to a sphere in `H`.
* `inner_inversionNormal_sub_one`: the image of a point of `H` is on the side of the hyperplane that
  is given by the power of the point with respect to the sphere.
* `inversionNormal_injective`, `exists_inversionNormal_eq`: every hyperplane that does not contain
  `c` belongs to exactly one sphere in `H`, with a real number as the square of its radius.
* `nearestSites_iff_exists_supporting`, `farthestSites_iff_exists_supporting`: the sets of nearest
  and of farthest sites of the points of `H` are the sets of sites on supporting hyperplanes.
* `isExposed_convexHull_inversion_nearest`, `isExposed_convexHull_inversion_farthest`: these sets
  span exposed faces of the convex hull of the images.
* `existsUnique_center_iff_existsUnique_normal`: a set of sites determines a vertex of the diagram
  if and only if the images determine a hyperplane.

## References

* K. Q. Brown, *Voronoi diagrams from convex hulls*, Inform. Process. Lett. 9 (1979), 223–228.
-/

@[expose] public section

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperplane of the points `x` with `⟪e, x - c⟫ = h`. For a unit vector `e` its distance from
`c` is `|h|`. -/
def siteHyperplane (c e : E) (h : ℝ) : Set E := {x | ⟪e, x - c⟫ = h}

/-- The vector `a` for which the inversion with centre `c` and radius `R` maps the sphere in
`siteHyperplane c e h` with centre `q` and squared radius `s` into the hyperplane `⟪a, y - c⟫ = 1`.
-/
noncomputable def inversionNormal (c e : E) (h R : ℝ) (q : E) (s : ℝ) : E :=
  (R ^ 2)⁻¹ • ((2 : ℝ) • (q - c) - ((‖q - c‖ ^ 2 - s) / h) • e)

variable {c e : E} {h R : ℝ}

theorem ne_of_mem_siteHyperplane (hh : h ≠ 0) {x : E} (hx : x ∈ siteHyperplane c e h) : x ≠ c := by
  rintro rfl
  refine hh ?_
  have h1 : ⟪e, x - x⟫ = h := hx
  rw [← h1, sub_self, inner_zero_right]

/-- **Spheres and hyperplanes under the inversion**: for a point `x` of the hyperplane `H`, the
value of `⟪a, y - c⟫ - 1` at the image `y` of `x` is the negative power of `x` with respect to the
sphere with centre `q` and squared radius `s`, up to the positive factor `‖x - c‖ ^ 2`. -/
theorem inner_inversionNormal_sub_one (hh : h ≠ 0) (hR : R ≠ 0) (q : E) (s : ℝ) {x : E}
    (hx : x ∈ siteHyperplane c e h) :
    ⟪inversionNormal c e h R q s, inversion c R x - c⟫ - 1 = (s - dist q x ^ 2) / dist x c ^ 2 := by
  have hxc : dist x c ≠ 0 := dist_ne_zero.2 (ne_of_mem_siteHyperplane hh hx)
  have h1 : ⟪e, x - c⟫ = h := hx
  have h2 : inversion c R x - c = (R / dist x c) ^ 2 • (x - c) := by
    simp [inversion]
  have h3 : dist q x ^ 2 = ‖q - c‖ ^ 2 - 2 * ⟪q - c, x - c⟫ + dist x c ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  rw [h2, h3, inversionNormal, inner_smul_left, inner_smul_right, inner_sub_left, inner_smul_left,
    inner_smul_left, h1]
  simp only [RCLike.conj_to_real]
  field_simp
  ring

/-- A point of `H` is in the open ball if and only if its image is in the open half-space that does
not contain `c`. -/
theorem one_lt_inner_iff (hh : h ≠ 0) (hR : R ≠ 0) (q : E) (s : ℝ) {x : E}
    (hx : x ∈ siteHyperplane c e h) :
    1 < ⟪inversionNormal c e h R q s, inversion c R x - c⟫ ↔ dist q x ^ 2 < s := by
  have hxc : 0 < dist x c ^ 2 := pow_pos (dist_pos.2 (ne_of_mem_siteHyperplane hh hx)) 2
  rw [← sub_pos, inner_inversionNormal_sub_one hh hR q s hx, div_pos_iff_of_pos_right hxc, sub_pos]

/-- A point of `H` is on the sphere if and only if its image is on the hyperplane. -/
theorem inner_eq_one_iff (hh : h ≠ 0) (hR : R ≠ 0) (q : E) (s : ℝ) {x : E}
    (hx : x ∈ siteHyperplane c e h) :
    ⟪inversionNormal c e h R q s, inversion c R x - c⟫ = 1 ↔ dist q x ^ 2 = s := by
  have hxc : dist x c ^ 2 ≠ 0 :=
    pow_ne_zero 2 (dist_ne_zero.2 (ne_of_mem_siteHyperplane hh hx))
  rw [← sub_eq_zero, inner_inversionNormal_sub_one hh hR q s hx, div_eq_zero_iff,
    or_iff_left hxc, sub_eq_zero, eq_comm]

/-- A point of `H` is outside the open ball if and only if its image is in the closed half-space
that contains `c`. -/
theorem inner_le_one_iff (hh : h ≠ 0) (hR : R ≠ 0) (q : E) (s : ℝ) {x : E}
    (hx : x ∈ siteHyperplane c e h) :
    ⟪inversionNormal c e h R q s, inversion c R x - c⟫ ≤ 1 ↔ s ≤ dist q x ^ 2 := by
  rw [← not_lt, one_lt_inner_iff hh hR q s hx, not_lt]

/-- A point of `H` is in the closed ball if and only if its image is in the closed half-space that
does not contain `c` in the interior. -/
theorem one_le_inner_iff (hh : h ≠ 0) (hR : R ≠ 0) (q : E) (s : ℝ) {x : E}
    (hx : x ∈ siteHyperplane c e h) :
    1 ≤ ⟪inversionNormal c e h R q s, inversion c R x - c⟫ ↔ dist q x ^ 2 ≤ s := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, one_lt_inner_iff hh hR q s hx, eq_comm,
    inner_eq_one_iff hh hR q s hx]

/-- **Every hyperplane that does not contain `c`**, in the form `⟪a, y - c⟫ = 1`, belongs to a
sphere with centre in `H` and a real number as squared radius. -/
theorem exists_inversionNormal_eq (he : ‖e‖ = 1) (hh : h ≠ 0) (hR : R ≠ 0) (a : E) :
    ∃ q ∈ siteHyperplane c e h, ∃ s : ℝ, inversionNormal c e h R q s = a := by
  set l : ℝ := 2 * h - R ^ 2 * ⟪e, a⟫ with hl
  set w : E := (2 : ℝ)⁻¹ • (R ^ 2 • a + l • e) with hw
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  refine ⟨c + w, ?_, ‖w‖ ^ 2 - l * h, ?_⟩
  · change ⟪e, c + w - c⟫ = h
    rw [add_sub_cancel_left, hw, inner_smul_right, inner_add_right, inner_smul_right,
      inner_smul_right, hee, hl]
    ring
  · rw [inversionNormal, add_sub_cancel_left, sub_sub_cancel, mul_div_cancel_right₀ _ hh, hw,
      smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hR), one_smul]

/-- Different spheres with centre in `H` belong to different hyperplanes. -/
theorem inversionNormal_injective (he : ‖e‖ = 1) (hh : h ≠ 0) (hR : R ≠ 0) {q q' : E} {s s' : ℝ}
    (hq : q ∈ siteHyperplane c e h) (hq' : q' ∈ siteHyperplane c e h)
    (heq : inversionNormal c e h R q s = inversionNormal c e h R q' s') : q = q' ∧ s = s' := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hq1 : ⟪e, q - c⟫ = h := hq
  have hq2 : ⟪e, q' - c⟫ = h := hq'
  have h1 := smul_right_injective E (inv_ne_zero (pow_ne_zero 2 hR)) heq
  have h2 : (‖q - c‖ ^ 2 - s) / h = (‖q' - c‖ ^ 2 - s') / h := by
    have h3 := congrArg (fun z => ⟪e, z⟫) h1
    simp only [inner_sub_right, inner_smul_right, hee] at h3
    rw [← inner_sub_right, ← inner_sub_right, hq1, hq2] at h3
    linarith
  have h4 : q = q' := by
    simp only [h2] at h1
    exact sub_left_injective (smul_right_injective E (two_ne_zero (α := ℝ)) (sub_left_injective h1))
  refine ⟨h4, ?_⟩
  rw [h4] at h2
  have h5 := (div_left_inj₀ hh).1 h2
  linarith

section Diagrams

variable {ι : Type*} {p : ι → E}

/-- The sites at the least distance from `q`. The point `q` is in the Voronoi cells of these sites
only. -/
def nearestSites (p : ι → E) (q : E) : Set ι := {i | ∀ j, dist q (p i) ≤ dist q (p j)}

/-- The sites at the greatest distance from `q`. -/
def farthestSites (p : ι → E) (q : E) : Set ι := {i | ∀ j, dist q (p j) ≤ dist q (p i)}

/-- **The nearest-site Voronoi diagram from the convex hull** (K. Q. Brown, *Voronoi diagrams from
convex hulls*, 1979): a nonempty set of sites is the set of the nearest sites of a point of `H` if
and only if it is the set of the sites whose images are on a hyperplane that does not contain the
centre `c` of the inversion and has all images and `c` on the same side. -/
theorem nearestSites_iff_exists_supporting (he : ‖e‖ = 1) (hh : h ≠ 0) (hR : R ≠ 0)
    (hp : ∀ i, p i ∈ siteHyperplane c e h) {T : Set ι} (hT : T.Nonempty) :
    (∃ q ∈ siteHyperplane c e h, nearestSites p q = T) ↔
      ∃ a : E, (∀ j, ⟪a, inversion c R (p j) - c⟫ ≤ 1) ∧
        {i | ⟪a, inversion c R (p i) - c⟫ = 1} = T := by
  obtain ⟨i₀, hi₀⟩ := hT
  constructor
  · rintro ⟨q, -, rfl⟩
    refine ⟨inversionNormal c e h R q (dist q (p i₀) ^ 2), fun j => ?_, ?_⟩
    · rw [inner_le_one_iff hh hR _ _ (hp j)]
      exact pow_le_pow_left₀ dist_nonneg (hi₀ j) 2
    · ext i
      rw [Set.mem_ofPred_eq, inner_eq_one_iff hh hR _ _ (hp i),
        sq_eq_sq₀ dist_nonneg dist_nonneg]
      exact ⟨fun hi j => hi.trans_le (hi₀ j), fun hi => le_antisymm (hi i₀) (hi₀ i)⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨q, hq, s, rfl⟩ := exists_inversionNormal_eq (c := c) he hh hR a
    have hi₀' := (inner_eq_one_iff hh hR q s (hp i₀)).1 hi₀
    refine ⟨q, hq, ?_⟩
    ext i
    refine Iff.trans ?_ (inner_eq_one_iff hh hR _ _ (hp i)).symm
    constructor
    · intro hi
      refine le_antisymm ?_ ((inner_le_one_iff hh hR q s (hp i)).1 (ha i))
      rw [← hi₀']
      exact pow_le_pow_left₀ dist_nonneg (hi i₀) 2
    · intro hi j
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [hi]
      exact (inner_le_one_iff hh hR q s (hp j)).1 (ha j)

/-- **The farthest-site Voronoi diagram from the convex hull** (K. Q. Brown, *Voronoi diagrams from
convex hulls*, 1979): a nonempty set of sites is the set of the farthest sites of a point of `H` if
and only if it is the set of the sites whose images are on a hyperplane that separates the images
from the centre `c` of the inversion and does not contain `c`. -/
theorem farthestSites_iff_exists_supporting (he : ‖e‖ = 1) (hh : h ≠ 0) (hR : R ≠ 0)
    (hp : ∀ i, p i ∈ siteHyperplane c e h) {T : Set ι} (hT : T.Nonempty) :
    (∃ q ∈ siteHyperplane c e h, farthestSites p q = T) ↔
      ∃ a : E, (∀ j, 1 ≤ ⟪a, inversion c R (p j) - c⟫) ∧
        {i | ⟪a, inversion c R (p i) - c⟫ = 1} = T := by
  obtain ⟨i₀, hi₀⟩ := hT
  constructor
  · rintro ⟨q, -, rfl⟩
    refine ⟨inversionNormal c e h R q (dist q (p i₀) ^ 2), fun j => ?_, ?_⟩
    · rw [one_le_inner_iff hh hR _ _ (hp j)]
      exact pow_le_pow_left₀ dist_nonneg (hi₀ j) 2
    · ext i
      rw [Set.mem_ofPred_eq, inner_eq_one_iff hh hR _ _ (hp i),
        sq_eq_sq₀ dist_nonneg dist_nonneg]
      exact ⟨fun hi j => (hi₀ j).trans_eq hi.symm, fun hi => le_antisymm (hi₀ i) (hi i₀)⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨q, hq, s, rfl⟩ := exists_inversionNormal_eq (c := c) he hh hR a
    have hi₀' := (inner_eq_one_iff hh hR q s (hp i₀)).1 hi₀
    refine ⟨q, hq, ?_⟩
    ext i
    refine Iff.trans ?_ (inner_eq_one_iff hh hR _ _ (hp i)).symm
    constructor
    · intro hi
      refine le_antisymm ((one_le_inner_iff hh hR q s (hp i)).1 (ha i)) ?_
      rw [← hi₀']
      exact pow_le_pow_left₀ dist_nonneg (hi i₀) 2
    · intro hi j
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [hi]
      exact (one_le_inner_iff hh hR q s (hp j)).1 (ha j)

/-- The points of a convex hull on a supporting hyperplane form an exposed face. -/
theorem isExposed_convexHull_of_inner_le {y : ι → E} (a : E) (b : ℝ) (hab : ∀ j, ⟪a, y j⟫ ≤ b)
    {i₀ : ι} (hi₀ : ⟪a, y i₀⟫ = b) :
    IsExposed ℝ (convexHull ℝ (Set.range y)) {z ∈ convexHull ℝ (Set.range y) | ⟪a, z⟫ = b} := by
  have hconv : ∀ z ∈ convexHull ℝ (Set.range y), ⟪a, z⟫ ≤ b := fun z hz =>
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact hab j)
      (convex_halfSpace_le (innerₛₗ ℝ a).isLinear b) hz
  refine fun _ => ⟨innerSL ℝ a, ?_⟩
  ext z
  refine and_congr_right fun hz => ⟨fun h1 w hw => ?_, fun h1 => ?_⟩
  · change ⟪a, w⟫ ≤ ⟪a, z⟫
    rw [h1]
    exact hconv w hw
  · have h2 : ⟪a, y i₀⟫ ≤ ⟪a, z⟫ := h1 _ (subset_convexHull ℝ _ ⟨i₀, rfl⟩)
    exact le_antisymm (hconv z hz) (hi₀.symm.le.trans h2)

/-- The nearest sites of a point of `H` are the sites whose images are on an exposed face of the
convex hull of the images. -/
theorem isExposed_convexHull_inversion_nearest (hh : h ≠ 0) (hR : R ≠ 0)
    (hp : ∀ i, p i ∈ siteHyperplane c e h) {q : E} (hT : (nearestSites p q).Nonempty) :
    ∃ F, IsExposed ℝ (convexHull ℝ (Set.range fun i => inversion c R (p i))) F ∧
      nearestSites p q = {i | inversion c R (p i) ∈ F} := by
  obtain ⟨i₀, hi₀⟩ := hT
  set a := inversionNormal c e h R q (dist q (p i₀) ^ 2) with ha
  have h1 : ∀ z, ⟪a, z⟫ = ⟪a, z - c⟫ + ⟪a, c⟫ := fun z => by rw [inner_sub_right, sub_add_cancel]
  have h2 : ∀ j, ⟪a, inversion c R (p j)⟫ ≤ 1 + ⟪a, c⟫ := fun j => by
    rw [h1]
    exact (add_le_add_iff_right _).2 ((inner_le_one_iff hh hR _ _ (hp j)).2
      (pow_le_pow_left₀ dist_nonneg (hi₀ j) 2))
  have h3 : ∀ i, ⟪a, inversion c R (p i)⟫ = 1 + ⟪a, c⟫ ↔ dist q (p i) = dist q (p i₀) := fun i => by
    rw [h1, add_left_inj, ha, inner_eq_one_iff hh hR _ _ (hp i), sq_eq_sq₀ dist_nonneg dist_nonneg]
  refine ⟨_, isExposed_convexHull_of_inner_le a _ h2 ((h3 i₀).2 rfl), ?_⟩
  ext i
  constructor
  · exact fun hi => ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, (h3 i).2 (le_antisymm (hi i₀) (hi₀ i))⟩
  · exact fun hi j => ((h3 i).1 hi.2).trans_le (hi₀ j)

/-- The farthest sites of a point of `H` are the sites whose images are on an exposed face of the
convex hull of the images. -/
theorem isExposed_convexHull_inversion_farthest (hh : h ≠ 0) (hR : R ≠ 0)
    (hp : ∀ i, p i ∈ siteHyperplane c e h) {q : E} (hT : (farthestSites p q).Nonempty) :
    ∃ F, IsExposed ℝ (convexHull ℝ (Set.range fun i => inversion c R (p i))) F ∧
      farthestSites p q = {i | inversion c R (p i) ∈ F} := by
  obtain ⟨i₀, hi₀⟩ := hT
  set a := inversionNormal c e h R q (dist q (p i₀) ^ 2) with ha
  have h1 : ∀ z, ⟪-a, z⟫ = -⟪a, z - c⟫ - ⟪a, c⟫ := fun z => by
    rw [inner_neg_left, inner_sub_right]
    ring
  have h2 : ∀ j, ⟪-a, inversion c R (p j)⟫ ≤ -1 - ⟪a, c⟫ := fun j => by
    rw [h1]
    have := (one_le_inner_iff hh hR _ _ (hp j)).2 (pow_le_pow_left₀ dist_nonneg (hi₀ j) 2)
    linarith
  have h3 : ∀ i, ⟪-a, inversion c R (p i)⟫ = -1 - ⟪a, c⟫ ↔
      dist q (p i) = dist q (p i₀) := fun i => by
    rw [h1, sub_left_inj, neg_inj, ha, inner_eq_one_iff hh hR _ _ (hp i),
      sq_eq_sq₀ dist_nonneg dist_nonneg]
  refine ⟨_, isExposed_convexHull_of_inner_le (-a) _ h2 ((h3 i₀).2 rfl), ?_⟩
  ext i
  constructor
  · exact fun hi => ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, (h3 i).2 (le_antisymm (hi₀ i) (hi i₀))⟩
  · exact fun hi j => (hi₀ j).trans_eq ((h3 i).1 hi.2).symm

/-- **Vertices of the diagram and facets of the convex hull**: a nonempty set `T` of sites has
exactly one centre in `H`, that is, a point of `H` at the same distance from all sites of `T`, if
and only if the images of the sites of `T` are on exactly one hyperplane that does not contain `c`.
-/
theorem existsUnique_center_iff_existsUnique_normal (he : ‖e‖ = 1) (hh : h ≠ 0) (hR : R ≠ 0)
    (hp : ∀ i, p i ∈ siteHyperplane c e h) {T : Set ι} (hT : T.Nonempty) :
    (∃! q, q ∈ siteHyperplane c e h ∧ ∀ i ∈ T, ∀ j ∈ T, dist q (p i) = dist q (p j)) ↔
      ∃! a : E, ∀ i ∈ T, ⟪a, inversion c R (p i) - c⟫ = 1 := by
  obtain ⟨i₀, hi₀⟩ := hT
  have key : ∀ q : E, (∀ i ∈ T, ∀ j ∈ T, dist q (p i) = dist q (p j)) →
      ∀ i ∈ T, ⟪inversionNormal c e h R q (dist q (p i₀) ^ 2), inversion c R (p i) - c⟫ = 1 :=
    fun q hq i hi => (inner_eq_one_iff hh hR _ _ (hp i)).2 (by rw [hq i hi i₀ hi₀])
  have key' : ∀ (q : E) (s : ℝ),
      (∀ i ∈ T, ⟪inversionNormal c e h R q s, inversion c R (p i) - c⟫ = 1) →
        (∀ i ∈ T, ∀ j ∈ T, dist q (p i) = dist q (p j)) ∧ s = dist q (p i₀) ^ 2 := by
    intro q s h1
    have h2 : ∀ i ∈ T, dist q (p i) ^ 2 = s := fun i hi =>
      (inner_eq_one_iff hh hR _ _ (hp i)).1 (h1 i hi)
    exact ⟨fun i hi j hj => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((h2 i hi).trans (h2 j hj).symm),
      (h2 i₀ hi₀).symm⟩
  constructor
  · rintro ⟨q, ⟨hq, hqT⟩, huniq⟩
    refine ⟨_, key q hqT, fun a ha => ?_⟩
    obtain ⟨q', hq', s, rfl⟩ := exists_inversionNormal_eq (c := c) he hh hR a
    obtain ⟨h1, rfl⟩ := key' q' s ha
    rw [huniq q' ⟨hq', h1⟩]
  · rintro ⟨a, ha, huniq⟩
    obtain ⟨q, hq, s, rfl⟩ := exists_inversionNormal_eq (c := c) he hh hR a
    refine ⟨q, ⟨hq, (key' q s ha).1⟩, fun q' hq' => ?_⟩
    exact (inversionNormal_injective he hh hR hq'.1 hq (huniq _ (key q' hq'.2))).1

end Diagrams

end TopComb
