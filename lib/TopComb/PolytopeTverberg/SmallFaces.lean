module

public import TopComb.Polytope.Skeleton
public import TopComb.PolytopeTverberg.GreatCircles
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Tverberg-type theorems for polytopes with small faces

Let `P` be a polytope of dimension `m` with a homeomorphism `h` from the boundary `∂P` to the unit
sphere `S^{m-1}`. The proper faces of `P` have *diameter less than `δ`* if any two points of a
proper face have images under `h` at spherical distance less than `δ` (`HasSmallFaces`). For such
polytopes the dimension in the topological Tverberg theorem can be lowered.

* `exists_disjoint_faces_of_prime`: if `r` is prime, `m ≥ (r - 1) d + 2` and the proper faces have
  diameter less than `π / r`, then for every continuous `f : ∂P → ℝ^d` there are `r` pairwise
  disjoint proper faces of `P` whose images under `f` have a common point (Theorem 3.1 of
  P. Soberón, S. Zerbib, *Improved Tverberg theorems for certain families of polytopes*,
  arXiv:2404.11533).
* `exists_disjoint_faces_of_odd_prime`: for an odd prime `r` it suffices that
  `m ≥ (r - 1) d / 2 + 2`.
* `exists_disjoint_faces_of_le_prime`, `exists_disjoint_faces_of_le_odd_prime`: for every `r ≤ p`,
  where `p` is a prime and the faces have diameter less than `π / p` (Corollary 3.3 of
  arXiv:2404.11533, with the prime `p` in place of an estimate for it, and with the bound `π / p`
  for the diameter in place of `π / r`).
* `exists_disjoint_faces`: for every `r ≥ 1`, if `m ≥ (r - 1) d + 2` and the proper faces have
  diameter less than `π / (2 r - 1)`. By Bertrand's postulate there is a prime `p` with
  `r ≤ p ≤ 2 r - 1`.
* `eventually_exists_disjoint_faces`: for every `ε > 0` and all large `r`, if
  `m ≥ (1 + ε) r d / 2 + 2` and the proper faces have diameter less than `π / ((1 + ε) r)`.

## The proof

By the theorem on great circles there are points `x₁, …, x_r` of `S^{m-1}` with pairwise distance at
least `2 π / r` at which `f ∘ h⁻¹` has the same value. The faces are the minimal faces of the points
`h⁻¹ x_i`. If two of them had a common point `h⁻¹ w`, then the distance of `x_i` and `x_j` would be
less than `π / r + π / r`, by the triangle inequality for `x_i`, `w`, `x_j`. The argument uses only
a map from the sphere onto `∂P` (`exists_disjoint_faces_of_equallySpaced`).

## Conventions

Polytopes are `Convex.IsPolytope`, faces are `Convex.IsFace`, the dimension is `Convex.affineDim`,
and `∂P` is the relative boundary `intrinsicFrontier ℝ P`, which is the union of the proper faces.
Two faces of a polytope are disjoint if and only if they have no common vertex. The map `f` is
needed on the boundary only.
-/

@[expose] public section

open Set Metric Real

namespace TopComb.PolytopeTverberg

open Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The proper faces of `P` have diameter less than `δ` with respect to the map `h` from the sphere
`S^n` to the boundary of `P`: any two points of `S^n` with images in a common proper face of `P`
have spherical distance less than `δ`. -/
def HasSmallFaces {n : ℕ} (P : Set E) (h : Sphere n → E) (δ : ℝ) : Prop :=
  ∀ F, Convex.IsFace P F → F ≠ P → ∀ x y, h x ∈ F → h y ∈ F →
    InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin (n + 1))) y < δ

theorem HasSmallFaces.mono {n : ℕ} {P : Set E} {h : Sphere n → E} {δ δ' : ℝ}
    (hP : HasSmallFaces P h δ) (hδ : δ ≤ δ') : HasSmallFaces P h δ' :=
  fun F hF hne x y hx hy => (hP F hF hne x y hx hy).trans_le hδ

variable [FiniteDimensional ℝ E] {P : Set E}

theorem mem_of_mem_intrinsicFrontier (hP : Convex.IsPolytope P) {x : E}
    (hx : x ∈ intrinsicFrontier ℝ P) : x ∈ P := by
  rw [TopComb.Polytope.intrinsicFrontier_eq_sUnion hP] at hx
  obtain ⟨F, ⟨hF, -, -⟩, hxF⟩ := hx
  exact hF.subset hxF

/-- The minimal face of a point of the relative boundary of a polytope is a proper face. -/
theorem minimalFace_ne_of_mem_intrinsicFrontier (hP : Convex.IsPolytope P) {x : E}
    (hx : x ∈ intrinsicFrontier ℝ P) : Convex.minimalFace P x ≠ P := by
  rw [TopComb.Polytope.intrinsicFrontier_eq_sUnion hP] at hx
  obtain ⟨F, ⟨hF, -, hne⟩, hxF⟩ := hx
  exact fun h => hne (hF.subset.antisymm (h ▸ Convex.minimalFace_subset hF hxF))

/-- If the proper faces of `P` have diameter less than `π / r`, then the minimal faces of the images
of two points of the sphere at distance at least `2 π / r` are disjoint. -/
theorem HasSmallFaces.disjoint_minimalFace {n : ℕ} {h : Sphere n → E} {δ : ℝ}
    (hs : HasSmallFaces P h δ) (hP : Convex.IsPolytope P)
    (hh : range h = intrinsicFrontier ℝ P) {x y : Sphere n}
    (hxy : 2 * δ ≤ InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin (n + 1))) y) :
    Disjoint (Convex.minimalFace P (h x)) (Convex.minimalFace P (h y)) := by
  have hb : ∀ z, h z ∈ intrinsicFrontier ℝ P := fun z => hh ▸ mem_range_self z
  have hmem : ∀ z, h z ∈ P := fun z => mem_of_mem_intrinsicFrontier hP (hb z)
  have hF : ∀ z, Convex.IsFace P (Convex.minimalFace P (h z)) := fun z =>
    Convex.isFace_minimalFace hP (hmem z)
  have hne : ∀ z, Convex.minimalFace P (h z) ≠ P := fun z =>
    minimalFace_ne_of_mem_intrinsicFrontier hP (hb z)
  rw [Set.disjoint_left]
  intro u hux huy
  have hu : u ∈ intrinsicFrontier ℝ P := by
    rw [TopComb.Polytope.intrinsicFrontier_eq_sUnion hP]
    exact ⟨_, ⟨hF x, ⟨u, hux⟩, hne x⟩, hux⟩
  rw [← hh] at hu
  obtain ⟨w, rfl⟩ := hu
  have h1 := hs _ (hF x) (hne x) x w (Convex.mem_minimalFace P _) hux
  have h2 := hs _ (hF y) (hne y) w y huy (Convex.mem_minimalFace P _)
  have h3 := InnerProductGeometry.angle_le_angle_add_angle
    (x : EuclideanSpace ℝ (Fin (n + 1))) w y
  linarith

/-- The step from great circles to faces. Let `h` be a map from `S^n` onto the boundary of the
polytope `P`, and let the proper faces of `P` have diameter less than `π / p`. If `f ∘ h` has the
same value at `p` equally spaced points of a great circle, then for every `r ≤ p` there are `r`
pairwise disjoint proper faces of `P` whose images under `f` have a common point. -/
theorem exists_disjoint_faces_of_equallySpaced {Y : Type*} {n p r : ℕ} (hrp : r ≤ p)
    (hP : Convex.IsPolytope P) {h : Sphere n → E} (hh : range h = intrinsicFrontier ℝ P)
    (hs : HasSmallFaces P h (π / p)) {f : E → Y} {x : Fin p → Sphere n} (hx : IsEquallySpaced x)
    (hfx : ∀ i j, f (h (x i)) = f (h (x j))) (hY : Nonempty Y) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  have hb : ∀ z, h z ∈ intrinsicFrontier ℝ P := fun z => hh ▸ mem_range_self z
  have hmem : ∀ z, h z ∈ P := fun z => mem_of_mem_intrinsicFrontier hP (hb z)
  refine ⟨fun i => Convex.minimalFace P (h (x (Fin.castLE hrp i))), fun i =>
    ⟨Convex.isFace_minimalFace hP (hmem _), minimalFace_ne_of_mem_intrinsicFrontier hP (hb _)⟩,
    fun i j hij => ?_, ?_⟩
  · refine hs.disjoint_minimalFace hP hh ?_
    have := hx.le_angle ((Fin.castLE_injective hrp).ne hij)
    calc 2 * (π / p) = 2 * π / p := by ring
      _ ≤ _ := this
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact hY.elim fun y => ⟨y, fun i => i.elim0⟩
    · exact ⟨f (h (x (Fin.castLE hrp ⟨0, hr⟩))), fun i =>
        ⟨_, Convex.mem_minimalFace P _, hfx _ _⟩⟩

/-! ### Boundaries homeomorphic to a sphere -/

/-- The proper faces of the polytope `P` of dimension `m` have diameter less than `δ` with respect
to a homeomorphism `h : ∂P → S^{m-1}`: any two points of a proper face of `P` have images at
spherical distance less than `δ`. -/
def FaceDiameterLT (P : Set E)
    (h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1)
    (δ : ℝ) : Prop :=
  ∀ F, Convex.IsFace P F → F ≠ P → ∀ x y : intrinsicFrontier ℝ P, (x : E) ∈ F → (y : E) ∈ F →
    InnerProductGeometry.angle (h x : EuclideanSpace ℝ (Fin (Convex.affineDim P))) (h y) < δ

omit [FiniteDimensional ℝ E] in
theorem FaceDiameterLT.mono
    {h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1}
    {δ δ' : ℝ} (hs : FaceDiameterLT P h δ) (hδ : δ ≤ δ') : FaceDiameterLT P h δ' :=
  fun F hF hne x y hx hy => (hs F hF hne x y hx hy).trans_le hδ

/-- The reduction to `exists_disjoint_faces_of_equallySpaced`: it suffices to find equally spaced
points with equal values for every continuous map on a sphere of dimension `dim P - 1`. -/
theorem exists_disjoint_faces_of_forall_sphere {d p r : ℕ} (hrp : r ≤ p)
    (hP : Convex.IsPolytope P) (hdim : 1 ≤ Convex.affineDim P)
    (h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1)
    (hs : FaceDiameterLT P h (π / p))
    (hsphere : ∀ n, n + 1 = Convex.affineDim P → ∀ g : Sphere n → Fin d → ℝ, Continuous g →
      ∃ x : Fin p → Sphere n, IsEquallySpaced x ∧ ∀ i j, g (x i) = g (x j))
    {f : E → Fin d → ℝ} (hf : ContinuousOn f (intrinsicFrontier ℝ P)) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  unfold FaceDiameterLT at hs
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = Convex.affineDim P := ⟨Convex.affineDim P - 1, by omega⟩
  specialize hsphere n hn
  generalize Convex.affineDim P = m at *
  subst hn
  obtain ⟨x, hx, hfx⟩ := hsphere (fun z => f (h.symm z))
    (hf.comp_continuous (continuous_subtype_val.comp h.symm.continuous) fun z => (h.symm z).2)
  refine exists_disjoint_faces_of_equallySpaced (h := fun z => (h.symm z : E)) hrp hP ?_
    (fun F hF hne z w hz hw => ?_) hx hfx inferInstance
  · ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ (h.symm w).2, fun hz => ⟨h ⟨z, hz⟩, by simp⟩⟩
  · simpa using hs F hF hne _ _ hz hw

/-! ### The main theorems -/

/-- **Polytopes with small faces, odd primes.** Let `r` be an odd prime and let `P` be a polytope of
dimension at least `(r - 1) d / 2 + 2` whose proper faces have diameter less than `π / r`. For every
continuous map `f` from the boundary of `P` to `ℝ^d` there are `r` pairwise disjoint proper faces of
`P` whose images under `f` have a common point. This is Theorem 3.1 of arXiv:2404.11533 with about
half of the dimension stated there. -/
theorem exists_disjoint_faces_of_odd_prime {d r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hP : Convex.IsPolytope P) (hm : (r - 1) * d / 2 + 2 ≤ Convex.affineDim P)
    (h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1)
    (hs : FaceDiameterLT P h (π / r))
    {f : E → Fin d → ℝ} (hf : ContinuousOn f (intrinsicFrontier ℝ P)) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i :=
  exists_disjoint_faces_of_forall_sphere le_rfl hP (by omega) h hs
    (fun n hn _ hg => exists_isEquallySpaced_of_odd hr hr2 (by rw [mul_comm d]; omega) hg) hf

/-- **Theorem 3.1 of arXiv:2404.11533.** Let `r` be a prime and let `P` be a polytope of dimension
at least `(r - 1) d + 2` whose proper faces have diameter less than `π / r`. For every continuous
map `f` from the boundary of `P` to `ℝ^d` there are `r` pairwise disjoint proper faces of `P` whose
images under `f` have a common point. -/
theorem exists_disjoint_faces_of_prime {d r : ℕ} (hr : r.Prime)
    (hP : Convex.IsPolytope P) (hm : (r - 1) * d + 2 ≤ Convex.affineDim P)
    (h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1)
    (hs : FaceDiameterLT P h (π / r))
    {f : E → Fin d → ℝ} (hf : ContinuousOn f (intrinsicFrontier ℝ P)) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i :=
  exists_disjoint_faces_of_forall_sphere le_rfl hP (by omega) h hs
    (fun n hn _ hg => exists_isEquallySpaced hr (by rw [mul_comm d]; omega) hg) hf

omit [FiniteDimensional ℝ E] in
/-- The faces of a family indexed by `Fin p` can be restricted to `Fin r` for `r ≤ p`. -/
theorem exists_disjoint_faces_castLE {Y : Type*} {p r : ℕ} (hrp : r ≤ p) {f : E → Y}
    (H : ∃ F : Fin p → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  obtain ⟨F, hF, hd, y, hy⟩ := H
  exact ⟨fun i => F (Fin.castLE hrp i), fun i => hF _,
    fun i j hij => hd _ _ ((Fin.castLE_injective hrp).ne hij), y, fun i => hy _⟩

/-- **Every number of faces, with a prime bound** (Corollary 3.3 of arXiv:2404.11533). Let `p` be a
prime, let `r ≤ p`, and let `P` be a polytope of dimension at least `(p - 1) d + 2` whose proper
faces have diameter less than `π / p`. Every continuous map from the boundary of `P` to `ℝ^d` maps
some `r` pairwise disjoint proper faces of `P` to sets with a common point. The bound for the
diameter depends on the prime `p`, which is the number of points on the great circle; the paper has
`π / r`. -/
theorem exists_disjoint_faces_of_le_prime {d p r : ℕ} (hp : p.Prime) (hrp : r ≤ p)
    (hP : Convex.IsPolytope P) (hm : (p - 1) * d + 2 ≤ Convex.affineDim P)
    (h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1)
    (hs : FaceDiameterLT P h (π / p))
    {f : E → Fin d → ℝ} (hf : ContinuousOn f (intrinsicFrontier ℝ P)) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i :=
  exists_disjoint_faces_castLE hrp (exists_disjoint_faces_of_prime hp hP hm h hs hf)

/-- Every number of faces, with an odd prime `p ≥ r`: dimension at least `(p - 1) d / 2 + 2`
suffices if the proper faces have diameter less than `π / p`. -/
theorem exists_disjoint_faces_of_le_odd_prime {d p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hrp : r ≤ p) (hP : Convex.IsPolytope P) (hm : (p - 1) * d / 2 + 2 ≤ Convex.affineDim P)
    (h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1)
    (hs : FaceDiameterLT P h (π / p))
    {f : E → Fin d → ℝ} (hf : ContinuousOn f (intrinsicFrontier ℝ P)) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i :=
  exists_disjoint_faces_castLE hrp (exists_disjoint_faces_of_odd_prime hp hp2 hP hm h hs hf)

/-- **Every number of faces.** Let `r ≥ 1` and let `P` be a polytope of dimension at least
`(r - 1) d + 2` whose proper faces have diameter less than `π / (2 r - 1)`. Every continuous map
from the boundary of `P` to `ℝ^d` maps some `r` pairwise disjoint proper faces of `P` to sets with a
common point. By Bertrand's postulate there is a prime `p` with `r ≤ p ≤ 2 r - 1` if `r ≥ 2`. -/
theorem exists_disjoint_faces {d r : ℕ} (hr : 1 ≤ r)
    (hP : Convex.IsPolytope P) (hm : (r - 1) * d + 2 ≤ Convex.affineDim P)
    (h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1)
    (hs : FaceDiameterLT P h (π / (2 * r - 1 : ℝ)))
    {f : E → Fin d → ℝ} (hf : ContinuousOn f (intrinsicFrontier ℝ P)) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  rcases hr.eq_or_lt with rfl | hr2
  · obtain ⟨n, hn⟩ : ∃ n, Convex.affineDim P = n + 1 := ⟨Convex.affineDim P - 1, by omega⟩
    obtain ⟨z⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1) := by
      rw [hn]
      exact sphere_nonempty n
    have hz := (h.symm z).2
    have hzP : (h.symm z : E) ∈ P := mem_of_mem_intrinsicFrontier hP hz
    exact ⟨fun _ => Convex.minimalFace P (h.symm z), fun _ => ⟨Convex.isFace_minimalFace hP hzP,
      minimalFace_ne_of_mem_intrinsicFrontier hP hz⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, f (h.symm z),
      fun _ => ⟨_, Convex.mem_minimalFace P _, rfl⟩⟩
  · obtain ⟨p, hp, hrp, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
    have hp2 : p ≠ 2 := by omega
    have hodd : p ≠ 2 * r := fun h => by
      have := (hp.eq_one_or_self_of_dvd 2 ⟨r, h⟩)
      omega
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    refine exists_disjoint_faces_of_le_odd_prime hp hp2 hrp.le hP ?_ h (hs.mono ?_) hf
    · have h1 : (p - 1) * d ≤ 2 * ((r - 1) * d) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right d (by omega)
      omega
    · have h2 : (p : ℝ) + 1 ≤ 2 * r := by exact_mod_cast (by omega : p + 1 ≤ 2 * r)
      exact div_le_div_of_nonneg_left pi_pos.le (by exact_mod_cast hp.pos) (by linarith)

/-- **Large numbers of faces.** For every `ε > 0` and all sufficiently large `r`: if `P` is a
polytope of dimension at least `(1 + ε) r d / 2 + 2` whose proper faces have diameter less than
`π / ((1 + ε) r)`, then every continuous map from the boundary of `P` to `ℝ^d` maps some `r`
pairwise disjoint proper faces of `P` to sets with a common point. The bound for `r` depends on `ε`
only. This is a form of Corollary 3.3 of arXiv:2404.11533 with the prime number theorem as the
source of the prime. -/
theorem eventually_exists_disjoint_faces (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop, ∀ (d : ℕ) (P : Set E), Convex.IsPolytope P →
      (1 + ε) * r * d / 2 + 2 ≤ Convex.affineDim P →
      ∀ h : intrinsicFrontier ℝ P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Convex.affineDim P))) 1,
      FaceDiameterLT P h (π / ((1 + ε) * r)) →
      ∀ f : E → Fin d → ℝ, ContinuousOn f (intrinsicFrontier ℝ P) →
      ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i) ∧ F i ≠ P) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Nat.eventually_exists_prime_mem_Ioc hε),
    Filter.eventually_ge_atTop 2] with r ⟨p, hp, hrp, hpr⟩ hr d P hP hm h hs f hf
  have hrp' : r < p := by exact_mod_cast hrp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine exists_disjoint_faces_of_le_odd_prime hp (by omega) hrp'.le hP ?_ h (hs.mono ?_) hf
  · have h1 : (((p - 1) * d / 2 : ℕ) : ℝ) ≤ (1 + ε) * r * d / 2 := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      gcongr
      refine le_trans ?_ hpr
      exact_mod_cast Nat.sub_le p 1
    have h2 : (((p - 1) * d / 2 + 2 : ℕ) : ℝ) ≤ Convex.affineDim P := by
      rw [Nat.cast_add, Nat.cast_two]
      linarith
    exact_mod_cast h2
  · exact div_le_div_of_nonneg_left pi_pos.le hp0 hpr

end TopComb.PolytopeTverberg
