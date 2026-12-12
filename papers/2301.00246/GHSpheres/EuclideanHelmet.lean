module

public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Rips.Critical.Helmet

@[expose] public section

/-! # Distortion of the helmet extension in the Euclidean metric -/

noncomputable section

open Set TopComb TopComb.Examples Metric
open scoped ENNReal

namespace GHSpheres

open TopComb.Rips

variable {k n : ℕ}

theorem chord_le_two (x y : Sphere n) : dist x y ≤ 2 := by
  rw [GeoSphere.chord_eq_two_mul_sin]
  linarith [Real.sin_le_one (Rips.θ x y / 2)]

theorem chord_neg_neg (x y : Sphere n) : dist (-x) (-y) = dist x y := by
  rw [GeoSphere.chord_eq_two_mul_sin, Rips.neg_both, ← GeoSphere.chord_eq_two_mul_sin]

/-- The two chords from a point to opposite endpoints of a diameter form a right triangle. -/
theorem chord_antipodal_sq (x y : Sphere n) : dist x (-y) ^ 2 = 4 - dist x y ^ 2 := by
  rw [GeoSphere.chord_sq_eq, Rips.neg_right, Real.cos_pi_sub, GeoSphere.chord_sq_eq]
  ring

private theorem complementary_difference_of_le {a b u v D : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eus : u ^ 2 = 4 - a ^ 2) (evs : v ^ 2 = 4 - b ^ 2) (he : b - a ≤ D) (hD : D ≤ 2) :
    |u - v| ≤ Real.sqrt (D * (4 - D)) := by
  have hvu : v ≤ u := (sq_le_sq₀ hv hu).mp (by
    rw [eus, evs]
    gcongr)
  rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
  apply Real.le_sqrt_of_sq_le
  calc
    (u-v)^2 ≤ u^2-v^2 := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hvu)]
    _ = (b-a)*(b+a) := by nlinarith
    _ ≤ (b-a)*(4-(b-a)) := by gcongr; linarith
    _ ≤ D*(4-D) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 4-D-(b-a) by linarith)]

private theorem cross_deviation {a b : Sphere k} {c d : Sphere n} {D : ℝ}
    (he : |dist a b - dist c d| ≤ D) (hD : D ≤ 2) :
    |dist a (-b) - dist c (-d)| ≤ Real.sqrt (D * (4 - D)) := by
  rcases le_total (dist a b) (dist c d) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    exact complementary_difference_of_le dist_nonneg h (chord_le_two _ _) dist_nonneg dist_nonneg
      (chord_antipodal_sq a b) (chord_antipodal_sq c d) (by linarith) hD
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    rw [abs_sub_comm]
    exact complementary_difference_of_le dist_nonneg h (chord_le_two _ _) dist_nonneg dist_nonneg
      (chord_antipodal_sq c d) (chord_antipodal_sq a b) he hD

/-- Distortion bound on the original set together with its antipodal image.
The total function `f` is used only through its values on `C`. -/
theorem euclideanHelmetOn_pair {C : Set (Sphere k)} (f : Sphere k → Sphere n)
    {D : ℝ} (h0 : 0 ≤ D) (hD : D ≤ 2)
    (hf : ∀ x ∈ C, ∀ y ∈ C, |dist x y - dist (f x) (f y)| ≤ D)
    {x y : Sphere k} (hx : x ∈ C ∨ -x ∈ C) (hy : y ∈ C ∨ -y ∈ C) :
    |dist x y - dist (helmetOn Neg.neg Neg.neg C f x) (helmetOn Neg.neg Neg.neg C f y)| ≤
      Real.sqrt (D * (4 - D)) := by
  have same : D ≤ Real.sqrt (D * (4 - D)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg h0 (sub_nonneg.mpr hD)])
  by_cases mx : x ∈ C <;> by_cases my : y ∈ C
  · rw [helmetOn_of_mem mx, helmetOn_of_mem my]
    exact (hf x mx y my).trans same
  · rw [helmetOn_of_mem mx, helmetOn_of_notMem my]
    simpa only [neg_neg] using cross_deviation (hf x mx (-y) (hy.resolve_left my)) hD
  · rw [helmetOn_of_notMem mx, helmetOn_of_mem my, dist_comm x y, dist_comm (-(f (-x))) (f y)]
    simpa only [neg_neg] using cross_deviation (hf y my (-x) (hx.resolve_left mx)) hD
  · rw [helmetOn_of_notMem mx, helmetOn_of_notMem my, chord_neg_neg]
    have h := hf (-x) (hx.resolve_left mx) (-y) (hy.resolve_left my)
    rw [chord_neg_neg] at h
    exact h.trans same

/-- Every map between subsets of unit spheres has chordal distortion at most two. -/
theorem mapEDistortion_le_two_of_chords {X : Type*} [PseudoMetricSpace X] (f : X → Sphere n)
    (hX : ∀ x y : X, dist x y ≤ 2) : mapEDistortion f ≤ ENNReal.ofReal 2 := by
  apply mapEDistortion_le_iff.mpr
  intro x y
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr (by
    constructor <;> linarith [hX x y, chord_le_two (f x) (f y),
      dist_nonneg (x := x) (y := y), dist_nonneg (x := f x) (y := f y)]))

theorem mapEDistortion_le_two (f : Sphere k → Sphere n) :
    mapEDistortion f ≤ ENNReal.ofReal 2 := mapEDistortion_le_two_of_chords f chord_le_two

private theorem deviation_le_real_distortion {X : Type*} [PseudoMetricSpace X]
    (f : X → Sphere n) (hX : ∀ x y : X, dist x y ≤ 2) (x y : X) :
    |dist x y - dist (f x) (f y)| ≤ (mapEDistortion f).toReal := by
  have hf := (mapEDistortion_le_two_of_chords f hX).trans_lt ENNReal.ofReal_lt_top
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  simpa only [edist_dist, Real.dist_eq] using edist_dist_le_mapEDistortion f x y

/-- All points in the set or in its antipodal image. -/
def antipodalHull (C : Set (Sphere k)) : Set (Sphere k) := {x | x ∈ C ∨ -x ∈ C}

/-- Negation restricted to the antipodal hull. -/
def hullNeg {C : Set (Sphere k)} (x : antipodalHull C) : antipodalHull C :=
  ⟨-x.val, x.property.elim (fun h => Or.inr (by simpa using h)) Or.inl⟩

/-- Lemma 7.13. A function defined only on an antipodally disjoint subset extends
oddly to that subset and its opposite, with the paper's square-root bound. -/
theorem lemma713 {C : Set (Sphere k)} (hC : ∀ x ∈ C, -x ∉ C) (f : C → Sphere n) :
    ∃ g : antipodalHull C → Sphere n,
      (∀ x : C, g ⟨x.val, Or.inl x.property⟩ = f x) ∧
      (∀ x, g (hullNeg x) = -g x) ∧
      mapEDistortion g ≤ ENNReal.ofReal
        (Real.sqrt ((mapEDistortion f).toReal * (4 - (mapEDistortion f).toReal))) := by
  classical
  let F : Sphere k → Sphere n := fun x =>
    if hx : x ∈ C then f ⟨x, hx⟩ else Classical.choice (sphere_nonempty n)
  have atC (x : Sphere k) (hx : x ∈ C) : F x = f ⟨x, hx⟩ := by simp [F, hx]
  let g : antipodalHull C → Sphere n := fun x => helmetOn Neg.neg Neg.neg C F x.val
  refine ⟨g, fun x => (helmetOn_of_mem x.property).trans (atC x.val x.property), ?_, ?_⟩
  · intro x
    change helmetOn Neg.neg Neg.neg C F (-x.val) = -helmetOn Neg.neg Neg.neg C F x.val
    by_cases hx : x.val ∈ C
    · rw [helmetOn_of_notMem (hC _ hx), helmetOn_of_mem hx, neg_neg]
    · rw [helmetOn_of_mem (x.property.resolve_left hx), helmetOn_of_notMem hx, neg_neg]
  · have hX (x y : C) : dist x y ≤ 2 := chord_le_two x.val y.val
    have upper := mapEDistortion_le_two_of_chords f hX
    have hD := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
    rw [ENNReal.toReal_ofReal (by norm_num)] at hD
    apply mapEDistortion_le_iff.mpr
    intro x y
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    apply euclideanHelmetOn_pair F ENNReal.toReal_nonneg hD _ x.property y.property
    intro a ha b hb
    rw [atC a ha, atC b hb]
    exact deviation_le_real_distortion f hX ⟨a, ha⟩ ⟨b, hb⟩

/-- The global form of the Euclidean helmet bound for the orbit section used in
the Gromov–Hausdorff argument. -/
theorem euclideanOddify_distortion (f : Sphere k → Sphere n) :
    mapEDistortion (oddify Neg.neg Neg.neg f) ≤ ENNReal.ofReal
      (Real.sqrt ((mapEDistortion f).toReal * (4 - (mapEDistortion f).toReal))) := by
  have upper := mapEDistortion_le_two f
  have hD := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  rw [ENNReal.toReal_ofReal (by norm_num)] at hD
  have horbit (x : Sphere k) : x ∈ fundamentalDomain Neg.neg ∨ -x ∈ fundamentalDomain Neg.neg := by
    rw [flip_mem_fundamentalDomain neg_neg (projectiveDoubleCover k).free]
    exact em _
  apply mapEDistortion_le_iff.mpr
  intro x y
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (euclideanHelmetOn_pair f ENNReal.toReal_nonneg hD
    (fun a _ b _ => deviation_le_real_distortion f chord_le_two a b) (horbit x) (horbit y))

end GHSpheres
