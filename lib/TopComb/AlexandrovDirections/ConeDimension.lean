module

public import TopComb.AlexandrovCones.ConeBases
public import TopComb.Strainers.Dimension
public import TopComb.AlexandrovVolume.ConeVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hausdorff dimension of cones over Alexandrov spaces

**The `κ`-cone over an Alexandrov space `A` of curvature at least `1` has the dimension
`dim A + 1`** (`dimH_kCone`). For products and cones of metric spaces the Hausdorff dimension needs
not be additive. Here `A` has an open set with a bi-Lipschitz chart in `ℝᵐ`, where `m` is the
dimension of `A`. The part of the Euclidean cone over it with distances between `1` and `2` from the
apex is bi-Lipschitz equivalent to an open set of `ℝᵐ⁺¹`, and all nonempty open sets of the cone
have the same dimension, because the cone is an Alexandrov space. The volumes of balls about the
apex for different `κ` are positive multiples of each other, which gives the general case.

The cone over a pair of points at distance `π` has the dimension `1`
(`IsAntipodalPair.dimH_kCone`).

This is left as an exercise in the proof of Corollary 10.9.6 in D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry* (2001).
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones MeasureTheory Measure
open TopComb.MetricCones.KCone TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.AlexandrovVolume TopComb.Strainers
open scoped Topology ENNReal NNReal

namespace TopComb.AlexandrovDirections

variable {A : Type*} [MetricSpace A] {κ : ℝ}

/-! ### Distances at a positive distance from the apex -/

/-- Points of the Euclidean cone at distances between `1` and `2` from the apex: the square of the
distance is between `(r - s) ^ 2 + θ ^ 2 / 4` and `(r - s) ^ 2 + 4 * θ ^ 2`. -/
theorem sq_dist_mk_mk_mem {r s : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) (hs : s ∈ Ioo (1 : ℝ) 2) {x y : A}
    (h : dist x y ≤ π) : dist (mk 0 r x) (mk 0 s y) ^ 2 ∈
      Icc ((r - s) ^ 2 + dist x y ^ 2 / 4) ((r - s) ^ 2 + 4 * dist x y ^ 2) := by
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hs1, hs2⟩ := hs
  rw [dist_mk_mk_sq (by linarith) (by linarith), angDist_eq_dist h]
  have h2 := cos_le_one_sub_mul_cos_sq (x := dist x y) (by rwa [abs_of_nonneg dist_nonneg])
  have h3 : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_pos, pi_le_four]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (dist x y))
  have h5 := one_sub_sq_div_two_le_cos (x := dist x y)
  have h6 : 1 ≤ r * s := by nlinarith
  have h7 : r * s ≤ 4 := by nlinarith
  have h8 : 0 ≤ 1 - cos (dist x y) := by linarith [cos_le_one (dist x y)]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h6 h8, mul_le_mul_of_nonneg_right h7 h8]

/-! ### Charts -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The dimension of a cone from a chart of the base**: if the Euclidean cone over `A` is an
Alexandrov space and a nonempty open set of `A` is bi-Lipschitz equivalent to an open set of `E`,
then the cone has the dimension `dim E + 1`. -/
theorem dimH_kCone_zero_of_chart [H : IsAlexandrov κ (KCone 0 A)] (hd : ∀ x y : A, dist x y ≤ π)
    {V : Set E} (hV : IsOpen V) (hne : V.Nonempty) {g : E → A} (hg : IsOpen (g '' V)) {K : ℝ}
    (hK : 1 ≤ K) (h1 : ∀ v ∈ V, ∀ w ∈ V, dist (g v) (g w) ≤ K * dist v w)
    (h2 : ∀ v ∈ V, ∀ w ∈ V, dist v w ≤ K * dist (g v) (g w)) :
    dimH (univ : Set (KCone 0 A)) = Module.finrank ℝ E + 1 := by
  let G : ℝ × E → KCone 0 A := fun q => mk 0 q.1 (g q.2)
  let W : Set (ℝ × E) := Ioo (1 : ℝ) 2 ×ˢ V
  have hW : IsOpen W := isOpen_Ioo.prod hV
  have hWne : W.Nonempty := (nonempty_Ioo.2 one_lt_two).prod hne
  have hdim : dimH W = Module.finrank ℝ E + 1 := by
    rw [Real.dimH_of_nonempty_interior (by rwa [hW.interior_eq]), Module.finrank_prod,
      Module.finrank_self, add_comm]
    push_cast
    rfl
  have hK0 : 0 < K := by linarith
  -- the map is Lipschitz
  have hu : ∀ q ∈ W, ∀ q' ∈ W, dist (G q) (G q') ≤ 3 * K * dist q q' := by
    rintro ⟨r, v⟩ ⟨hr, hv⟩ ⟨s, w⟩ ⟨hs, hw⟩
    refine le_of_sq_le_sq ((sq_dist_mk_mk_mem hr hs (hd _ _)).2.trans ?_) (by positivity)
    have e1 : |r - s| ≤ dist (r, v) (s, w) := le_max_left _ _
    have e2 : dist v w ≤ dist (r, v) (s, w) := le_max_right _ _
    set D := dist (r, v) (s, w)
    have hD : 0 ≤ D := dist_nonneg
    have e3 := (h1 v hv w hw).trans (mul_le_mul_of_nonneg_left e2 hK0.le)
    have e4 := pow_le_pow_left₀ dist_nonneg e3 2
    have e5 := pow_le_pow_left₀ (abs_nonneg _) e1 2
    rw [sq_abs] at e5
    have e6 : D ^ 2 ≤ (K * D) ^ 2 := pow_le_pow_left₀ hD (le_mul_of_one_le_left hD hK) 2
    nlinarith
  -- its inverse is Lipschitz
  have hl : ∀ q ∈ W, ∀ q' ∈ W, dist q q' ≤ 2 * K * dist (G q) (G q') := by
    rintro ⟨r, v⟩ ⟨hr, hv⟩ ⟨s, w⟩ ⟨hs, hw⟩
    have h3 := (sq_dist_mk_mk_mem hr hs (hd (g v) (g w))).1
    have h4 := h2 v hv w hw
    change _ ≤ 2 * K * dist (mk 0 r (g v)) (mk 0 s (g w))
    set D := dist (mk 0 r (g v) : KCone 0 A) (mk 0 s (g w))
    have hD : 0 ≤ D := dist_nonneg
    refine max_le ?_ ?_
    · have h5 : |r - s| ≤ D := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (g v) (g w))]) hD
      exact h5.trans (le_mul_of_one_le_left hD (by linarith))
    · have h5 : dist (g v) (g w) ≤ 2 * D :=
        le_of_sq_le_sq (by nlinarith [sq_nonneg (r - s)]) (by positivity)
      calc dist v w ≤ K * dist (g v) (g w) := h4
        _ ≤ K * (2 * D) := mul_le_mul_of_nonneg_left h5 hK0.le
        _ = _ := by ring
  refine le_antisymm ?_ ?_
  · -- the image is open
    have hopen : IsOpen (G '' W) := by
      have h3 := isOpenEmbedding_mk (κ := 0) (X := A)
      have h4 : G '' W = (fun p : {r : ℝ // 0 < r ∧ √0 * r < π} × A => mk 0 p.1 p.2) ''
          ((Subtype.val ⁻¹' Ioo (1 : ℝ) 2) ×ˢ (g '' V)) := by
        ext z
        constructor
        · rintro ⟨⟨r, v⟩, ⟨hr, hv⟩, rfl⟩
          exact ⟨⟨⟨r, by linarith [hr.1], by simp [pi_pos]⟩, g v⟩, ⟨hr, mem_image_of_mem g hv⟩, rfl⟩
        · rintro ⟨⟨r, _⟩, ⟨hr, v, hv, rfl⟩, rfl⟩
          exact ⟨⟨r, v⟩, ⟨hr, hv⟩, rfl⟩
      rw [h4]
      exact h3.isOpenMap _ ((isOpen_Ioo.preimage continuous_subtype_val).prod hg)
    rw [← H.dimH_eq κ hopen (hWne.image G), ← hdim]
    exact (LipschitzOnWith.of_dist_le_mul (K := ⟨3 * K, by positivity⟩) hu).dimH_image_le
  · rw [← hdim]
    exact dimH_le_of_dist_le (K := 2 * K) (by positivity) (mapsTo_univ G W) hl

end Chart

/-! ### Cones over Alexandrov spaces -/

private theorem dist_le_pi [h : IsAlexandrov 1 A] (x y : A) : dist x y ≤ π := by
  simpa using h.dist_le one_pos x y

private theorem dimH_kCone_zero [Nonempty A] [H : IsAlexandrov 1 A] {m : ℕ}
    (hm : dimH (univ : Set A) = m) : dimH (univ : Set (KCone 0 A)) = m + 1 := by
  obtain ⟨p, hp⟩ := exists_isStrainedPoint_of_le (κ := 1) (X := A) (m := m) (by
    have := H.strainerNumber_eq_dimH A 1
    rw [hm] at this
    exact (by exact_mod_cast this.ge))
  obtain ⟨φ, h1, -, h2⟩ := H.exists_chart hm hp univ_mem
  have h3 := biLipschitzOnWith_iff_dist.1 h2
  have := isAlexandrov_kCone (X := A) 0
  -- a common constant
  set K : ℝ := 1 + 50 * m + √m with hK
  have hs := sqrt_nonneg (m : ℝ)
  have hm0 : (0 : ℝ) ≤ 50 * m := by positivity
  have h4 : ∀ x ∈ φ.source, ∀ y ∈ φ.source,
      dist x y ≤ K * dist (φ x) (φ y) ∧ dist (φ x) (φ y) ≤ K * dist x y := fun x hx y hy => by
    obtain ⟨h5, h6⟩ := h3 x hx y hy
    refine ⟨h5.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg),
      h6.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)⟩
    · push_cast; linarith
    · rw [Real.coe_sqrt, NNReal.coe_natCast]; linarith
  have h7 := dimH_kCone_zero_of_chart (κ := 0) (A := A) dist_le_pi φ.open_target
    ⟨φ p, φ.map_source h1⟩ (g := φ.symm)
    (by rw [φ.symm_image_target_eq_source]; exact φ.open_source) (K := K) (by linarith) (fun v hv w hw => ?_) (fun v hv w hw => ?_)
  · rwa [finrank_euclideanSpace_fin] at h7
  all_goals have h8 := h4 _ (φ.map_target hv) _ (φ.map_target hw)
  all_goals rw [φ.right_inv hv, φ.right_inv hw] at h8
  exacts [h8.1, h8.2]

variable (κ) in
/-- The cones over `A` of all curvatures have the same dimension, if they are Alexandrov spaces. -/
private theorem dimH_kCone_eq_iff [H : IsAlexandrov κ (KCone κ A)]
    [H₀ : IsAlexandrov 0 (KCone 0 A)] {n : ℕ} (hn : n ≠ 0) :
    dimH (univ : Set (KCone κ A)) = n ↔ dimH (univ : Set (KCone 0 A)) = n := by
  rw [H.dimH_eq_iff_measure_ball one_pos apex, H₀.dimH_eq_iff_measure_ball one_pos apex,
    KCone.measure_ball_apex (Y := A) κ hn zero_le_one]
  have h4 : 0 < (n : ℝ) * radialVolume κ n 1 :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (radialVolume_pos one_pos)
  have h5 := (ENNReal.ofReal_pos.2 h4).ne'
  have h6 : ENNReal.ofReal (n * radialVolume κ n 1) ≠ ∞ := ENNReal.ofReal_ne_top
  generalize ENNReal.ofReal (n * radialVolume κ n 1) = c at h5 h6 ⊢
  simp [ENNReal.mul_eq_top, h5, h6]

/-- The base of a cone has at most the dimension of the cone. -/
theorem dimH_le_dimH_kCone (hd : ∀ x y : A, dist x y ≤ π) :
    dimH (univ : Set A) ≤ dimH (univ : Set (KCone 0 A)) := by
  refine dimH_le_of_dist_le (K := 2) two_pos (mapsTo_univ (fun x => mk 0 1.5 x) univ)
    fun x _ y _ => ?_
  have h := (sq_dist_mk_mk_mem (r := 1.5) (s := 1.5) (by norm_num) (by norm_num) (hd x y)).1
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith
variable (κ A) in
/-- **The dimension of cones**: the `κ`-cone over a nonempty Alexandrov space `A` of curvature at
least `1` has the Hausdorff dimension `dim A + 1`. The value `∞` is allowed. -/
theorem dimH_kCone [Nonempty A] [H : IsAlexandrov 1 A] :
    dimH (univ : Set (KCone κ A)) = dimH (univ : Set A) + 1 := by
  have h0 := isAlexandrov_kCone (X := A) 0
  have h1 := isAlexandrov_kCone (X := A) κ
  rcases H.exists_dimH_eq A 1 with h | ⟨m, hm⟩
  · -- infinite dimension
    have h2 : dimH (univ : Set (KCone 0 A)) = ⊤ :=
      top_le_iff.1 (h ▸ dimH_le_dimH_kCone (A := A) dist_le_pi)
    rw [h]
    rcases h1.exists_dimH_eq (KCone κ A) κ with h3 | ⟨n, hn⟩
    · rw [h3]; rfl
    rcases eq_or_ne n 0 with rfl | hn0
    · have := h1.subsingleton_of_dimH_eq_zero (by simpa using hn)
      obtain ⟨ρ, h3, h4⟩ := exists_radius κ
      obtain ⟨x⟩ := ‹Nonempty A›
      have h5 := radius_mk (κ := κ) h3.le (h4.trans (by linarith [pi_pos])) x
      rw [Subsingleton.elim (mk κ ρ x) apex, radius_apex] at h5
      exact absurd h5 h3.ne
    · rw [(dimH_kCone_eq_iff κ hn0).1 hn] at h2
      exact absurd h2 (ENNReal.natCast_ne_top n)
  · rw [hm]
    have := (dimH_kCone_eq_iff κ m.succ_ne_zero).2 (by rw [dimH_kCone_zero hm]; push_cast; rfl)
    rw [this]
    push_cast
    rfl

/-- The cone over a pair of points at distance `π` has the dimension `1`. -/
theorem _root_.TopComb.AlexandrovCones.IsAntipodalPair.dimH_kCone (h : IsAntipodalPair A) (κ : ℝ) :
    dimH (univ : Set (KCone κ A)) = 1 := by
  have h0 := h.isAlexandrov_kCone 0
  have h1 := h.isAlexandrov_kCone κ
  obtain ⟨x, y, hxy, hz⟩ := h
  have hd (a b : A) : dist a b ≤ π := by
    rcases hz a with ha | ha <;> rcases hz b with hb | hb <;> rw [ha, hb]
    exacts [by simp [pi_pos.le], hxy.le, by rw [dist_comm, hxy], by simp [pi_pos.le]]
  have : Finite A := Finite.of_finite_univ
    ((Set.toFinite {x, y}).subset fun z _ => hz z)
  have h2 := dimH_kCone_zero_of_chart (κ := 0) hd (E := EuclideanSpace ℝ (Fin 0)) isOpen_univ
    univ_nonempty (g := fun _ => x) (isOpen_discrete _) le_rfl
    (fun v _ w _ => by simp) (fun v _ w _ => by simp [Subsingleton.elim v w])
  simpa using (dimH_kCone_eq_iff (A := A) κ one_ne_zero).2 (by simpa using h2)

/-- A pair of points at distance `π` has the dimension `0`. -/
theorem _root_.TopComb.AlexandrovCones.IsAntipodalPair.dimH_eq_zero (h : IsAntipodalPair A) :
    dimH (univ : Set A) = 0 := by
  obtain ⟨x, y, -, hz⟩ := h
  exact ((Set.toFinite {x, y}).subset fun z _ => hz z).dimH_zero

end TopComb.AlexandrovDirections
