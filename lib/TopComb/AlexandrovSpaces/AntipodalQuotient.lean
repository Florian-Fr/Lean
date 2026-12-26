module

public import TopComb.AlexandrovSpaces.Spheres
public import TopComb.Dimension.ManifoldDimension
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient

/-!
# The quotient of a Euclidean space by the symmetry in the origin

Let the group `{1, -1}` act on a real inner product space `E` by `x ↦ -x`. The quotient is an
Alexandrov space of curvature at least `0` if `E` is complete (`isAlexandrov_antipodalQuotient`).

* `coneMap_surjective`, `dist_coneMap_sq`: **the quotient is the metric cone over the projective
  space**. The map that sends the pair of `r ≥ 0` and the line through a unit vector `x` to the
  class of `r • x` is surjective, and the distances are given by the law of cosines
  `d² = r² + s² - 2 r s cos θ`, where `θ` is the distance of the lines in the projective space. By
  `coneMap_eq_iff` two pairs have the same image if and only if they are equal or both have the
  radius `0`.
* `not_isLocallyEuclideanAt_antipodalQuotient`: **if `3 ≤ dim E < ∞`, then the quotient is not a
  topological manifold**: the class of the origin has no neighbourhood homeomorphic to `ℝᵐ`, for any
  `m`.

For `E = ℝ³` this is Exercise 10.2.5 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).
-/

@[expose] public section

open Real Set Filter Metric Module TauCeti TopComb.LengthSpaces MulAction TopComb.Discontinuity
open scoped Topology

namespace TopComb.AlexandrovSpaces

/-! ### The metric of the quotient -/

section Metric

variable {E : Type*} [NormedAddCommGroup E]

instance isIsometricSMul_units_int : IsIsometricSMul ℤˣ E :=
  ⟨fun g => Isometry.of_dist_eq fun x y => by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp⟩

/-- The distance in the quotient by `x ↦ -x`. -/
theorem dist_antipodalQuotient (x y : E) :
    dist (⟦x⟧ : orbitRel.Quotient ℤˣ E) ⟦y⟧ = min ‖x - y‖ ‖x + y‖ := by
  rw [dist_mk_mk_units, dist_eq_norm, dist_eq_norm]
  simp

variable [InnerProductSpace ℝ E]

/-- The quotient of a complete real inner product space by `x ↦ -x` is an Alexandrov space of
curvature at least `0`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
p. 356.) -/
theorem isAlexandrov_antipodalQuotient [CompleteSpace E] :
    letI := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ) (X := E))
    IsAlexandrov 0 (orbitRel.Quotient ℤˣ E) :=
  have : IsAlexandrov 0 E := isAlexandrov_zero_iff.2
    ⟨inferInstance, isCBBSpace_zero_iff.1 inferInstance⟩
  isAlexandrov_quotient_of_finite

/-- The map from pairs of a radius and a line to the quotient of `E` by `x ↦ -x`: the image of `r`
and the line through the unit vector `x` is the class of `r • x`. -/
noncomputable def coneMap (r : ℝ) :
    orbitRel.Quotient ℤˣ (AngSphere E) → orbitRel.Quotient ℤˣ E :=
  Quotient.map (fun x => r • (x : E)) fun x y h => by
    obtain ⟨g, rfl⟩ := h
    exact ⟨g, by rcases Int.units_eq_one_or g with rfl | rfl <;> simp⟩

@[simp] theorem coneMap_mk (r : ℝ) (x : AngSphere E) :
    coneMap r (⟦x⟧ : orbitRel.Quotient ℤˣ (AngSphere E)) = ⟦r • (x : E)⟧ := rfl

/-- Every point of the quotient is the image of a radius `r ≥ 0` and a line. -/
theorem coneMap_surjective [Nontrivial E] (q : orbitRel.Quotient ℤˣ E) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ p : orbitRel.Quotient ℤˣ (AngSphere E), coneMap r p = q := by
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective q
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨w, hw⟩ := exists_ne (0 : E)
    refine ⟨0, le_rfl, ⟦.ofSphere ⟨(‖w‖⁻¹ : ℝ) • w, by simp [norm_smul, hw]⟩⟧, ?_⟩
    rw [coneMap_mk, zero_smul]
  · refine ⟨‖v‖, norm_nonneg v, ⟦.ofSphere ⟨(‖v‖⁻¹ : ℝ) • v, by simp [norm_smul, hv]⟩⟧, ?_⟩
    rw [coneMap_mk, AngSphere.coe_ofSphere, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv),
      one_smul]

/-- **The quotient of `E` by `x ↦ -x` is the metric cone over the projective space**: the distance
of the points with radii `r`, `s` on the rays of the lines `p`, `q` is given by the law of cosines
with the angle `dist p q`. The distance of two lines is at most `π / 2`. (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.2.5.) -/
theorem dist_coneMap_sq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (p q : orbitRel.Quotient ℤˣ (AngSphere E)) :
    dist (coneMap r p) (coneMap s q) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (dist p q) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
  have hi : inner ℝ (x : E) y = cos (dist x y) := by
    rw [AngSphere.dist_eq_arccos, cos_arccos]
    · have := neg_le_of_abs_le (abs_real_inner_le_norm (x : E) y)
      simpa using this
    · have := real_inner_le_norm (x : E) y
      simpa using this
  have h1 : ‖r • (x : E) - s • (y : E)‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (dist x y) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hi]
    simp only [AngSphere.coe_norm, norm_eq_abs, mul_one, sq_abs]; ring
  have h2 : ‖r • (x : E) + s • (y : E)‖ ^ 2 = r ^ 2 + s ^ 2 + 2 * r * s * cos (dist x y) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hi]
    simp only [AngSphere.coe_norm, norm_eq_abs, mul_one, sq_abs]; ring
  have hrs := mul_nonneg hr hs
  rw [coneMap_mk, coneMap_mk, dist_antipodalQuotient, dist_projective]
  rcases le_total (dist x y) (π - dist x y) with h | h
  · have hc : 0 ≤ cos (dist x y) := cos_nonneg_of_mem_Icc
      ⟨by linarith [dist_nonneg (x := x) (y := y), pi_pos], by linarith⟩
    rw [min_eq_left h, min_eq_left (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
      two_ne_zero |>.1 (by rw [h1, h2]; nlinarith [mul_nonneg hrs hc])), h1]
  · have hc : cos (dist x y) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith)
      (by linarith [AngSphere.dist_le_pi x y, pi_pos])
    rw [min_eq_right h, min_eq_right (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
      two_ne_zero |>.1 (by rw [h1, h2]; nlinarith [mul_nonneg hrs (neg_nonneg.2 hc)])), h2,
      cos_pi_sub]
    ring

/-- The distance of two lines is at most `π / 2`. -/
theorem dist_projective_le (p q : orbitRel.Quotient ℤˣ (AngSphere E)) : dist p q ≤ π / 2 := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
  rw [dist_projective]
  rcases le_total (dist x y) (π / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- The identifications in the cone: two pairs of a radius and a line have the same image if and
only if they are equal or both radii are zero. -/
theorem coneMap_eq_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (p q : orbitRel.Quotient ℤˣ (AngSphere E)) :
    coneMap r p = coneMap s q ↔ r = s ∧ (r = 0 ∨ p = q) := by
  constructor
  · intro h
    have h1 := dist_coneMap_sq hr hs p q
    rw [h, dist_self] at h1
    have hrs := mul_nonneg hr hs
    have h2 : 0 ≤ 1 - cos (dist p q) := by linarith [cos_le_one (dist p q)]
    have h3 : (r - s) ^ 2 + 2 * (r * s * (1 - cos (dist p q))) = 0 := by nlinarith
    have h4 := mul_nonneg hrs h2
    have h5 : r = s := by
      have : (r - s) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    subst h5
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => ?_⟩
    have h6 : cos (dist p q) = cos 0 := by
      have : r * r * (1 - cos (dist p q)) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 h0)
      rw [cos_zero]; linarith
    have h7 := injOn_cos ⟨dist_nonneg, (dist_projective_le p q).trans (by linarith [pi_pos])⟩
      ⟨le_rfl, pi_pos.le⟩ h6
    exact forall_eq_of_dist_eq_zero_iff.2 isClosed_orbit_of_finite p q h7
  · rintro ⟨rfl, rfl | rfl⟩
    · obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      rw [coneMap_mk, coneMap_mk, zero_smul, zero_smul]
    · rfl

end Metric

/-! ### The class of the origin -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A Euclidean space of dimension at least three without a point is simply connected. -/
private theorem simplyConnectedSpace_compl_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : 2 < Module.rank ℝ V) : SimplyConnectedSpace ({0}ᶜ : Set V) := by
  have := TauCeti.simplyConnectedSpace_sphere h (0 : V) zero_le_one
  have hc : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  obtain ⟨e⟩ := hc.hequiv_unit'
  exact ((homeomorphUnitSphereProd V).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).trans
      (Homeomorph.prodPUnit _).toHomotopyEquiv)).simplyConnectedSpace

omit [InnerProductSpace ℝ E] in
private theorem mk_eq_mk_iff {x y : E} :
    (⟦x⟧ : orbitRel.Quotient ℤˣ E) = ⟦y⟧ ↔ x = y ∨ x = -y := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := Quotient.exact h
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound ⟨-1, by simp⟩

/-- The projection to the quotient by `x ↦ -x` is a covering map outside the origin. -/
private theorem isCoveringMapOn_mk :
    IsCoveringMapOn (Quotient.mk (orbitRel ℤˣ E)) {(⟦0⟧ : orbitRel.Quotient ℤˣ E)}ᶜ := by
  refine (isQuotientMap_quotient_mk'.isCoveringMapOn_of_smul_disjoint (G := ℤˣ)
    (Quotient.eq (r := orbitRel ℤˣ E)) fun x => ?_).mono ?_
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨univ, univ_mem, fun g _ => smul_zero g⟩
    refine ⟨ball x ‖x‖, ball_mem_nhds x (norm_pos_iff.2 hx), fun g hg => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ _
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hg
    simp only [one_smul, Units.neg_smul, mem_ball, dist_eq_norm] at hy hy'
    have : ‖(2 : ℝ) • x‖ ≤ ‖y - x‖ + ‖-y - x‖ := by
      rw [← norm_neg]
      convert norm_add_le (y - x) (-y - x) using 2
      rw [two_smul]; abel
    rw [norm_smul, norm_two] at this
    linarith
  · intro q hq
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    refine ⟨x, ?_, rfl⟩
    have hx : x ≠ 0 := by rintro rfl; exact hq rfl
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · have h1 : -x = x := by simpa using mem_stabilizer_iff.1 hg
      have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 1 [← h1]; exact neg_add_cancel x
      exact absurd ((smul_eq_zero.1 h2).resolve_left two_ne_zero) hx

/-- Near a point different from the origin the quotient by `x ↦ -x` is locally Euclidean. -/
private theorem isLocallyEuclideanAt_mk [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    IsLocallyEuclideanAt (⟦x⟧ : orbitRel.Quotient ℤˣ E) (finrank ℝ E) := by
  obtain ⟨e, hxe, he⟩ := isCoveringMapOn_mk.isLocalHomeomorphOn x
    (fun h => hx (by simpa using mk_eq_mk_iff.1 h))
  obtain ⟨φ, hφ, ⟨v, rfl⟩, hφe⟩ :=
    (isLocallyEuclideanAt_of_chartedSpace (E := E) x).exists_subset (e.open_source.mem_nhds hxe)
  have hopen : Topology.IsOpenEmbedding (Quotient.mk (orbitRel ℤˣ E) ∘ φ) := by
    rw [he]
    have h1 : Topology.IsOpenEmbedding fun u => (⟨φ u, hφe ⟨u, rfl⟩⟩ : e.source) :=
      .of_comp _ e.open_source.isOpenEmbedding_subtypeVal hφ
    exact e.isOpenEmbedding_restrict.comp h1
  exact ⟨_, hopen, v, rfl⟩

/-- **The quotient of a Euclidean space of dimension at least three by the symmetry `x ↦ -x` is not
a manifold**: the class of the origin has no neighbourhood homeomorphic to `ℝᵐ`, for any `m`. (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.2.5.) -/
theorem not_isLocallyEuclideanAt_antipodalQuotient [FiniteDimensional ℝ E]
    (hE : 3 ≤ finrank ℝ E) (m : ℕ) :
    ¬ IsLocallyEuclideanAt (⟦0⟧ : orbitRel.Quotient ℤˣ E) m := by
  rintro ⟨φ, hφ, v, hv⟩
  -- a chart with the origin at zero
  wlog hv0 : v = 0 generalizing φ v
  · exact this (φ ∘ Homeomorph.addRight v) (hφ.comp (Homeomorph.addRight v).isOpenEmbedding) 0
      (by simp [hv]) rfl
  subst hv0
  have hπ : Continuous (Quotient.mk (orbitRel ℤˣ E)) := continuous_quotient_mk'
  -- a small sphere about the origin
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hφ.isOpen_range.preimage hπ) 0 ⟨0, hv⟩
  have hrank : 1 < Module.rank ℝ E := by rw [← finrank_eq_rank]; exact_mod_cast (by omega)
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).2 (half_pos hr).le
  have hne {y : E} (hy : y ∈ sphere (0 : E) (r / 2)) : y ≠ 0 :=
    ne_of_mem_sphere hy (half_pos hr).ne'
  have hrange (y : sphere (0 : E) (r / 2)) : ∃ u, φ u = ⟦(y : E)⟧ :=
    hsub (sphere_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr)) y.2)
  choose τ hτ using hrange
  have hτc : Continuous τ := by
    rw [hφ.isInducing.continuous_iff, show φ ∘ τ = Quotient.mk (orbitRel ℤˣ E) ∘ (↑) from funext hτ]
    exact hπ.comp continuous_subtype_val
  have hτ0 (y : sphere (0 : E) (r / 2)) : τ y ≠ 0 := fun h => by
    have := hτ y
    rw [h, hv] at this
    exact hne y.2 (by simpa using mk_eq_mk_iff.1 this.symm)
  -- the dimension
  obtain rfl : m = finrank ℝ E :=
    IsLocallyEuclideanAt.eq ⟨φ, hφ, τ ⟨x, hx⟩, hτ ⟨x, hx⟩⟩ (isLocallyEuclideanAt_mk (hne hx))
  -- a lift of the chart without the origin
  have : SimplyConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :=
    simplyConnectedSpace_compl_zero (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega))
  have : LocallyPathConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMapOn_mk.existsUnique_continuousMap_lifts
    (A := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))))
    ⟨fun u => φ u, hφ.continuous.comp continuous_subtype_val⟩ (a₀ := ⟨τ ⟨x, hx⟩, hτ0 _⟩)
    (e₀ := x) (hτ ⟨x, hx⟩).symm fun u h => u.2 (hφ.injective (Eq.trans h hv.symm))
  -- the lift is an odd choice of sign on the sphere
  let h (y : sphere (0 : E) (r / 2)) : E := F ⟨τ y, hτ0 y⟩
  have hh (y : sphere (0 : E) (r / 2)) : h y = y ∨ h y = -y :=
    mk_eq_mk_iff.1 ((congrFun hF ⟨τ y, hτ0 y⟩).trans (hτ y))
  have hc : Continuous fun y : sphere (0 : E) (r / 2) => inner ℝ (h y) (y : E) :=
    (F.continuous.comp (hτc.subtype_mk _)).inner continuous_subtype_val
  have hodd (y : sphere (0 : E) (r / 2)) :
      inner ℝ (h (-y)) ((-y : sphere (0 : E) (r / 2)) : E) = -inner ℝ (h y) (y : E) := by
    have h1 : τ (-y) = τ y := hφ.injective (by
      rw [hτ, hτ]; exact mk_eq_mk_iff.2 (.inr rfl))
    have h2 : h (-y) = h y := congrArg F (Subtype.ext h1)
    rw [h2, coe_neg_sphere, inner_neg_right]
  have hpre : PreconnectedSpace (sphere (0 : E) (r / 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 _)
  obtain ⟨y, hy⟩ : (0 : ℝ) ∈ range fun y : sphere (0 : E) (r / 2) => inner ℝ (h y) (y : E) := by
    rcases le_total (inner ℝ (h ⟨x, hx⟩) x) 0 with h1 | h1
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨⟨x, hx⟩, h1⟩
        ⟨-⟨x, hx⟩, by rw [hodd]; exact neg_nonneg.2 h1⟩
    · exact mem_range_of_exists_le_of_exists_ge hc
        ⟨-⟨x, hx⟩, by rw [hodd]; exact neg_nonpos.2 h1⟩ ⟨⟨x, hx⟩, h1⟩
  have h0 : inner ℝ (y : E) (y : E) ≠ 0 := inner_self_ne_zero.2 (hne y.2)
  rcases hh y with h1 | h1
  · exact h0 (by simpa only [h1] using hy)
  · exact h0 (by simpa only [h1, inner_neg_left, neg_eq_zero] using hy)

/-- The quotient of a Euclidean space of dimension at least three by `x ↦ -x` has no atlas with
values in a finite-dimensional normed space. -/
theorem isEmpty_chartedSpace_antipodalQuotient [FiniteDimensional ℝ E] (hE : 3 ≤ finrank ℝ E)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    IsEmpty (ChartedSpace V (orbitRel.Quotient ℤˣ E)) :=
  ⟨fun _ => not_isLocallyEuclideanAt_antipodalQuotient hE _
    (isLocallyEuclideanAt_of_chartedSpace (E := V) ⟦0⟧)⟩

end Manifold

end TopComb.AlexandrovSpaces
