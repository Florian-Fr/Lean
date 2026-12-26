module

public import TopComb.AlexandrovRegularPoints.Stability

/-!
# Neighbourhoods of regular points

Let `X` be an Alexandrov space of dimension `n`. For every `ε > 0` there is `δ > 0`, which depends
only on `n` and `ε`, such that every `(n, δ)`-strained point has arbitrarily small open
neighbourhoods at a Lipschitz distance smaller than `ε` from an open subset of `ℝⁿ`
(`exists_forall_isStrained_lipschitzEDist_lt`). The same holds if the space of directions is near
the unit sphere of `ℝⁿ` for the Gromov-Hausdorff distance (`exists_forall_lipschitzEDist_lt`).

A point `p` of `X` is regular if and only if

* it has neighbourhoods at arbitrarily small Lipschitz distances from open subsets of `ℝⁿ`;
* the spaces `(λX, p)` converge to `(ℝⁿ, 0)` for `λ → ∞`;
* the closed balls `(1/r) B(p, r)` converge to the closed unit ball of `ℝⁿ` for `r → 0`

(`IsAlexandrov.isRegularPoint_tfae`). That the first of these conditions implies the second one
holds for all metric spaces (`isTangentCone_of_forall_lipschitzEDist_lt`).

The points whose space of directions is nearer than `ε` to the sphere contain an open dense set
(`IsAlexandrov.dense_interior_setOf_correspondenceEGHDist_lt`).

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorems 10.8.4 and
10.9.16, Corollaries 10.9.17 and 10.9.19, and Remark 10.9.18.
-/

@[expose] public section

open Real Set Metric Filter TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.Discontinuity TopComb.AlexandrovDirections TopComb.MetricConvergence
open TopComb.MetricCones TopComb.MetricCones.KCone TopComb.MetricAngles TopComb.Strainers
open TopComb.TangentCones TopComb.PointedConvergence
open scoped ENNReal NNReal Topology

namespace TopComb.AlexandrovRegularPoints

universe u

/-! ### Neighbourhoods of strained points -/

/-- A bi-Lipschitz chart gives a bound for the Lipschitz distance of its source and its target. -/
theorem lipschitzEDist_source_target_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (φ : OpenPartialHomeomorph X Y) {r : ℝ} (hr : 0 ≤ r) {K : ℝ≥0} (hK : K ≤ exp r)
    (h : BiLipschitzOnWith K K φ φ.source) :
    lipschitzEDist φ.source φ.target ≤ ENNReal.ofReal r := by
  refine lipschitzEDist_le_ofReal hr (e := φ.toHomeomorphSourceTarget) fun x x' => ?_
  have h1 := biLipschitzOnWith_iff_dist.1 h x x.2 x' x'.2
  rw [Subtype.dist_eq, Subtype.dist_eq]
  change dist (φ x) (φ x') ≤ _ ∧ _ ≤ _ * dist (φ x) (φ x')
  exact ⟨h1.2.trans (by gcongr), h1.1.trans (by gcongr)⟩

/-- **Neighbourhoods of strained points, with an explicit bound**: an `(n, δ)`-strained point in an
Alexandrov space of dimension `n` has arbitrarily small open neighbourhoods at a Lipschitz distance
smaller than `ε` from an open subset of `ℝⁿ`, if `24 (n + 1) δ ≤ 1` and `200 (n + 1) ^ 3 δ ≤ ε`
(compare D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.9.16). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_lipschitzEDist_lt_of_isStrained
    {X : Type*} [MetricSpace X] {κ : ℝ} [H : IsAlexandrov κ X] {n : ℕ}
    (hn : dimH (univ : Set X) = n) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : 24 * (n + 1) * δ ≤ 1)
    (hδε : 200 * (n + 1) ^ 3 * δ ≤ ε) {p : X} (hp : IsStrained κ n δ p) {U : Set X}
    (hU : U ∈ 𝓝 p) : ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
      ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ lipschitzEDist V W < ENNReal.ofReal ε := by
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hδε
  obtain ⟨φ, h2, h3, h4⟩ := H.exists_chart_near_one hn hδ hδ1 hp hU
  refine ⟨φ.source, h3, φ.open_source, h2, φ.target, φ.open_target,
    (lipschitzEDist_source_target_le φ (r := ε / 2) (by positivity) ?_ h4).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith [add_one_le_exp (ε / 2)]

/-- **Neighbourhoods of strained points** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 10.9.16): for `n` and `ε > 0` there is `δ > 0` such that every
`(n, δ)`-strained point in an Alexandrov space of dimension `n`, of any lower curvature bound, has
arbitrarily small open neighbourhoods at a Lipschitz distance smaller than `ε` from an open subset
of `ℝⁿ`. -/
theorem exists_forall_isStrained_lipschitzEDist_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] (κ : ℝ) [IsAlexandrov κ X],
      dimH (univ : Set X) = n → ∀ p : X, IsStrained κ n δ p → ∀ U ∈ 𝓝 p,
        ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
          lipschitzEDist V W < ENNReal.ofReal ε := by
  have h1 : (0 : ℝ) < 24 * (n + 1) := by positivity
  have h2 : (0 : ℝ) < 200 * (n + 1) ^ 3 := by positivity
  exact ⟨min (1 / (24 * (n + 1))) (ε / (200 * (n + 1) ^ 3)), by positivity,
    fun X _ κ H hn p hp U hU => H.exists_lipschitzEDist_lt_of_isStrained hn (by positivity)
      ((le_div_iff₀' h1).1 (min_le_left _ _)) ((le_div_iff₀' h2).1 (min_le_right _ _)) hp hU⟩

/-- **Points whose space of directions is near the sphere** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Corollary 10.9.17): for `n` and `ε > 0` there is `δ > 0` such that
every point `p` in an Alexandrov space of dimension `n`, of any lower curvature bound, whose space
of directions has a Gromov-Hausdorff distance smaller than `δ` from the unit sphere of `ℝⁿ`, has
arbitrarily small open neighbourhoods at a Lipschitz distance smaller than `ε` from an open subset
of `ℝⁿ`. -/
theorem exists_forall_lipschitzEDist_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] (κ : ℝ) [IsAlexandrov κ X],
      dimH (univ : Set X) = n → ∀ p : X,
        correspondenceEGHDist (SpaceOfDirections p) (AngSphere (EuclideanSpace ℝ (Fin n))) <
          ENNReal.ofReal δ → ∀ U ∈ 𝓝 p, ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
            ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
              lipschitzEDist V W < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_isStrained_lipschitzEDist_lt.{u} n hε
  refine ⟨δ / 2, by positivity, fun X _ κ H hn p hp => h X κ hn p ?_⟩
  have := H.isStrained_of_correspondenceEGHDist_lt κ (by positivity) hp
  rwa [mul_div_cancel₀ _ two_ne_zero] at this

/-- **Directions at strained points**: for `n` and `ε > 0` there is `δ > 0` such that the space of
directions at every `(n, δ)`-strained point in an Alexandrov space of dimension `n`, of any lower
curvature bound, has a Gromov-Hausdorff distance smaller than `ε` from the unit sphere of `ℝⁿ`. -/
theorem exists_forall_isStrained_correspondenceEGHDist_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] (κ : ℝ) [IsAlexandrov κ X],
      dimH (univ : Set X) = n → ∀ p : X, IsStrained κ n δ p →
        correspondenceEGHDist (SpaceOfDirections p) (AngSphere (EuclideanSpace ℝ (Fin n))) <
          ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_angSphere_lt.{u} n hε
  refine ⟨min (δ / 10) π, by positivity, fun X _ κ H hn p hp => ?_⟩
  have hX : dimH (univ : Set X) ≠ ⊤ := hn ▸ ENNReal.natCast_ne_top n
  rcases subsingleton_or_nontrivial X with hX' | hX'
  · have h1 := (H.isRegularPoint_iff_forall_isStrained κ hn p).2 fun ε _ => by
      obtain rfl : n = 0 := by
        rw [subsingleton_univ.dimH_zero] at hn
        exact_mod_cast hn.symm
      exact isStrained_zero κ ε p
    obtain ⟨g⟩ := h1
    have h4 := g.isApproxIsometry.correspondenceEGHDist_le
    rw [mul_zero, ENNReal.ofReal_zero] at h4
    exact h4.trans_lt (ENNReal.ofReal_pos.2 hε)
  · obtain ⟨ξ, ζ, h1⟩ := (H.isStrained_iff_exists_directions κ (min_le_right _ _)).1 hp
    have h2 := min_le_left (δ / 10) π
    exact h _ (H.isAlexandrov_or_isAntipodalPair_spaceOfDirections κ hX p)
      (dimH_spaceOfDirections_lt κ hn p) ξ ζ (h1.mono (by linarith) (by linarith))

/-! ### From neighbourhoods to the tangent cone -/

/-- If a point `p` of a metric space has neighbourhoods at arbitrarily small Lipschitz distances
from open subsets of a normed space `E`, then the spaces `(λX, p)` converge to `(E, 0)` for
`λ → ∞`. -/
theorem isTangentCone_of_forall_lipschitzEDist_lt {X : Type*} [PseudoMetricSpace X] {p : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ ε > 0, ∃ V ∈ 𝓝 p, ∃ W : Set E, IsOpen W ∧
      lipschitzEDist V W < ENNReal.ofReal ε) : IsTangentCone p (0 : E) := by
  classical
  refine (isTangentCone_normedSpace (0 : E)).of_almost_isometry fun ε hε => ?_
  obtain ⟨V, hV, W, hW, hVW⟩ := h (log (1 + ε)) (log_pos (by linarith))
  obtain ⟨s, hs0, hs, e, he⟩ := lipschitzEDist_lt_iff.1 hVW
  have hK : exp s ≤ 1 + ε := by
    rw [← exp_log (by linarith : 0 < 1 + ε)]
    exact exp_le_exp.2 hs.le
  have hpV := mem_of_mem_nhds hV
  let p' : V := ⟨p, hpV⟩
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (e p').2)
  refine ⟨fun x => if hx : x ∈ V then (e ⟨x, hx⟩ : E) - e p' else 0, min (ρ₁ / 2) (ρ₂ / 2),
    by positivity, by simp [hpV, p'], fun x hx x' hx' => ?_, fun y hy => ?_⟩
  · have hxV : x ∈ V := h1 (lt_of_le_of_lt (mem_closedBall.1 hx)
      ((min_le_left _ _).trans_lt (half_lt_self hρ₁)))
    have hxV' : x' ∈ V := h1 (lt_of_le_of_lt (mem_closedBall.1 hx')
      ((min_le_left _ _).trans_lt (half_lt_self hρ₁)))
    simp only [hxV, hxV', dite_true, dist_sub_right]
    have h3 := he ⟨x, hxV⟩ ⟨x', hxV'⟩
    rw [Subtype.dist_eq, Subtype.dist_eq] at h3
    have h4 : 0 ≤ dist x x' := dist_nonneg
    have h5 : dist x x' ≤ dist x p + dist x' p := dist_triangle_right _ _ _
    set d := dist (e ⟨x, hxV⟩ : E) (e ⟨x', hxV'⟩)
    have h6 : d ≤ (1 + ε) * dist x x' := h3.1.trans (by gcongr)
    have h7 : dist x x' ≤ (1 + ε) * d := h3.2.trans (by gcongr)
    have h8 : ε * dist x x' ≤ ε * (dist x p + dist x' p) := by gcongr
    refine abs_le.2 ⟨?_, by linarith⟩
    nlinarith [mul_nonneg hε.le (mul_nonneg hε.le h4)]
  · have hy' : y + e p' ∈ W := h2 (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      rw [mem_closedBall, dist_zero_right] at hy
      exact hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₂)))
    refine ⟨e.symm ⟨_, hy'⟩, ?_, by simp⟩
    have h3 := (he (e.symm ⟨_, hy'⟩) p').2
    rw [e.apply_symm_apply, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm (y + _),
      add_sub_cancel_right] at h3
    rw [dist_zero_right]
    exact h3.trans (by gcongr)

/-! ### Unit balls of cones -/

/-- If the closed unit balls about the apex of the Euclidean cone over `A` and about `0` in an inner
product space `E` are isometric, then `A` is isometric to the unit sphere of `E` with the angular
metric. The isometry of the balls need not send the apex to `0`. -/
theorem nonempty_isometryEquiv_angSphere_of_closedBall {A : Type*} [MetricSpace A]
    (hA : ∀ x y : A, dist x y ≤ π) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : closedBall (apex : KCone 0 A) 1 ≃ᵢ closedBall (0 : E) 1) :
    Nonempty (A ≃ᵢ AngSphere E) := by
  have hr : ∀ a : A, dist (KCone.mk 0 1 a) apex = 1 := fun a => by
    rw [dist_apex_right, radius_mk zero_le_one (by simp [pi_pos.le])]
  let o : closedBall (apex : KCone 0 A) 1 := ⟨apex, mem_closedBall_self zero_le_one⟩
  let m : A → closedBall (apex : KCone 0 A) 1 := fun a => ⟨KCone.mk 0 1 a, (hr a).le⟩
  have h0 : (g o : E) = 0 := by
    by_contra hne
    have hpos : 0 < ‖(g o : E)‖ := norm_pos_iff.2 hne
    let v : E := -(‖(g o : E)‖⁻¹ • (g o : E))
    have hv : v ∈ closedBall (0 : E) 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
    have h1 : dist (g.symm ⟨v, hv⟩) o ≤ 1 := (g.symm ⟨v, hv⟩).2
    rw [← g.dist_eq, g.apply_symm_apply, Subtype.dist_eq, dist_eq_norm] at h1
    have h2 : v - g o = -((‖(g o : E)‖⁻¹ + 1) • (g o : E)) := by
      simp only [v, add_smul, one_smul]; abel
    change ‖v - g o‖ ≤ 1 at h1
    rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), add_mul,
      inv_mul_cancel₀ hpos.ne'] at h1
    linarith
  have h1 : ∀ z, ‖(g z : E)‖ = dist (z : KCone 0 A) apex := fun z => by
    have h2 : dist (g z) (g o) = dist (z : KCone 0 A) apex := g.dist_eq _ _
    rw [← h2, Subtype.dist_eq, h0, dist_zero_right]
  let F : A → AngSphere E := fun a => AngSphere.ofSphere ⟨g (m a), by
    rw [mem_sphere_zero_iff_norm, h1, hr]⟩
  have hF : ∀ a, (F a : E) = g (m a) := fun a => rfl
  have hiso : Isometry F := .of_dist_eq fun a b => by
    have h2 := AngSphere.chord_sq_eq (F a).toSphere (F b).toSphere
    have h3 := dist_mk_mk_sq (zero_le_one' ℝ) (zero_le_one' ℝ) a b
    rw [angDist_eq_dist (hA a b)] at h3
    have h4 : dist (F a).toSphere (F b).toSphere = dist (KCone.mk 0 1 a) (KCone.mk 0 1 b) :=
      g.dist_eq (m a) (m b)
    rw [h4, h3] at h2
    refine injOn_cos ⟨dist_nonneg, AngSphere.dist_le_pi _ _⟩ ⟨dist_nonneg, hA a b⟩ ?_
    rw [AngSphere.dist_eq_angle]
    simp only [AngSphere.coe_toSphere] at h2
    linarith
  refine ⟨IsometryEquiv.mk (Equiv.ofBijective F ⟨hiso.injective, fun u => ?_⟩) hiso⟩
  obtain ⟨z, hz⟩ := g.surjective ⟨u, by simp⟩
  have h2 : radius (z : KCone 0 A) = 1 := by
    rw [← dist_apex_right, ← h1, hz, u.coe_norm]
  rcases (z : KCone 0 A).eq_apex_or_eq_coapex_or_exists with h3 | h3 | ⟨r, a, h3, h4, h5⟩
  · simp [h3] at h2
  · simp [h3] at h2
  · rw [h5, radius_mk h3.le h4.le] at h2
    refine ⟨a, AngSphere.ext ?_⟩
    rw [hF, show m a = z from Subtype.ext (by rw [h5, h2]), hz]

/-! ### Characterizations of regular points -/

section Alexandrov

variable {X : Type*} [MetricSpace X] {κ : ℝ} {n : ℕ}

variable (κ) in
/-- **Regular points** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 10.8.4 and Corollary 10.9.19). For a point `p` of an Alexandrov space of dimension `n` the
following statements are equivalent:

1. `p` is regular: the space of directions at `p` is isometric to the unit sphere of `ℝⁿ`;
2. for every `ε > 0`, every neighbourhood of `p` contains an open neighbourhood of `p` at a
  Lipschitz distance smaller than `ε` from an open subset of `ℝⁿ`;
3. for every `ε > 0` there is a neighbourhood of `p` at a Lipschitz distance smaller than `ε` from
  an open subset of `ℝⁿ`;
4. the pointed spaces `(λX, p)` converge to `(ℝⁿ, 0)` for `λ → ∞`;
5. the closed unit balls about `p` in the spaces `(1/r) X`, which are the closed balls of radius `r`
  about `p` in `X` with the distances multiplied by `1/r`, converge to the closed unit ball of `ℝⁿ`
  in the Gromov-Hausdorff distance for `r → 0`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isRegularPoint_tfae [H : IsAlexandrov κ X]
    (hn : dimH (univ : Set X) = n) (p : X) : List.TFAE
      [IsRegularPoint n p,
        ∀ ε > 0, ∀ U ∈ 𝓝 p, ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
          ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ lipschitzEDist V W < ENNReal.ofReal ε,
        ∀ ε > 0, ∃ V ∈ 𝓝 p, ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
          lipschitzEDist V W < ENNReal.ofReal ε,
        IsTangentCone p (0 : EuclideanSpace ℝ (Fin n)),
        Tendsto (fun r : ℝ => correspondenceEGHDist (closedBall (toScaled r⁻¹ p) 1)
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) (𝓝[>] 0) (𝓝 0)] := by
  have hX : dimH (univ : Set X) ≠ ⊤ := hn ▸ ENNReal.natCast_ne_top n
  tfae_have 1 → 2 := fun h ε hε U hU => by
    obtain ⟨δ, hδ, h1⟩ := exists_forall_isStrained_lipschitzEDist_lt n hε
    exact h1 X κ hn p ((H.isRegularPoint_iff_forall_isStrained κ hn p).1 h δ hδ) U hU
  tfae_have 2 → 3 := fun h ε hε => by
    obtain ⟨V, -, hV, hp, W, hW⟩ := h ε hε univ univ_mem
    exact ⟨V, hV.mem_nhds hp, W, hW⟩
  tfae_have 3 → 4 := isTangentCone_of_forall_lipschitzEDist_lt
  tfae_have 4 → 5 := fun h => by
    have h1 := h.tendsto_closedBall one_pos
    exact h1.comp tendsto_inv_nhdsGT_zero
  tfae_have 5 → 1 := fun h => by
    have hT := H.isAlexandrov_tangentCone κ hX p
    have := hT.isGeodesicSpace
    have h1 := ((H.isTangentCone_apex κ hX p).tendsto_closedBall one_pos).comp
      tendsto_inv_nhdsGT_zero
    have := H.properSpace_of_dimH_ne_top X κ hX
    have := (H.isTangentCone_apex κ hX p).properSpace
    obtain ⟨g⟩ := nonempty_isometryEquiv_of_tendsto h1 h
    exact nonempty_isometryEquiv_angSphere_of_closedBall dist_spaceOfDirections_le g
  tfae_finish

variable (κ) in
/-- **Neighbourhoods of regular points** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Corollary 10.9.19): a regular point of an Alexandrov space of dimension `n` has
arbitrarily small open neighbourhoods at arbitrarily small Lipschitz distances from open subsets of
`ℝⁿ`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_lipschitzEDist_lt_of_isRegularPoint
    [H : IsAlexandrov κ X] {p : X} (h : IsRegularPoint n p) {ε : ℝ} (hε : 0 < ε) {U : Set X}
    (hU : U ∈ 𝓝 p) : ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
      ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ lipschitzEDist V W < ENNReal.ofReal ε := by
  have h1 := (H.isRegularPoint_tfae κ (h.dimH_eq κ) p).out 1 2
  exact h1.1 h ε hε U hU

variable (κ) in
/-- **Almost regular points contain an open dense set** (compare D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Remark 10.9.18): in an Alexandrov space of dimension `n` the
interior of the set of points whose space of directions has a Gromov-Hausdorff distance smaller
than `ε` from the unit sphere of `ℝⁿ` is dense. It contains all `(n, δ)`-strained points for a
number `δ > 0` that depends only on `n` and `ε`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.dense_interior_setOf_correspondenceEGHDist_lt
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) {ε : ℝ} (hε : 0 < ε) :
    Dense (interior {p : X | correspondenceEGHDist (SpaceOfDirections p)
      (AngSphere (EuclideanSpace ℝ (Fin n))) < ENNReal.ofReal ε}) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_isStrained_correspondenceEGHDist_lt n hε
  obtain ⟨h1, h2⟩ := H.isOpen_and_dense_isStrained hn hδ
  exact h2.mono (interior_maximal (fun p hp => h X κ hn p hp) h1)

end Alexandrov

end TopComb.AlexandrovRegularPoints
