import SphericalRips.RipsLawInitConc
import SphericalRips.RipsJoinSandwich

/-!
# The straight-line motion to the recovered regular simplex

Manuscript, Section `sec:initial` (*Recovery of a regular simplex*, *The deformation*), in the
non-merging law spaces `B'_N`.

Let `R` be the recovery of Lim–Mémoli–Wang (`JoinPlateau.exists_recovery`, `LawRecovery`): for a
law `μ` of diameter at most `ζ_n + ε` with small mean, every vertex of `R μ ∈ Q_d` is `η`-close to
a support point of `μ`. For a balanced law of `B'_N(b)`, `ζ_n ≤ b ≤ ζ_n + ε`, every label is then
compatible with every vertex up to `-1/d - κ`, `κ = (-cos b - 1/d) + η`, so by the cluster
estimate (`exists_vertex_near`) it lies within `δ` of a vertex, `2dκ ≤ δ²`
(`exists_vertex_near_rec`).

* `gmove t P x`: the normalized straight segment `x ↦ (x + t (a - x))/‖…‖` from `x` to the vertex
  `a = nearV x P` of `P` near `x`.
* `moveData`: the family of moved tuples, the input of the balancing-tilt transport of weights
  (`tiltTransport`, module `RipsLawTransport`). The segments stay within the pair bound `-cos b'`
  of a larger level `b'` as soon as `(-cos b + 3δ) ≤ -cos b' (1 - δ)²` (`pairBound_move`); the
  room `b' - b` replaces the manuscript's quadratic estimate (the levels `b, b'` are joined by the
  descent of Proposition `prop:descent`).
* `lawKey_tilt_labelwise`: moving every label by the same map and rebalancing by the tilt only
  sees the key, so the motion descends to `B'_N` (`moveLaw`).
* `endPt`, `endLaw : B'_N(b) → B'_N(ζ_n)`: the end of the motion, a split law on the recovered
  simplex; `endLaw ∘ mono = id` on `B'_N(ζ_n)` (`endLaw_mono`), and the motion is a homotopy in
  `B'_N(b')` from the inclusion to `mono ∘ endLaw` (`moveHomotopy`).
* `hequivCritOfMove`: with a homotopy equivalence `B'_N(b) ≃ B'_N(b')` given by the inclusion
  (Proposition `prop:descent`), the sandwich criterion (`homotopyEquivOfSandwich`) makes
  `B'_N(ζ_n) ↪ B'_N(b)` a homotopy equivalence.
-/

noncomputable section

open Finset Topology Real
open scoped RealInnerProductSpace unitInterval
open TopComb TopComb.CriticalSphere TopComb.Discontinuity TopComb.Rips.Plateau
open SphericalRips.JoinPlateau

namespace SphericalRips.Law

variable {n N : ℕ}

/-! ## Estimates -/

section Est

/-- Chords are shorter than arcs. -/
theorem norm_sub_le_dist_sph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : AngSphere E) : ‖(x : E) - (y : E)‖ ≤ dist x y := by
  have h := AngSphere.chord_le_angle (AngSphere.toSphere x) (AngSphere.toSphere y)
  rw [Subtype.dist_eq, dist_eq_norm] at h
  rw [AngSphere.dist_eq_angle]
  exact h

/-- **The motion estimate.** Moving two unit vectors `x, y` with `⟪x, y⟫ ≥ -α` along straight
segments towards points within `δ`, and normalizing, keeps the pair bound `-α'` when
`α + 3δ ≤ α' (1 - δ)²`. -/
theorem neg_le_inner_move {x y a c : Eu (n + 1)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {α α' δ t : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hax : ‖a - x‖ ≤ δ) (hcy : ‖c - y‖ ≤ δ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hxy : -α ≤ ⟪x, y⟫) (hα' : 0 ≤ α') (hroom : α + 3 * δ ≤ α' * (1 - δ) ^ 2) :
    -α' ≤ ⟪‖x + t • (a - x)‖⁻¹ • (x + t • (a - x)), ‖y + t • (c - y)‖⁻¹ • (y + t • (c - y))⟫ := by
  set u := x + t • (a - x)
  set v := y + t • (c - y)
  have hnu : 1 - δ ≤ ‖u‖ := by
    have h1 := norm_sub_norm_le x (-(t • (a - x)))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht0] at h1
    have : t * ‖a - x‖ ≤ δ := by nlinarith [norm_nonneg (a - x)]
    rw [hx] at h1; linarith
  have hnv : 1 - δ ≤ ‖v‖ := by
    have h1 := norm_sub_norm_le y (-(t • (c - y)))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht0] at h1
    have : t * ‖c - y‖ ≤ δ := by nlinarith [norm_nonneg (c - y)]
    rw [hy] at h1; linarith
  have hinner : -α - 3 * δ ≤ ⟪u, v⟫ := by
    have e : ⟪u, v⟫ = ⟪x, y⟫ + t * ⟪a - x, y⟫ + t * ⟪x, c - y⟫ + t * t * ⟪a - x, c - y⟫ := by
      simp only [u, v, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have b1 : |⟪a - x, y⟫| ≤ δ := by
      refine (abs_real_inner_le_norm _ _).trans ?_; rw [hy, mul_one]; exact hax
    have b2 : |⟪x, c - y⟫| ≤ δ := by
      refine (abs_real_inner_le_norm _ _).trans ?_; rw [hx, one_mul]; exact hcy
    have b3 : |⟪a - x, c - y⟫| ≤ δ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg (a - x), norm_nonneg (c - y)]
    rw [e]
    have := abs_le.mp b1; have := abs_le.mp b2; have := abs_le.mp b3
    have htt : t * t ≤ 1 := by nlinarith
    nlinarith
  have hupos : 0 < ‖u‖ := by linarith
  have hvpos : 0 < ‖v‖ := by linarith
  rw [real_inner_smul_left, real_inner_smul_right]
  by_cases hs : 0 ≤ ⟪u, v⟫
  · have : 0 ≤ ‖u‖⁻¹ * (‖v‖⁻¹ * ⟪u, v⟫) := by positivity
    linarith
  · push Not at hs
    have hprod : (1 - δ) ^ 2 ≤ ‖u‖ * ‖v‖ := by
      have h0 : 0 ≤ 1 - δ := by linarith
      calc (1 - δ) ^ 2 = (1 - δ) * (1 - δ) := sq _
        _ ≤ ‖u‖ * ‖v‖ := mul_le_mul hnu hnv h0 hupos.le
    have hδ2 : 0 < (1 - δ) ^ 2 := by have : 0 < 1 - δ := by linarith
                                     positivity
    have e : ‖u‖⁻¹ * (‖v‖⁻¹ * ⟪u, v⟫) = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    -- `-α' ‖u‖‖v‖ ≤ -α' (1 - δ)² ≤ -α - 3δ ≤ ⟪u, v⟫` is not the right direction; use
    -- `⟪u, v⟫ < 0` and `‖u‖‖v‖ ≥ (1 - δ)²`.
    have h1 : -α' * (‖u‖ * ‖v‖) ≤ -α' * (1 - δ) ^ 2 * ((‖u‖ * ‖v‖) / (1 - δ) ^ 2) := by
      rw [mul_assoc, mul_div_cancel₀ _ hδ2.ne']
    have h2 : ⟪u, v⟫ * ((‖u‖ * ‖v‖) / (1 - δ) ^ 2) ≤ ⟪u, v⟫ := by
      have : 1 ≤ (‖u‖ * ‖v‖) / (1 - δ) ^ 2 := by rw [le_div_iff₀ hδ2]; linarith
      nlinarith
    have h3 : -α' * (1 - δ) ^ 2 ≤ ⟪u, v⟫ := by linarith
    have h4 : 0 ≤ (‖u‖ * ‖v‖) / (1 - δ) ^ 2 := by positivity
    nlinarith

end Est

/-! ## Recovery near the simplex scale -/

section Rec

/-- The properties of the Lim–Mémoli–Wang recovery `R` (`JoinPlateau.exists_recovery`): it fixes
`Q_d`, every vertex of `R μ` is `η`-close to the support of `μ`, and `R` is continuous at `μ`,
for the laws `μ` of diameter at most `ζ_n + ε` and mean of norm at most `ε`. -/
structure LawRecovery (n : ℕ) (R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n)
    (ε η : ℝ) : Prop where
  fix : ∀ P : SimplexSpace n, R P.1.1 = P
  near : ∀ μ, DiamLE μ (TopComb.Rips.simplexAngle n + ε) → ‖sphereMean μ‖ ≤ ε →
    ∀ a ∈ (R μ).1.1.weights.support, ∃ x ∈ μ.weights.support, dist x a < η
  cont : ∀ μ, DiamLE μ (TopComb.Rips.simplexAngle n + ε) → ‖sphereMean μ‖ ≤ ε → ContinuousAt R μ

/-- The recovery of Lim–Mémoli–Wang, for every `η > 0` and every bound `t₀ > 0` on `ε`. -/
theorem exists_lawRecovery (hn : 1 ≤ n) {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 < t₀) :
    ∃ ε ∈ Set.Ioc 0 t₀, ∃ R, LawRecovery n R ε η := by
  obtain ⟨ε, hε, R, hfix, h⟩ := exists_recovery hn hη ht₀
  exact ⟨ε, hε, R, hfix, fun μ h1 h2 => (h μ h1 h2).1, fun μ h1 h2 => (h μ h1 h2).2⟩

variable {R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n} {εR η : ℝ}

/-- The hypotheses on a level `b` near `ζ_n` for the recovery. -/
structure NearLevel (n : ℕ) (εR : ℝ) (b : ℝ) : Prop where
  ge : zeta n ≤ b
  le : b ≤ zeta n + εR
  le_pi : b ≤ π

theorem NearLevel.diamLE {b : ℝ} (hb : NearLevel n εR b) {C : Finset (Eu (n + 1)) → Prop}
    (z : BalLab (n + 1) N (-cos b) C) : DiamLE (lawOf z) (TopComb.Rips.simplexAngle n + εR) :=
  fun _ ha _ ha' => (dist_le_of_mem_support_lawOf ((zeta_nonneg n).trans hb.ge) hb.le_pi ha
    ha').trans hb.le

theorem NearLevel.one_div_le {b : ℝ} (hb : NearLevel n εR b) : 1 / ((n : ℝ) + 1) ≤ -cos b := by
  rw [← neg_cos_zeta]
  exact neg_cos_le_of_le (zeta_nonneg n) hb.ge hb.le_pi

/-- The recovered simplex of a point of `E_N(b)`. -/
def recSimplex (R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n)
    {α : ℝ} {C : Finset (Eu (n + 1)) → Prop} (z : BalLab (n + 1) N α C) : SimplexSpace n :=
  R (lawOf z)

theorem continuous_recSimplex (hR : LawRecovery n R εR η) {b : ℝ} (hb : NearLevel n εR b)
    (hε : 0 ≤ εR) {C : Finset (Eu (n + 1)) → Prop} :
    Continuous (recSimplex (N := N) R : BalLab (n + 1) N (-cos b) C → SimplexSpace n) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h := hR.cont (lawOf z) (hb.diamLE z) (by rw [sphereMean_lawOf, norm_zero]; exact hε)
  exact h.comp continuous_lawOf.continuousAt

/-- **Every label is near a vertex of the recovered simplex.** -/
theorem exists_vertex_near_rec (hR : LawRecovery n R εR η) (hη : 0 ≤ η) {b : ℝ}
    (hb : NearLevel n εR b) (hε : 0 ≤ εR) {C : Finset (Eu (n + 1)) → Prop}
    (z : BalLab (n + 1) N (-cos b) C) (j : Fin N) :
    ∃ v ∈ (recSimplex R z).1.1.weights.support, ‖z.1.1 j - (v : Eu (n + 1))‖ ^ 2 ≤
      2 * ((n : ℝ) + 1) * ((-cos b - 1 / ((n : ℝ) + 1)) + η) := by
  have hα := hb.one_div_le
  have hα0 : 0 ≤ -cos b := le_trans (by positivity) hα
  refine exists_vertex_near (isRegularSphereSimplex_support _) (z.2.1.1 j)
    (by linarith) fun v hv => ?_
  obtain ⟨s, hs, hsv⟩ := hR.near (lawOf z) (hb.diamLE z)
    (by rw [sphereMean_lawOf, norm_zero]; exact hε) v hv
  have h1 := neg_le_inner_of_mem_support hα0 hs j
  have h2 : ⟪z.1.1 j, (v : Eu (n + 1))⟫ = ⟪z.1.1 j, (s : Eu (n + 1))⟫ +
      ⟪z.1.1 j, (v : Eu (n + 1)) - (s : Eu (n + 1))⟫ := by
    rw [inner_sub_right]; ring
  have h3 : |⟪z.1.1 j, (v : Eu (n + 1)) - (s : Eu (n + 1))⟫| ≤ η := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [z.2.1.1 j, one_mul, norm_sub_rev]
    exact (norm_sub_le_dist_sph s v).trans hsv.le
  have := (abs_le.mp h3).1
  have e : -1 / ((n : ℝ) + 1) - (-cos b - 1 / ((n : ℝ) + 1) + η) = -(-cos b) - η := by ring
  rw [e, h2]; linarith

end Rec

/-! ## The moved tuples -/

section Move

/-- The normalized straight segment from `x` towards the vertex of `P` near `x`. -/
def gmove (n : ℕ) (t : ℝ) (P : SimplexSpace n) (x : Eu (n + 1)) : Eu (n + 1) :=
  ‖x + t • (nearV n x P - x)‖⁻¹ • (x + t • (nearV n x P - x))

theorem gmove_zero (P : SimplexSpace n) {x : Eu (n + 1)} (hx : ‖x‖ = 1) : gmove n 0 P x = x := by
  simp [gmove, hx]

theorem gmove_of_vertex (t : ℝ) (P : SimplexSpace n) {v : AngSphere (SphereAmbient n)}
    (hv : v ∈ P.1.1.weights.support) : gmove n t P (v : Eu (n + 1)) = v := by
  rw [gmove, nearV_eq hv (by simp), sub_self, smul_zero, add_zero, AngSphere.coe_norm, inv_one,
    one_smul]

theorem gmove_one (P : SimplexSpace n) {v : AngSphere (SphereAmbient n)}
    (hv : v ∈ P.1.1.weights.support) {x : Eu (n + 1)} (hx : ‖x - (v : Eu (n + 1))‖ ≤ 1 / 3) :
    gmove n 1 P x = v := by
  rw [gmove, nearV_eq hv hx, one_smul, add_sub_cancel, AngSphere.coe_norm, inv_one, one_smul]

variable {R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n} {εR η : ℝ}

/-- The parameters of the motion from level `b` into level `b'`. -/
structure MoveParams (n : ℕ) (R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n)
    (εR η b b' δ : ℝ) : Prop where
  hrec : LawRecovery n R εR η
  η_nonneg : 0 ≤ η
  εR_nonneg : 0 ≤ εR
  near : NearLevel n εR b
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ 1 / 3
  κ_le : 2 * ((n : ℝ) + 1) * ((-cos b - 1 / ((n : ℝ) + 1)) + η) ≤ δ ^ 2
  α'_nonneg : 0 ≤ -cos b'
  room : -cos b + 3 * δ ≤ -cos b' * (1 - δ) ^ 2
  band' : BandParam (n + 1) (-cos b')

variable {b b' δ : ℝ}

theorem MoveParams.exists_vertex (hM : MoveParams n R εR η b b' δ)
    (z : BalLab (n + 1) N (-cos b) fun _ => True) (j : Fin N) :
    ∃ v ∈ (recSimplex R z).1.1.weights.support, ‖z.1.1 j - (v : Eu (n + 1))‖ ≤ δ := by
  obtain ⟨v, hv, hd⟩ := exists_vertex_near_rec hM.hrec hM.η_nonneg hM.near hM.εR_nonneg z j
  refine ⟨v, hv, ?_⟩
  have := hd.trans hM.κ_le
  nlinarith [norm_nonneg (z.1.1 j - (v : Eu (n + 1))), hM.δ_nonneg]

theorem MoveParams.norm_near_sub (hM : MoveParams n R εR η b b' δ)
    (z : BalLab (n + 1) N (-cos b) fun _ => True) (j : Fin N) :
    ‖nearV n (z.1.1 j) (recSimplex R z) - z.1.1 j‖ ≤ δ := by
  obtain ⟨v, hv, hd⟩ := hM.exists_vertex z j
  rw [nearV_eq hv (hd.trans hM.δ_le), norm_sub_rev]; exact hd

/-- The moved tuple. -/
def moveTup (R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n)
    (q : I × BalLab (n + 1) N (-cos b) fun _ => True) : Fin N → Eu (n + 1) :=
  fun j => gmove n q.1 (recSimplex R q.2) (q.2.1.1 j)

theorem MoveParams.ne_zero (hM : MoveParams n R εR η b b' δ)
    (q : I × BalLab (n + 1) N (-cos b) fun _ => True) (j : Fin N) :
    q.2.1.1 j + (q.1 : ℝ) • (nearV n (q.2.1.1 j) (recSimplex R q.2) - q.2.1.1 j) ≠ 0 := by
  intro h0
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_neg, norm_smul, Real.norm_of_nonneg q.1.2.1, q.2.2.1.1 j] at h1
  have h2 := hM.norm_near_sub q.2 j
  have h3 : (q.1 : ℝ) * ‖nearV n (q.2.1.1 j) (recSimplex R q.2) - q.2.1.1 j‖ ≤ δ := by
    nlinarith [q.1.2.2, norm_nonneg (nearV n (q.2.1.1 j) (recSimplex R q.2) - q.2.1.1 j)]
  linarith [hM.δ_le]

theorem MoveParams.continuous_moveTup (hM : MoveParams n R εR η b b' δ) :
    Continuous (moveTup (N := N) (b := b) R) := by
  refine continuous_pi fun j => ?_
  show Continuous fun q : I × BalLab (n + 1) N (-cos b) (fun _ => True) =>
    ‖q.2.1.1 j + (q.1 : ℝ) • (nearV n (q.2.1.1 j) (recSimplex R q.2) - q.2.1.1 j)‖⁻¹ •
      (q.2.1.1 j + (q.1 : ℝ) • (nearV n (q.2.1.1 j) (recSimplex R q.2) - q.2.1.1 j))
  have hx : Continuous fun q : I × BalLab (n + 1) N (-cos b) (fun _ => True) => q.2.1.1 j :=
    (continuous_apply j).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hP : Continuous fun q : I × BalLab (n + 1) N (-cos b) (fun _ => True) =>
      recSimplex R q.2 :=
    (continuous_recSimplex hM.hrec hM.near hM.εR_nonneg).comp continuous_snd
  have hu : Continuous fun q : I × BalLab (n + 1) N (-cos b) (fun _ => True) =>
      q.2.1.1 j + (q.1 : ℝ) • (nearV n (q.2.1.1 j) (recSimplex R q.2) - q.2.1.1 j) :=
    hx.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_nearV hx hP).sub hx))
  exact (hu.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hM.ne_zero q j)).smul hu

theorem MoveParams.moveTup_mem (hM : MoveParams n R εR η b b' δ)
    (q : I × BalLab (n + 1) N (-cos b) fun _ => True) :
    moveTup R q ∈ bandTup (n + 1) (Fin N) (-cos b') := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · simp only [moveTup, gmove]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hM.ne_zero q j))]
  · have hδ1 : δ < 1 := by linarith [hM.δ_le]
    have h := neg_le_inner_move (q.2.2.1.1 i) (q.2.2.1.1 j) hM.δ_nonneg hδ1
      (hM.norm_near_sub q.2 i) (hM.norm_near_sub q.2 j) q.1.2.1 q.1.2.2 (q.2.2.1.2 i j hij)
      hM.α'_nonneg hM.room
    simpa [moveTup, gmove, neg_neg] using h

/-- **The motion data** for the tilt transport of weights. -/
def moveData (hM : MoveParams n R εR η b b' δ) :
    TransportData (n + 1) N (-cos b) (-cos b') (fun _ => True) I where
  γ := ⟨moveTup R, hM.continuous_moveTup⟩
  t₀ := 0
  base z := funext fun j => gmove_zero _ (z.2.1.1 j)
  band q := hM.moveTup_mem q
  cond _ := trivial

end Move

/-! ## Keys of the motion -/

section Keys

variable {m : ℕ}

theorem sum_tiltVec_smul (x : Fin N → Eu m) (q : Fin N → ℝ) (w : Eu m) :
    ∑ i, tiltVec x q w i • x i = (tiltZ x q w)⁻¹ • ∑ i, (q i * exp ⟪w, x i⟫) • x i := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tiltVec, smul_smul, div_eq_inv_mul]

/-- **Moving labels by a common map and rebalancing sees only the key.** -/
theorem lawKey_tilt_labelwise {z z' : (Fin N → Eu m) × (Fin N → ℝ)} (hzz : lawKey z = lawKey z')
    (g : Eu m → Eu m) (ht : IsTiltable (g ∘ z.1) z.2) (ht' : IsTiltable (g ∘ z'.1) z'.2) :
    lawKey (g ∘ z.1, balTilt (g ∘ z.1) z.2) = lawKey (g ∘ z'.1, balTilt (g ∘ z'.1) z'.2) := by
  set w := balW (g ∘ z.1) z.2
  have hsum : ∀ w₀ : Eu m, ∑ i, (z.2 i * exp ⟪w₀, g (z.1 i)⟫) • g (z.1 i) =
      ∑ i, (z'.2 i * exp ⟪w₀, g (z'.1 i)⟫) • g (z'.1 i) := fun w₀ =>
    sum_eq_of_lawKey_eq hzz (fun a => (a.2 * exp ⟪w₀, g a.1⟫) • g a.1) fun x => by simp
  have hZ : ∀ w₀ : Eu m, tiltZ (g ∘ z.1) z.2 w₀ = tiltZ (g ∘ z'.1) z'.2 w₀ := fun w₀ =>
    sum_eq_of_lawKey_eq hzz (fun a => a.2 * exp ⟪w₀, g a.1⟫) fun x => by simp
  have hw : w = balW (g ∘ z'.1) z'.2 := by
    refine eq_balW ht' ?_
    have h0 := (balW_spec ht).1
    rw [sum_tiltVec_smul] at h0 ⊢
    have hZ0 := tiltZ_pos ht w
    have h1 : ∑ i, (z.2 i * exp ⟪w, (g ∘ z.1) i⟫) • (g ∘ z.1) i = 0 :=
      (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hZ0.ne')
    have h2 : ∑ i, (z'.2 i * exp ⟪w, (g ∘ z'.1) i⟫) • (g ∘ z'.1) i = 0 := by
      have := hsum w
      simp only [Function.comp] at h1 ⊢
      rw [← this]; exact h1
    rw [h2, smul_zero]
  let φ : Eu m × ℝ → Eu m × ℝ := fun a => (g a.1, a.2 * exp ⟪w, g a.1⟫ / tiltZ (g ∘ z.1) z.2 w)
  have hφ : ∀ a, (φ a).2 ≠ 0 ↔ a.2 ≠ 0 := by
    intro a
    have := tiltZ_pos ht w
    simp only [φ, ne_eq, div_eq_zero_iff, mul_eq_zero, exp_ne_zero, or_false, this.ne',
      or_false]
  have e1 : (g ∘ z.1, balTilt (g ∘ z.1) z.2) = labelwise φ z := by
    rw [balTilt_of_isTiltable ht]; rfl
  have e2 : (g ∘ z'.1, balTilt (g ∘ z'.1) z'.2) = labelwise φ z' := by
    rw [balTilt_of_isTiltable ht', ← hw]
    simp only [labelwise, φ, hZ w]
    rfl
  rw [e1, e2, lawKey_labelwise_eq φ hφ hzz]

end Keys

/-! ## The motion on `B'_N` -/

section MoveLaw

variable {R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n} {εR η b b' δ : ℝ}

theorem recSimplex_eq_of_lawKey_eq {α : ℝ} {C : Finset (Eu (n + 1)) → Prop}
    {z z' : BalLab (n + 1) N α C} (h : lawKey z.1 = lawKey z'.1) :
    recSimplex R z = recSimplex R z' := by
  unfold recSimplex; rw [lawOf_eq_of_lawKey_eq h]

theorem transport_lawKey_eq (hM : MoveParams n R εR η b b' δ) (t : I)
    {z z' : BalLab (n + 1) N (-cos b) fun _ => True} (h : lawKey z.1 = lawKey z'.1) :
    lawKey (tiltTransport (moveData hM) hM.band' (t, z)).1 =
      lawKey (tiltTransport (moveData hM) hM.band' (t, z')).1 := by
  have ht := (moveData hM).isTiltable hM.band' (t, z)
  have ht' := (moveData hM).isTiltable hM.band' (t, z')
  change lawKey (moveTup R (t, z), balTilt (moveTup R (t, z)) z.1.2) =
    lawKey (moveTup R (t, z'), balTilt (moveTup R (t, z')) z'.1.2)
  have e : moveTup R (t, z') = gmove n t (recSimplex R z) ∘ z'.1.1 := by
    funext j; simp only [moveTup, Function.comp, recSimplex_eq_of_lawKey_eq (R := R) h]
  have e0 : moveTup R (t, z) = gmove n t (recSimplex R z) ∘ z.1.1 := rfl
  change IsTiltable (moveTup R (t, z)) z.1.2 at ht
  change IsTiltable (moveTup R (t, z')) z'.1.2 at ht'
  rw [e0] at ht ⊢
  rw [e] at ht' ⊢
  exact lawKey_tilt_labelwise h _ ht ht'

/-- **The motion on `B'_N(b)`**, with values in `B'_N(b')`. -/
def moveLaw (hM : MoveParams n R εR η b b' δ) :
    C(I × BLaw (n + 1) N (-cos b) (fun _ => True), BLaw (n + 1) N (-cos b') fun _ => True) :=
  ⟨fun q => Quotient.liftOn q.2 (fun z => BLaw.mk (tiltTransport (moveData hM) hM.band' (q.1, z)))
    fun _ _ h => BLaw.mk_eq_mk_iff.mpr (transport_lawKey_eq hM q.1 h),
    BLaw.isQuotientMap_mk.continuous_lift_prod_right
      (BLaw.continuous_mk.comp (tiltTransport (moveData hM) hM.band').continuous)⟩

theorem moveLaw_mk (hM : MoveParams n R εR η b b' δ) (t : I)
    (z : BalLab (n + 1) N (-cos b) fun _ => True) :
    moveLaw hM (t, BLaw.mk z) = BLaw.mk (tiltTransport (moveData hM) hM.band' (t, z)) := rfl

/-- The moved pair (tuple, rebalanced weights). -/
def movePair (R : FiniteProbability (AngSphere (SphereAmbient n)) → SimplexSpace n)
    (q : I × BalLab (n + 1) N (-cos b) fun _ => True) : (Fin N → Eu (n + 1)) × (Fin N → ℝ) :=
  (moveTup R q, balTilt (moveTup R q) q.2.1.2)

theorem transport_val (hM : MoveParams n R εR η b b' δ)
    (q : I × BalLab (n + 1) N (-cos b) fun _ => True) :
    (tiltTransport (moveData hM) hM.band' q).1 = movePair R q :=
  Prod.ext (transport_fst _ _ q) (transport_snd _ _ q)

/-- The end of the motion lands at the simplex scale. -/
theorem MoveParams.endPt_mem (hM : MoveParams n R εR η b b' δ)
    (z : BalLab (n + 1) N (-cos b) fun _ => True) :
    movePair R ((1 : I), z) ∈ balLab (n + 1) N (-cos (zeta n)) fun _ => True := by
  have hmem := (tiltTransport (moveData hM) hM.band' ((1 : I), z)).2
  rw [transport_val] at hmem
  have hpos : ∀ j, ∃ v ∈ (recSimplex R z).1.1.weights.support,
      moveTup R ((1 : I), z) j = v := by
    intro j
    obtain ⟨v, hv, hd⟩ := hM.exists_vertex z j
    exact ⟨v, hv, gmove_one _ hv (hd.trans hM.δ_le)⟩
  refine ⟨⟨hmem.1.1, fun i j _ => ?_⟩, trivial, hmem.2.2⟩
  obtain ⟨v, hv, hvi⟩ := hpos i
  obtain ⟨w, hw, hwj⟩ := hpos j
  change -(-cos (zeta n)) ≤ ⟪moveTup R ((1 : I), z) i, moveTup R ((1 : I), z) j⟫
  rw [hvi, hwj, neg_neg, cos_zeta]
  by_cases hvw : v = w
  · subst hvw
    rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm]
    have : -1 / ((n : ℝ) + 1) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity)
    linarith
  · rw [inner_vertex_of_regular (isRegularSphereSimplex_support _) hv hw hvw]

theorem continuous_movePair_one (hM : MoveParams n R εR η b b' δ) :
    Continuous fun z : BalLab (n + 1) N (-cos b) (fun _ => True) => movePair R ((1 : I), z) := by
  have e : (fun z : BalLab (n + 1) N (-cos b) (fun _ => True) => movePair R ((1 : I), z)) =
      fun z => (tiltTransport (moveData hM) hM.band' ((1 : I), z)).1 :=
    funext fun z => (transport_val hM _).symm
  rw [e]
  exact continuous_subtype_val.comp ((tiltTransport (moveData hM) hM.band').continuous.comp
    (Continuous.prodMk continuous_const continuous_id))

/-- **The end of the motion** `E_N(b) → E_N(ζ_n)`. -/
def endPt (hM : MoveParams n R εR η b b' δ) :
    C(BalLab (n + 1) N (-cos b) (fun _ => True), CritLab n N) :=
  ⟨fun z => ⟨movePair R ((1 : I), z), hM.endPt_mem z⟩, (continuous_movePair_one hM).subtype_mk _⟩

theorem endPt_lawKey_eq (hM : MoveParams n R εR η b b' δ)
    {z z' : BalLab (n + 1) N (-cos b) fun _ => True} (h : lawKey z.1 = lawKey z'.1) :
    lawKey (endPt hM z).1 = lawKey (endPt hM z').1 := by
  have := transport_lawKey_eq hM 1 h
  rw [transport_val, transport_val] at this
  exact this

/-- **The end of the motion** `B'_N(b) → B'_N(ζ_n)`. -/
def endLaw (hM : MoveParams n R εR η b b' δ) :
    C(BLaw (n + 1) N (-cos b) (fun _ => True), BLaw (n + 1) N (-cos (zeta n)) fun _ => True) :=
  BLaw.lift ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(CritLab n N, _)).comp (endPt hM)) fun _ _ h =>
    BLaw.mk_eq_mk_iff.mpr (endPt_lawKey_eq hM h)

theorem endLaw_mk (hM : MoveParams n R εR η b b' δ)
    (z : BalLab (n + 1) N (-cos b) fun _ => True) :
    endLaw hM (BLaw.mk z) = BLaw.mk (endPt hM z) := rfl

theorem BLaw.mono_comp_mono {m : ℕ} {α α' α'' : ℝ} {C : Finset (Eu m) → Prop} (h : α ≤ α')
    (h' : α' ≤ α'') :
    (BLaw.mono h').comp (BLaw.mono h : C(BLaw m N α C, BLaw m N α' C)) =
      BLaw.mono (h.trans h') := by
  ext q
  induction q using BLaw.ind with
  | h z => rfl

theorem zeta_le_of_near (hM : MoveParams n R εR η b b' δ) : -cos (zeta n) ≤ -cos b :=
  neg_cos_le_of_le (zeta_nonneg n) hM.near.ge hM.near.le_pi

theorem le_b' (hM : MoveParams n R εR η b b' δ) : -cos b ≤ -cos b' := by
  have hδ : 0 ≤ δ := hM.δ_nonneg
  have h1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith [hM.δ_le]
  have h2 := hM.room
  nlinarith [hM.α'_nonneg]

/-- At the start the motion is the level inclusion. -/
theorem moveLaw_zero (hM : MoveParams n R εR η b b' δ)
    (q : BLaw (n + 1) N (-cos b) fun _ => True) :
    moveLaw hM (0, q) = BLaw.mono (le_b' hM) q := by
  induction q using BLaw.ind with
  | h z =>
  rw [moveLaw_mk, BLaw.mono_mk]
  congr 1
  exact transport_base (moveData hM) hM.band' (le_b' hM) z

/-- At the end the motion is the split simplex law, included in level `b'`. -/
theorem moveLaw_one (hM : MoveParams n R εR η b b' δ)
    (q : BLaw (n + 1) N (-cos b) fun _ => True) :
    moveLaw hM (1, q) = BLaw.mono ((zeta_le_of_near hM).trans (le_b' hM)) (endLaw hM q) := by
  induction q using BLaw.ind with
  | h z =>
  rw [moveLaw_mk, endLaw_mk, BLaw.mono_mk]
  refine BLaw.mk_eq_mk_iff.mpr ?_
  rw [transport_val]
  rfl

/-- **The motion as a homotopy** in `B'_N(b')` from the inclusion to `mono ∘ endLaw`. -/
def moveHomotopy (hM : MoveParams n R εR η b b' δ) :
    ContinuousMap.Homotopy (BLaw.mono (C := fun _ => True) (N := N) (le_b' hM))
      ((BLaw.mono ((zeta_le_of_near hM).trans (le_b' hM))).comp (endLaw hM)) where
  toFun := moveLaw hM
  continuous_toFun := (moveLaw hM).continuous
  map_zero_left q := moveLaw_zero hM q
  map_one_left q := moveLaw_one hM q

theorem balLabMono_val {m : ℕ} {α α' : ℝ} {C : Finset (Eu m) → Prop} (h : α ≤ α')
    (z : BalLab m N α C) : (balLabMono h z).1 = z.1 := rfl

/-- **Sandwich, abstract form**: a retraction `g` of `f : J → A` such that the composite with a
homotopy equivalence `i : A → C` is homotopic to `i ∘ f ∘ g` makes `f` a homotopy equivalence. -/
def hequivOfRetract {J A C : Type*} [TopologicalSpace J] [TopologicalSpace A]
    [TopologicalSpace C] (f : C(J, A)) (g : C(A, J)) (i : C(A, C))
    (e : ContinuousMap.HomotopyEquiv A C) (he : e.toFun = i) (hgf : ∀ x, g (f x) = x)
    {k : C(A, C)} (H : ContinuousMap.Homotopy i k) (hk : k = (i.comp f).comp g) :
    ContinuousMap.HomotopyEquiv J A :=
  (homotopyEquivOfSandwich f g i e (by rw [he]) (by
      have : g.comp f = ContinuousMap.id _ := ContinuousMap.ext hgf
      rw [this])
    (by
      rw [← ContinuousMap.comp_assoc, ← hk]
      exact ⟨H.symm⟩)).symm

theorem hequivOfRetract_toFun {J A C : Type*} [TopologicalSpace J] [TopologicalSpace A]
    [TopologicalSpace C] (f : C(J, A)) (g : C(A, J)) (i : C(A, C))
    (e : ContinuousMap.HomotopyEquiv A C) (he : e.toFun = i) (hgf : ∀ x, g (f x) = x)
    {k : C(A, C)} (H : ContinuousMap.Homotopy i k) (hk : k = (i.comp f).comp g) :
    (hequivOfRetract f g i e he hgf H hk).toFun = f := rfl

theorem lawOf_congr {α α' : ℝ} {C C' : Finset (Eu (n + 1)) → Prop} {z : BalLab (n + 1) N α C}
    {z' : BalLab (n + 1) N α' C'} (h : z.1 = z'.1) : lawOf z = lawOf z' := by
  refine FiniteProbability.ext (Finsupp.ext fun a => ?_)
  rw [lawOf_weights_apply, lawOf_weights_apply, h]

/-- **`endLaw` is a retraction**: on `B'_N(ζ_n)` the motion is trivial. -/
theorem endLaw_mono (hM : MoveParams n R εR η b b' δ)
    (q : BLaw (n + 1) N (-cos (zeta n)) fun _ => True) :
    endLaw hM (BLaw.mono (zeta_le_of_near hM) q) = q := by
  induction q using BLaw.ind with
  | h z =>
  rw [BLaw.mono_mk, endLaw_mk]
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = balLabMono (C := fun _ => True) (zeta_le_of_near hM) z :=
    ⟨_, rfl⟩
  rw [← hz₁]
  have hv : z₁.1 = z.1 := by rw [hz₁]; exact balLabMono_val _ z
  refine congrArg BLaw.mk (Subtype.ext ?_)
  have hP : recSimplex R z₁ = critLaw z := by
    have h1 : lawOf z₁ = (critLaw z).1.1 := lawOf_congr hv
    show R (lawOf z₁) = _
    rw [h1]; exact hM.hrec.fix _
  have hγ : moveTup R ((1 : I), z₁) = z.1.1 := by
    funext j
    obtain ⟨v, hv', hvj⟩ := exists_vertex_eq_crit z j
    show gmove n 1 (recSimplex R z₁) (z₁.1.1 j) = z.1.1 j
    rw [hP, hv, ← hvj]
    exact gmove_of_vertex 1 _ hv'
  have ht := (moveData hM).isTiltable hM.band' ((1 : I), z₁)
  change IsTiltable (moveTup R ((1 : I), z₁)) z₁.1.2 at ht
  show (moveTup R ((1 : I), z₁), balTilt (moveTup R ((1 : I), z₁)) z₁.1.2) = z.1
  rw [hγ, hv] at ht ⊢
  rw [balTilt_eq_self ht z.2.2.2]

/-- **Sandwich.** If the inclusion `B'_N(b) ↪ B'_N(b')` is a homotopy equivalence, then so is
`B'_N(ζ_n) ↪ B'_N(b)`, with homotopy inverse the end of the motion. -/
def hequivCritOfMove (hM : MoveParams n R εR η b b' δ)
    (e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos b) fun _ => True)
      (BLaw (n + 1) N (-cos b') fun _ => True))
    (he : e.toFun = BLaw.mono (le_b' hM)) :
    ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos (zeta n)) fun _ => True)
      (BLaw (n + 1) N (-cos b) fun _ => True) :=
  hequivOfRetract (BLaw.mono (zeta_le_of_near hM)) (endLaw hM) (BLaw.mono (le_b' hM)) e he
    (endLaw_mono hM) (moveHomotopy hM) (ContinuousMap.ext fun q =>
      (DFunLike.congr_fun (BLaw.mono_comp_mono (zeta_le_of_near hM) (le_b' hM))
        (endLaw hM q)).symm)

theorem hequivCritOfMove_toFun (hM : MoveParams n R εR η b b' δ)
    (e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos b) fun _ => True)
      (BLaw (n + 1) N (-cos b') fun _ => True))
    (he : e.toFun = BLaw.mono (le_b' hM)) :
    (hequivCritOfMove hM e he).toFun = BLaw.mono (zeta_le_of_near hM) := rfl

end MoveLaw

end SphericalRips.Law
