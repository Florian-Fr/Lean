module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

@[expose] public section

/-!
# Fields of complex lines on a euclidean space

For every point `z` of a finite-dimensional real vector space `E` let `D(z)` be a nonempty set of
nonzero vectors of a complex Hilbert space `W` that lie in one complex line `ℓ(z)`. Let `ℓ(z)`
depend continuously on `z` in the following sense: for `x ∈ E` and `ε > 0` and all `z` near `x`
there are `w ∈ D(x)`, `w' ∈ D(z)` with `|w' - w| ≤ ε |w|`.

Then over every ball there is a continuous map `s` with `0 ≠ s(z) ∈ ℓ(z)`
(`TopComb.exists_lineSection`): `s(z)` is the image of a vector of `ℓ(0)` under the projections to
the lines at the points `z / n, 2 z / n, …, z` for a large `n`. If `dim E ≥ 3` and `ℓ(z)` is the
line of a fixed vector `w₀` for all large `z`, then there is such a map `s` on `E` with
`s(z) = w₀` for all large `z` (`TopComb.exists_lineSection_eq_const`).
-/

noncomputable section

open Set Topology Filter Metric

open scoped InnerProductSpace

namespace TopComb

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The orthogonal projection `v ↦ ⟨w, v⟩ w / |w|²` to the line of `w`. -/
def planeLineProj (w : W) : W →L[ℂ] W :=
  ((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ • (innerSL ℂ w).smulRight w

theorem planeLineProj_apply (w v : W) :
    planeLineProj w v = (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪w, v⟫_ℂ) • w := by
  rw [planeLineProj, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
  rfl

theorem planeLineProj_smul_self {w : W} (hw : w ≠ 0) (ζ : ℂ) : planeLineProj w (ζ • w) = ζ • w := by
  have h : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))
  rw [planeLineProj_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
  congr 1
  rw [mul_comm ζ, ← mul_assoc]
  refine (congrArg (· * ζ) ?_).trans (one_mul ζ)
  push_cast at h ⊢
  exact inv_mul_cancel₀ h

theorem planeLineProj_smul {ζ : ℂ} (hζ : ζ ≠ 0) (w : W) :
    planeLineProj (ζ • w) = planeLineProj w := by
  ext v
  rw [planeLineProj_apply, planeLineProj_apply, smul_smul, inner_smul_left, norm_smul]
  congr 1
  have h1 : ((‖ζ‖ : ℝ) : ℂ) ^ 2 = (starRingEnd ℂ) ζ * ζ := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h2 : (starRingEnd ℂ) ζ ≠ 0 := (map_ne_zero _).2 hζ
  push_cast
  rw [mul_pow, h1]
  field_simp

theorem continuousAt_planeLineProj {w : W} (hw : w ≠ 0) :
    ContinuousAt (planeLineProj : W → W →L[ℂ] W) w := by
  have h : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))
  have h1 : Continuous fun w : W => (innerSL ℂ w).smulRight w :=
    ((ContinuousLinearMap.smulRightL ℂ W W).continuous.comp (innerSL ℂ).continuous).clm_apply
      continuous_id
  have h2 : ContinuousAt (fun w : W => ((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) w :=
    ContinuousAt.inv₀ (by fun_prop) h
  exact h2.smul h1.continuousAt

/-- **Sections of fields of lines**: a field of complex lines on a finite-dimensional space has a
continuous section without zeros over every ball. -/
theorem exists_lineSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : E → Set W} (hne : ∀ z, (D z).Nonempty)
    (h0 : ∀ z, ∀ w ∈ D z, w ≠ 0) (hline : ∀ z, ∀ w ∈ D z, ∀ w' ∈ D z, ∃ ζ : ℂ, w' = ζ • w)
    (hcont : ∀ x, ∀ ε > 0, ∀ᶠ z in 𝓝 x, ∃ w ∈ D x, ∃ w' ∈ D z, ‖w' - w‖ ≤ ε * ‖w‖) (R : ℝ) :
    ∃ s : E → W, ContinuousOn s (closedBall 0 R) ∧
      ∀ z ∈ closedBall (0 : E) R, s z ≠ 0 ∧ ∀ w ∈ D z, ∃ ζ : ℂ, w = ζ • s z := by
  choose d hd using hne
  let Q : E → W →L[ℂ] W := fun z => planeLineProj (d z)
  have hQ : ∀ z, ∀ w ∈ D z, Q z = planeLineProj w := fun z w hw => by
    obtain ⟨ζ, rfl⟩ := hline z _ (hd z) w hw
    exact (planeLineProj_smul (fun h => h0 z _ hw (by rw [h, zero_smul])) _).symm
  have hQc : Continuous Q := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    refine tendsto_def.2 fun N hN => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (continuousAt_planeLineProj (h0 x _ (hd x)) hN)
    have hpos : 0 < ‖d x‖ := norm_pos_iff.2 (h0 x _ (hd x))
    filter_upwards [hcont x (δ / 2 / ‖d x‖) (by positivity)] with z hz
    obtain ⟨w, hw, w', hw', h⟩ := hz
    obtain ⟨ζ, hζ⟩ := hline x _ hw _ (hd x)
    have hζ0 : ζ ≠ 0 := fun h => h0 x _ (hd x) (by rw [hζ, h, zero_smul])
    have h1 : ζ • w' ∈ ball (d x) δ := by
      rw [mem_ball_iff_norm, hζ, ← smul_sub, norm_smul]
      calc ‖ζ‖ * ‖w' - w‖ ≤ ‖ζ‖ * (δ / 2 / ‖d x‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = δ / 2 / ‖d x‖ * ‖d x‖ := by rw [hζ, norm_smul]; ring
        _ = δ / 2 := div_mul_cancel₀ _ hpos.ne'
        _ < δ := half_lt_self hδ
    have h2 := hball h1
    rwa [mem_preimage, planeLineProj_smul hζ0, ← hQ z w' hw'] at h2
  have hQd : ∀ z v, ∃ ζ : ℂ, Q z v = ζ • d z := fun z v => ⟨_, planeLineProj_apply _ _⟩
  have hQQ : ∀ z v, Q z (Q z v) = Q z v := fun z v => by
    obtain ⟨ζ, h⟩ := hQd z v
    rw [h]
    exact planeLineProj_smul_self (h0 z _ (hd z)) ζ
  have := FiniteDimensional.proper ℝ E
  -- a subdivision
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hQc.continuousOn) 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (|R| / δ)
  have hn0 : (0 : ℝ) < n := (div_nonneg (abs_nonneg R) hδ.le).trans_lt hn
  let p : ℕ → E → E := fun k z => ((k : ℝ) / n) • z
  have hp : ∀ k, k ≤ n → ∀ z ∈ closedBall (0 : E) R, p k z ∈ closedBall (0 : E) R := by
    intro k hk z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg z) ?_).trans hz
    exact (div_le_one hn0).2 (Nat.cast_le.2 hk)
  have key : ∀ k, k ≤ n → ∃ s : E → W, ContinuousOn s (closedBall 0 R) ∧
      ∀ z ∈ closedBall (0 : E) R, s z ≠ 0 ∧ Q (p k z) (s z) = s z := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨fun _ => d 0, continuousOn_const, fun z _ => ⟨h0 0 _ (hd 0), ?_⟩⟩
      have h1 : p 0 z = 0 := by simp [p]
      rw [h1]
      simpa using planeLineProj_smul_self (h0 0 _ (hd 0)) 1
    | succ k ih =>
      intro hk
      obtain ⟨s, hs, hs'⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨fun z => Q (p (k + 1) z) (s z), ContinuousOn.clm_apply
        (hQc.comp (by fun_prop : Continuous (p (k + 1)))).continuousOn hs, fun z hz => ⟨?_, ?_⟩⟩
      · intro h1
        replace h1 : Q (p (k + 1) z) (s z) = 0 := h1
        obtain ⟨h2, h3⟩ := hs' z hz
        have h4 : dist (p k z) (p (k + 1) z) < δ := by
          have h5 : p k z - p (k + 1) z = (-(1 / n) : ℝ) • z := by
            rw [← sub_smul]
            congr 1
            push_cast
            ring
          rw [dist_eq_norm, h5, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
          have h6 : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 hz).trans (le_abs_self R)
          calc 1 / (n : ℝ) * ‖z‖ ≤ 1 / n * |R| :=
                mul_le_mul_of_nonneg_left h6 (by positivity)
            _ = |R| / n := one_div_mul_eq_div _ _
            _ < δ := (div_lt_iff₀ hn0).2 ((div_lt_iff₀' hδ).1 hn)
        have h5 := hunif _ (hp k (Nat.le_of_succ_le hk) z hz) _ (hp (k + 1) hk z hz) h4
        rw [dist_eq_norm] at h5
        have h6 : ‖s z‖ ≤ ‖Q (p k z) - Q (p (k + 1) z)‖ * ‖s z‖ := by
          refine le_trans (le_of_eq ?_) ((Q (p k z) - Q (p (k + 1) z)).le_opNorm (s z))
          rw [sub_apply, h1, h3, sub_zero]
        nlinarith [norm_pos_iff.2 h2]
      · exact hQQ _ _
  obtain ⟨s, hs, hs'⟩ := key n le_rfl
  refine ⟨s, hs, fun z hz => ⟨(hs' z hz).1, fun w hw => ?_⟩⟩
  have h1 : p n z = z := by simp [p, div_self hn0.ne']
  have h2 := (hs' z hz).2
  rw [h1] at h2
  obtain ⟨ζ, hζ⟩ := hQd z (s z)
  obtain ⟨ζ', hζ'⟩ := hline z _ (hd z) w hw
  rw [h2] at hζ
  have hζ0 : ζ ≠ 0 := fun h => (hs' z hz).1 (by rw [hζ, h, zero_smul])
  exact ⟨ζ' * ζ⁻¹, by rw [hζ', hζ, smul_smul, inv_mul_cancel_right₀ hζ0]⟩

/-- **Sections of fields of lines that are constant outside of a ball**: if the line at `z` is the
line of a fixed vector `w₀` for `|z| ≥ R`, then there is a section on the whole space that is `w₀`
for `|z| ≥ R + 1`. -/
theorem exists_lineSection_eq_const {n : ℕ} (hn : 2 ≤ n)
    {D : EuclideanSpace ℝ (Fin (n + 1)) → Set W} (hne : ∀ z, (D z).Nonempty)
    (h0 : ∀ z, ∀ w ∈ D z, w ≠ 0)
    (hline : ∀ z, ∀ w ∈ D z, ∀ w' ∈ D z, ∃ ζ : ℂ, w' = ζ • w)
    (hcont : ∀ x, ∀ ε > 0, ∀ᶠ z in 𝓝 x, ∃ w ∈ D x, ∃ w' ∈ D z, ‖w' - w‖ ≤ ε * ‖w‖) {R : ℝ}
    (hR : 0 < R) {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hcol : ∀ z, R ≤ ‖z‖ → ∀ w ∈ D z, ∃ ζ : ℂ, w = ζ • w₀) :
    ∃ s : EuclideanSpace ℝ (Fin (n + 1)) → W, Continuous s ∧
      (∀ z, s z ≠ 0 ∧ ∀ w ∈ D z, ∃ ζ : ℂ, w = ζ • s z) ∧ ∀ z, R + 1 ≤ ‖z‖ → s z = w₀ := by
  obtain ⟨s, hs, hs'⟩ := exists_lineSection hne h0 hline hcont R
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : SimplyConnectedSpace S := inferInstance
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (k + 2))) S
  have hnS : ∀ x : S, ‖(x : EuclideanSpace ℝ (Fin (k + 2 + 1)))‖ = 1 := fun x =>
    mem_sphere_zero_iff_norm.1 x.2
  have hSR : ∀ x : S, ‖R • (x : EuclideanSpace ℝ (Fin (k + 2 + 1)))‖ = R := fun x => by
    rw [norm_smul, hnS, mul_one, Real.norm_of_nonneg hR.le]
  have hSb : ∀ x : S, R • (x : EuclideanSpace ℝ (Fin (k + 2 + 1))) ∈ closedBall 0 R := fun x =>
    mem_closedBall_zero_iff.2 (hSR x).le
  -- the coordinate of the section on the sphere of radius `R`
  have hcoord : ∀ x : S, ∃ ζ : ℂ, s (R • x) = ζ • w₀ := fun x => by
    obtain ⟨w, hw⟩ := hne (R • x)
    obtain ⟨ζ, h1⟩ := hcol _ (hSR x).ge w hw
    obtain ⟨ζ', h2⟩ := (hs' _ (hSb x)).2 w hw
    have h3 : ζ' ≠ 0 := fun h => h0 _ w hw (by rw [h2, h, zero_smul])
    exact ⟨ζ'⁻¹ * ζ, by rw [mul_smul, ← h1, h2, inv_smul_smul₀ h3]⟩
  have hsS : Continuous fun x : S => s (R • (x : EuclideanSpace ℝ (Fin (k + 2 + 1)))) :=
    hs.comp_continuous (by fun_prop) hSb
  have hn0 : ((‖w₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hw₀))
  let c : C(S, ℂ) := ⟨fun x => ((‖w₀‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪w₀, s (R • x)⟫_ℂ,
    continuous_const.mul (continuous_const.inner hsS)⟩
  have hc : ∀ x : S, s (R • x) = c x • w₀ := fun x => by
    obtain ⟨ζ, hζ⟩ := hcoord x
    have h1 := planeLineProj_smul_self hw₀ ζ
    rw [← hζ, planeLineProj_apply] at h1
    exact h1.symm
  have hc0 : ∀ x, c x ∈ ({0}ᶜ : Set ℂ) := fun x h => (hs' _ (hSb x)).1 (by
    rw [hc, show c x = 0 from h, zero_smul])
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts c
    (a₀ := x₀) (Complex.exp_log (hc0 x₀)) hc0
  have hL' : ∀ x, Complex.exp (L x) = c x := fun x => congrFun hL x
  -- the extension
  classical
  let e : EuclideanSpace ℝ (Fin (k + 2 + 1)) → S := fun z =>
    if h : z = 0 then x₀ else ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩
  have he : ∀ z, z ≠ 0 → (e z : EuclideanSpace ℝ (Fin (k + 2 + 1))) = ‖z‖⁻¹ • z := fun z hz =>
    congrArg Subtype.val (dite_eq_right hz)
  have hec : ContinuousOn e {0}ᶜ := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr ?_ fun z hz => he z hz)
    exact (continuousOn_id.norm.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_id
  let s' : EuclideanSpace ℝ (Fin (k + 2 + 1)) → W := fun z =>
    if ‖z‖ ≤ R then s z else Complex.exp ((max 0 (1 - (‖z‖ - R)) : ℝ) * L (e z)) • w₀
  have hz0 : ∀ z : EuclideanSpace ℝ (Fin (k + 2 + 1)), R ≤ ‖z‖ → z ≠ 0 := fun z h h' => by
    rw [h', norm_zero] at h
    exact hR.not_ge h
  have hs'c : Continuous s' := by
    refine continuousOn_univ.1 ?_
    have hcl : (univ : Set (EuclideanSpace ℝ (Fin (k + 2 + 1)))) =
        closedBall 0 R ∪ {z | R ≤ ‖z‖} := by
      ext z
      simp [le_total]
    rw [hcl]
    refine ContinuousOn.union_of_isClosed (hs.congr fun z hz =>
      ite_eq_left (mem_closedBall_zero_iff.1 hz)) ?_ isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    refine ContinuousOn.congr (f := fun z =>
      Complex.exp ((max 0 (1 - (‖z‖ - R)) : ℝ) * L (e z)) • w₀) ?_ fun z hz => ?_
    · refine ContinuousOn.smul (Complex.continuous_exp.comp_continuousOn ?_) continuousOn_const
      refine ContinuousOn.mul (by fun_prop) ?_
      exact L.continuous.comp_continuousOn (hec.mono fun z hz => hz0 z hz)
    · rcases (show R ≤ ‖z‖ from hz).eq_or_lt with h | h
      · refine (ite_eq_left h.ge).trans ?_
        have h1 : s z = c (e z) • w₀ := by
          rw [← hc, he z (hz0 z hz), ← h, smul_inv_smul₀ hR.ne']
        change s z = _
        rw [h1, ← hL']
        simp [← h]
      · exact ite_eq_right (not_le.2 h)
  refine ⟨s', hs'c, fun z => ?_, fun z hz => ?_⟩
  · by_cases h : ‖z‖ ≤ R
    · rw [show s' z = s z from ite_eq_left h]
      exact hs' z (mem_closedBall_zero_iff.2 h)
    · rw [show s' z = _ from ite_eq_right h]
      refine ⟨smul_ne_zero (Complex.exp_ne_zero _) hw₀, fun w hw => ?_⟩
      obtain ⟨ζ, hζ⟩ := hcol z (not_le.1 h).le w hw
      exact ⟨ζ * (Complex.exp ((max 0 (1 - (‖z‖ - R)) : ℝ) * L (e z)))⁻¹, by
        rw [smul_smul, inv_mul_cancel_right₀ (Complex.exp_ne_zero _), hζ]⟩
  · refine (ite_eq_right (by linarith)).trans ?_
    rw [max_eq_left (by linarith)]
    simp

end TopComb
