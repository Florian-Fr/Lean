module

public import TopComb.Index.EquivHopf.Regular
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum

@[expose] public section

/-!
# Equivariant regular perturbation on a product of spheres times a line

Let a finite group `G` act on `W = (ℝ^{m+1})^k` by linear isometries that commute with the
factorwise normalization (`SphAct`), on `Y = W × ℝ` through the first factor, and on `V`,
`dim V = km + 1`, by linear isometries. Every continuous equivariant `F : Y → V` is uniformly
approximated by smooth equivariant maps `H` all of whose zeros in a given compact set `C` of free
points of `Z = (S^m)^k × ℝ` are regular zero points (`SphAct.exists_regular_approx`); these zeros
are isolated in `Z` (`TopComb.EquivHopf.eventually_ne_of_isRegZ`).

The proof follows the equivariant avoidance of `Index/Dihedral/Avoid.lean`: `F` is approximated by
a smooth map (`Continuous.exists_contDiff_approx`) and averaged over `G` (`SphAct.avg`). Then on
finitely many free balls in turn the map is moved by the symmetrization `∑_g β(g⁻¹ y) • g c` of
`β · c`, for a bump `β` equal to `1` near the centre (`SphAct.exists_step`). The constant `c` is
small, so the zeros that were regular stay regular (regularity is an open condition, and the
zeros of the moved map lie where `|H|` is small), and `−c` is a regular value of `H ∘ nrm` near
the centre by the Morse–Sard theorem (`TauCeti.interior_image_criticalPoints_eq_empty`), so the
new zeros there are regular.
-/

noncomputable section

open Set Metric Function Topology Module Filter
open scoped ContDiff

namespace TopComb.EquivHopf

variable {k m : ℕ}

/-- A finite group acting on `W = (ℝ^{m+1})^k` by linear isometries that preserve the points with
all factors nonzero and commute with the factorwise normalization, and on `V` by linear
isometries. -/
structure SphAct (G : Type*) [Group G] (k m : ℕ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  /-- The action on `W`. -/
  act : G →* (Amb k m ≃L[ℝ] Amb k m)
  norm_act : ∀ g w, ‖act g w‖ = ‖w‖
  act_mem_dom : ∀ g w, w ∈ Dom k m → act g w ∈ Dom k m
  nrm_act : ∀ g w, w ∈ Dom k m → nrm (act g w) = act g (nrm w)
  /-- The action on `V`. -/
  rep : G →* (V ≃L[ℝ] V)
  norm_rep : ∀ g v, ‖rep g v‖ = ‖v‖

namespace SphAct

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (A : SphAct G k m V)

/-- The action on `Y = W × ℝ`. -/
def actY (g : G) (y : AmbY k m) : AmbY k m := (A.act g y.1, y.2)

theorem actY_mul (g h : G) (y : AmbY k m) : A.actY (g * h) y = A.actY g (A.actY h y) := by
  simp only [actY, map_mul]; rfl

theorem actY_one (y : AmbY k m) : A.actY 1 y = y := by
  simp only [actY, map_one]; rfl

theorem dist_actY (g : G) (y y' : AmbY k m) : dist (A.actY g y) (A.actY g y') = dist y y' := by
  rw [actY, actY, Prod.dist_eq, Prod.dist_eq, dist_eq_norm (A.act g y.1), dist_eq_norm y.1,
    ← map_sub, A.norm_act]

theorem contDiff_actY (g : G) : ContDiff ℝ ∞ (A.actY g) :=
  (((A.act g : Amb k m →L[ℝ] Amb k m)).contDiff.comp contDiff_fst).prodMk contDiff_snd

theorem continuous_actY (g : G) : Continuous (A.actY g) :=
  (A.contDiff_actY g).continuous

theorem act_mem_sph (g : G) {w : Amb k m} (hw : w ∈ Sph k m) : A.act g w ∈ Sph k m := by
  have h := A.nrm_act g w (sph_subset_dom hw)
  rw [nrm_of_mem_sph hw] at h
  rw [← h]
  exact nrm_mem_sph (A.act_mem_dom g w (sph_subset_dom hw))

theorem rep_mul_apply (g h : G) (x : V) : A.rep (g * h) x = A.rep g (A.rep h x) := by
  rw [map_mul]; rfl

theorem rep_inv_apply_apply (g : G) (x : V) : A.rep g⁻¹ (A.rep g x) = x := by
  rw [← rep_mul_apply, inv_mul_cancel, map_one]; rfl

theorem rep_apply_inv_apply (g : G) (x : V) : A.rep g (A.rep g⁻¹ x) = x := by
  rw [← rep_mul_apply, mul_inv_cancel, map_one]; rfl

/-- Equivariance of a map `Y → V`. -/
def Equi (H : AmbY k m → V) : Prop := ∀ g y, H (A.actY g y) = A.rep g (H y)

/-- A ball in `Y` disjoint from its translates by the nontrivial elements. -/
def FreeBall (z : AmbY k m) (r : ℝ) : Prop := ∀ g ≠ (1 : G), ∀ y ∈ ball z r, A.actY g y ∉ ball z r

variable [Fintype G]

/-- The symmetrization operator `∑_g β(g⁻¹ y) • g` of a function `β : Y → ℝ`. -/
def symOp (β : AmbY k m → ℝ) (y : AmbY k m) : V →L[ℝ] V :=
  ∑ g, β (A.actY g⁻¹ y) • ((A.rep g : V ≃L[ℝ] V) : V →L[ℝ] V)

theorem symOp_apply (β : AmbY k m → ℝ) (y : AmbY k m) (c : V) :
    A.symOp β y c = ∑ g, β (A.actY g⁻¹ y) • A.rep g c := by
  simp [symOp]

theorem equi_symOp (β : AmbY k m → ℝ) (c : V) : A.Equi fun y => A.symOp β y c := by
  intro h y
  simp only [symOp_apply, map_sum, map_smul]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  have h1 : A.actY (h * g)⁻¹ (A.actY h y) = A.actY g⁻¹ y := by
    rw [← A.actY_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have h2 : A.rep (h * g) c = A.rep h (A.rep g c) := by rw [map_mul]; rfl
  simp only [Equiv.coe_mulLeft, h1, h2]

theorem contDiff_symOp {β : AmbY k m → ℝ} (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (A.symOp β) :=
  ContDiff.sum fun g _ => ((hβ.comp (A.contDiff_actY g⁻¹)).smul contDiff_const)

/-- On a free ball, the symmetrization of a function supported in the ball is the function. -/
theorem symOp_eq {β : AmbY k m → ℝ} {z : AmbY k m} {r : ℝ} (hB : A.FreeBall z r)
    (hβ : ∀ y, y ∉ ball z r → β y = 0) {y : AmbY k m} (hy : y ∈ ball z r) :
    A.symOp β y = β y • ContinuousLinearMap.id ℝ V := by
  classical
  rw [symOp, Finset.sum_eq_single (1 : G)]
  · simp [A.actY_one]; rfl
  · intro g _ hg
    rw [hβ _ (hB g⁻¹ (inv_ne_one.2 hg) y hy), zero_smul]
  · simp

theorem norm_symOp_apply_le {β : AmbY k m → ℝ} (h0 : ∀ y, 0 ≤ β y) (h1 : ∀ y, β y ≤ 1)
    (y : AmbY k m) (c : V) : ‖A.symOp β y c‖ ≤ Fintype.card G * ‖c‖ := by
  rw [symOp_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ g, ‖β (A.actY g⁻¹ y) • A.rep g c‖ ≤ ∑ _g : G, ‖c‖ := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [norm_smul, A.norm_rep, Real.norm_of_nonneg (h0 _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (h1 _)
    _ = Fintype.card G * ‖c‖ := by simp

omit [Fintype G] in
theorem equi_add {H H' : AmbY k m → V} (h : A.Equi H) (h' : A.Equi H') :
    A.Equi fun y => H y + H' y := fun g y => by
  show H (A.actY g y) + H' (A.actY g y) = A.rep g (H y + H' y)
  rw [h, h', map_add]

/-! ### One perturbation step -/

variable [FiniteDimensional ℝ V]

/-- **One perturbation step**, on a free ball `B(z₀, r)`: a
smooth equivariant `H` whose zeros in the compact set `Q ⊆ Z` are regular zero points is moved by
less than `η` to a smooth equivariant `H'` whose zeros in `Q` and in `Z ∩ B̄(z₀, r/2)` are regular
zero points. -/
theorem exists_step (hV : finrank ℝ V = k * m + 1)
    {H : AmbY k m → V} (hH : ContDiff ℝ ∞ H) (he : A.Equi H)
    {Q : Set (AmbY k m)} (hQ : IsCompact Q) (hQS : ∀ z ∈ Q, z.1 ∈ Sph k m)
    (hQreg : ∀ z ∈ Q, H z = 0 → IsRegZ H z)
    {z₀ : AmbY k m} {r : ℝ} (hr : 0 < r) (hB : A.FreeBall z₀ r) {η : ℝ} (hη : 0 < η) :
    ∃ H' : AmbY k m → V, ContDiff ℝ ∞ H' ∧ A.Equi H' ∧ (∀ y, ‖H' y - H y‖ < η) ∧
      (∀ z ∈ Q, H' z = 0 → IsRegZ H' z) ∧
      ∀ z : AmbY k m, z.1 ∈ Sph k m → z ∈ closedBall z₀ (r / 2) → H' z = 0 →
        IsRegZ H' z := by
  classical
  set S : Set (AmbY k m →L[ℝ] V × (Fin k → ℝ)) :=
    range (ContinuousLinearEquiv.toContinuousLinearMap : (AmbY k m ≃L[ℝ] V × (Fin k → ℝ)) → _)
  have hSo : IsOpen S := ContinuousLinearEquiv.isOpen
  set DY : Set (AmbY k m) := {y | y.1 ∈ Dom k m}
  have hDY : IsOpen DY := isOpen_dom.preimage continuous_fst
  have hQD : Q ⊆ DY := fun z hz => sph_subset_dom (hQS z hz)
  -- `thickD H` is continuous on `DY`.
  have hthick : ContDiffOn ℝ ∞ (thick H) DY := fun y hy => (contDiffAt_thick hH hy).contDiffWithinAt
  have htd : ContinuousOn (thickD H) DY := by
    have := hthick.continuousOn_fderiv_of_isOpen hDY (by simp)
    exact this.congr fun y hy => ((hasFDerivAt_thick hH hy).fderiv).symm
  -- The margin `μ` of `H` on the points of `Q` that are not regular.
  set Q₀ := {z ∈ Q | thickD H z ∉ S}
  have hQ₀ : IsCompact Q₀ := by
    have hcl : IsClosed (Q ∩ thickD H ⁻¹' Sᶜ) :=
      (htd.mono hQD).preimage_isClosed_of_isClosed hQ.isClosed hSo.isClosed_compl
    exact hQ.of_isClosed_subset hcl fun z hz => hz.1
  obtain ⟨μ, hμ, hμQ₀⟩ : ∃ μ > 0, ∀ z ∈ Q₀, μ ≤ ‖H z‖ := by
    rcases Q₀.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨q, hq, hqmin⟩ := hQ₀.exists_isMinOn hne
        (continuous_norm.comp hH.continuous).continuousOn
      refine ⟨‖H q‖, norm_pos_iff.2 fun h0 => hq.2 (hQreg q hq.1 h0), fun z hz => hqmin hz⟩
  set Q₁ := {z ∈ Q | ‖H z‖ ≤ μ / 2}
  have hQ₁ : IsCompact Q₁ :=
    hQ.of_isClosed_subset (hQ.isClosed.inter (isClosed_le (continuous_norm.comp hH.continuous)
      continuous_const)) fun z hz => hz.1
  have hQ₁S : thickD H '' Q₁ ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    have := hμQ₀ z ⟨hz.1, h⟩
    linarith [hz.2]
  obtain ⟨δ, hδ, hδS⟩ := (hQ₁.image_of_continuousOn (htd.mono fun z hz => hQD hz.1))
    |>.exists_thickening_subset_open hSo hQ₁S
  -- The bump and its symmetrization.
  let β : ContDiffBump z₀ := ⟨3 * r / 4, r, by positivity, by linarith⟩
  set B := A.symOp (fun y => β y)
  have hBc : ContDiff ℝ ∞ B := A.contDiff_symOp β.contDiff
  have hβ0 : ∀ y, y ∉ ball z₀ r → β y = 0 := fun y hy =>
    β.zero_of_le_dist (not_lt.1 fun h => hy (mem_ball.2 h))
  -- A bound for the derivative of `y ↦ B (nrm y) c` on `Q`.
  have hBn : ContDiffOn ℝ ∞ (fun y => B (nrmY y)) DY := fun y hy =>
    (hBc.contDiffAt.comp y (contDiffAt_nrmY hy)).contDiffWithinAt
  obtain ⟨Kd, hKd⟩ := hQ.exists_bound_of_continuousOn
    ((hBn.continuousOn_fderiv_of_isOpen hDY (by simp)).mono hQD)
  set K := max Kd 0
  set ρ := min (min (μ / 2) η) δ / ((Fintype.card G : ℝ) + K + 1)
  have hden : 0 < (Fintype.card G : ℝ) + K + 1 := by positivity
  have hρ : 0 < ρ := div_pos (lt_min (lt_min (by linarith) hη) hδ) hden
  -- A regular value `−c` of `Ĥ` near the centre, with `c` small (Morse–Sard).
  set U : Set (AmbY k m) := {y | y.1 ∈ Dom k m ∧ nrmY y ∈ ball z₀ (3 * r / 4)}
  have hint : interior (hat H '' (U ∩ {y | ¬ Surjective (fderiv ℝ (hat H) y)})) = ∅ :=
    TauCeti.interior_image_criticalPoints_eq_empty (n := ∞)
      (fun y hy => contDiffAt_hat hH hy.1) (by simp)
  obtain ⟨v, hvball, hvcrit⟩ := (interior_eq_empty_iff_dense_compl.1 hint).inter_open_nonempty
    (ball 0 ρ) isOpen_ball (nonempty_ball.2 hρ)
  rw [mem_ball_zero_iff] at hvball
  set c : V := -v
  have hc : ‖c‖ < ρ := by rwa [norm_neg]
  have hPn : ∀ y, ‖B y c‖ ≤ Fintype.card G * ‖c‖ :=
    fun y => A.norm_symOp_apply_le (fun y => β.nonneg' y) (fun y => β.le_one) y c
  have hGc : (Fintype.card G : ℝ) * ‖c‖ < min (min (μ / 2) η) δ := by
    calc (Fintype.card G : ℝ) * ‖c‖ ≤ ((Fintype.card G : ℝ) + K + 1) * ‖c‖ := by
          gcongr; linarith [le_max_right Kd 0]
      _ < ((Fintype.card G : ℝ) + K + 1) * ρ := by gcongr
      _ = min (min (μ / 2) η) δ := by rw [mul_div_cancel₀ _ hden.ne']
  have hKc : K * ‖c‖ < δ := by
    calc K * ‖c‖ ≤ ((Fintype.card G : ℝ) + K + 1) * ‖c‖ := by
          gcongr; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card G)]
      _ < ((Fintype.card G : ℝ) + K + 1) * ρ := by gcongr
      _ = min (min (μ / 2) η) δ := by rw [mul_div_cancel₀ _ hden.ne']
      _ ≤ δ := min_le_right _ _
  set H' : AmbY k m → V := fun y => H y + B y c
  have hH' : ContDiff ℝ ∞ H' := hH.add (hBc.clm_apply contDiff_const)
  -- The thickened maps differ by `y ↦ (B (nrm y) c, 0)`.
  have hdiff : ∀ z ∈ Q, ‖thickD H' z - thickD H z‖ ≤ K * ‖c‖ := by
    intro z hzQ
    have hz : z ∈ DY := hQD hzQ
    have hP : HasFDerivAt (fun y => (B (nrmY y) c, (0 : Fin k → ℝ)))
        ((fderiv ℝ (fun y => B (nrmY y) c) z).prod 0) z :=
      ((((hBc.contDiffAt.comp z (contDiffAt_nrmY hz)).clm_apply contDiffAt_const).differentiableAt
        (by simp)).hasFDerivAt).prodMk (hasFDerivAt_const _ _)
    have hsum : thick H' = thick H + fun y => (B (nrmY y) c, (0 : Fin k → ℝ)) := by
      funext y; simp [thick, hat, H']
    have h1 : thickD H' z = thickD H z + (fderiv ℝ (fun y => B (nrmY y) c) z).prod 0 := by
      have := (hasFDerivAt_thick hH hz).add hP
      rw [← hsum] at this
      exact ((hasFDerivAt_thick hH' hz).unique this)
    rw [h1, add_sub_cancel_left]
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hfd : fderiv ℝ (fun y => B (nrmY y) c) z = (fderiv ℝ (fun y => B (nrmY y)) z).flip c := by
      have hdB : DifferentiableAt ℝ (fun y => B (nrmY y)) z :=
        (hBc.contDiffAt.comp z (contDiffAt_nrmY hz)).differentiableAt (by simp)
      rw [fderiv_clm_apply (c := fun y => B (nrmY y)) (u := fun _ => c) hdB
        (differentiableAt_const c), fderiv_const_apply,
        ContinuousLinearMap.comp_zero, zero_add]
    rw [hfd]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.opNorm_flip]))
      |>.trans (mul_le_mul_of_nonneg_right ((hKd z hzQ).trans (le_max_left _ _)) (norm_nonneg _))
  have hμη : (Fintype.card G : ℝ) * ‖c‖ < μ / 2 :=
    hGc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨H', hH', A.equi_add he (A.equi_symOp _ c), fun y => ?_, fun z hz h0 => ?_,
    fun z hzS hzB h0 => ?_⟩
  · -- `H'` is close to `H`.
    simp only [H', add_sub_cancel_left]
    exact (hPn y).trans_lt (hGc.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · -- The zeros in `Q` stay regular.
    have hHz : ‖H z‖ ≤ μ / 2 := by
      have : H z = -B z c := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
      exact (hPn z).trans hμη.le
    apply hδS
    rw [mem_thickening_iff]
    exact ⟨thickD H z, ⟨z, ⟨hz, hHz⟩, rfl⟩, by rw [dist_eq_norm]; exact (hdiff z hz).trans_lt hKc⟩
  · -- The zeros near the centre are regular: `−c = v` is a regular value of `Ĥ` there.
    have hBeq : ∀ y ∈ ball z₀ r, B y = β y • ContinuousLinearMap.id ℝ V :=
      fun y hy => A.symOp_eq hB hβ0 hy
    have hz34 : z ∈ ball z₀ (3 * r / 4) :=
      mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hzB) (by linarith))
    have hzr : z ∈ ball z₀ r := ball_subset_ball (by linarith) hz34
    have hBz : B z c = c := by
      rw [hBeq z hzr, β.one_of_mem_closedBall (ball_subset_closedBall hz34)]
      simp
    have hHz : H z = v := by
      have h1 : H z + c = 0 := by simpa [H', hBz] using h0
      exact add_neg_eq_zero.1 (by simpa [c] using h1)
    have hev : hat H' =ᶠ[𝓝 z] fun y => hat H y + c := by
      have hcont : ContinuousAt nrmY z := (contDiffAt_nrmY (sph_subset_dom hzS)).continuousAt
      have hball : ∀ᶠ y in 𝓝 z, nrmY y ∈ ball z₀ (3 * r / 4) :=
        hcont.eventually (isOpen_ball.mem_nhds (by rw [nrmY_of_mem hzS]; exact hz34))
      filter_upwards [hball] with y hy
      have hy' : nrmY y ∈ ball z₀ r := ball_subset_ball (by linarith) hy
      simp only [hat, H']
      rw [hBeq _ hy', β.one_of_mem_closedBall (ball_subset_closedBall hy)]
      simp
    have hfd : fderiv ℝ (hat H') z = fderiv ℝ (hat H) z := by
      rw [hev.fderiv_eq, fderiv_add_const]
    have hzU : z ∈ U := ⟨sph_subset_dom hzS, by rw [nrmY_of_mem hzS]; exact hz34⟩
    have hsurj : Surjective (fderiv ℝ (hat H) z) := by
      by_contra hns
      exact hvcrit ⟨z, ⟨hzU, hns⟩, by simp [hat, nrmY_of_mem hzS, hHz]⟩
    exact isRegZ_of_isRegPt hH' hV hzS (by rw [IsRegPt, hfd]; exact hsurj)

/-- **Iterated perturbation** over finitely many free balls. -/
theorem exists_finset (hV : finrank ℝ V = k * m + 1) {ι : Type*} (s : Finset ι)
    (z : ι → AmbY k m) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i) (hB : ∀ i ∈ s, A.FreeBall (z i) (r i))
    {C : Set (AmbY k m)}
    (hC : IsCompact C) (hCS : ∀ w ∈ C, w.1 ∈ Sph k m) :
    ∀ {H : AmbY k m → V}, ContDiff ℝ ∞ H → A.Equi H → ∀ {η : ℝ}, 0 < η →
      ∃ H' : AmbY k m → V, ContDiff ℝ ∞ H' ∧ A.Equi H' ∧ (∀ y, ‖H' y - H y‖ < η) ∧
        ∀ i ∈ s, ∀ w ∈ C, w ∈ closedBall (z i) (r i / 2) → H' w = 0 → IsRegZ H' w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro H hH he η hη
    exact ⟨H, hH, he, fun y => by simpa using hη, by simp⟩
  | insert i s hi ih =>
    intro H hH he η hη
    obtain ⟨H₁, hH₁, he₁, hη₁, hs₁⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      (fun j hj => hB j (Finset.mem_insert_of_mem hj)) hH he (half_pos hη)
    set Q := C ∩ ⋃ j ∈ s, closedBall (z j) (r j / 2)
    have hQ : IsCompact Q := hC.inter_right
      (s.finite_toSet.isClosed_biUnion fun j _ => isClosed_closedBall)
    have hQreg : ∀ w ∈ Q, H₁ w = 0 → IsRegZ H₁ w := by
      rintro w ⟨hwC, hw⟩ h0
      simp only [mem_iUnion] at hw
      obtain ⟨j, hj, hwj⟩ := hw
      exact hs₁ j hj w hwC hwj h0
    obtain ⟨H₂, hH₂, he₂, hη₂, hQ₂, hB₂⟩ := A.exists_step hV hH₁ he₁ hQ
      (fun w hw => hCS w hw.1) hQreg (hr i (Finset.mem_insert_self i s))
      (hB i (Finset.mem_insert_self i s)) (half_pos hη)
    refine ⟨H₂, hH₂, he₂, fun y => ?_, fun j hj w hwC hwB h0 => ?_⟩
    · calc ‖H₂ y - H y‖ = ‖(H₂ y - H₁ y) + (H₁ y - H y)‖ := by congr 1; abel
        _ ≤ ‖H₂ y - H₁ y‖ + ‖H₁ y - H y‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add (hη₂ y) (hη₁ y)
        _ = η := add_halves η
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hB₂ w (hCS w hwC) hwB h0
      · exact hQ₂ w ⟨hwC, mem_biUnion hj hwB⟩ h0

omit [FiniteDimensional ℝ V] in
/-- A free point `z` is the centre of a free ball. -/
theorem exists_freeBall {z : AmbY k m} (hfree : ∀ g, A.actY g z = z → g = 1) :
    ∃ r > 0, A.FreeBall z r := by
  have hd : ∀ g : G, g ≠ 1 → 0 < dist z (A.actY g z) := fun g hg =>
    dist_pos.2 fun h => hg (hfree g h.symm)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : G, g ≠ 1 → 2 * r < dist z (A.actY g z) := by
    refine Filter.eventually_all.2 fun g => ?_
    by_cases hg : g = 1
    · exact Filter.Eventually.of_forall fun _ h => absurd hg h
    · have : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 0) := by
        have h : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact (this.eventually (gt_mem_nhds (hd g hg))).mono fun _ h _ => h
  obtain ⟨r, hr0, hrd⟩ := (h1.and h3).exists
  refine ⟨r, hr0, fun g hg y hy hgy => ?_⟩
  have h1 := dist_triangle z (A.actY g y) (A.actY g z)
  rw [A.dist_actY] at h1
  have := hrd g hg
  rw [mem_ball] at hy hgy
  rw [dist_comm] at hgy
  linarith

omit [FiniteDimensional ℝ V] in
/-- The average `y ↦ |G|⁻¹ ∑_g g⁻¹ (S (g y))` of a map `S : Y → V`. -/
theorem equi_avg (S : AmbY k m → V) :
    A.Equi fun y => (Fintype.card G : ℝ)⁻¹ • ∑ g, A.rep g⁻¹ (S (A.actY g y)) := by
  intro h y
  show (Fintype.card G : ℝ)⁻¹ • ∑ g, A.rep g⁻¹ (S (A.actY g (A.actY h y))) =
    A.rep h ((Fintype.card G : ℝ)⁻¹ • ∑ g, A.rep g⁻¹ (S (A.actY g y)))
  rw [map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [Equiv.coe_mulRight, ← A.actY_mul, mul_inv_rev, rep_mul_apply, rep_apply_inv_apply]

/-- **Equivariant regular approximation.** A continuous equivariant `F : Y → V` is uniformly
approximated by smooth equivariant maps whose zeros in a compact set `C` of free points of `Z` are
regular zero points. -/
theorem exists_regular_approx (hV : finrank ℝ V = k * m + 1) {F : AmbY k m → V}
    (hF : Continuous F) (he : A.Equi F) {C : Set (AmbY k m)} (hC : IsCompact C)
    (hCS : ∀ w ∈ C, w.1 ∈ Sph k m) (hfree : ∀ w ∈ C, ∀ g, A.actY g w = w → g = 1) {η : ℝ}
    (hη : 0 < η) :
    ∃ H : AmbY k m → V, ContDiff ℝ ∞ H ∧ A.Equi H ∧ (∀ y, ‖H y - F y‖ < η) ∧
      ∀ w ∈ C, H w = 0 → IsRegZ H w := by
  classical
  -- Free balls covering `C`.
  choose! r hr hB using fun w (hw : w ∈ C) => A.exists_freeBall (hfree w hw)
  obtain ⟨s, hsC, hcov⟩ := hC.elim_nhds_subcover (fun w => ball w (r w / 2))
    fun w hw => ball_mem_nhds w (half_pos (hr w hw))
  -- A smooth equivariant approximation.
  obtain ⟨S, hS, hSF, -⟩ := hF.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => η / 2)
    continuous_const fun _ => half_pos hη
  set H₀ : AmbY k m → V := fun y => (Fintype.card G : ℝ)⁻¹ • ∑ g, A.rep g⁻¹ (S (A.actY g y))
  have hH₀ : ContDiff ℝ ∞ H₀ :=
    contDiff_const.smul (ContDiff.sum fun g _ =>
      (((A.rep g⁻¹ : V ≃L[ℝ] V) : V →L[ℝ] V).contDiff.comp (hS.comp (A.contDiff_actY g))))
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hH₀F : ∀ y, ‖H₀ y - F y‖ < η / 2 := by
    intro y
    have hFy : F y = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, A.rep g⁻¹ (F (A.actY g y)) := by
      have : ∀ g : G, A.rep g⁻¹ (F (A.actY g y)) = F y := fun g => by
        rw [he, rep_inv_apply_apply]
      simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hcard.ne', one_smul]
    rw [hFy]
    simp only [H₀, ← smul_sub, ← Finset.sum_sub_distrib, ← map_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg hcard.le]
    calc (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, A.rep g⁻¹ (S (A.actY g y) - F (A.actY g y))‖
        ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖A.rep g⁻¹ (S (A.actY g y) - F (A.actY g y))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hcard.le)
      _ < (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, η / 2 := by
          refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun g _ => ?_) (inv_pos.2 hcard)
          rw [A.norm_rep, ← dist_eq_norm]
          exact hSF _
      _ = η / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard.ne', one_mul]
  obtain ⟨H, hH, heH, hHη, hreg⟩ := A.exists_finset hV s id r (fun i hi => hr i (hsC i hi))
    (fun i hi => hB i (hsC i hi)) hC hCS hH₀ (A.equi_avg S)
    (half_pos hη)
  refine ⟨H, hH, heH, fun y => ?_, fun w hw h0 => ?_⟩
  · calc ‖H y - F y‖ = ‖(H y - H₀ y) + (H₀ y - F y)‖ := by congr 1; abel
      _ ≤ ‖H y - H₀ y‖ + ‖H₀ y - F y‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hHη y) (hH₀F y)
      _ = η := add_halves η
  · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hcov hw)
    exact hreg i hi w hw (ball_subset_closedBall hwi) h0

end SphAct

end TopComb.EquivHopf
