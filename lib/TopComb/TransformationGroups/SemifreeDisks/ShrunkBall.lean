module

public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TopComb.TransformationGroups.SemifreeDisks.BallCollar
public import TopComb.TransformationGroups.SemifreeDisks.BallExtension
public import TopComb.TransformationGroups.SemifreeDisks.InvariantFunction

/-!
# Shrinking the closed ball into its interior

A smooth circle action on the closed unit ball `D` of `ℝⁿ` restricts to the open unit ball, a
manifold without boundary. The collar flow of `BallCollar` gives a diffeomorphism of `ℝⁿ` that
carries `D` equivariantly onto a sublevel set `q ≤ 1` of an invariant function on the open ball that
is regular on `q = 1` (`exists_shrunkBall`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric TopologicalSpace TauCeti
open scoped ContDiff Manifold Real
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeDisks

variable {n : ℕ}

/-- The closed unit ball of `ℝⁿ`. -/
abbrev Ball (n : ℕ) : Type := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The open unit ball of `ℝⁿ` as an open subset. -/
def openBall (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, Metric.isOpen_ball⟩

theorem mem_openBall {x : EuclideanSpace ℝ (Fin n)} : x ∈ openBall n ↔ ‖x‖ < 1 :=
  mem_ball_zero_iff

/-- A retraction of `ℝⁿ` onto the closed ball. -/
def toClosedBall (x : EuclideanSpace ℝ (Fin n)) : Ball n :=
  if h : ‖x‖ ≤ 1 then ⟨x, mem_closedBall_zero_iff.2 h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩

theorem coe_toClosedBall {x : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ ≤ 1) :
    (toClosedBall x : EuclideanSpace ℝ (Fin n)) = x := by
  rw [toClosedBall, dite_eq_left h]

@[simp]
theorem toClosedBall_coe (x : Ball n) : toClosedBall (x : EuclideanSpace ℝ (Fin n)) = x :=
  Subtype.ext (coe_toClosedBall (mem_closedBall_zero_iff.1 x.2))

/-- A retraction of `ℝⁿ` onto the open ball. -/
def toOpenBall (x : EuclideanSpace ℝ (Fin n)) : openBall n :=
  if h : ‖x‖ < 1 then ⟨x, mem_openBall.2 h⟩ else ⟨0, mem_openBall.2 (by simp)⟩

theorem coe_toOpenBall {x : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ < 1) :
    (toOpenBall x : EuclideanSpace ℝ (Fin n)) = x := by
  rw [toOpenBall, dite_eq_left h]

@[simp]
theorem toOpenBall_coe (x : openBall n) : toOpenBall (x : EuclideanSpace ℝ (Fin n)) = x :=
  Subtype.ext (coe_toOpenBall (mem_openBall.1 x.2))

theorem contMDiffOn_toOpenBall : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (toOpenBall (n := n)) (ball 0 1) :=
  (ContMDiffOn.subtypeVal_comp_iff _ _ _).1 (contMDiffOn_id.congr fun _ hx ↦
    coe_toOpenBall (mem_ball_zero_iff.1 hx))

/-- **The shrunk ball.** The time one map of `Θ` is a diffeomorphism of `ℝⁿ` that carries the closed
unit ball equivariantly onto the set `q ≤ 1` in the open ball and the sphere onto `q = 1`. -/
structure ShrunkBall [MulAction Circle (Ball n)] [MulAction Circle (openBall n)]
    (Θ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (q : openBall n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Θ
  left_inv : ∀ x, Θ (-1, Θ (1, x)) = x
  right_inv : ∀ x, Θ (1, Θ (-1, x)) = x
  norm_lt : ∀ x, ‖x‖ ≤ 1 → ‖Θ (1, x)‖ < 1
  equivariant : ∀ (g : Circle) (x : Ball n) (z : openBall n), (z : EuclideanSpace ℝ (Fin n)) =
    Θ (1, x) → ((g • z : openBall n) : EuclideanSpace ℝ (Fin n)) = Θ (1, (g • x : Ball n))
  smooth_fun : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ q
  invariant : ∀ (g : Circle) z, q (g • z) = q z
  regular : ∀ z, q z = 1 → ¬ IsCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q z
  le_one_iff : ∀ z : openBall n, q z ≤ 1 ↔ ‖Θ (-1, z)‖ ≤ 1
  eq_one_iff : ∀ z : openBall n, q z = 1 ↔ ‖Θ (-1, z)‖ = 1

variable [NeZero n]

theorem contMDiffOn_toClosedBall : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞
    (toClosedBall (n := n)) (closedBall 0 1) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  exact contMDiffOn_iff_comp_subtypeVal_closedBall.2 (contMDiffOn_id.congr fun x hx ↦
    coe_toClosedBall (mem_closedBall_zero_iff.1 hx))

variable [MulAction Circle (Ball n)] [ContMDiffSMul (𝓡 1) (𝓡∂ n) ∞ Circle (Ball n)]

/-- A smooth circle action on the closed ball is a periodic flow that extends smoothly. -/
theorem exists_ballAction : ∃ A : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    BallAction A (2 * π) ∧ ∀ (t : ℝ) (x : Ball n), A (t, x) = (Circle.exp t • x : Ball n) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let f : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (Circle.exp p.1 • toClosedBall p.2 : Ball n)
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ closedBall 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡 1) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Circle.exp p.1) (univ ×ˢ closedBall 0 1) :=
      contMDiff_circleExp.comp_contMDiffOn contDiff_fst.contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ toClosedBall p.2) (univ ×ˢ closedBall 0 1) :=
      contMDiffOn_toClosedBall.comp contDiff_snd.contMDiff.contMDiffOn fun p hp ↦ hp.2
    exact contMDiff_subtypeVal_closedBall.comp_contMDiffOn (h1.smul h2)
  obtain ⟨A, hA, hAf⟩ := exists_contDiff_extension_closedBall hf
  have key (t : ℝ) (x : Ball n) : A (t, x) = (Circle.exp t • x : Ball n) := by
    rw [hAf t x x.2]
    change ((Circle.exp t • toClosedBall (x : EuclideanSpace ℝ (Fin n)) : Ball n) :
      EuclideanSpace ℝ (Fin n)) = _
    rw [toClosedBall_coe]
  refine ⟨A, ⟨by positivity, hA, fun t x hx ↦ ?_, fun x hx ↦ ?_, fun s t x hx ↦ ?_,
    fun t x hx ↦ ?_⟩, key⟩
  · exact key t ⟨x, hx⟩ ▸ Subtype.prop _
  · rw [key 0 ⟨x, hx⟩, Circle.exp_zero, one_smul]
  · rw [key (s + t) ⟨x, hx⟩, key t ⟨x, hx⟩, key s, Circle.exp_add, mul_smul]
  · rw [key (t + 2 * π) ⟨x, hx⟩, key t ⟨x, hx⟩, Circle.exp_add_two_pi]

/-- **Shrinking the ball.** The action on the closed ball restricts to the open ball, and there is
a shrunk ball for the two actions. -/
theorem exists_shrunkBall : ∃ (_ : MulAction Circle (openBall n))
    (_ : ContMDiffSMul (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Circle (openBall n))
    (Θ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (q : openBall n → ℝ),
    (∀ (g : Circle) (z : openBall n), ((g • z : openBall n) : EuclideanSpace ℝ (Fin n)) =
      (g • toClosedBall (z : EuclideanSpace ℝ (Fin n)) : Ball n)) ∧ ShrunkBall Θ q := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  obtain ⟨A, hA, hAD⟩ := exists_ballAction (n := n)
  obtain ⟨Θ, hΘ, hΘ0, hadd, hlt, hΘA, c, t₀, hc, ht₀, hrate⟩ := hA.exists_inward_flow
  -- The action on the open ball.
  have hnorm (g : Circle) (x : Ball n) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1) :
      ‖((g • x : Ball n) : EuclideanSpace ℝ (Fin n))‖ < 1 := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective g
    rw [← hAD]
    exact hA.norm_lt_one t hx
  have hnorm1 (g : Circle) (x : Ball n) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1) :
      ‖((g • x : Ball n) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective g
    rw [← hAD]
    exact hA.norm_eq_one t hx
  let ι : openBall n → Ball n := fun z ↦ ⟨z, ball_subset_closedBall z.2⟩
  have hι (z : openBall n) : toClosedBall (z : EuclideanSpace ℝ (Fin n)) = ι z :=
    toClosedBall_coe (ι z)
  let act : MulAction Circle (openBall n) :=
    { smul := fun g z ↦ ⟨(g • ι z : Ball n), mem_openBall.2 (hnorm g _ (mem_openBall.1 z.2))⟩
      one_smul := fun z ↦ by
        have h1 := congrArg Subtype.val (one_smul Circle (ι z))
        exact Subtype.ext h1
      mul_smul := fun g g' z ↦ by
        have h1 := congrArg Subtype.val (mul_smul g g' (ι z))
        exact Subtype.ext h1 }
  have hact (g : Circle) (z : openBall n) :
      ((g • z : openBall n) : EuclideanSpace ℝ (Fin n)) = (g • ι z : Ball n) := rfl
  have hsm : ContMDiffSMul (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Circle (openBall n) := by
    refine ⟨(ContMDiff.subtypeVal_comp_iff _ _).1 ?_⟩
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ ι :=
      contMDiff_iff_comp_subtypeVal_closedBall.2 contMDiff_subtype_val
    exact contMDiff_subtypeVal_closedBall.comp (contMDiff_fst.smul (h1.comp contMDiff_snd))
  have hinv (x : EuclideanSpace ℝ (Fin n)) : Θ (-1, Θ (1, x)) = x := by
    rw [← hadd, neg_add_cancel, hΘ0]
  have hinv' (x : EuclideanSpace ℝ (Fin n)) : Θ (1, Θ (-1, x)) = x := by
    rw [← hadd, add_neg_cancel, hΘ0]
  -- Equivariance of the flow.
  have heqv (g : Circle) (x : Ball n) (t : ℝ) (ht : 0 ≤ t) (z : openBall n)
      (hz : (z : EuclideanSpace ℝ (Fin n)) = Θ (t, x)) :
      ((g • z : openBall n) : EuclideanSpace ℝ (Fin n)) = Θ (t, (g • x : Ball n)) := by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective g
    rw [hact, ← hAD, ← hAD, hΘA s t x ht (mem_closedBall_zero_iff.1 x.2)]
    exact congrArg (fun y ↦ A (s, y)) hz
  have hcoe (g : Circle) (z : openBall n) (hz : ‖Θ (-1, z)‖ ≤ 1) :
      Θ (-1, (g • z : openBall n)) = (g • toClosedBall (Θ (-1, z)) : Ball n) := by
    rw [heqv g (toClosedBall (Θ (-1, z))) 1 zero_le_one z (by rw [coe_toClosedBall hz, hinv']),
      hinv]
  have hle (g : Circle) (z : openBall n) (hz : ‖Θ (-1, z)‖ ≤ 1) :
      ‖Θ (-1, (g • z : openBall n))‖ ≤ 1 := by
    rw [hcoe g z hz]
    exact mem_closedBall_zero_iff.1 (Subtype.prop _)
  have hle' (g : Circle) (z : openBall n) (hz : ¬ ‖Θ (-1, z)‖ ≤ 1) :
      ¬ ‖Θ (-1, (g • z : openBall n))‖ ≤ 1 := fun h ↦
    hz (by simpa only [inv_smul_smul] using hle g⁻¹ _ h)
  -- The invariant function.
  let ρ : openBall n → ℝ := fun z ↦ ‖Θ (-1, z)‖ ^ 2
  have hρ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ ρ :=
    ((hΘ.comp (contDiff_prodMk_right (-1 : ℝ))).norm_sq ℝ).contMDiff.comp contMDiff_subtype_val
  obtain ⟨q, hq, hqG, hqb⟩ := exists_invariant_average (𝓡 1) (G := Circle) hρ
  have hcont : ContinuousSMul Circle (openBall n) := ⟨hsm.contMDiff_smul.continuous⟩
  have hbd (z : openBall n) : ∃ g₁ g₂ : Circle, ρ (g₁ • z) ≤ q z ∧ q z ≤ ρ (g₂ • z) := by
    have h1 : Continuous fun g : Circle ↦ ρ (g • z) :=
      hρ.continuous.comp (continuous_id.smul continuous_const)
    obtain ⟨g₁, -, h₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty h1.continuousOn
    obtain ⟨g₂, -, h₂⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h1.continuousOn
    exact ⟨g₁, g₂, hqb z _ _ fun g ↦ ⟨h₁ (mem_univ g), h₂ (mem_univ g)⟩⟩
  have hsq {a : ℝ} (ha : 0 ≤ a) : a ^ 2 ≤ 1 ↔ a ≤ 1 := sq_le_one_iff₀ ha
  have hq1 (z : openBall n) : q z ≤ 1 ↔ ‖Θ (-1, z)‖ ≤ 1 := by
    obtain ⟨g₁, g₂, h₁, h₂⟩ := hbd z
    refine ⟨fun h ↦ ?_, fun h ↦ h₂.trans ((hsq (norm_nonneg _)).2 (hle g₂ z h))⟩
    by_contra h3
    exact hle' g₁ z h3 ((hsq (norm_nonneg _)).1 (h₁.trans h))
  have hq2 (z : openBall n) : q z = 1 ↔ ‖Θ (-1, z)‖ = 1 := by
    obtain ⟨g₁, g₂, h₁, h₂⟩ := hbd z
    constructor
    · intro h
      have h3 := (hq1 z).1 h.le
      refine h3.eq_of_not_lt fun h4 ↦ ?_
      have h5 : ‖Θ (-1, (g₂ • z : openBall n))‖ < 1 := by
        rw [hcoe g₂ z h3]
        exact hnorm g₂ _ (by rwa [coe_toClosedBall h3])
      exact absurd (h.symm.trans_le h₂) (not_le.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h5))
    · intro h
      have h5 (g : Circle) : ρ (g • z) = 1 := by
        change ‖Θ (-1, (g • z : openBall n))‖ ^ 2 = 1
        rw [hcoe g z h.le, hnorm1 g _ (by rwa [coe_toClosedBall h.le]), one_pow]
      exact le_antisymm (h₂.trans_eq (h5 g₂)) ((h5 g₁).symm.trans_le h₁)
  refine ⟨act, hsm, Θ, q, fun g z ↦ by rw [hι]; rfl, hΘ, hinv, hinv',
    fun x hx ↦ hlt 1 x one_pos hx, fun g x z hz ↦ heqv g x 1 zero_le_one z hz, hq, hqG,
    fun z hz hcrit ↦ ?_, hq1, hq2⟩
  -- Along the flow the function decreases at a positive rate.
  have hz1 := (hq2 z).1 hz
  have hzn := mem_openBall.1 z.2
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Θ (t, z)
  have hγ0 : γ 0 = z := hΘ0 z
  have hγ : ContDiff ℝ ∞ γ := hΘ.comp (contDiff_prodMk_left _)
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) q (toOpenBall (γ 0)) 0 := by
    rw [hγ0, toOpenBall_coe]
    exact hcrit ▸ (hq.mdifferentiable (by simp) z).hasMFDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun t ↦ toOpenBall (γ t)) 0 := by
    refine MDifferentiableAt.comp (0 : ℝ) (g := toOpenBall) (f := γ) ?_
      ((hγ.differentiable (by simp)) 0).mdifferentiableAt
    exact (contMDiffOn_toOpenBall.contMDiffAt (Metric.isOpen_ball.mem_nhds
      (by rw [hγ0]; exact z.2))).mdifferentiableAt (by simp)
  have h3 : HasDerivAt (fun t ↦ q (toOpenBall (γ t))) 0 0 := by
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ q (toOpenBall (γ t))) 0 (0 : ℝ →L[ℝ] ℝ) :=
      (h1.comp (0 : ℝ) h2.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.zero_comp _)
    have h5 : HasFDerivAt (fun t ↦ q (toOpenBall (γ t))) (0 : ℝ →L[ℝ] ℝ) 0 := h4.hasFDerivAt
    simpa using h5.hasDerivAt
  have h4 (t : ℝ) (ht : t ∈ Ioo 0 t₀) : slope (fun t ↦ q (toOpenBall (γ t))) 0 t ≤ -c := by
    have h5 : ‖γ t‖ < 1 := hlt t z ht.1 hzn.le
    have h6 : q (toOpenBall (γ t)) ≤ 1 - c * t := by
      obtain ⟨-, g, -, hg⟩ := hbd (toOpenBall (γ t))
      refine hg.trans ?_
      have h7 : (toOpenBall (γ t) : EuclideanSpace ℝ (Fin n)) =
          Θ (t + 1, toClosedBall (Θ (-1, z))) := by
        rw [coe_toOpenBall h5, coe_toClosedBall hz1.le, hadd, hinv']
      change ‖Θ (-1, (g • toOpenBall (γ t) : openBall n))‖ ^ 2 ≤ _
      rw [heqv g _ (t + 1) (by linarith [ht.1]) _ h7, ← hadd, neg_add_cancel_comm_assoc]
      exact hrate t (Ioo_subset_Icc_self ht) _ (hnorm1 g _ (by rwa [coe_toClosedBall hz1.le]))
    rw [slope_def_field, hγ0, toOpenBall_coe, hz, sub_zero, div_le_iff₀ ht.1]
    linarith
  have h5 := le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.1 h3).2
    (mem_of_superset (Ioo_mem_nhdsGT ht₀) h4)
  linarith

end TopComb.SemifreeDisks
