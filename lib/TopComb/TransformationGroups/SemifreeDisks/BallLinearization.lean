module

public import TopComb.TransformationGroups.ContractibleManifolds.OrthogonalActions
public import TopComb.TransformationGroups.SemifreeDisks.DiskLinearization
public import TopComb.TransformationGroups.SemifreeDisks.ShrunkBall

/-!
# Semifree circle actions on disks

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.9.1 (p. 347): a smooth semifree
action of the circle on the closed unit ball `Dⁿ`, `n ≥ 7`, whose fixed point set is a smoothly
embedded disk `Dᵏ` is smoothly equivalent to an orthogonal action. Actions, embeddings and the
equivalence are smooth up to the boundary, in the sense of manifolds with boundary. The embedding is
arbitrary in the interior; that it meets the boundary sphere of `Dⁿ` in the boundary sphere of `Dᵏ`
is a consequence. All dimensions `k ≤ n` are included.

* `exists_orthogonal_ball`: the theorem for a disk that is given by a smooth map of the ambient
  Euclidean spaces;
* `exists_orthogonal_ball_of_immersion`: the theorem for an injective immersion `Dᵏ → Dⁿ`, `k ≥ 1`;
* `exists_orthogonal_ball_of_isSmoothEmbedding`: the theorem for a smooth embedding, `k ≥ 1`;
* `exists_orthogonal_ball_of_fixedPoint`: the theorem for one fixed point, `k = 0`.
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric TopologicalSpace TauCeti
open scoped ContDiff Manifold Real
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeDisks

variable {n : ℕ}

namespace ShrunkBall

variable [MulAction Circle (Ball n)] [MulAction Circle (openBall n)]
  {Θ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : openBall n → ℝ}
  (h : ShrunkBall Θ q)

include h

theorem smooth_one : ContDiff ℝ ∞ fun x ↦ Θ (1, x) := h.smooth.comp (contDiff_prodMk_right _)

theorem smooth_neg_one : ContDiff ℝ ∞ fun x ↦ Θ (-1, x) := h.smooth.comp (contDiff_prodMk_right _)

/-- The closed ball is homeomorphic to the set `q ≤ 1`. -/
def homeomorph : Ball n ≃ₜ {z : openBall n // q z ≤ 1} where
  toFun x := ⟨⟨Θ (1, x), mem_openBall.2 (h.norm_lt x (mem_closedBall_zero_iff.1 x.2))⟩,
    (h.le_one_iff _).2 (by
      change ‖Θ (-1, Θ (1, x))‖ ≤ 1
      rw [h.left_inv]
      exact mem_closedBall_zero_iff.1 x.2)⟩
  invFun z := ⟨Θ (-1, z.1), mem_closedBall_zero_iff.2 ((h.le_one_iff _).1 z.2)⟩
  left_inv x := Subtype.ext (h.left_inv x)
  right_inv z := Subtype.ext (Subtype.ext (h.right_inv z.1))
  continuous_toFun :=
    ((h.smooth_one.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (h.smooth_neg_one.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- The unit sphere is homeomorphic to the set `q = 1`. -/
def sphereHomeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ {z : openBall n // q z = 1} where
  toFun x := ⟨⟨Θ (1, x), mem_openBall.2 (h.norm_lt x (mem_sphere_zero_iff_norm.1 x.2).le)⟩,
    (h.eq_one_iff _).2 (by
      change ‖Θ (-1, Θ (1, x))‖ = 1
      rw [h.left_inv]
      exact mem_sphere_zero_iff_norm.1 x.2)⟩
  invFun z := ⟨Θ (-1, z.1), mem_sphere_zero_iff_norm.2 ((h.eq_one_iff _).1 z.2)⟩
  left_inv x := Subtype.ext (h.left_inv x)
  right_inv z := Subtype.ext (Subtype.ext (h.right_inv z.1))
  continuous_toFun :=
    ((h.smooth_one.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (h.smooth_neg_one.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- Fixed points of the shrunk ball. -/
theorem fixed_iff (x : Ball n) (z : openBall n)
    (hz : (z : EuclideanSpace ℝ (Fin n)) = Θ (1, x)) (g : Circle) : g • z = z ↔ g • x = x := by
  rw [Subtype.ext_iff, Subtype.ext_iff, h.equivariant g x z hz, hz]
  exact (LeftInverse.injective (f := fun x ↦ Θ (1, x)) (g := fun x ↦ Θ (-1, x)) h.left_inv).eq_iff

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **The fixed disk in the shrunk ball.** -/
theorem fixedDisk {j : U → EuclideanSpace ℝ (Fin n)} (hj : ContDiff ℝ ∞ j)
    (hmaps : MapsTo j (closedBall 0 1) (closedBall 0 1)) (hinj : InjOn j (closedBall 0 1))
    (himm : ∀ y ∈ closedBall (0 : U) 1, Injective (fderiv ℝ j y))
    (hfix : ∀ x : Ball n, (∀ g : Circle, g • x = x) ↔
      (x : EuclideanSpace ℝ (Fin n)) ∈ j '' closedBall 0 1) :
    FixedDisk 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q {y | ‖Θ (1, j y)‖ < 1}
      fun y ↦ toOpenBall (Θ (1, j y)) := by
  have hjc : ContDiff ℝ ∞ fun y ↦ Θ (1, j y) := h.smooth_one.comp hj
  have hjD {y : U} (hy : y ∈ closedBall (0 : U) 1) : ‖j y‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (hmaps hy)
  have hΩ : IsOpen {y | ‖Θ (1, j y)‖ < 1} := isOpen_lt hjc.continuous.norm continuous_const
  have hsub : closedBall 0 1 ⊆ {y | ‖Θ (1, j y)‖ < 1} := fun y hy ↦ h.norm_lt _ (hjD hy)
  have hsm : ContMDiffOn 𝓘(ℝ, U) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun y ↦ toOpenBall (Θ (1, j y))) {y | ‖Θ (1, j y)‖ < 1} :=
    contMDiffOn_toOpenBall.comp hjc.contMDiff.contMDiffOn fun y hy ↦ mem_ball_zero_iff.2 hy
  refine ⟨h.smooth_fun, h.invariant, h.regular, hΩ, hsub, hsm, fun y hy y' hy' hyy' ↦ ?_,
    fun y hy ↦ ?_, fun z ↦ ?_⟩
  · have h1 := congrArg Subtype.val hyy'
    change ((toOpenBall (Θ (1, j y)) : openBall n) : EuclideanSpace ℝ (Fin n)) =
      (toOpenBall (Θ (1, j y')) : openBall n) at h1
    rw [coe_toOpenBall (hsub hy), coe_toOpenBall (hsub hy')] at h1
    exact hinj hy hy' (by rw [← h.left_inv (j y), h1, h.left_inv])
  · have h1 : MDifferentiableAt 𝓘(ℝ, U) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun y ↦ toOpenBall (Θ (1, j y))) y :=
      (hsm.contMDiffAt (hΩ.mem_nhds (hsub hy))).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun z : openBall n ↦ Θ (-1, z)) (toOpenBall (Θ (1, j y))) :=
      (h.smooth_neg_one.contMDiff.comp contMDiff_subtype_val).mdifferentiable (by simp) _
    have h3 : HasMFDerivAt 𝓘(ℝ, U) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) j y (fderiv ℝ j y) :=
      (hj.differentiable (by simp) y).hasFDerivAt.hasMFDerivAt
    have h4 := (h2.hasMFDerivAt.comp y h1.hasMFDerivAt).congr_of_eventuallyEq (f₁ := j) (by
      filter_upwards [hΩ.mem_nhds (hsub hy)] with w hw
      change j w = Θ (-1, (toOpenBall (Θ (1, j w)) : openBall n))
      rw [coe_toOpenBall hw, h.left_inv])
    have h5 := hasMFDerivAt_unique h3 h4
    intro v w hvw
    refine himm y hy ((DFunLike.congr_fun h5 v).trans (Eq.trans ?_ (DFunLike.congr_fun h5 w).symm))
    exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun z : openBall n ↦ Θ (-1, z)) (toOpenBall (Θ (1, j y)))) hvw
  · constructor
    · rintro ⟨hz, hqz⟩
      have h1 := (h.le_one_iff z).1 hqz
      have h2 : (z : EuclideanSpace ℝ (Fin n)) = Θ (1, toClosedBall (Θ (-1, z))) := by
        rw [coe_toClosedBall h1, h.right_inv]
      obtain ⟨y, hy, hyz⟩ := (hfix _).1 fun g ↦ (h.fixed_iff _ z h2 g).1 (hz g)
      refine ⟨y, hy, ?_⟩
      change toOpenBall (Θ (1, j y)) = z
      rw [hyz, ← h2, toOpenBall_coe]
    · rintro ⟨y, hy, rfl⟩
      have h2 : ((toOpenBall (Θ (1, j y)) : openBall n) : EuclideanSpace ℝ (Fin n)) =
          Θ (1, (⟨j y, mem_closedBall_zero_iff.2 (hjD hy)⟩ : Ball n)) := coe_toOpenBall (hsub hy)
      refine ⟨fun g ↦ (h.fixed_iff _ _ h2 g).2 ((hfix _).2 (mem_image_of_mem j hy) g), ?_⟩
      rw [h.le_one_iff, h2, h.left_inv]
      exact hjD hy

end ShrunkBall
theorem simplyConnectedSpace_sphere_of_three_le (h3 : 3 ≤ n) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain _ | n := n
  · omega
  · exact simplyConnectedSpace_sphere_euclideanSpace (by omega)

variable [NeZero n] [MulAction Circle (Ball n)] [ContMDiffSMul (𝓡 1) (𝓡∂ n) ∞ Circle (Ball n)]

/-- **Semifree circle actions on disks**, for a fixed disk that is given by a smooth map `j` of
Euclidean spaces (Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.9.1, p. 347).
A smooth semifree action of the circle on `Dⁿ`, `n ≥ 7`, whose fixed point set is the image of the
closed unit ball under `j`, injective and immersive on this ball, is equivalent to an orthogonal
action by a diffeomorphism of `Dⁿ`. -/
theorem exists_orthogonal_ball (h7 : 7 ≤ n)
    (hsemi : ∀ x : Ball n, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {j : U → EuclideanSpace ℝ (Fin n)} (hj : ContDiff ℝ ∞ j)
    (hmaps : MapsTo j (closedBall 0 1) (closedBall 0 1)) (hinj : InjOn j (closedBall 0 1))
    (himm : ∀ y ∈ closedBall (0 : U) 1, Injective (fderiv ℝ j y))
    (hfix : ∀ x : Ball n, (∀ g : Circle, g • x = x) ↔
      (x : EuclideanSpace ℝ (Fin n)) ∈ j '' closedBall 0 1) :
    ∃ (σ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ) (F : Ball n ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Ball n),
      Continuous σ ∧ ∀ (g : Circle) (x : Ball n),
        (F (g • x) : EuclideanSpace ℝ (Fin n)) = orthogonalOp σ g (F x) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  obtain ⟨_, _, Θ, q, hact, h⟩ := exists_shrunkBall (n := n)
  let φ : Ball n → openBall n := fun x ↦ (h.homeomorph x).1
  have hφ (x : Ball n) : (φ x : EuclideanSpace ℝ (Fin n)) = Θ (1, x) := rfl
  by_cases hne : ∃ (g : Circle) (z : openBall n), g • z ≠ z
  · have hcl (z : openBall n) : (toClosedBall (z : EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n)) = z := coe_toClosedBall (mem_openBall.1 z.2).le
    have hactf (g : Circle) (z : openBall n) : g • z = z ↔
        g • toClosedBall (z : EuclideanSpace ℝ (Fin n)) = toClosedBall z := by
      rw [Subtype.ext_iff, Subtype.ext_iff, hact, hcl]
    have hsemi' (z : openBall n) :
        (∀ g : Circle, g • z = z) ∨ ∀ g : Circle, g • z = z → g = 1 := by
      simpa only [hactf] using hsemi (toClosedBall z)
    have : PreconnectedSpace (openBall n) :=
      Subtype.preconnectedSpace (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
    have : LocallyCompactSpace (openBall n) := (openBall n).2.locallyCompactSpace
    have hc : CompactSpace {z : openBall n // q z ≤ 1} := h.homeomorph.compactSpace
    have : ContractibleSpace (Ball n) :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
        ⟨0, mem_closedBall_self zero_le_one⟩
    have := simplyConnectedSpace_sphere_of_three_le (n := n) (by omega)
    obtain ⟨V, _, _, _, _, _, _, hdim, hiso, e, he, hes, heq, het, hen, heG⟩ :=
      (h.fixedDisk hj hmaps hinj himm hfix).exists_linearization
        (by rwa [finrank_euclideanSpace_fin]) hsemi' hne (isCompact_iff_compactSpace.2 hc)
        h.homeomorph.symm.contractibleSpace
        h.sphereHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    rw [finrank_euclideanSpace_fin] at hdim
    obtain ⟨σ, L, hσ, hL⟩ := exists_orthogonalOp_of_norm_map hdim
      (Representation.ofDistribMulAction ℝ Circle V) hiso
      fun v ↦ continuous_id.smul continuous_const
    have hφq (x : Ball n) : q (φ x) ≤ 1 := (h.homeomorph x).2
    have hφe (x : Ball n) : φ x ∈ e.source := heq (hφq x)
    have hy (y : Ball n) : L.symm y ∈ closedBall (0 : V) 1 := by
      rw [mem_closedBall_zero_iff, L.symm.norm_map]
      exact mem_closedBall_zero_iff.1 y.2
    have hφs : ContMDiff (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ :=
      (ContMDiff.subtypeVal_comp_iff _ _).1
        (h.smooth_one.contMDiff.comp contMDiff_subtypeVal_closedBall)
    let G : Ball n → Ball n := fun y ↦ ⟨Θ (-1, e.symm (L.symm y)), by
      rw [mem_closedBall_zero_iff, ← h.le_one_iff, ← hen _ (e.map_target (het (hy y))),
        e.right_inv (het (hy y))]
      exact mem_closedBall_zero_iff.1 (hy y)⟩
    have hG (y : Ball n) : φ (G y) = e.symm (L.symm y) := Subtype.ext (h.right_inv _)
    let F : Ball n ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Ball n :=
      { toFun := fun x ↦ ⟨L (e (φ x)), by
          rw [mem_closedBall_zero_iff, L.norm_map]
          exact (hen _ (hφe x)).2 (hφq x)⟩
        invFun := G
        left_inv := fun x ↦ Subtype.ext (by
          change Θ (-1, e.symm (L.symm (L (e (φ x))))) = x
          rw [L.symm_apply_apply, e.left_inv (hφe x), hφ, h.left_inv])
        right_inv := fun y ↦ Subtype.ext (by
          change L (e (φ (G y))) = y
          rw [hG, e.right_inv (het (hy y)), L.apply_symm_apply])
        contMDiff_toFun := contMDiff_iff_comp_subtypeVal_closedBall.2
          (L.contDiff.contMDiff.comp (he.comp_contMDiff hφs hφe))
        contMDiff_invFun := contMDiff_iff_comp_subtypeVal_closedBall.2
          ((h.smooth_neg_one.contMDiff.comp contMDiff_subtype_val).comp
            (hes.comp_contMDiff (L.symm.contDiff.contMDiff.comp contMDiff_subtypeVal_closedBall)
              fun y ↦ het (hy y))) }
    refine ⟨σ, F, hσ, fun g x ↦ ?_⟩
    change L (e (φ (g • x))) = orthogonalOp σ g (L (e (φ x)))
    have h1 : φ (g • x) = g • φ x := Subtype.ext (h.equivariant g x (φ x) (hφ x)).symm
    rw [h1, (heG g _ (hφe x)).2, ← hL]
    rfl
  · push Not at hne
    refine ⟨1, Diffeomorph.refl _ _ _, continuous_const, fun g x ↦ ?_⟩
    have h1 : g • x = x := (h.fixed_iff x (φ x) (hφ x) g).1 (hne g _)
    change ((g • x : Ball n) : EuclideanSpace ℝ (Fin n)) = orthogonalOp 1 g x
    rw [h1]
    exact (orthogonalOp_one (1 : Circle →* Matrix.orthogonalGroup (Fin n) ℝ) ▸ rfl)

/-- **Semifree circle actions on disks** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.9.1, p. 347), for an injective immersion. A smooth semifree action of the circle on `Dⁿ`,
`n ≥ 7`, whose fixed point set is the image of an injective immersion `j` of `Dᵏ`, `k ≥ 1`, is
equivalent to an orthogonal action by a diffeomorphism of `Dⁿ`. -/
theorem exists_orthogonal_ball_of_immersion (h7 : 7 ≤ n)
    (hsemi : ∀ x : Ball n, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    {k : ℕ} [NeZero k] {j : Ball k → Ball n} (hj : ContMDiff (𝓡∂ k) (𝓡∂ n) ∞ j)
    (hinj : Injective j) (himm : ∀ y, Injective (mfderiv (𝓡∂ k) (𝓡∂ n) j y))
    (hfix : ∀ x : Ball n, (∀ g : Circle, g • x = x) ↔ x ∈ range j) :
    ∃ (σ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ) (F : Ball n ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Ball n),
      Continuous σ ∧ ∀ (g : Circle) (x : Ball n),
        (F (g • x) : EuclideanSpace ℝ (Fin n)) = orthogonalOp σ g (F x) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  -- The smooth extension of the embedding.
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      (j (toClosedBall p.2) : EuclideanSpace ℝ (Fin n))) (univ ×ˢ closedBall 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiff_subtypeVal_closedBall.comp hj).comp_contMDiffOn
      (contMDiffOn_toClosedBall.comp contDiff_snd.contMDiff.contMDiffOn fun p hp ↦ hp.2)
  obtain ⟨f, hf, hfj⟩ := exists_contDiff_extension_closedBall h1
  let i : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := fun y ↦ f (0, y)
  have hi : ContDiff ℝ ∞ i := hf.comp (contDiff_prodMk_right _)
  have hij (y : Ball k) : i y = j y := by
    change f (0, y) = _
    rw [hfj 0 y y.2, toClosedBall_coe]
  refine exists_orthogonal_ball h7 hsemi hi (fun y hy ↦ hij ⟨y, hy⟩ ▸ Subtype.prop _)
    (fun y hy y' hy' h ↦ ?_) (fun y hy ↦ ?_) fun x ↦ (hfix x).trans ⟨?_, ?_⟩
  · rw [hij ⟨y, hy⟩, hij ⟨y', hy'⟩] at h
    exact congrArg Subtype.val (hinj (Subtype.ext h))
  · let y' : Ball k := ⟨y, hy⟩
    let e := subtypeValClosedBallTangentEquiv (n := k) y'
    have he (w : TangentSpace (𝓡∂ k) y') :
        e w = mfderiv (𝓡∂ k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) Subtype.val y' w :=
      DFunLike.congr_fun (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := k) y') w
    have h2 := ((contMDiff_subtypeVal_closedBall (E := EuclideanSpace ℝ (Fin n)) (n := n)
      (k := ∞)).mdifferentiable (by simp) (j y')).hasMFDerivAt.comp y'
      (hj.mdifferentiable (by simp) y').hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) i
        (y' : EuclideanSpace ℝ (Fin k)) (fderiv ℝ i y) :=
      (hi.differentiable (by simp) y).hasFDerivAt.hasMFDerivAt
    have h4 := h3.comp y' ((contMDiff_subtypeVal_closedBall (E := EuclideanSpace ℝ (Fin k))
      (n := k) (k := ∞)).mdifferentiable (by simp) y').hasMFDerivAt
    have h5 : i ∘ Subtype.val = Subtype.val ∘ j := funext hij
    rw [h5] at h4
    have h6 := hasMFDerivAt_unique h4 h2
    intro v v' hv
    obtain ⟨w, rfl⟩ := e.surjective v
    obtain ⟨w', rfl⟩ := e.surjective v'
    rw [he, he] at hv
    refine congrArg e (himm y' (injective_mfderiv_subtypeVal_closedBall (n := n) (j y') ?_))
    exact (DFunLike.congr_fun h6 w).symm.trans (hv.trans (DFunLike.congr_fun h6 w'))
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.2, hij y⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨⟨y, hy⟩, Subtype.ext ((hij ⟨y, hy⟩).symm.trans hyx)⟩

/-- **Semifree circle actions on disks** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.9.1, p. 347). A smooth semifree action of the circle on `Dⁿ`, `n ≥ 7`, whose fixed point
set is a smoothly embedded disk `Dᵏ`, `k ≥ 1`, is equivalent to an orthogonal action by a
diffeomorphism of `Dⁿ`. -/
theorem exists_orthogonal_ball_of_isSmoothEmbedding (h7 : 7 ≤ n)
    (hsemi : ∀ x : Ball n, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    {k : ℕ} [NeZero k] {j : Ball k → Ball n} (hj : IsSmoothEmbedding (𝓡∂ k) (𝓡∂ n) ∞ j)
    (hfix : ∀ x : Ball n, (∀ g : Circle, g • x = x) ↔ x ∈ range j) :
    ∃ (σ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ) (F : Ball n ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Ball n),
      Continuous σ ∧ ∀ (g : Circle) (x : Ball n),
        (F (g • x) : EuclideanSpace ℝ (Fin n)) = orthogonalOp σ g (F x) :=
  exists_orthogonal_ball_of_immersion h7 hsemi hj.contMDiff hj.isEmbedding.injective
    (fun y ↦ hj.isImmersion.mfderiv_injective (by simp) y) hfix

/-- **Semifree circle actions on disks with one fixed point** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.9.1 with `k = 0`, p. 347). A smooth semifree action of the circle
on `Dⁿ`, `n ≥ 7`, with exactly one fixed point is equivalent to an orthogonal action by a
diffeomorphism of `Dⁿ`. -/
theorem exists_orthogonal_ball_of_fixedPoint (h7 : 7 ≤ n)
    (hsemi : ∀ x : Ball n, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (x₀ : Ball n) (hfix : ∀ x : Ball n, (∀ g : Circle, g • x = x) ↔ x = x₀) :
    ∃ (σ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ) (F : Ball n ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Ball n),
      Continuous σ ∧ ∀ (g : Circle) (x : Ball n),
        (F (g • x) : EuclideanSpace ℝ (Fin n)) = orthogonalOp σ g (F x) := by
  refine exists_orthogonal_ball h7 hsemi (U := EuclideanSpace ℝ (Fin 0))
    (j := fun _ ↦ (x₀ : EuclideanSpace ℝ (Fin n))) contDiff_const (fun _ _ ↦ x₀.2)
    (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
    fun x ↦ (hfix x).trans ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  · rintro ⟨_, _, h⟩
    exact (Subtype.ext h).symm

end TopComb.SemifreeDisks
