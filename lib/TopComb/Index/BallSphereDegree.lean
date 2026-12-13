module

public import TopComb.Index.BoundaryDegree
public import TopComb.Index.SphereDegree
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product

@[expose] public section

/-!
# The degree on the boundary of `Bⁿ⁺¹ × Sⁿ`

The compact manifold with boundary `W = Bⁿ⁺¹ × Sⁿ` (`BallSphere n`, the closed unit ball of
`ℝⁿ⁺¹` times the unit sphere) has interior `ℝⁿ⁺¹ × Sⁿ` (`BallSphereInt n`, embedded by the
homeomorphism `Homeomorph.unitBall` of `ℝⁿ⁺¹` onto the open ball, `ballSphereι`), a manifold
modelled on `ℝⁿ⁺¹ × ℝⁿ` with the product charts, orientable for `n ≥ 2`
(`nonempty_orientation_ballSphereInt`), and boundary `Sⁿ × Sⁿ = Fin 2 → Sⁿ`
(`ballSphereBoundary`), collared by `((x, y), t) ↦ ((1 − t) x, y)` (`isCollared_ballSphere`).

For a continuous map `φ : W → V` to a real inner product space of dimension `2n + 1` without zeros
on the boundary, the degree of `φ/|φ| : Sⁿ × Sⁿ → S(V)` is, up to a sign depending only on the
orientations, the local degree of `φ` on the interior at `0`
(`TopComb.BallSphereDegree.degree_ballSphere_eq`). This is the first step of the proof of
Lemma 5.6 of P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Topology of the
Grünbaum–Hadwiger–Ramos hyperplane mass partition problem* (arXiv:1502.02975), with
`W = {(H₁, H₂) | H₁ has the origin on its positive side, H₂ is linear} ≅ B^d × S^{d−1}`,
`d = n + 1`.
-/

noncomputable section

open Metric Module Set Topology TauCeti TopComb.BoundaryDegree

namespace TopComb.BallSphereDegree

variable (n : ℕ)

/-- `W = Bⁿ⁺¹ × Sⁿ`. -/
abbrev BallSphere := (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × Examples.Sphere n

/-- The interior `ℝⁿ⁺¹ × Sⁿ` of `W`. -/
abbrev BallSphereInt := EuclideanSpace ℝ (Fin (n + 1)) × Examples.Sphere n

/-- The model `ℝⁿ⁺¹ × ℝⁿ` of the interior. -/
abbrev BallSphereModel := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)

/-- `ℝⁿ⁺¹ × Sⁿ` as a manifold modelled on `ℝⁿ⁺¹ × ℝⁿ`, with the product charts
(`prodChartedSpace`; its model `ModelProd` is the product as a type). -/
instance instChartedSpaceBallSphereInt : ChartedSpace (BallSphereModel n) (BallSphereInt n) :=
  prodChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))
    (EuclideanSpace ℝ (Fin n)) (Examples.Sphere n)

theorem finrank_ballSphereModel : finrank ℝ (BallSphereModel n) = n + 1 + n := by
  rw [Module.finrank_prod]
  simp

instance : CompactSpace (BallSphere n) := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  infer_instance

/-- **The interior `ℝⁿ⁺¹ × Sⁿ` is orientable for `n ≥ 2`.** -/
theorem nonempty_orientation_ballSphereInt {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (HomologicalOrientation (BallSphereInt n) (BallSphereModel n) (n + 1 + n)) := by
  have : SimplyConnectedSpace (Examples.Sphere n) :=
    SphereDegree.simplyConnectedSpace_examplesSphere hn
  have : SimplyConnectedSpace (BallSphereInt n) := inferInstance
  exact HomologicalOrientation.nonempty_of_simplyConnectedSpace (finrank_ballSphereModel n)

/-! ### The interior and the boundary -/

/-- The embedding of the interior, `(x, y) ↦ (x / √(1 + |x|²), y)`. -/
def ballSphereι (p : BallSphereInt n) : BallSphere n :=
  (⟨Homeomorph.unitBall p.1, ball_subset_closedBall (Homeomorph.unitBall p.1).2⟩, p.2)

theorem isOpenEmbedding_ballSphereι : IsOpenEmbedding (ballSphereι n) := by
  have h1 : IsOpenEmbedding (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      (⟨Homeomorph.unitBall x, ball_subset_closedBall (Homeomorph.unitBall x).2⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
    have hb : IsOpenEmbedding (Set.inclusion (ball_subset_closedBall (x := (0 :
        EuclideanSpace ℝ (Fin (n + 1)))) (ε := 1))) :=
      IsOpenEmbedding.inclusion _ (isOpen_ball.preimage continuous_subtype_val)
    exact hb.comp (Homeomorph.unitBall).isOpenEmbedding
  exact h1.prodMap IsOpenEmbedding.id

theorem range_ballSphereι :
    range (ballSphereι n) = {x : BallSphere n | ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact mem_ball_zero_iff.1 (Homeomorph.unitBall p.1).2
  · intro hx
    refine ⟨(Homeomorph.unitBall.symm ⟨x.1, mem_ball_zero_iff.2 hx⟩, x.2), ?_⟩
    simp [ballSphereι]

theorem mem_compl_range_ballSphereι {x : BallSphere n} :
    x ∈ (range (ballSphereι n))ᶜ ↔ ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  rw [range_ballSphereι, mem_compl_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 x.1.2) h, fun h => h.ge⟩

/-- The boundary `∂W = Sⁿ × Sⁿ` of `W`. -/
abbrev BallSphereBdry := ((range (ballSphereι n))ᶜ : Set (BallSphere n))

/-- `∂W ≅ Sⁿ × Sⁿ`. -/
def ballSphereBdryProd : BallSphereBdry n ≃ₜ Examples.Sphere n × Examples.Sphere n where
  toFun b := (⟨b.1.1.1, mem_sphere_zero_iff_norm.2 ((mem_compl_range_ballSphereι n).1 b.2)⟩,
    b.1.2)
  invFun y := ⟨(⟨y.1, sphere_subset_closedBall y.1.2⟩, y.2),
    (mem_compl_range_ballSphereι n).2 (mem_sphere_zero_iff_norm.1 y.1.2)⟩
  left_inv b := rfl
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `∂W ≅ (Sⁿ)² = Fin 2 → Sⁿ`. -/
def ballSphereBoundary : BallSphereBdry n ≃ₜ (Fin 2 → Examples.Sphere n) :=
  (ballSphereBdryProd n).trans (Homeomorph.piFinTwo fun _ => Examples.Sphere n).symm

theorem ballSphereBoundary_symm_apply (y : Fin 2 → Examples.Sphere n) :
    (((ballSphereBoundary n).symm y : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1))) = y 0 ∧
      ((ballSphereBoundary n).symm y : BallSphere n).2 = y 1 :=
  ⟨rfl, rfl⟩

/-- The boundary as a manifold modelled on `Fin 2 → ℝⁿ`, by `ballSphereBoundary`. -/
instance instChartedSpaceBallSphereBdry :
    ChartedSpace (Fin 2 → EuclideanSpace ℝ (Fin n)) (BallSphereBdry n) :=
  (ballSphereBoundary n).symm.chartedSpace

/-! ### The collar of the boundary -/

/-- The points of `W` off the core `{0} × Sⁿ`. -/
abbrev BallSphereCollar := {x : BallSphere n // (x.1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0}

theorem norm_smul_bdry (b : BallSphereBdry n) (t : Ico (0 : ℝ) 1) :
    ‖(1 - (t : ℝ)) • ((b : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 - t := by
  rw [norm_smul, (mem_compl_range_ballSphereι n).1 b.2, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith [t.2.2])]

/-- `∂W × [0, 1) ≅ W ∖ ({0} × Sⁿ)`, `((x, y), t) ↦ ((1 − t) x, y)`. -/
def collarHomeomorph : BallSphereBdry n × Ico (0 : ℝ) 1 ≃ₜ BallSphereCollar n where
  toFun p := ⟨(⟨(1 - (p.2 : ℝ)) • ((p.1 : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1))),
      mem_closedBall_zero_iff.2 (by rw [norm_smul_bdry]; linarith [p.2.2.1])⟩,
      (p.1 : BallSphere n).2),
    fun h => by
      have := norm_smul_bdry n p.1 p.2
      rw [show (1 - (p.2 : ℝ)) • ((p.1 : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1))) = 0
        from h, norm_zero] at this
      linarith [p.2.2.2]⟩
  invFun x := (⟨(⟨‖(x.1.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
        (x.1.1 : EuclideanSpace ℝ (Fin (n + 1))),
      mem_closedBall_zero_iff.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.2 x.2)])⟩, x.1.2),
      (mem_compl_range_ballSphereι n).2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)])⟩,
    ⟨1 - ‖(x.1.1 : EuclideanSpace ℝ (Fin (n + 1)))‖,
      by linarith [mem_closedBall_zero_iff.1 x.1.1.2],
      by linarith [norm_pos_iff.2 x.2]⟩)
  left_inv p := by
    obtain ⟨b, t⟩ := p
    have hb := (mem_compl_range_ballSphereι n).1 b.2
    have ht : 0 < 1 - (t : ℝ) := by linarith [t.2.2]
    refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)) (Subtype.ext ?_)
    · change ‖(1 - (t : ℝ)) • ((b : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
        ((1 - (t : ℝ)) • ((b : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1)))) = _
      rw [norm_smul_bdry, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    · change 1 - ‖(1 - (t : ℝ)) • ((b : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = t
      rw [norm_smul_bdry]
      ring
  right_inv x := by
    have hx := norm_ne_zero_iff.2 x.2
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change (1 - (1 - ‖(x.1.1 : EuclideanSpace ℝ (Fin (n + 1)))‖)) •
      (‖(x.1.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (x.1.1 : EuclideanSpace ℝ (Fin (n + 1)))) = _
    rw [smul_smul, sub_sub_cancel, mul_inv_cancel₀ hx, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous fun x : BallSphereCollar n =>
        ‖(x.1.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ :=
      (continuous_norm.comp (by fun_prop)).inv₀ fun x => norm_ne_zero_iff.2 x.2
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
      exact (h.smul (by fun_prop)).subtype_mk _
    · exact ((continuous_const.sub (continuous_norm.comp (by fun_prop)))).subtype_mk _

/-- **The boundary of `W` is collared**, by `((x, y), t) ↦ ((1 − t) x, y)`. -/
theorem isCollared_ballSphere : IsCollared (Subtype.val : BallSphereBdry n → BallSphere n) := by
  refine isCollared_iff.2 ⟨fun p => ((collarHomeomorph n p : BallSphereCollar n) : BallSphere n),
    ?_, ?_⟩
  · have hU : IsOpen {x : BallSphere n | (x.1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    exact hU.isOpenEmbedding_subtypeVal.comp (collarHomeomorph n).isOpenEmbedding
  · intro b
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1 - (0 : ℝ)) • ((b : BallSphere n).1 : EuclideanSpace ℝ (Fin (n + 1))) = _
    rw [sub_zero, one_smul]

/-! ### The degree on the boundary -/

/-- The inclusion of the boundary `(Sⁿ)² → W`, `y ↦ (y₀, y₁)`. -/
def bdryIncl : C(Fin 2 → Examples.Sphere n, BallSphere n) :=
  ⟨fun y => (⟨y 0, sphere_subset_closedBall (y 0).2⟩, y 1), by fun_prop⟩

theorem norm_bdryIncl (y : Fin 2 → Examples.Sphere n) :
    ‖((bdryIncl n y).1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (y 0).2

theorem connectedSpace_examplesSphere {n : ℕ} (hn : 1 ≤ n) :
    ConnectedSpace (Examples.Sphere n) := by
  have : PreconnectedSpace (Examples.Sphere n) := SphereDegree.preconnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1))
  have hne : Nonempty (Examples.Sphere n) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact { toPreconnectedSpace := this, toNonempty := hne }

variable {n} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]

/-- The normalized restriction `φ/|φ| : Sⁿ × Sⁿ → S(V)` of `φ : W → V` to the boundary. -/
def bdryMap (φ : C(BallSphere n, V))
    (hφ : ∀ x : BallSphere n, ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → φ x ≠ 0) :
    C(Fin 2 → Examples.Sphere n, sphere (0 : V) 1) :=
  (radial V).comp ⟨fun y => ⟨φ (bdryIncl n y), hφ _ (norm_bdryIncl n y)⟩, by fun_prop⟩

omit [FiniteDimensional ℝ V] [Fact (finrank ℝ V = m + 1 + 1)] in
theorem coe_bdryMap_apply (φ : C(BallSphere n, V))
    (hφ : ∀ x : BallSphere n, ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → φ x ≠ 0)
    (y : Fin 2 → Examples.Sphere n) :
    (bdryMap φ hφ y : V) = ‖φ (bdryIncl n y)‖⁻¹ • φ (bdryIncl n y) :=
  coe_radial_apply _

/-- **The degree on the boundary of `Bⁿ⁺¹ × Sⁿ` is the local degree at the zeros.** For
orientations of the interior `ℝⁿ⁺¹ × Sⁿ`, of `(Sⁿ)²`, of `V` (of dimension `2n + 1`) and of
`S(V)`, there is a sign `ε = ±1` such that for every continuous `φ : Bⁿ⁺¹ × Sⁿ → V` without zeros
on the boundary, the degree of `φ/|φ| : (Sⁿ)² → S(V)` is `ε` times the local degree at `0` of `φ`
on the interior. -/
theorem degree_ballSphere_eq
    (o : HomologicalOrientation (BallSphereInt n) (BallSphereModel n) (m + 1 + 1))
    (hE : finrank ℝ (BallSphereModel n) = m + 1 + 1)
    (oY : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n))
      (m + 1))
    (hY : finrank ℝ (Fin 2 → EuclideanSpace ℝ (Fin n)) = m + 1)
    (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (φ : C(BallSphere n, V))
      (hφ : ∀ x : BallSphere n, ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → φ x ≠ 0),
      oY.degree oS hY (bdryMap φ hφ) =
        ε * o.localDegree oV hE (φ.comp ⟨ballSphereι n, (isOpenEmbedding_ballSphereι n).continuous⟩)
          0 := by
  have hn : 1 ≤ n := by
    rw [SphereDegree.finrank_spherePowModel] at hY
    omega
  have : ConnectedSpace (Examples.Sphere n) := connectedSpace_examplesSphere hn
  have : ConnectedSpace (BallSphereBdry n) :=
    (ballSphereBoundary n).symm.surjective.connectedSpace (ballSphereBoundary n).symm.continuous
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
  set jB : C(BallSphereBdry n, Fin 2 → Examples.Sphere n) :=
    ⟨ballSphereBoundary n, (ballSphereBoundary n).continuous⟩
  have hj : IsOpenEmbedding jB := (ballSphereBoundary n).isOpenEmbedding
  obtain ⟨ε, hε, H⟩ := degree_boundary_eq o hE (isOpenEmbedding_ballSphereι n)
    (isCollared_ballSphere n) (oY.comap hj) hY oV oS
  refine ⟨ε, hε, fun φ hφ => ?_⟩
  have hφ' : ∀ z ∈ (range (ballSphereι n))ᶜ, φ z ≠ 0 :=
    fun z hz => hφ z ((mem_compl_range_ballSphereι n).1 hz)
  rw [← H φ hφ']
  have hcomp : boundaryMap (ballSphereι n) φ hφ' = (bdryMap φ hφ).comp jB := rfl
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (m := m)
  have hne : Nonempty (sphere (0 : V) 1) := ConnectedSpace.toNonempty
  rw [hcomp, HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ hne,
    HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ hne]
  exact (HomologicalOrientation.localDegree_comap_comp oY oS hY hS hj _
    (fun y _ => ⟨(ballSphereBoundary n).symm y, by simp [jB]⟩)).symm

end TopComb.BallSphereDegree
