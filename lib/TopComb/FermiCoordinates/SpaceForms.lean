module

public import TopComb.HyperbolicPlane.ModelBridge
public import TopComb.MetricCones.SpaceForms
public import TopComb.MetricGluing.Homogeneous
public import TopComb.RiemannianCurvature.PolarMaps
import Mathlib.Analysis.Real.Pi.Bounds
import TopComb.ModelSpaces.Homogeneity
import TopComb.RiemannianCurvature.CurvatureBounds

/-!
# Manifolds of constant curvature are locally isometric to the model spaces

Let the sectional curvature of a Riemannian manifold be equal to `κ` near a point `p`. Then a ball
about `p` is isometric to a ball of the same radius in the model space of curvature `κ`, and the
centre of this ball is arbitrary:

* `exists_isometryEquiv_ball_euclidean`: in a Euclidean space if `κ = 0`,
* `exists_isometryEquiv_ball_sphere`: in the sphere of radius `1 / √κ` with the angular metric if
  `κ > 0`,
* `exists_isometryEquiv_ball_hyperbolicSpace`: in the hyperbolic space with the metric multiplied by
  `1 / √(-κ)` if `κ < 0`; for surfaces also in the upper half-plane with this factor
  (`exists_isometryEquiv_ball_upperHalfPlane`).

The isometry is the comparison of exponential coordinates, `exists_isometryEquiv_ball_kCone`. So
any two points near which the curvature has the same constant value have isometric balls
(`exists_isometryEquiv_ball_ball`), and a manifold of constant curvature is locally isometric to the
model space (`isLocallyIsometricTo_euclidean`, `isLocallyIsometricTo_sphere`,
`isLocallyIsometricTo_hyperbolicSpace`).

In curvature one the distance of the end points of two orthogonal vectors of length `t` is less than
`√2 t` by at least a constant times `t ^ 3`
(`exists_mul_cube_le_norm_sub_sub_dist_riemannianExp`). So the exponent in the estimate
`exists_abs_dist_riemannianExp_sub_le_max_cube` cannot be improved.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Lemma 6.4.13,
  Exercise 6.4.14.
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.Discontinuity TopComb.HyperbolicPlane TopComb.MetricCones TopComb.MetricConvergence
open TopComb.MetricGluing TopComb.ModelSpaces TopComb.RiemannianCurvature
open scoped ContDiff Manifold Topology UpperHalfPlane

noncomputable section

namespace TopComb.FermiCoordinates

/-- An isometry maps a ball onto the ball about the image of the centre. -/
private theorem nonempty_isometryEquiv_ball {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {x : X} {y : Y} (h : e x = y) (r : ℝ) :
    Nonempty (ball x r ≃ᵢ ball y r) := by
  refine ⟨⟨e.toEquiv.subtypeEquiv fun z ↦ ?_, fun a b ↦ e.isometry a b⟩⟩
  rw [mem_ball, mem_ball, ← h]
  exact (e.dist_eq z x).symm ▸ Iff.rfl

/-- In a fully homogeneous space all balls of the same radius are isometric. -/
private theorem nonempty_isometryEquiv_ball_of_isFullyHomogeneous {X : Type*} [PseudoMetricSpace X]
    (hX : IsFullyHomogeneous X) (x y : X) (r : ℝ) : Nonempty (ball x r ≃ᵢ ball y r) := by
  obtain ⟨F, hF⟩ := hX {x} (fun _ ↦ y) fun a b ↦ by
    rw [edist_self, Subsingleton.elim a b, edist_self]
  exact nonempty_isometryEquiv_ball F (hF ⟨x, rfl⟩) r

/-- A linear isometry between Euclidean spaces of the same dimension. -/
private def linearIsometryEquivOfFinrankEq {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (h : Module.finrank ℝ V = Module.finrank ℝ W) : V ≃ₗᵢ[ℝ] W :=
  (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ W) (finCongr h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {p : M} {κ : ℝ}

/-- Near a point with the constant curvature `κ`, exponential coordinates preserve the distances of
the model space. -/
theorem exists_dist_riemannianExp_eq_modelDist
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ) :
    ∃ R > 0, IsNormalDomain I M p (ball 0 R) ∧ √κ * R ≤ Real.pi ∧
      ∀ u v : TangentSpace I p, ‖u‖ + ‖v‖ < R →
        dist (riemannianExp I M p u) (riemannianExp I M p v) = modelDist κ u v := by
  obtain ⟨r₁, hr₁, hn⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 hK
  have hs : 0 < √κ + 1 := by positivity
  set R := min (min r₁ r₂) (Real.pi / (√κ + 1))
  have hR : 0 < R := by positivity
  have hn' : IsNormalDomain I M p (ball 0 R) :=
    hn.ball (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) hR
  have hR' : √κ * R ≤ Real.pi := by
    have h3 : R ≤ Real.pi / (√κ + 1) := min_le_right _ _
    rw [le_div_iff₀ hs] at h3
    linarith
  have h4 (x : M) (hx : x ∈ ball p R) : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ :=
    h2 x (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)
  exact ⟨R, hR, hn', hR', fun u v huv ↦ dist_riemannianExp_eq_modelDist hn' hR'
    (fun x hx u v h ↦ ((h4 x hx).sectionalCurvature_eq u v h).le)
    (fun x hx u v h ↦ ((h4 x hx).sectionalCurvature_eq u v h).ge) huv⟩

/-- **A ball about a point near which the curvature is constant is isometric to a ball of the model
space**, given as the `κ`-cone over the unit sphere of a Euclidean space `V` of the same
dimension. -/
theorem exists_isometryEquiv_ball_kCone [Nontrivial E]
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball (KCone.apex : KCone κ (AngSphere V)) r) := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have hV0 : 0 < Module.finrank ℝ V := by rw [hV]; exact Module.finrank_pos
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hV0
  obtain ⟨R, hR, hn, hR', hd⟩ := exists_dist_riemannianExp_eq_modelDist hK
  let Φ : TangentSpace I p ≃ₗᵢ[ℝ] V := linearIsometryEquivOfFinrankEq hV.symm
  have hb (v : TangentSpace I p) (hv : ‖v‖ < R) : √κ * ‖Φ v‖ ≤ Real.pi := by
    rw [Φ.norm_map]
    exact (mul_le_mul_of_nonneg_left hv.le (Real.sqrt_nonneg κ)).trans hR'
  choose! l hl hl' using fun (x : M) (hx : dist p x < R) ↦
    TopComb.RiemannianCurvature.exists_riemannianExp_eq_of_dist_lt hn hx
  refine ⟨R / 2, by positivity, fun r hr ↦ ?_⟩
  have hx (x : ball p r) : dist p x < r := by
    rw [dist_comm]
    exact x.2
  have hxR (x : ball p r) : dist p x < R := by linarith [hx x]
  have hlR (x : ball p r) : ‖l x‖ < R := by rw [hl _ (hxR x)]; exact hxR x
  let f (x : ball p r) : ball (KCone.apex : KCone κ (AngSphere V)) r :=
    ⟨modelPoint κ (Φ (l x)), by
      rw [mem_ball, KCone.dist_apex_right, radius_modelPoint (hb _ (hlR x)), Φ.norm_map,
        hl _ (hxR x)]
      exact hx x⟩
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    change dist (modelPoint κ (Φ (l x))) (modelPoint κ (Φ (l y))) = _
    rw [dist_modelPoint (hb _ (hlR x)) (hb _ (hlR y)), ← Φ.coe_toLinearIsometry,
      modelDist_map κ Φ.toLinearIsometry, ← hd _ _ (by
        rw [hl _ (hxR x), hl _ (hxR y)]; linarith [hx x, hx y]), hl' _ (hxR x), hl' _ (hxR y)]
  have hs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨v, hv, rfl⟩ := exists_modelPoint_eq y
    rw [mem_ball, KCone.dist_apex_right, ← hv, ← Φ.symm.norm_map] at hy
    have h1 : Φ.symm v ∈ ball (0 : TangentSpace I p) R := mem_ball_zero_iff.2 (by linarith)
    have h2 := hn.dist_riemannianExp_eq_of_mem_ball subset_rfl h1
    have h3 : dist p (riemannianExp I M p (Φ.symm v)) < R := by rw [h2]; linarith
    refine ⟨⟨riemannianExp I M p (Φ.symm v), by rw [mem_ball, dist_comm, h2]; exact hy⟩, ?_⟩
    refine Subtype.ext ?_
    change modelPoint κ (Φ (l (riemannianExp I M p (Φ.symm v)))) = modelPoint κ v
    rw [hn.injOn (mem_ball_zero_iff.2 (by rw [hl _ h3]; exact h3)) h1 (hl' _ h3),
      Φ.apply_symm_apply]
  exact ⟨⟨Equiv.ofBijective f ⟨hf.injective, hs⟩, hf⟩⟩

/-- The model space may be replaced by any fully homogeneous space isometric to it, and the centre
of the ball by any point. -/
private theorem exists_isometryEquiv_ball_of_equiv [Nontrivial E]
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E) {X : Type*} [PseudoMetricSpace X]
    (e : KCone κ (AngSphere V) ≃ᵢ X) (x : X) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r) := by
  obtain ⟨r₀, hr₀, h⟩ := exists_isometryEquiv_ball_kCone hK hV
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  obtain ⟨i⟩ := h r hr
  obtain ⟨j⟩ := nonempty_isometryEquiv_ball_of_isFullyHomogeneous (isFullyHomogeneous_kCone κ)
    (KCone.apex : KCone κ (AngSphere V)) (e.symm x) r
  obtain ⟨k⟩ := nonempty_isometryEquiv_ball e (e.apply_symm_apply x) r
  exact ⟨(i.trans j).trans k⟩

/-- **Curvature zero**: a ball about `p` is isometric to a ball of a Euclidean space. -/
theorem exists_isometryEquiv_ball_euclidean [Nontrivial E]
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x 0)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E) (x : V) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r) :=
  exists_isometryEquiv_ball_of_equiv hK hV (KCone.euclideanEquiv V) x

/-- **Positive curvature**: a ball about `p` is isometric to a ball of the sphere of radius
`1 / √κ` with the angular metric. -/
theorem exists_isometryEquiv_ball_sphere [Nontrivial E] (hκ : 0 < κ)
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E + 1) (x : ScaledSpace (1 / √κ) (AngSphere V)) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r) := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hW : Module.finrank ℝ W = Module.finrank ℝ E := finrank_euclideanSpace_fin
  let L : WithLp 2 (ℝ × W) ≃ₗᵢ[ℝ] V := linearIsometryEquivOfFinrankEq (by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × W)).finrank_eq, Module.finrank_prod, Module.finrank_self,
      hW, hV, add_comm])
  exact exists_isometryEquiv_ball_of_equiv hK hW
    ((KCone.scaledSphereEquiv W hκ).trans (scaledCongr _ (AngSphere.mapEquiv L))) x

/-- **Negative curvature**: a ball about `p` is isometric to a ball of the hyperbolic space with the
metric multiplied by `1 / √(-κ)`. -/
theorem exists_isometryEquiv_ball_hyperbolicSpace [Nontrivial E] (hκ : κ < 0)
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E)
    (x : ScaledSpace (1 / √(-κ)) (HyperbolicSpace V)) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r) :=
  exists_isometryEquiv_ball_of_equiv hK hV (KCone.scaledHyperbolicEquiv V hκ) x

/-- **Surfaces of negative curvature**: a ball about `p` is isometric to a ball of the upper
half-plane with the metric multiplied by `1 / √(-κ)`. -/
theorem exists_isometryEquiv_ball_upperHalfPlane (hκ : κ < 0) (hdim : Module.finrank ℝ E = 2)
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ) (x : ScaledSpace (1 / √(-κ)) ℍ) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  exact exists_isometryEquiv_ball_of_equiv hK (hV.trans hdim.symm)
    ((KCone.scaledHyperbolicEquiv _ hκ).trans
      (scaledCongr _ (hyperbolicSpaceIsometryEquiv _ hV).symm)) x

section TwoManifolds

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : N ↦ TangentSpace J x)] [IsRiemannianManifold J N]
  {q : N}

/-- **Two manifolds of the same dimension and the same constant curvature are locally isometric**:
the points `p` and `q` have isometric balls. -/
theorem exists_isometryEquiv_ball_ball [Nontrivial E]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hp : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x κ)
    (hq : ∀ᶠ x in 𝓝 q, (leviCivitaConnection J N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) x κ) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball q r) := by
  have : Nontrivial E' := Module.nontrivial_of_finrank_pos (R := ℝ)
    (hdim ▸ Module.finrank_pos (R := ℝ) (M := E))
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = Module.finrank ℝ E :=
    finrank_euclideanSpace_fin
  obtain ⟨r₁, hr₁, h1⟩ := exists_isometryEquiv_ball_kCone hp hV
  obtain ⟨r₂, hr₂, h2⟩ := exists_isometryEquiv_ball_kCone hq (hV.trans hdim)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr ↦ ?_⟩
  obtain ⟨i⟩ := h1 r (hr.trans (min_le_left _ _))
  obtain ⟨j⟩ := h2 r (hr.trans (min_le_right _ _))
  exact ⟨i.trans j.symm⟩

end TwoManifolds

/-! ### Manifolds of constant curvature -/

private theorem isLocallyIsometricTo_of_forall {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (h : ∀ x : X, ∃ y : Y, ∃ r₀ > 0, ∀ r ≤ r₀,
      Nonempty (ball x r ≃ᵢ ball y r)) :
    IsLocallyIsometricTo X Y := by
  intro x
  obtain ⟨y, r, hr, h1⟩ := h x
  exact ⟨ball x r, ball_mem_nhds x hr, ball y r, isOpen_ball, h1 r le_rfl⟩

/-- A Riemannian manifold of curvature zero is locally isometric to a Euclidean space. -/
theorem isLocallyIsometricTo_euclidean [Nontrivial E]
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E) : IsLocallyIsometricTo M V :=
  isLocallyIsometricTo_of_forall fun _ ↦
    ⟨0, exists_isometryEquiv_ball_euclidean (Eventually.of_forall
      ((leviCivitaConnection I M).hasConstantSectionalCurvature_iff _ _ |>.1 hK)) hV 0⟩

/-- A Riemannian manifold of constant curvature `κ > 0` is locally isometric to the sphere of
radius `1 / √κ`. -/
theorem isLocallyIsometricTo_sphere [Nontrivial E] (hκ : 0 < κ)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E + 1) :
    IsLocallyIsometricTo M (ScaledSpace (1 / √κ) (AngSphere V)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact isLocallyIsometricTo_of_forall fun _ ↦ ⟨toScaled _ (AngSphere.normalize v hv),
    exists_isometryEquiv_ball_sphere hκ (Eventually.of_forall
      ((leviCivitaConnection I M).hasConstantSectionalCurvature_iff _ _ |>.1 hK)) hV _⟩

/-- A Riemannian manifold of constant curvature `κ < 0` is locally isometric to the hyperbolic space
with the metric multiplied by `1 / √(-κ)`. -/
theorem isLocallyIsometricTo_hyperbolicSpace [Nontrivial E] (hκ : κ < 0)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E) :
    IsLocallyIsometricTo M (ScaledSpace (1 / √(-κ)) (HyperbolicSpace V)) :=
  isLocallyIsometricTo_of_forall fun _ ↦ ⟨toScaled _ HyperbolicSpace.origin,
    exists_isometryEquiv_ball_hyperbolicSpace hκ (Eventually.of_forall
      ((leviCivitaConnection I M).hasConstantSectionalCurvature_iff _ _ |>.1 hK)) hV _⟩

/-! ### The order of the distortion -/

/-- **The distortion of the exponential map is not of higher order than three.** If the curvature is
`1` near `p` and `u`, `v` are orthogonal unit vectors at `p`, then for small `t > 0` the distance
of `exp_p (t u)` and `exp_p (t v)` is less than `‖t u - t v‖` by at least `t ^ 3 / 12`. -/
theorem exists_mul_cube_le_norm_sub_sub_dist_riemannianExp
    (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x 1)
    {u v : TangentSpace I p} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ∃ r > 0, ∀ t ∈ Ioo 0 r, t ^ 3 / 12 ≤
      ‖t • u - t • v‖ - dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) := by
  obtain ⟨R, hR, -, -, h⟩ := exists_dist_riemannianExp_eq_modelDist hK
  refine ⟨min (R / 2) 1, by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
  have ht2 : t < R / 2 := ht.2.trans_le (min_le_left _ _)
  have hut : ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht0.le]
  have hvt : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht0.le]
  rw [h _ _ (by rw [hut, hvt]; linarith)]
  have hpi : √1 * t ≤ Real.pi := by rw [Real.sqrt_one, one_mul]; linarith [Real.pi_gt_three]
  set d := modelDist 1 (t • u) (t • v)
  set n := ‖t • u - t • v‖
  have hn : n ^ 2 = 2 * t ^ 2 := by
    rw [norm_sub_sq_real, hut, hvt, real_inner_smul_left, real_inner_smul_right, huv]
    ring
  have hn0 : 0 ≤ n := norm_nonneg _
  have hd0 : 0 ≤ d := modelDist_nonneg _ _ _
  have hdpi : d ≤ Real.pi := by
    have h1 := sqrt_mul_modelDist_le 1 (t • u) (t • v)
    rwa [Real.sqrt_one, one_mul] at h1
  -- the law of cosines
  have h1 : 4 * Real.sin (d / 2) ^ 2 = 2 * Real.sin t ^ 2 := by
    have h2 := four_mul_hav_modelDist (κ := 1) (u := t • u) (v := t • v) (by rwa [hut])
      (by rwa [hvt])
    have h3 := norm_mul_radialFactor 1 (t • u)
    have h4 := norm_mul_radialFactor 1 (t • v)
    rw [hut, curvatureSine_of_pos one_pos, Real.sqrt_one, one_mul, div_one] at h3
    rw [hvt, curvatureSine_of_pos one_pos, Real.sqrt_one, one_mul, div_one] at h4
    rw [hut, hvt, sub_self, TopComb.LengthSpaces.hav_zero_right, TopComb.LengthSpaces.hav,
      curvatureSine_of_pos one_pos, Real.sqrt_one,
      one_mul, div_one] at h2
    change 4 * Real.sin (d / 2) ^ 2 = 4 * 0 + _ * (n ^ 2 - 0 ^ 2) at h2
    rw [h2, hn]
    linear_combination 2 * (t * radialFactor 1 (t • v)) * h3 + 2 * Real.sin t * h4
  have h5 : t * Real.sin (d / 2) = n / 2 * Real.sin t := by
    have h6 : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith)
    have h7 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le
      (by linarith [Real.pi_gt_three])
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    linear_combination t ^ 2 / 4 * h1 - Real.sin t ^ 2 / 4 * hn
  have h8 : 7 / 5 * t ≤ n := le_of_sq_le_sq (by rw [hn]; nlinarith) hn0
  have h9 : n ≤ 3 / 2 * t := le_of_sq_le_sq (by rw [hn]; nlinarith) (by positivity)
  have ht3 : 0 < t ^ 3 := by positivity
  have ht4 : t ^ 3 ≤ t := by nlinarith [mul_pos ht0 ht0]
  by_contra! h10
  -- the sine of `y = n / 2 - t ^ 3 / 24`
  set y := n / 2 - t ^ 3 / 24 with hy
  have hy0 : 0 ≤ y := by linarith
  have hyd : y < d / 2 := by linarith
  have h11 : Real.sin y < Real.sin (d / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hyd
  have h12 := Real.sin_ge_sub_cube hy0
  have h13 : y ^ 3 ≤ n * t ^ 2 / 4 := by
    calc y ^ 3 ≤ (n / 2) ^ 3 := by gcongr; linarith
      _ = n * n ^ 2 / 8 := by ring
      _ = _ := by rw [hn]; ring
  have h14 : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 100 := by
    have h15 := (abs_le.1 (Real.sin_bound (x := t) (by rw [abs_of_pos ht0]; exact ht1.le))).2
    rw [abs_of_pos ht0] at h15
    linarith
  have h16 : t * (y - n * t ^ 2 / 24) < n / 2 * (t - t ^ 3 / 6 + t ^ 5 / 100) := by
    calc t * (y - n * t ^ 2 / 24) ≤ t * Real.sin y := by gcongr; linarith
      _ < t * Real.sin (d / 2) := by gcongr
      _ = n / 2 * Real.sin t := h5
      _ ≤ _ := by gcongr
  have h17 : n * t ^ 3 / 24 < t ^ 4 / 24 + n * t ^ 5 / 200 := by rw [hy] at h16; nlinarith
  have h18 : t ^ 5 ≤ t ^ 3 := pow_le_pow_of_le_one ht0.le ht1.le (by norm_num)
  have h19 : 7 / 5 * t * t ^ 3 ≤ n * t ^ 3 := by gcongr
  have h20 : n * t ^ 5 ≤ n * t ^ 3 := by gcongr
  have h21 : 0 < t ^ 4 := by positivity
  nlinarith

end TopComb.FermiCoordinates
