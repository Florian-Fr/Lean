module

public import TopComb.Discontinuity.SphericalJung
public import TopComb.MetricThickening.Continuity
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Normalized barycenters of spherical metric thickenings

Finite probability laws on an angular unit sphere have a continuous vector-valued barycenter.
Below the regular-simplex angle, the spherical Jung bound makes this vector nonzero.
Normalization therefore gives a continuous map from the metric thickening to the angular
sphere, commuting with linear isometries. This is the spherical retraction used for the
lower bound in Lemma 4.8 of arXiv:2511.07636.
-/

noncomputable section

open scoped BigOperators ContinuousMap

namespace TopComb.MetricThickening

open Discontinuity

variable {X Y E F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {δ : ℝ}

/-- Integration of an inner-product-space-valued function against a finite probability law. -/
def linearExtVec (f : X → E) (μ : MetricThickening X δ) : E :=
  μ.weights.sum fun x t => t • f x

@[simp] theorem linearExtVec_dirac (f : X → E) (hδ : 0 ≤ δ) (x : X) :
    linearExtVec f (dirac hδ x) = f x := by
  simp [linearExtVec]

/-- Vector-valued integration commutes with pushforward of finite probability laws. -/
theorem linearExtVec_map (f : Y → E) (g : X → Y)
    (hg : ∀ x y, dist (g x) (g y) ≤ dist x y) (μ : MetricThickening X δ) :
    linearExtVec f (map g hg μ) = linearExtVec (f ∘ g) μ := by
  simp [linearExtVec, Finsupp.sum_mapDomain_index, add_smul]

/-- Linear maps commute with finite vector-valued integration. -/
theorem map_linearExtVec (L : E →ₗ[ℝ] F) (f : X → E) (μ : MetricThickening X δ) :
    L (linearExtVec f μ) = linearExtVec (L ∘ f) μ := by
  simp [linearExtVec, Finsupp.sum]

/-- A barycentric sum belongs to the convex hull of the values on its support. -/
theorem linearExtVec_mem_convexHull (f : X → E) (μ : MetricThickening X δ) :
    linearExtVec f μ ∈ convexHull ℝ (f '' (μ.weights.support : Set X)) := by
  classical
  apply (convex_convexHull ℝ _).sum_mem (fun x _ => μ.nonneg x) μ.total
  intro x hx
  exact subset_convexHull ℝ _ (Set.mem_image_of_mem f hx)

/-- Scalar products of a vector-valued integral are scalar integrals. -/
theorem inner_linearExtVec (v : E) (f : X → E) (μ : MetricThickening X δ) :
    inner ℝ v (linearExtVec f μ) = linearExt (fun x => inner ℝ v (f x)) μ := by
  simp [linearExtVec, linearExt, weights, FiniteProbability.linearExt, Finsupp.sum,
    inner_sum, real_inner_smul_right]

/-- Bounded continuous functions into a finite-dimensional inner product space have
continuous vector-valued integrals in the Wasserstein metric. -/
theorem continuous_linearExtVec [FiniteDimensional ℝ E] {f : X → E}
    (hf : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Continuous (linearExtVec (δ := δ) f) := by
  classical
  obtain ⟨C, hC⟩ := hb
  let b := stdOrthonormalBasis ℝ E
  have repr (μ : MetricThickening X δ) :
      linearExtVec f μ = ∑ i, linearExt (fun x => inner ℝ (b i) (f x)) μ • b i := by
    simpa only [inner_linearExtVec] using (b.sum_repr' (linearExtVec f μ)).symm
  have eq : linearExtVec (δ := δ) f =
      fun μ => ∑ i, linearExt (fun x => inner ℝ (b i) (f x)) μ • b i := funext repr
  rw [eq]
  apply continuous_finsetSum _
  intro i _
  apply Continuous.smul _ continuous_const
  apply continuous_linearExt (continuous_const.inner hf)
  refine ⟨‖b i‖ * C, fun x => ?_⟩
  exact (abs_real_inner_le_norm (b i) (f x)).trans
    (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

/-- The ambient vector barycenter of a law on an angular unit sphere. -/
def barycenter (μ : MetricThickening (AngSphere E) δ) : E :=
  linearExtVec (fun x : AngSphere E => (x : E)) μ

@[simp] theorem barycenter_dirac (hδ : 0 ≤ δ) (x : AngSphere E) :
    barycenter (dirac hδ x) = (x : E) :=
  linearExtVec_dirac _ _ _

/-- A spherical barycenter lies in the convex hull of its supporting unit vectors. -/
theorem barycenter_mem_convexHull (μ : MetricThickening (AngSphere E) δ) :
    barycenter μ ∈ convexHull ℝ
      ((fun x : AngSphere E => (x : E)) '' (μ.weights.support : Set (AngSphere E))) :=
  linearExtVec_mem_convexHull _ _

/-- The spherical barycenter is continuous in the Wasserstein metric. -/
theorem continuous_barycenter [FiniteDimensional ℝ E] :
    Continuous (barycenter : MetricThickening (AngSphere E) δ → E) :=
  continuous_linearExtVec AngSphere.continuous_coe ⟨1, fun x => x.coe_norm.le⟩

/-- Linear isometries commute with spherical barycenters. -/
theorem barycenter_map (e : E →ₗᵢ[ℝ] F) (μ : MetricThickening (AngSphere E) δ) :
    barycenter (map (AngSphere.map e)
      (fun x y => (AngSphere.isometry_map e).dist_eq x y |>.le) μ) = e (barycenter μ) := by
  rw [barycenter, linearExtVec_map]
  exact (map_linearExtVec e.toLinearMap (fun x : AngSphere E => (x : E)) μ).symm

/-- Below the regular-simplex angle, spherical barycenters do not vanish. This is the
nonvanishing assertion used for the lower bound in Lemma 4.8 of arXiv:2511.07636. -/
theorem barycenter_ne_zero [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    (hδ : δ < Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))
    (μ : MetricThickening (AngSphere E) δ) : barycenter μ ≠ 0 := by
  have h := zero_notMem_convexHull_of_dist_le hdim
    (A := (μ.weights.support : Set (AngSphere E))) hδ
    (fun x hx y hy => μ.dist_le x hx y hy)
  intro eq
  apply h
  simpa only [eq] using barycenter_mem_convexHull μ

/-- The normalized barycenter map below the regular-simplex angle, used in the lower bound
of Lemma 4.8 of arXiv:2511.07636. -/
def normalizedBarycenter [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    (hδ : δ < Real.arccos (-1 / (Module.finrank ℝ E : ℝ))) :
    C(MetricThickening (AngSphere E) δ, AngSphere E) where
  toFun μ := AngSphere.normalize (barycenter μ) (barycenter_ne_zero hdim hδ μ)
  continuous_toFun := AngSphere.continuous_normalize.comp
    (continuous_barycenter.subtype_mk (barycenter_ne_zero hdim hδ))

@[simp] theorem coe_normalizedBarycenter [FiniteDimensional ℝ E]
    (hdim : 0 < Module.finrank ℝ E)
    (hδ : δ < Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))
    (μ : MetricThickening (AngSphere E) δ) :
    (normalizedBarycenter hdim hδ μ : E) = ‖barycenter μ‖⁻¹ • barycenter μ := rfl

/-- The normalized barycenter retracts the Dirac inclusion of the angular sphere. -/
@[simp] theorem normalizedBarycenter_dirac [FiniteDimensional ℝ E]
    (hdim : 0 < Module.finrank ℝ E)
    (hδ : δ < Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))
    (hδ₀ : 0 ≤ δ) (x : AngSphere E) :
    normalizedBarycenter hdim hδ (dirac hδ₀ x) = x := by
  apply AngSphere.ext
  simp

/-- Normalized barycenters commute with linear isometries, giving equivariance for their
actions on metric thickenings as required in Lemma 4.8 of arXiv:2511.07636. -/
theorem normalizedBarycenter_map [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdimE : 0 < Module.finrank ℝ E)
    (hδE : δ < Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))
    (hdimF : 0 < Module.finrank ℝ F)
    (hδF : δ < Real.arccos (-1 / (Module.finrank ℝ F : ℝ)))
    (e : E →ₗᵢ[ℝ] F) (μ : MetricThickening (AngSphere E) δ) :
    normalizedBarycenter hdimF hδF (map (AngSphere.map e)
      (fun x y => (AngSphere.isometry_map e).dist_eq x y |>.le) μ) =
      AngSphere.map e (normalizedBarycenter hdimE hδE μ) := by
  apply AngSphere.ext
  simp only [coe_normalizedBarycenter, AngSphere.coe_map, barycenter_map,
    e.norm_map, map_smul]

end TopComb.MetricThickening
