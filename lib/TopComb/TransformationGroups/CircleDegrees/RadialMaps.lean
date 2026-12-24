module

public import TopComb.Index.EquivHopf.SphereJoin
public import TopComb.Index.EquivHopf.CircleDegree
public import TopComb.Index.EquivHopf.ManifoldOrientation
public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Radial maps between normed spaces and their degrees

A radial map is a continuous map `f : E → F` with `‖f x‖ = ‖x‖` and `f (c x) = c f x` for real
numbers `c ≥ 0`. Radial maps correspond to maps of the unit spheres, and direct sums of radial maps
correspond to joins of maps of spheres.

* `TopComb.RadialMap`, `TopComb.RadialMap.sphereMap`, `TopComb.RadialMap.ofSphereMap`: radial maps
  and maps of the unit spheres.
* `TopComb.RadialMap.degree`: the degree on the unit sphere of a radial map `E → E`.
* `TopComb.RadialMap.exists_orientation`: comparison with the degree of maps of oriented manifolds.
-/

@[expose] public section

noncomputable section

open CategoryTheory Metric Module TauCeti

namespace TopComb

/-- A radial map: a continuous map which preserves the norm and commutes with multiplication by
nonnegative real numbers. -/
structure RadialMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] where
  /-- The underlying function. -/
  toFun : E → F
  /-- The function is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The function preserves the norm. -/
  norm_map' : ∀ x, ‖toFun x‖ = ‖x‖
  /-- The function commutes with multiplication by nonnegative real numbers. -/
  map_smul' : ∀ c : ℝ, 0 ≤ c → ∀ x, toFun (c • x) = c • toFun x

namespace RadialMap

section Basic

variable {E F G E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

instance : FunLike (RadialMap E F) E F where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The value of a radial map given by its underlying function. -/
@[simp]
theorem coe_mk (f : E → F) (h₁ h₂ h₃) (x : E) : (⟨f, h₁, h₂, h₃⟩ : RadialMap E F) x = f x := rfl

/-- Two radial maps with the same values are equal. -/
@[ext]
theorem ext {f g : RadialMap E F} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Radial maps are continuous. -/
theorem continuous (f : RadialMap E F) : Continuous f := f.continuous_toFun

/-- Radial maps preserve the norm. -/
@[simp]
theorem norm_map (f : RadialMap E F) (x : E) : ‖f x‖ = ‖x‖ := f.norm_map' x

/-- Radial maps commute with multiplication by nonnegative real numbers. -/
theorem map_smul (f : RadialMap E F) {c : ℝ} (hc : 0 ≤ c) (x : E) : f (c • x) = c • f x :=
  f.map_smul' c hc x

/-- Radial maps send `0` to `0`. -/
@[simp]
theorem map_zero (f : RadialMap E F) : f 0 = 0 := by
  rw [← norm_eq_zero, f.norm_map, norm_zero]

/-- The identity as a radial map. -/
def id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : RadialMap E E :=
  ⟨fun x ↦ x, continuous_id, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The value of the identity. -/
@[simp]
theorem id_apply (x : E) : id E x = x := rfl

/-- The composition of radial maps. -/
def comp (g : RadialMap F G) (f : RadialMap E F) : RadialMap E G :=
  ⟨fun x ↦ g (f x), g.continuous.comp f.continuous, fun x ↦ by simp,
    fun c hc x ↦ by rw [f.map_smul hc, g.map_smul hc]⟩

/-- The value of a composition of radial maps. -/
@[simp]
theorem comp_apply (g : RadialMap F G) (f : RadialMap E F) (x : E) : g.comp f x = g (f x) := rfl

/-- A linear isometry as a radial map. -/
def ofIsometry (e : E ≃ₗᵢ[ℝ] F) : RadialMap E F :=
  ⟨e, e.continuous, e.norm_map, fun c _ x ↦ e.map_smul c x⟩

/-- The value of the radial map given by a linear isometry. -/
@[simp]
theorem ofIsometry_apply (e : E ≃ₗᵢ[ℝ] F) (x : E) : ofIsometry e x = e x := rfl

/-- Radial maps send the unit sphere to the unit sphere. -/
theorem map_mem_sphere (f : RadialMap E F) (x : sphere (0 : E) 1) : f x ∈ sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm, f.norm_map, norm_eq_of_mem_sphere x]

/-- The restriction of a radial map to the unit spheres. -/
def sphereMap (f : RadialMap E F) : C(sphere (0 : E) 1, sphere (0 : F) 1) :=
  ⟨fun x ↦ ⟨f x, f.map_mem_sphere x⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The value of the restriction of a radial map to the unit spheres. -/
@[simp]
theorem coe_sphereMap (f : RadialMap E F) (x : sphere (0 : E) 1) : (f.sphereMap x : F) = f x := rfl

/-- The radial map which extends a map of the unit spheres. -/
def ofSphereMap (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) : RadialMap E F where
  toFun := sphereCone fun x ↦ (f x : F)
  continuous_toFun := continuous_sphereCone (continuous_subtype_val.comp f.continuous)
    fun x ↦ (norm_eq_of_mem_sphere (f x)).le
  norm_map' := norm_sphereCone fun x ↦ norm_eq_of_mem_sphere (f x)
  map_smul' _ hc x := sphereCone_smul hc x

/-- The radial extension of a map of unit spheres extends the map. -/
@[simp]
theorem ofSphereMap_coe (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) (x : sphere (0 : E) 1) :
    ofSphereMap f x = f x := sphereCone_coe x

/-- The restriction of the radial extension of a map of unit spheres is the map. -/
@[simp]
theorem sphereMap_ofSphereMap (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) :
    (ofSphereMap f).sphereMap = f := by
  ext x
  exact ofSphereMap_coe f x

/-- Two radial maps which agree on the unit sphere are equal. -/
theorem ext_sphere {f g : RadialMap E F} (h : ∀ x : sphere (0 : E) 1, f x = g x) : f = g := by
  ext x
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  · rw [f.map_smul hr.le, g.map_smul hr.le, h]

/-- If two maps `α`, `β` commute with multiplication by nonnegative real numbers and a map `f` of
the unit spheres satisfies `f ∘ α = β ∘ f`, then so does its radial extension. -/
theorem ofSphereMap_equivariant (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) (α : E ≃ₗᵢ[ℝ] E)
    (β : F ≃ₗᵢ[ℝ] F) (h : ∀ x y : sphere (0 : E) 1, (y : E) = α x → (f y : F) = β (f x)) (x : E) :
    ofSphereMap f (α x) = β (ofSphereMap f x) := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  · have hu : ‖α (u : E)‖ = 1 := by rw [α.norm_map, norm_eq_of_mem_sphere u]
    rw [α.map_smul, (ofSphereMap f).map_smul hr.le, (ofSphereMap f).map_smul hr.le,
      β.map_smul, ofSphereMap_coe,
      ← h u ⟨α u, mem_sphere_zero_iff_norm.2 hu⟩ rfl, ← ofSphereMap_coe]

/-- The restriction of a radial map to linear subspaces, or more generally to spaces with isometric
embeddings `i` and `j`. -/
def restrict (f : RadialMap E F) (i : E' →ₗᵢ[ℝ] E) (j : F' →ₗᵢ[ℝ] F) (g : E' → F')
    (h : ∀ x, j (g x) = f (i x)) : RadialMap E' F' where
  toFun := g
  continuous_toFun := by
    rw [j.isometry.isEmbedding.continuous_iff]
    exact (f.continuous.comp i.continuous).congr fun x ↦ (h x).symm
  norm_map' x := by rw [← j.norm_map, h, f.norm_map, i.norm_map]
  map_smul' c hc x := j.injective (by
    rw [h, j.map_smul, i.map_smul, f.map_smul hc, h])

/-- The value of the restriction of a radial map to subspaces. -/
@[simp]
theorem restrict_apply (f : RadialMap E F) (i : E' →ₗᵢ[ℝ] E) (j : F' →ₗᵢ[ℝ] F) (g : E' → F')
    (h : ∀ x, j (g x) = f (i x)) (x : E') : f.restrict i j g h x = g x := rfl

/-- The direct sum of two radial maps. On the unit spheres it is the join. -/
def prod (f : RadialMap E F) (f' : RadialMap E' F') :
    RadialMap (WithLp 2 (E × E')) (WithLp 2 (F × F')) where
  toFun x := WithLp.toLp 2 (f x.fst, f' x.snd)
  continuous_toFun := by
    have := f.continuous
    have := f'.continuous
    fun_prop
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp
  map_smul' c hc x := by
    rw [WithLp.smul_fst, WithLp.smul_snd, f.map_smul hc, f'.map_smul hc]
    rfl

/-- The first coordinate of a direct sum of radial maps. -/
@[simp]
theorem prod_apply_fst (f : RadialMap E F) (f' : RadialMap E' F') (x : WithLp 2 (E × E')) :
    (f.prod f' x).fst = f x.fst := rfl

/-- The second coordinate of a direct sum of radial maps. -/
@[simp]
theorem prod_apply_snd (f : RadialMap E F) (f' : RadialMap E' F') (x : WithLp 2 (E × E')) :
    (f.prod f' x).snd = f' x.snd := rfl

end Basic

section Degree

universe w

variable {E F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open scoped Classical in
/-- The degree of a radial map `E → E` on the unit sphere of `E`. For `E = 0` the unit sphere is
empty and the degree is `1`. -/
def degree (f : RadialMap E E) : ℤ :=
  if _h : Nontrivial E then f.sphereMap.sphereDegree else 1

/-- For `E ≠ 0` the degree of a radial map is the degree of its map of the unit sphere. -/
theorem degree_eq_sphereDegree [h : Nontrivial E] (f : RadialMap E E) :
    f.degree = f.sphereMap.sphereDegree := dite_eq_left h

/-- For `E = 0` the degree is `1`. -/
theorem degree_of_subsingleton [h : Subsingleton E] (f : RadialMap E E) : f.degree = 1 :=
  dite_eq_right (not_nontrivial_iff_subsingleton.2 h)

/-- The degree of the radial extension of a map of the unit sphere. -/
@[simp]
theorem degree_ofSphereMap [Nontrivial E] (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    (ofSphereMap f).degree = f.sphereDegree := by
  rw [degree_eq_sphereDegree, sphereMap_ofSphereMap]

/-- The identity has degree `1`. -/
@[simp]
theorem degree_id : (id E).degree = 1 := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact degree_of_subsingleton _
  · rw [degree_eq_sphereDegree]
    exact ContinuousMap.sphereDegree_id

/-- The degree is multiplicative under composition. -/
theorem degree_comp (g f : RadialMap E E) : (g.comp f).degree = g.degree * f.degree := by
  rcases subsingleton_or_nontrivial E with h | h
  · simp [degree_of_subsingleton]
  · simp only [degree_eq_sphereDegree]
    exact ContinuousMap.sphereDegree_comp g.sphereMap f.sphereMap

/-- Radial maps which correspond under a linear isometry have the same degree. -/
theorem degree_conj (e : E ≃ₗᵢ[ℝ] F) (f : RadialMap E E) (g : RadialMap F F)
    (h : ∀ x, g (e x) = e (f x)) : g.degree = f.degree := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton F := e.symm.toEquiv.subsingleton
    rw [degree_of_subsingleton, degree_of_subsingleton]
  have : Nontrivial F := e.symm.toEquiv.nontrivial
  let i : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
    { toFun := (ofIsometry e).sphereMap
      invFun := (ofIsometry e.symm).sphereMap
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply (x : E))
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply (y : F))
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  rw [degree_eq_sphereDegree, degree_eq_sphereDegree]
  refine Eq.trans ?_ (f.sphereMap.sphereDegree_conj_homeomorph i)
  congr 1
  ext y
  change g y = e (f (e.symm y))
  rw [← h, e.apply_symm_apply]

end Degree

section Orientation

/-- The unit sphere of a real inner product space of dimension `m + 2` is orientable. -/
private theorem nonempty_orientation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] :
    Nonempty (HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1)))
      (m + 1)) := by
  have hv : finrank ℝ V = m + 1 + 1 := Fact.out
  have : FiniteDimensional ℝ V := .of_finrank_eq_succ hv
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hv
  exact ⟨EquivHopf.orientationOfFundamentalClass (EuclideanSpace ℝ (Fin (m + 1)))
    (EquivHopf.isFundamentalClass_sphereClass o)⟩

/-- There is an orientation of the unit sphere as a manifold for which the reduced homological
degree of every self-map is its degree as a map of oriented manifolds. -/
theorem exists_orientation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] :
    ∃ o : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1),
      ∀ f : C(sphere (0 : V) 1, sphere (0 : V) 1),
        f.sphereDegree = o.degree o finrank_euclideanSpace_fin f := by
  obtain ⟨o⟩ := nonempty_orientation (V := V) (m := m)
  refine ⟨o, fun f ↦ ?_⟩
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  rw [f.sphereDegree_eq_iff (n := m + 1) Fact.out]
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj R
  let i := (reducedSingularHomologySuccIso R m).app (TopCat.of (sphere (0 : V) 1))
  have hs := (reducedSingularHomologySuccIso R m).hom.naturality (TopCat.ofHom f)
  have hF : F.map (TopCat.ofHom f) = o.degree o finrank_euclideanSpace_fin f • 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun γ ↦
      o.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin f γ)
  rw [← cancel_mono i.hom]
  refine hs.trans ?_
  rw [Preadditive.zsmul_comp, Category.id_comp]
  exact (congrArg (fun φ ↦ i.hom ≫ φ) hF).trans (by rw [Preadditive.comp_zsmul, Category.comp_id])

end Orientation

end RadialMap

end TopComb
