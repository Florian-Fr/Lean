module

public import TopComb.Index.EquivHopf.SphereJoin
public import TopComb.Index.EquivHopf.ManifoldOrientation
public import PaperLib.AlgebraicTopology.Sphere.HopfClassification

/-!
# The degree of a direct sum of norm-preserving maps

* `TopComb.sphereRestrict`: the restriction of a norm-preserving map to the unit spheres.
* `TopComb.sphereDegree_eq_degree`: the reduced homological degree `ContinuousMap.sphereDegree` of
  a self-map of a sphere is its degree for any orientation of the sphere as a manifold.
* `TopComb.sphereDegree_sphereRestrict_prod`: let `f₁` and `f₂` be norm-preserving and positively
  homogeneous self-maps of `E₁` and `E₂`. The degree of `f₁ ⊕ f₂` on the unit sphere of `E₁ ⊕ E₂` is
  the product of the degrees of `f₁` and `f₂`. The unit sphere of the direct sum is the join of the
  unit spheres, and `f₁ ⊕ f₂` is the join of the maps (T. tom Dieck, *Transformation Groups*,
  p. 128).
-/

@[expose] public section

noncomputable section

open CategoryTheory Metric Module TauCeti

namespace TopComb

section Restrict

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The restriction of a norm-preserving map to the unit spheres. -/
def sphereRestrict (f : C(E, F)) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    C(sphere (0 : E) 1, sphere (0 : F) 1) :=
  ⟨fun x ↦ ⟨f x, by rw [mem_sphere_zero_iff_norm, hf, norm_eq_of_mem_sphere x]⟩, by fun_prop⟩

@[simp]
theorem coe_sphereRestrict (f : C(E, F)) (hf : ∀ x, ‖f x‖ = ‖x‖) (x : sphere (0 : E) 1) :
    (sphereRestrict f hf x : F) = f x := rfl

end Restrict

/-- The unit sphere of a real inner product space of dimension `m + 2` has an orientation as a
manifold. -/
theorem nonempty_sphere_orientation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] :
    Nonempty (HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1)))
      (m + 1)) := by
  have hv : finrank ℝ V = m + 1 + 1 := Fact.out
  have : FiniteDimensional ℝ V := .of_finrank_eq_succ hv
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hv
  exact ⟨EquivHopf.orientationOfFundamentalClass (EuclideanSpace ℝ (Fin (m + 1)))
    (EquivHopf.isFundamentalClass_sphereClass o)⟩

/-- The reduced homological degree of a self-map of a sphere of positive dimension is its degree as
a map of oriented manifolds, for each orientation. -/
theorem sphereDegree_eq_degree {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
    (o : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1)) :
    f.sphereDegree = o.degree o finrank_euclideanSpace_fin f := by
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

/-- An isometry with a Euclidean space, for a chosen dimension. -/
def euclideanIsometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (h : finrank ℝ V = n) : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr

/-- A linear isometry as a homeomorphism of the unit spheres. -/
def isometrySphere {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) : sphere (0 : V) 1 ≃ₜ sphere (0 : W) 1 where
  toFun := sphereRestrict ⟨e, e.continuous⟩ e.norm_map
  invFun := sphereRestrict ⟨e.symm, e.symm.continuous⟩ e.symm.norm_map
  left_inv x := Subtype.ext (e.symm_apply_apply (x : V))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : W))

/-- Conjugation by a linear isometry does not change the degree. -/
theorem sphereDegree_of_isometry {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] (e : V ≃ₗᵢ[ℝ] W)
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1)) (g : C(sphere (0 : W) 1, sphere (0 : W) 1))
    (h : ∀ (x : sphere (0 : V) 1) (y : sphere (0 : W) 1), (y : W) = e x → (g y : W) = e (f x)) :
    g.sphereDegree = f.sphereDegree := by
  rw [← f.sphereDegree_conj_homeomorph (isometrySphere e)]
  congr 1
  ext1 y
  refine Subtype.ext (h ((isometrySphere e).symm y) y ?_)
  exact (e.apply_symm_apply (y : W)).symm

section Join

variable {E E₁ E₂ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [Nontrivial E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [Nontrivial E₂]

/-- The join coordinates of the sphere of a direct sum. -/
private def joinIsometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) {a b : ℕ}
    (e₁ : E₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (a + 1)))
    (e₂ : E₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (b + 1))) :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (a + b + 1 + 1)) where
  toLinearEquiv := ((L.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (E₁ × E₂))).trans
    (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv)).trans (SphereJoin.split a b).symm.toLinearEquiv
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [SphereJoin.split_norm_sq a b, ← L.norm_map x, WithLp.prod_norm_sq_eq_of_L2]
    have h : SphereJoin.split a b ((SphereJoin.split a b).symm (e₁ (L x).fst, e₂ (L x).snd)) =
        (e₁ (L x).fst, e₂ (L x).snd) := (SphereJoin.split a b).apply_symm_apply _
    change ‖(SphereJoin.split a b ((SphereJoin.split a b).symm
      (e₁ (L x).fst, e₂ (L x).snd))).1‖ ^ 2 + ‖(SphereJoin.split a b ((SphereJoin.split a b).symm
      (e₁ (L x).fst, e₂ (L x).snd))).2‖ ^ 2 = _
    rw [h, e₁.norm_map, e₂.norm_map]

/-- **The degree of a direct sum.** If `f₁` and `f₂` preserve the norm and commute with
multiplication by nonnegative real numbers, the degree of `f₁ ⊕ f₂` on the unit sphere is the
product of the degrees of `f₁` and `f₂`. Both spheres have positive dimension. -/
theorem sphereDegree_sphereRestrict_prod (L : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂))
    (h₁ : 2 ≤ finrank ℝ E₁) (h₂ : 2 ≤ finrank ℝ E₂)
    {f : C(E, E)} {f₁ : C(E₁, E₁)} {f₂ : C(E₂, E₂)}
    (hf : ∀ x, ‖f x‖ = ‖x‖) (hf₁ : ∀ x, ‖f₁ x‖ = ‖x‖) (hf₂ : ∀ x, ‖f₂ x‖ = ‖x‖)
    (hs₁ : ∀ (c : ℝ), 0 ≤ c → ∀ x, f₁ (c • x) = c • f₁ x)
    (hs₂ : ∀ (c : ℝ), 0 ≤ c → ∀ x, f₂ (c • x) = c • f₂ x)
    (h : ∀ x, L (f x) = WithLp.toLp 2 (f₁ (L x).fst, f₂ (L x).snd)) :
    (sphereRestrict f hf).sphereDegree =
      (sphereRestrict f₁ hf₁).sphereDegree * (sphereRestrict f₂ hf₂).sphereDegree := by
  obtain ⟨a, ha⟩ : ∃ a, finrank ℝ E₁ = a + 1 + 1 := ⟨finrank ℝ E₁ - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, finrank ℝ E₂ = b + 1 + 1 := ⟨finrank ℝ E₂ - 2, by omega⟩
  let e₁ := euclideanIsometry ha
  let e₂ := euclideanIsometry hb
  let e := joinIsometry L e₁ e₂
  let i₁ := isometrySphere e₁
  let i₂ := isometrySphere e₂
  let g₁ : C(Examples.Sphere (a + 1), Examples.Sphere (a + 1)) :=
    ContinuousMap.comp ⟨i₁, i₁.continuous⟩
      ((sphereRestrict f₁ hf₁).comp ⟨i₁.symm, i₁.symm.continuous⟩)
  let g₂ : C(Examples.Sphere (b + 1), Examples.Sphere (b + 1)) :=
    ContinuousMap.comp ⟨i₂, i₂.continuous⟩
      ((sphereRestrict f₂ hf₂).comp ⟨i₂.symm, i₂.symm.continuous⟩)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (a + 1 + 1))) = a + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (b + 1 + 1))) = b + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (a + 1 + (b + 1) + 1 + 1))) =
    a + 1 + (b + 1) + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨o⟩ := nonempty_sphere_orientation (V := EuclideanSpace ℝ (Fin (a + 1 + 1))) (m := a)
  obtain ⟨p⟩ := nonempty_sphere_orientation (V := EuclideanSpace ℝ (Fin (b + 1 + 1))) (m := b)
  obtain ⟨q⟩ := nonempty_sphere_orientation
    (V := EuclideanSpace ℝ (Fin (a + 1 + (b + 1) + 1 + 1))) (m := a + 1 + (b + 1))
  have h1 : g₁.sphereDegree = (sphereRestrict f₁ hf₁).sphereDegree :=
    (sphereRestrict f₁ hf₁).sphereDegree_conj_homeomorph i₁
  have h2 : g₂.sphereDegree = (sphereRestrict f₂ hf₂).sphereDegree :=
    (sphereRestrict f₂ hf₂).sphereDegree_conj_homeomorph i₂
  have h3 := EquivHopf.degree_sphereJoinMap g₁ g₂ (Nat.succ_pos a) (Nat.succ_pos b) o p q
  rw [← sphereDegree_eq_degree, ← sphereDegree_eq_degree, ← sphereDegree_eq_degree, h1, h2] at h3
  rw [← h3]
  symm
  refine sphereDegree_of_isometry e _ _ fun x y hxy ↦ ?_
  obtain ⟨⟨u, v, t⟩, rfl⟩ := SphereJoin.map_surjective (a + 1) (b + 1) y
  rw [EquivHopf.sphereJoinMap_apply]
  have hsplit := congrArg (SphereJoin.split (a + 1) (b + 1)) hxy
  change SphereJoin.split (a + 1) (b + 1) ((SphereJoin.split (a + 1) (b + 1)).symm
      (Real.sqrt (1 - t.val) • u.val, Real.sqrt t.val • v.val)) =
    SphereJoin.split (a + 1) (b + 1) ((SphereJoin.split (a + 1) (b + 1)).symm
      (e₁ (L x).fst, e₂ (L x).snd)) at hsplit
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hsplit
  have hu : (L x).fst = Real.sqrt (1 - t.val) • e₁.symm u := by
    rw [← map_smul, LinearIsometryEquiv.eq_symm_apply]
    exact (congrArg Prod.fst hsplit).symm
  have hv : (L x).snd = Real.sqrt t.val • e₂.symm v := by
    rw [← map_smul, LinearIsometryEquiv.eq_symm_apply]
    exact (congrArg Prod.snd hsplit).symm
  change (SphereJoin.split (a + 1) (b + 1)).symm
      (Real.sqrt (1 - t.val) • e₁ (f₁ (e₁.symm u)), Real.sqrt t.val • e₂ (f₂ (e₂.symm v))) =
    (SphereJoin.split (a + 1) (b + 1)).symm (e₁ (L (f x)).fst, e₂ (L (f x)).snd)
  rw [h x]
  change _ = (SphereJoin.split (a + 1) (b + 1)).symm (e₁ (f₁ (L x).fst), e₂ (f₂ (L x).snd))
  rw [hu, hv, hs₁ _ (Real.sqrt_nonneg _), hs₂ _ (Real.sqrt_nonneg _), map_smul, map_smul]

end Join

end TopComb
