module

public import TopComb.Index.BoundaryDegree
public import TopComb.Index.Dihedral.Join
public import TopComb.Index.JoinMaps
public import TopComb.Index.SphereDegree

@[expose] public section

/-!
# The product extension used in the degree computation

Split each ambient vector of the larger sphere into its equatorial and normal blocks.
The product extension is the original map applied to the equatorial directions, weighted
by their lengths, together with the two unchanged normal blocks.
-/

noncomputable section

open Metric Module Set Topology
open TopComb TopComb.Examples TopComb.BoundaryDegree

namespace TransversalEquipartitions

abbrev DegreeEuclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev DegreeNormal (e : ℕ) := EuclideanSpace ℝ (Fin 2 × Fin e)

/-- The orthogonal splitting of a larger sphere's ambient space into the equatorial
and normal coordinate blocks. -/
def degreeSplitLp (a e : ℕ) : DegreeEuclidean (a + e + 1) ≃ₗᵢ[ℝ] WithLp 2 (DegreeEuclidean (a + 1) × DegreeEuclidean e) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((finSumFinEquiv (m := a + 1) (n := e)).trans (finCongr (by omega))).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin (a + 1) ⊕ Fin e => ℝ))

/-- The coordinate splitting with the product topology. -/
def degreeSplit (a e : ℕ) : DegreeEuclidean (a + e + 1) ≃L[ℝ] DegreeEuclidean (a + 1) × DegreeEuclidean e :=
  (degreeSplitLp a e).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

theorem degreeSplit_norm_sq (a e : ℕ) (x : DegreeEuclidean (a + e + 1)) :
    ‖x‖ ^ 2 = ‖(degreeSplit a e x).1‖ ^ 2 + ‖(degreeSplit a e x).2‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (degreeSplitLp a e x)
  rw [(degreeSplitLp a e).norm_map] at h
  exact h

/-- The equatorial coordinates of the two sphere factors. -/
def degreeLow (a e : ℕ) (x : Fin 2 → Sphere (a + e)) : Fin 2 → DegreeEuclidean (a + 1) :=
  fun i => (degreeSplit a e (x i).1).1

/-- The normal coordinates of the two sphere factors. -/
def degreeHigh (a e : ℕ) (x : Fin 2 → Sphere (a + e)) : DegreeNormal e :=
  WithLp.toLp 2 fun p => (degreeSplit a e (x p.1).1).2 p.2

theorem continuous_degreeLow (a e : ℕ) : Continuous (degreeLow a e) := by
  exact continuous_pi fun i => continuous_fst.comp
    ((degreeSplit a e).continuous.comp (continuous_subtype_val.comp (continuous_apply i)))

theorem continuous_degreeHigh (a e : ℕ) : Continuous (degreeHigh a e) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  exact (continuous_apply p.2).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
    ((degreeSplit a e).continuous.comp (continuous_subtype_val.comp (continuous_apply p.1)))))

variable {a e : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first component of the extension, where the lengths remove the singularities
of radial projection at zero. -/
def degreeLiftLow (f : C(Fin 2 → Sphere a, V)) (x : Fin 2 → Sphere (a + e)) : V :=
  (‖degreeLow a e x 0‖ * ‖degreeLow a e x 1‖) • f (Dihedral.ptOf (degreeLow a e x))

theorem continuous_degreeLiftLow (f : C(Fin 2 → Sphere a, V)) :
    Continuous (degreeLiftLow (e := e) f) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hl i := (continuous_apply i).comp (continuous_degreeLow a e)
  apply Dihedral.continuous_smul_of_bounded ((hl 0).norm.mul (hl 1).norm)
    (fun x => hC _ (mem_univ (Dihedral.ptOf (degreeLow a e x))))
  intro x hx
  exact f.continuous.continuousAt.comp ((Dihedral.continuous_ptOf_at
    (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))).comp
      (continuous_degreeLow a e).continuousAt)

/-- The product extension of `f` in the orthogonal splitting. -/
def degreeLift (f : C(Fin 2 → Sphere a, V)) :
    C(Fin 2 → Sphere (a + e), WithLp 2 (V × DegreeNormal e)) :=
  ⟨fun x => WithLp.toLp 2 (degreeLiftLow f x, degreeHigh a e x),
    (WithLp.prodContinuousLinearEquiv 2 ℝ V (DegreeNormal e)).symm.continuous.comp
      ((continuous_degreeLiftLow f).prodMk (continuous_degreeHigh a e))⟩

@[simp]
theorem degreeLift_blocks (f : C(Fin 2 → Sphere a, V)) (x : Fin 2 → Sphere (a + e)) :
    WithLp.ofLp (degreeLift f x) = (degreeLiftLow f x, degreeHigh a e x) := rfl

theorem degreeLow_norm_sq (x : Fin 2 → Sphere (a + e)) (i : Fin 2) :
    ‖degreeLow a e x i‖ ^ 2 + ‖(degreeSplit a e (x i).1).2‖ ^ 2 = 1 := by
  rw [degreeLow, ← degreeSplit_norm_sq, show ‖(x i).1‖ = 1 by simp, one_pow]

theorem degreeLift_ne_zero (f : C(Fin 2 → Sphere a, V)) (hf : ∀ y, f y ≠ 0)
    (x : Fin 2 → Sphere (a + e)) : degreeLift f x ≠ 0 := by
  intro h
  have h0 : degreeLiftLow f x = 0 ∧ degreeHigh a e x = 0 := by
    simpa using congrArg WithLp.ofLp h
  have hn (i : Fin 2) : (degreeSplit a e (x i).1).2 = 0 := by
    ext j
    exact congrArg (fun v : DegreeNormal e => v (i, j)) h0.2
  have hl (i : Fin 2) : degreeLow a e x i ≠ 0 := by
    intro hz
    simpa [hz, hn i] using degreeLow_norm_sq x i
  exact (smul_ne_zero (mul_ne_zero (norm_ne_zero_iff.2 (hl 0)) (norm_ne_zero_iff.2 (hl 1)))
    (hf _)) h0.1

/-- The radial normalization of a continuous nonvanishing map. -/
def degreeNormalize {X : Type} [TopologicalSpace X] (f : C(X, V)) (hf : ∀ x, f x ≠ 0) :
    C(X, sphere (0 : V) 1) :=
  (radial V).comp ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩

@[simp]
theorem coe_degreeNormalize {X : Type} [TopologicalSpace X] (f : C(X, V))
    (hf : ∀ x, f x ≠ 0) (x : X) :
    ((degreeNormalize f hf x : sphere (0 : V) 1) : V) = ‖f x‖⁻¹ • f x :=
  coe_radial_apply (V := V) (⟨f x, hf x⟩ : ({0}ᶜ : Set V))

section Tube

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The open part of the sphere where the first orthogonal component is nonzero. -/
def sphereTubeRange (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] : Set (sphere (0 : WithLp 2 (V × W)) 1) :=
  {x | (WithLp.ofLp x.1).1 ≠ 0}

theorem isOpen_sphereTubeRange : IsOpen (sphereTubeRange V W) :=
  isOpen_ne_fun (continuous_fst.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).continuous.comp
    continuous_subtype_val)) continuous_const

/-- The unnormalized vector with a unit first component and arbitrary second component. -/
def sphereTubeVector : C(sphere (0 : V) 1 × W, WithLp 2 (V × W)) :=
  ⟨fun x => WithLp.toLp 2 (x.1.1, x.2),
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

theorem sphereTubeVector_ne_zero (x : sphere (0 : V) 1 × W) :
    sphereTubeVector x ≠ 0 := by
  intro h
  have h₀ := congrArg (fun z : WithLp 2 (V × W) => (WithLp.ofLp z).1) h
  have h₁ : ‖x.1.1‖ = (1 : ℝ) := by simp
  change x.1.1 = 0 at h₀
  simp [h₀] at h₁

/-- The open tube parametrization `(x, w) ↦ (x, w) / ‖(x, w)‖`. -/
def sphereTube : C(sphere (0 : V) 1 × W, sphere (0 : WithLp 2 (V × W)) 1) :=
  degreeNormalize sphereTubeVector sphereTubeVector_ne_zero

theorem sphereTube_blocks (x : sphere (0 : V) 1 × W) :
    WithLp.ofLp (sphereTube x).1 =
      (‖sphereTubeVector x‖⁻¹ • x.1.1, ‖sphereTubeVector x‖⁻¹ • x.2) := by
  rw [sphereTube, coe_degreeNormalize]
  rfl

theorem sphereTube_norm_fst (x : sphere (0 : V) 1 × W) :
    ‖(WithLp.ofLp (sphereTube x).1).1‖ = ‖sphereTubeVector x‖⁻¹ := by
  rw [sphereTube_blocks, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  simp

theorem sphereTube_mem (x : sphere (0 : V) 1 × W) : sphereTube x ∈ sphereTubeRange V W := by
  change (WithLp.ofLp (sphereTube x).1).1 ≠ 0
  rw [← norm_ne_zero_iff, sphereTube_norm_fst]
  exact inv_ne_zero (norm_ne_zero_iff.2 (sphereTubeVector_ne_zero x))

/-- The first direction and relative second coordinate of a vector in the open tube. -/
def sphereTubeInv (z : sphereTubeRange V W) : sphere (0 : V) 1 × W :=
  let x := (WithLp.ofLp z.1.1).1
  let α := ‖x‖⁻¹
  (⟨α • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])⟩, α • (WithLp.ofLp z.1.1).2)

theorem continuous_sphereTubeInv : Continuous (sphereTubeInv (V := V) (W := W)) := by
  have h : Continuous (fun z : sphereTubeRange V W => WithLp.ofLp z.1.1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hα : Continuous (fun z : sphereTubeRange V W => ‖(WithLp.ofLp z.1.1).1‖⁻¹) :=
    h.fst.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2
  exact ((hα.smul h.fst).subtype_mk _).prodMk (hα.smul h.snd)

theorem sphereTubeInv_apply_sphereTube (x : sphere (0 : V) 1 × W) :
    sphereTubeInv ⟨sphereTube x, sphereTube_mem x⟩ = x := by
  have hn := norm_ne_zero_iff.2 (sphereTubeVector_ne_zero x)
  refine Prod.ext (Subtype.ext ?_) ?_
  · change ‖(WithLp.ofLp (sphereTube x).1).1‖⁻¹ • (WithLp.ofLp (sphereTube x).1).1 = x.1.1
    rw [sphereTube_norm_fst, inv_inv, sphereTube_blocks, smul_smul, mul_inv_cancel₀ hn, one_smul]
  · change ‖(WithLp.ofLp (sphereTube x).1).1‖⁻¹ • (WithLp.ofLp (sphereTube x).1).2 = x.2
    rw [sphereTube_norm_fst, inv_inv, sphereTube_blocks, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem sphereTube_apply_sphereTubeInv (z : sphereTubeRange V W) :
    sphereTube (sphereTubeInv z) = z.1 := by
  have he : sphereTubeVector (sphereTubeInv z) = ‖(WithLp.ofLp z.1.1).1‖⁻¹ • z.1.1 := rfl
  have hnorm : ‖z.1.1‖ = 1 := by simp
  have hn := norm_ne_zero_iff.2 z.2
  apply Subtype.ext
  rw [sphereTube, coe_degreeNormalize, he, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hnorm, mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The open tube is homeomorphic to the equatorial sphere times its normal space. -/
def sphereTubeHomeomorph : sphere (0 : V) 1 × W ≃ₜ sphereTubeRange V W where
  toFun x := ⟨sphereTube x, sphereTube_mem x⟩
  invFun := sphereTubeInv
  left_inv := sphereTubeInv_apply_sphereTube
  right_inv z := Subtype.ext (sphereTube_apply_sphereTubeInv z)
  continuous_toFun := sphereTube.continuous.subtype_mk _
  continuous_invFun := continuous_sphereTubeInv

theorem isOpenEmbedding_sphereTube : IsOpenEmbedding (sphereTube (V := V) (W := W)) :=
  (isOpen_sphereTubeRange (V := V) (W := W)).isOpenEmbedding_subtypeVal.comp
    sphereTubeHomeomorph.isOpenEmbedding

end Tube

/-- The homeomorphism that interleaves the two normal blocks with the two equatorial
directions. -/
def degreeTubeParams (a e : ℕ) :
    (Fin 2 → Sphere a) × DegreeNormal e ≃ₜ (Fin 2 → Sphere a × DegreeEuclidean e) where
  toFun x i := (x.1 i, WithLp.toLp 2 fun j => x.2 (i, j))
  invFun x := (fun i => (x i).1, WithLp.toLp 2 fun p => (x p.1).2 p.2)
  left_inv x := by ext <;> rfl
  right_inv x := by ext <;> rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (continuous_apply (i, j)).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
  continuous_invFun := (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => (continuous_apply p.2).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp (continuous_apply p.1)))))

/-- The sphere homeomorphism induced by the block splitting. -/
def degreeSplitSphere (a e : ℕ) : Sphere (a + e) ≃ₜ
    sphere (0 : WithLp 2 (DegreeEuclidean (a + 1) × DegreeEuclidean e)) 1 :=
  (degreeSplitLp a e).toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

/-- Product of the two open tubes around the equators. -/
def degreeSourceTube (a e : ℕ) : C((Fin 2 → Sphere a) × DegreeNormal e, Fin 2 → Sphere (a + e)) :=
  ⟨fun x i => (degreeSplitSphere a e).symm (sphereTube (degreeTubeParams a e x i)),
    continuous_pi fun i => (degreeSplitSphere a e).symm.continuous.comp
      (sphereTube.continuous.comp ((continuous_apply i).comp (degreeTubeParams a e).continuous))⟩

theorem isOpenEmbedding_degreeSourceTube (a e : ℕ) : IsOpenEmbedding (degreeSourceTube a e) := by
  have h := IsOpenEmbedding.piMap (fun _ : Fin 2 =>
    (degreeSplitSphere a e).symm.isOpenEmbedding.comp isOpenEmbedding_sphereTube)
  exact h.comp (degreeTubeParams a e).isOpenEmbedding

theorem degreeSourceTube_blocks (x : (Fin 2 → Sphere a) × DegreeNormal e) (i : Fin 2) :
    degreeSplit a e (degreeSourceTube a e x i).1 =
      WithLp.ofLp (sphereTube (degreeTubeParams a e x i)).1 := by
  exact congrArg (fun y : sphere (0 : WithLp 2 (DegreeEuclidean (a + 1) × DegreeEuclidean e)) 1 =>
    WithLp.ofLp y.1) ((degreeSplitSphere a e).apply_symm_apply _)

theorem degreeSourceTube_range (x : Fin 2 → Sphere (a + e)) (h : ∀ i, degreeLow a e x i ≠ 0) :
    x ∈ range (degreeSourceTube a e) := by
  let p (i : Fin 2) := sphereTubeInv ⟨degreeSplitSphere a e (x i), h i⟩
  refine ⟨(degreeTubeParams a e).symm p, funext fun i => ?_⟩
  change (degreeSplitSphere a e).symm
    (sphereTube (degreeTubeParams a e ((degreeTubeParams a e).symm p) i)) = x i
  rw [(degreeTubeParams a e).apply_symm_apply, show sphereTube (p i) = degreeSplitSphere a e (x i)
    from sphereTube_apply_sphereTubeInv ⟨degreeSplitSphere a e (x i), h i⟩,
    (degreeSplitSphere a e).symm_apply_apply]

/-- The radial factor in the `i`th source chart. -/
def degreeTubeFactor (x : (Fin 2 → Sphere a) × DegreeNormal e) (i : Fin 2) : ℝ :=
  ‖sphereTubeVector (degreeTubeParams a e x i)‖⁻¹

theorem degreeTubeFactor_pos (x : (Fin 2 → Sphere a) × DegreeNormal e) (i : Fin 2) :
    0 < degreeTubeFactor x i := inv_pos.2 (norm_pos_iff.2 (sphereTubeVector_ne_zero _))

theorem degreeLow_sourceTube (x : (Fin 2 → Sphere a) × DegreeNormal e) (i : Fin 2) :
    degreeLow a e (degreeSourceTube a e x) i = degreeTubeFactor x i • (x.1 i).1 := by
  rw [degreeLow, degreeSourceTube_blocks, sphereTube_blocks]
  rfl

theorem degreeHigh_sourceTube (x : (Fin 2 → Sphere a) × DegreeNormal e) (i : Fin 2) (j : Fin e) :
    degreeHigh a e (degreeSourceTube a e x) (i, j) = degreeTubeFactor x i * x.2 (i, j) := by
  change (degreeSplit a e (degreeSourceTube a e x i).1).2 j = _
  rw [degreeSourceTube_blocks, sphereTube_blocks]
  rfl

theorem degreeLiftLow_sourceTube (f : C(Fin 2 → Sphere a, V))
    (x : (Fin 2 → Sphere a) × DegreeNormal e) :
    degreeLiftLow f (degreeSourceTube a e x) =
      (degreeTubeFactor x 0 * degreeTubeFactor x 1) • f x.1 := by
  have hn (i : Fin 2) : ‖degreeLow a e (degreeSourceTube a e x) i‖ = degreeTubeFactor x i := by
    rw [degreeLow_sourceTube, norm_smul, Real.norm_of_nonneg (degreeTubeFactor_pos x i).le]
    simp
  have hpt : Dihedral.ptOf (degreeLow a e (degreeSourceTube a e x)) = x.1 := by
    funext i
    rw [Dihedral.ptOf, degreeLow_sourceTube, Dihedral.normalize_smul (degreeTubeFactor_pos x i)]
    apply Subtype.ext
    have hne : (x.1 i).1 ≠ 0 := by
      intro h
      have hu : ‖(x.1 i).1‖ = (1 : ℝ) := by simp
      simp [h] at hu
    rw [Dihedral.normalize_coe hne]
    simp
  rw [degreeLiftLow, hn 0, hn 1, hpt]

end TransversalEquipartitions
