module

public import TopComb.KTheory.EquivariantStable.SelfMapCoefficients
public import TopComb.KTheory.StructuredIndex.HopfCharacters
public import TopComb.KTheory.StructuredIndex.HopfMap
public import TopComb.KTheory.StructuredIndex.LineFields

/-!
# The index of the equivariant quaternionic Hopf bundle

Let `p : P(W) → S` be the equivariant quaternionic Hopf map, where `W = ℂ⁴` with the involution
`g = diag(1, 1, -1, -1)`, and where `S` is the sphere for the representation `ℂ²` with the
involution `y ↦ -y`. For a class `ξ` in `K_G(S)` the characters at `g` of the index bundles of
`p*(ξ)` define a germ `TopComb.HopfSpace.hopfCharacter ξ` of sequences of complex numbers.

* `TopComb.HopfSpace.hopfCharacter_hopfClass`: let `η` be the class of the quaternionic Hopf bundle
  `H`. For odd `n` the character of the index of `p*(η - η_∞)` is `n + 2`. Here `η_∞` is the class
  of the product bundle with the same fibre at the pole `(1, 0)`.
* `TopComb.HopfSpace.poleDifference_mul_hopfCharacter`: for each class `ξ` with the difference `D`
  of the characters at the poles, the character of the index of `p*(ξ - ξ_∞)` is `-D (n + 2) / 4`
  for odd `n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory Filter
open scoped Classical MonoidalCategory ComplexConjugate InnerProductSpace

namespace TopComb.HopfSpace

open EquivariantThom UnitSphere BurnsideRing ContinuousBundle Quantization PoleSphere

/-! ### Line fields in `W` -/

/-- The linear representation on `W`. -/
def hopfRho : Representation ℂ TwoGroup HopfSpace :=
  Representation.ofDistribMulAction ℂ TwoGroup HopfSpace

theorem hopfRho_apply (g : TwoGroup) (w : HopfSpace) : hopfRho g w = g • w := rfl

theorem lineProjection_twoGroup_smul (g : TwoGroup) (s : UnitSphere HopfSpace) (w : HopfSpace) :
    lineProjection (g • s) (g • w) = g • lineProjection s w := by
  rw [lineProjection_apply, lineProjection_apply, coe_smul, inner_units_smul,
    smul_comm g]

theorem lineProjection_idem (s : UnitSphere HopfSpace) (w : HopfSpace) :
    lineProjection s (lineProjection s w) = lineProjection s w := by
  rw [lineProjection_apply, lineProjection_apply, inner_smul_right, inner_coe_self, mul_one]

/-- An equivariant map of the unit sphere of `W` which induces a map on the space of the lines. -/
structure SphereField where
  /-- The map. -/
  toFun : UnitSphere HopfSpace → UnitSphere HopfSpace
  continuous_toFun : Continuous toFun
  smul_toFun : ∀ (g : TwoGroup) s, toFun (g • s) = g • toFun s
  congr : ∀ s t, lineProjection s = lineProjection t →
    lineProjection (toFun s) = lineProjection (toFun t)

namespace SphereField

variable (σ : SphereField)

/-- The projections onto the lines of a field, as a function on the space of the lines. -/
def proj : ProjSpace HopfSpace → HopfSpace →L[ℂ] HopfSpace :=
  Quotient.lift (fun s ↦ lineProjection (σ.toFun s)) σ.congr

theorem proj_mk (s : UnitSphere HopfSpace) :
    σ.proj (ProjSpace.mk s) = lineProjection (σ.toFun s) := rfl

theorem continuous_proj : Continuous σ.proj :=
  Continuous.quotient_lift (f := fun s ↦ lineProjection (σ.toFun s))
    (continuous_lineProjection.comp σ.continuous_toFun) σ.congr

theorem proj_idem (y : ProjSpace HopfSpace) (w : HopfSpace) :
    σ.proj y (σ.proj y w) = σ.proj y w := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  exact lineProjection_idem _ w

theorem proj_smul (g : TwoGroup) (y : ProjSpace HopfSpace) (w : HopfSpace) :
    σ.proj (g • y) (hopfRho g w) = hopfRho g (σ.proj y w) := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  rw [ProjSpace.smul_mk, proj_mk, proj_mk, σ.smul_toFun]
  exact lineProjection_twoGroup_smul g _ w

/-- The line field in the representation `W` given by a map of the unit sphere. -/
def lineField : LineField (UnitSphere HopfSpace) (FDRep.of hopfRho) where
  up s := ofOp (ContinuousLinearMap.toSpanSingleton ℂ (σ.toFun s : HopfSpace))
  dn s := ofOp (innerSL ℂ (σ.toFun s : HopfSpace))
  continuous_up := matrixContinuous_ofOp
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := HopfSpace)).continuous.comp
      (continuous_coe.comp σ.continuous_toFun))
  continuous_dn := matrixContinuous_ofOp
    ((innerSL ℂ).continuous.comp (continuous_coe.comp σ.continuous_toFun))
  up_dn s := FGModuleCat.hom_ext (LinearMap.ext fun c ↦ by
    change ⟪(σ.toFun s : HopfSpace), c • (σ.toFun s : HopfSpace)⟫_ℂ = c
    rw [inner_smul_right, inner_coe_self, mul_one])
  smul_up g s := FGModuleCat.hom_ext (LinearMap.ext fun c ↦ by
    change g • c • (σ.toFun s : HopfSpace) = c • (σ.toFun (g • s) : HopfSpace)
    rw [σ.smul_toFun, coe_smul, smul_comm g])
  smul_dn g s := FGModuleCat.hom_ext (LinearMap.ext fun w ↦ by
    change ⟪(σ.toFun (g • s) : HopfSpace), g • w⟫_ℂ = ⟪(σ.toFun s : HopfSpace), w⟫_ℂ
    rw [σ.smul_toFun, coe_smul, inner_units_smul])
  idem y := ofOp (σ.proj y)
  continuous_idem := matrixContinuous_ofOp σ.continuous_proj
  smul_idem g y := FGModuleCat.hom_ext (LinearMap.ext fun w ↦ σ.proj_smul g y w)
  idem_proj _ := rfl
  idem_idem y := FGModuleCat.hom_ext (LinearMap.ext fun w ↦ σ.proj_idem y w)

/-- The class of the line bundle of a field. -/
def lineClass : ContinuousK TwoGroup (ProjSpace HopfSpace) :=
  SplitK0.of (opBundle hopfRho σ.proj σ.continuous_proj σ.proj_idem σ.proj_smul)

theorem trace_smulRight (v u : HopfSpace) :
    LinearMap.trace ℂ HopfSpace ((innerSL ℂ v).smulRight u).toLinearMap = ⟪v, u⟫_ℂ := by
  have h : ((innerSL ℂ v).smulRight u).toLinearMap =
      LinearMap.smulRight (innerSL ℂ v).toLinearMap u := rfl
  rw [h, LinearMap.trace_smulRight]
  rfl

/-- The character of the line bundle at a fixed line. -/
theorem fixedCharacter_lineClass (g : TwoGroup) (s : UnitSphere HopfSpace)
    (h : g • ProjSpace.mk s = ProjSpace.mk s) :
    fixedCharacter g (ProjSpace.mk s) h σ.lineClass =
      ⟪(σ.toFun s : HopfSpace), g • (σ.toFun s : HopfSpace)⟫_ℂ := by
  rw [lineClass, fixedCharacter_opBundle, ← trace_smulRight]
  congr 1
  refine LinearMap.ext fun w ↦ ?_
  change g • ⟪(σ.toFun s : HopfSpace), w⟫_ℂ • (σ.toFun s : HopfSpace) = _
  rw [smul_comm g]
  rfl

/-- The index of the line bundle of a field over the point. -/
theorem indexK_lineClass (m : ℕ → ℕ) (c : UnitSphere HopfSpace → UnitSphere HopfSpace → ℂ)
    (hc : ∀ s t, ⟪(σ.toFun s : HopfSpace), (σ.toFun t : HopfSpace)⟫_ℂ = c s t)
    (h : KernelNull fun (n : ℕ) (_ : PUnit.{1}) (s t : UnitSphere HopfSpace) ↦
      kernel (m n) s t - kernel n s t * c s t) :
    indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd
        σ.lineClass) =
      bundleGerm fun n ↦
        (trivial TwoGroup PUnit.{1}).obj (scalarRep TwoGroup (UnitSphere HopfSpace) (m n)) := by
  have h1 := σ.lineField.isIndex (X := PUnit.{1}) m c (fun s t ↦
    FGModuleCat.hom_ext (LinearMap.ext fun z ↦ by
      change ⟪(σ.toFun s : HopfSpace), z • (σ.toFun t : HopfSpace)⟫_ℂ = c s t * z
      rw [inner_smul_right, hc, mul_comm])) h
  rw [lineClass, pullContinuousK_of]
  exact indexK_of h1

/-- The field of the vectors `s`. -/
def self : SphereField := ⟨id, continuous_id, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩

/-- The field of the vectors `j(s)`. -/
def quat : SphereField where
  toFun := symmetry.toHomeomorph
  continuous_toFun := symmetry.toHomeomorph.continuous
  smul_toFun := symmetry_smul
  congr s t h := by
    rw [lineProjection_eq_iff_inner] at h ⊢
    refine Eq.trans ?_ h
    exact (congrArg norm (inner_quat_quat _ _)).trans (RCLike.norm_conj _)

/-- The constant field of a fixed vector. -/
def const (e : UnitSphere HopfSpace) (he : ∀ g : TwoGroup, g • e = e) : SphereField :=
  ⟨fun _ ↦ e, continuous_const, fun g _ ↦ (he g).symm, fun _ _ _ ↦ rfl⟩

/-- **The index of the tautological line bundle** is given by the polynomials of degree `n + 1`. -/
theorem indexK_self :
    indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd
        self.lineClass) =
      bundleGerm fun n ↦
        (trivial TwoGroup PUnit.{1}).obj (scalarRep TwoGroup (UnitSphere HopfSpace) (n + 1)) := by
  refine self.indexK_lineClass (· + 1) (fun s t ↦ ⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ)
    (fun _ _ ↦ rfl) ⟨fun n _ s l ↦ ?_, fun l ε hε ↦ ?_⟩
  · have h : Continuous fun t ↦ kernel (n + 1) s t -
        kernel n s t * ⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ :=
      (continuous_kernel_right _ s).sub
        ((continuous_kernel_right n s).mul (continuous_inner_right s))
    exact l.continuous_of_finiteDimensional.comp h
  have hB : (0 : ℝ) < 2 ^ projDim HopfSpace := by positivity
  let C := ‖l 1‖ + 1
  have hC : 0 < C := by positivity
  filter_upwards [eventually_polyDim_sub_le HopfSpace 1
    (show 0 < ε / (C * 2 ^ projDim HopfSpace) by positivity)] with n hn _ s
  set δ := ε / (C * 2 ^ projDim HopfSpace) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hD : 0 ≤ (polyDim HopfSpace (n + 1) : ℝ) - polyDim HopfSpace n :=
    sub_nonneg.2 (Nat.cast_le.2 (Nat.choose_le_choose _ (by omega)))
  have h1 (t : UnitSphere HopfSpace) : kernel (n + 1) s t -
      kernel n s t * ⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ =
        ((polyDim HopfSpace (n + 1) - polyDim HopfSpace n : ℝ) : ℂ) *
          ⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ ^ (n + 1) := by
    rw [kernel_eq, kernel_eq]
    push_cast
    ring
  have h2 (t : UnitSphere HopfSpace) : ‖l (kernel (n + 1) s t -
      kernel n s t * ⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ)‖ ≤ ‖kernel n s t‖ * (δ * C) := by
    have h8 (z : ℂ) : ‖l z‖ = ‖z‖ * ‖l 1‖ := by
      rw [← norm_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have h9 : ‖⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ‖ ^ (n + 1) ≤
        ‖⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) (norm_inner_le s t) (Nat.le_succ n)
    rw [h8, h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD, norm_pow, kernel_eq, norm_mul,
      Complex.norm_natCast, norm_pow]
    calc _ ≤ δ * polyDim HopfSpace n * ‖⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ‖ ^ n * C := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one
      _ = _ := by ring
  have hk : Continuous fun t ↦ ‖kernel n s t‖ := (continuous_kernel_right n s).norm
  calc _ ≤ ∫ t, ‖kernel n s t‖ * (δ * C) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_of_continuous hk).mul_const _) (.of_forall h2)
    _ = (∫ t, ‖kernel n s t‖) * (δ * C) := integral_mul_const _ _
    _ ≤ 2 ^ projDim HopfSpace * (δ * C) := by
        gcongr
        exact Quantization.integral_norm_kernel_le n s
    _ = ε := by
        rw [hδ]
        field_simp

/-- The index of the line bundle of the vectors `j(s)` is given by the polynomials of degree
`n - 1`. -/
theorem indexK_quat :
    indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd
        quat.lineClass) =
      bundleGerm fun n ↦
        (trivial TwoGroup PUnit.{1}).obj (scalarRep TwoGroup (UnitSphere HopfSpace) (n - 1)) := by
  refine quat.indexK_lineClass (· - 1) (fun s t ↦ ⟪(t : HopfSpace), (s : HopfSpace)⟫_ℂ ^ 1)
    (fun s t ↦ ?_) (kernelNull_line PUnit.{1} 1)
  rw [pow_one, ← inner_conj_symm (t : HopfSpace) (s : HopfSpace)]
  exact inner_quat_quat _ _

theorem indexK_const (e : UnitSphere HopfSpace) (he : ∀ g : TwoGroup, g • e = e) :
    indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd
        (const e he).lineClass) =
      bundleGerm fun n ↦
        (trivial TwoGroup PUnit.{1}).obj (scalarRep TwoGroup (UnitSphere HopfSpace) n) := by
  refine (const e he).indexK_lineClass id (fun _ _ ↦ 1) (fun _ _ ↦ inner_coe_self e) ?_
  simp only [id, mul_one, sub_self]
  exact ⟨fun _ _ _ ↦ MatrixContinuous.const 0, fun l ε hε ↦ .of_forall fun n _ s ↦ by
    simpa using hε.le⟩

end SphereField

end TopComb.HopfSpace
