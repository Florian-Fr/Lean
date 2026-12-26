module

public import TopComb.KTheory.HopfInvariant.BottClasses
public import TopComb.KTheory.StructuredIndex.HopfBundle
public import TopComb.KTheory.StructuredIndex.HopfCharacters
public import TopComb.RealSphereBundles.StructuredBundles

/-!
# The index of the Bott class along the quaternionic Hopf map

Let `t : ℂP³ → S⁴` be the quaternionic Hopf map, and let `b` be the Bott class of `S⁴`, the
one-point compactification of `ℂ²`. The index in degree `n` of a class on `Y × ℂP³` is a class on
`Y`; for the powers of the dual of the tautological bundle it is the space of the homogeneous
polynomials of degree `n` in four variables, whose dimension is `C(n + 3, 3)`.

* `TopComb.RealSphereBundles.exists_mul_indexK_bott`: **the index of the Bott class**: there is an
  integer `m` such that `m` times the index of `t^* b` in degree `n` is
  `C(n + 4, 3) + C(n + 2, 3) - 2 C(n + 3, 3) = n + 2` for all large `n`.

For the proof the quaternionic Hopf bundle `H` over `S⁴` is used. Its class is `2 + m b`, and
`t^* H` is the sum of the line bundles of the vectors `s` and `j(s)`, whose indices are the spaces
of the polynomials of degree `n + 1` and `n - 1`.

All spaces have the action of the group with one element.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory Filter Module
open scoped Classical ComplexConjugate InnerProductSpace

namespace TopComb.RealSphereBundles

open BurnsideRing ContinuousBundle Quantization KTheory EquivariantThom UnitSphere HopfSpace
  PoleSphere

/-! ### Integers in the representation ring -/

section Integers

theorem character_eq_finrank (V : FDRep ℂ OneElementGroup) (g : OneElementGroup) :
    V.character g = finrank ℂ V := by
  rw [Subsingleton.elim g (1 : OneElementGroup), FDRep.char_one]

/-- The class of a representation of the group with one element is its dimension. -/
theorem repRing_of_eq_natCast (V : FDRep ℂ OneElementGroup) :
    (SplitK0.of V : repRing ℂ OneElementGroup) = (finrank ℂ V : ℕ) := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [repRingCharacter_of, character_eq_finrank, map_natCast]
  rfl

/-- The elements of the representation ring of the group with one element are integers. -/
theorem exists_repRing_eq_intCast (r : repRing ℂ OneElementGroup) : ∃ m : ℤ, r = m := by
  induction r using SplitK0.induction_on with
  | zero => exact ⟨0, Int.cast_zero.symm⟩
  | of V => exact ⟨finrank ℂ V, by rw [repRing_of_eq_natCast, Int.cast_natCast]⟩
  | add a b ha hb =>
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact ⟨m + n, (Int.cast_add m n).symm⟩
  | neg a ha =>
    obtain ⟨m, rfl⟩ := ha
    exact ⟨-m, (Int.cast_neg m).symm⟩

variable {X : Type} [TopologicalSpace X] [MulAction OneElementGroup X]

/-- The class of a product bundle is the dimension of its fibre. -/
theorem bundleCls_trivial (V : FDRep ℂ OneElementGroup) :
    bundleCls ((trivial OneElementGroup X).obj V) = (finrank ℂ V : ℕ) := by
  refine (productBundleK_of OneElementGroup X V).symm.trans ?_
  rw [repRing_of_eq_natCast, map_natCast]

/-- The elements of the K-theory of a point are integers. -/
theorem exists_eq_intCast_point [Unique X] (a : ContinuousK OneElementGroup X) :
    ∃ m : ℤ, a = m := by
  have : CompactSpace X := Finite.compactSpace
  have : ContractibleSpace X :=
    (Homeomorph.homeomorphOfUnique X PUnit.{1}).contractibleSpace
  obtain ⟨m, hm⟩ := K.exists_eq_intCast_of_contractible (unitKEquiv OneElementGroup X a)
  exact ⟨m, (unitKEquiv OneElementGroup X).injective (hm.trans (map_intCast _ m).symm)⟩

end Integers

/-! ### The spaces -/

/-- The action of the group with one element on the space `ℂ⁴`. -/
scoped instance : DistribMulAction OneElementGroup HopfSpace where
  smul _ w := w
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

scoped instance : SMulCommClass OneElementGroup ℂ HopfSpace := ⟨fun _ _ _ ↦ rfl⟩

scoped instance : IsIsometricSMul OneElementGroup HopfSpace := ⟨fun _ ↦ isometry_id⟩

/-- The space `ℂ²` with the action of the group with one element. -/
abbrev PlaneSpace : Type := UnitSpace SignSpace

theorem finrank_hopfSpace : finrank ℂ HopfSpace = 4 := finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 4)

theorem polyDim_hopfSpace (n : ℕ) : polyDim HopfSpace n = (n + 3).choose 3 := by
  have h : projDim HopfSpace = 3 := by rw [projDim, finrank_hopfSpace]
  rw [polyDim, h]

/-- The dimension of the space of the homogeneous polynomials of degree `n`. -/
theorem finrank_scalarRep (n : ℕ) :
    finrank ℂ (scalarRep OneElementGroup (UnitSphere HopfSpace) n) = (n + 3).choose 3 := by
  let P := UnitSphere HopfSpace
  have h1 : finrank ℂ (scalarRep OneElementGroup P n) = Fintype.card (Idx P n) :=
    finrank_fintype_fun_eq_card (η := Idx P n) ℂ
  have h2 : ∫ s : P, kernel n s s = (Fintype.card (Idx P n) : ℂ) := by
    have h3 (s : P) : kernel n s s = ∑ k, dual n k s * mon n k s :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp only [h3]
    refine (integral_finsetSum _ fun k _ ↦ integrable_of_continuous
      ((continuous_dual n k).mul (continuous_mon n k))).trans ?_
    simp [integral_dual_mul_mon]
  have h4 : ∫ s : P, kernel n s s = ((n + 3).choose 3 : ℂ) := by
    have h5 (s : P) : kernel n s s = ((n + 3).choose 3 : ℂ) := by
      rw [kernel_eq, inner_coe_self, one_pow, mul_one, polyDim_hopfSpace]
    simp [h5]
  rw [h1]
  exact_mod_cast h2.symm.trans h4

/-- The quaternionic Hopf map `ℂP³ → S⁴`. -/
def lineHopf : ProjSpace HopfSpace →[OneElementGroup] OnePoint PlaneSpace :=
  ⟨fun y ↦ (onePointHomeomorph SignSpace).symm (hopfMap y), fun g y ↦ by
    rw [subsingleton_smul]
    exact (subsingleton_smul OneElementGroup _ g _).symm⟩

theorem continuous_lineHopf : Continuous lineHopf :=
  (onePointHomeomorph SignSpace).symm.continuous.comp continuous_hopfMap

theorem lineHopf_symmetry (s : UnitSphere HopfSpace) :
    lineHopf (ProjSpace.mk (symmetry.toHomeomorph s)) = lineHopf (ProjSpace.mk s) :=
  congrArg (onePointHomeomorph SignSpace).symm (hopfMap_quat s)

/-! ### Line fields -/

/-- The index of a constant line. -/
def constLine : LineField (UnitSphere HopfSpace) (FDRep.of (1 : Representation ℂ OneElementGroup ℂ))
    where
  up _ := ofOp (.id ℂ ℂ)
  dn _ := ofOp (.id ℂ ℂ)
  continuous_up := MatrixContinuous.const _
  continuous_dn := MatrixContinuous.const _
  up_dn _ := rfl
  smul_up _ _ := rfl
  smul_dn _ _ := rfl
  idem _ := ofOp (.id ℂ ℂ)
  continuous_idem := MatrixContinuous.const _
  smul_idem _ _ := rfl
  idem_proj _ := rfl
  idem_idem _ := rfl

/-- The unit vectors in the lines of a field, as a line field for the group with one element. -/
def unitLine (σ : SphereField) :
    LineField (UnitSphere HopfSpace) (FDRep.of (1 : Representation ℂ OneElementGroup HopfSpace))
    where
  up := σ.lineField.up
  dn := σ.lineField.dn
  continuous_up := σ.lineField.continuous_up
  continuous_dn := σ.lineField.continuous_dn
  up_dn := σ.lineField.up_dn
  smul_up _ _ := rfl
  smul_dn _ _ := rfl
  idem := σ.lineField.idem
  continuous_idem := σ.lineField.continuous_idem
  smul_idem _ _ := by rw [subsingleton_smul]; rfl
  idem_proj := σ.lineField.idem_proj
  idem_idem := σ.lineField.idem_idem

/-- The class of the line bundle of a field over the space of the lines in `ℂ⁴`. -/
def fieldCls (σ : SphereField) : ContinuousK OneElementGroup (ProjSpace HopfSpace) :=
  bundleCls (unitLine σ).bundle

section Index

variable (Y : Type) [TopologicalSpace Y] [MulAction OneElementGroup Y] [CompactSpace Y]

/-- The number `C(n + 3, 3)` in the K-theory of a space. -/
def polyInt (n : ℕ) : ContinuousK OneElementGroup Y := ((n + 3).choose 3 : ℕ)

/-- The pullback of a class on the space of the lines in `ℂ⁴` to a product. -/
abbrev pullLines : ContinuousK OneElementGroup (ProjSpace HopfSpace) →+*
    ContinuousK OneElementGroup (Y × ProjSpace HopfSpace) :=
  pullContinuousK (baseSnd OneElementGroup Y (ProjSpace HopfSpace)) continuous_baseSnd

omit [CompactSpace Y] in
/-- The germ of the classes of the spaces of polynomials. -/
theorem bundleGerm_scalarRep (m : ℕ → ℕ) : bundleGerm (fun n ↦ (trivial OneElementGroup Y).obj
    (scalarRep OneElementGroup (UnitSphere HopfSpace) (m n))) =
      Germ.ofFun (l := atTop) fun n ↦ polyInt Y (m n) :=
  congrArg (Germ.ofFun (l := atTop)) (funext fun n ↦ by
    rw [polyInt, ← finrank_scalarRep]
    exact bundleCls_trivial _)

theorem indexK_one : indexK (UnitSphere HopfSpace)
    (1 : ContinuousK OneElementGroup (Y × ProjSpace HopfSpace)) =
      Germ.ofFun (l := atTop) fun n ↦ polyInt Y n := by
  have h1 := constLine.isIndex (X := Y) id (fun _ _ ↦ 1) (fun _ _ ↦ (one_smul ℂ _).symm) (by
    simp only [id, mul_one, sub_self]
    exact ⟨fun _ _ _ ↦ MatrixContinuous.const 0, fun l ε hε ↦ .of_forall fun n _ s ↦ by
      simpa using hε.le⟩)
  have h2 : Nonempty (constLine.bundle ≅ (trivial OneElementGroup (ProjSpace HopfSpace)).obj
      (FDRep.of (1 : Representation ℂ OneElementGroup ℂ))) :=
    nonempty_iso_of_ambientFun (fun _ ↦ 𝟙 _) (fun _ ↦ 𝟙 _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (MatrixContinuous.const _) (MatrixContinuous.const _)
      (fun y ↦ (Category.id_comp _).trans (idemFun_idemBundle constLine.idem
        constLine.smul_idem constLine.continuous_idem constLine.idem_idem y).symm)
      fun y ↦ (Category.id_comp _).trans (idemFun_trivial _ _).symm
  have h3 : bundleCls constLine.bundle = 1 := by
    rw [bundleCls_congr h2.some, bundleCls_trivial]
    exact (congrArg Nat.cast (finrank_self ℂ)).trans Nat.cast_one
  rw [← map_one (pullLines Y), ← h3, pull_bundleCls]
  exact (indexK_of h1).trans (bundleGerm_scalarRep Y id)

/-- The index of the line bundle of a field. -/
theorem indexK_fieldCls (σ : SphereField) (m : ℕ → ℕ)
    (c : UnitSphere HopfSpace → UnitSphere HopfSpace → ℂ)
    (hc : ∀ s t, ⟪(σ.toFun s : HopfSpace), (σ.toFun t : HopfSpace)⟫_ℂ = c s t)
    (h : KernelNull fun (n : ℕ) (_ : Y) (s t : UnitSphere HopfSpace) ↦
      kernel (m n) s t - kernel n s t * c s t) :
    indexK (UnitSphere HopfSpace) (pullLines Y (fieldCls σ)) =
      Germ.ofFun (l := atTop) fun n ↦ polyInt Y (m n) := by
  have h0 (s t : UnitSphere HopfSpace) :
      σ.lineField.up t ≫ σ.lineField.dn s = c s t • 𝟙 (FGModuleCat.of ℂ ℂ) :=
    FGModuleCat.hom_ext (LinearMap.ext fun z ↦ by
      change ⟪(σ.toFun s : HopfSpace), z • (σ.toFun t : HopfSpace)⟫_ℂ = c s t * z
      rw [inner_smul_right, hc, mul_comm])
  have h1 := (unitLine σ).isIndex (X := Y) m c h0 h
  rw [fieldCls, pull_bundleCls]
  exact (indexK_of h1).trans (bundleGerm_scalarRep Y m)

theorem indexK_quat : indexK (UnitSphere HopfSpace) (pullLines Y (fieldCls .quat)) =
    Germ.ofFun (l := atTop) fun n ↦ polyInt Y (n - 1) := by
  refine indexK_fieldCls Y .quat (· - 1) (fun s t ↦ ⟪(t : HopfSpace), (s : HopfSpace)⟫_ℂ ^ 1)
    (fun s t ↦ ?_) (kernelNull_line Y 1)
  rw [pow_one, ← inner_conj_symm (t : HopfSpace) (s : HopfSpace)]
  exact inner_quat_quat _ _

omit [TopologicalSpace Y] [MulAction OneElementGroup Y] [CompactSpace Y] in
/-- The kernels of degree `n + 1` and the products of the kernels of degree `n` with the inner
products have the same limit. -/
theorem kernelNull_succ : KernelNull fun (n : ℕ) (_ : Y) (s t : UnitSphere HopfSpace) ↦
    kernel (n + 1) s t - kernel n s t * ⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ := by
  refine ⟨fun n _ s l ↦ ?_, fun l ε hε ↦ ?_⟩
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

theorem indexK_self : indexK (UnitSphere HopfSpace) (pullLines Y (fieldCls .self)) =
    Germ.ofFun (l := atTop) fun n ↦ polyInt Y (n + 1) :=
  indexK_fieldCls Y .self (· + 1) (fun s t ↦ ⟪(s : HopfSpace), (t : HopfSpace)⟫_ℂ)
    (fun _ _ ↦ rfl) (kernelNull_succ Y)

end Index

/-! ### The quaternionic Hopf bundle -/

/-- The class of the quaternionic Hopf bundle over `S⁴`. -/
def hopfCls : ContinuousK OneElementGroup (OnePoint PlaneSpace) :=
  bundleCls (opBundle (1 : Representation ℂ OneElementGroup HopfSpace)
    (fun x ↦ hopfProj (onePointHomeomorph SignSpace x))
    (continuous_hopfProj.comp (onePointHomeomorph SignSpace).continuous)
    (fun x ↦ hopfProj_idem (onePointHomeomorph SignSpace x))
    fun g x v ↦ by rw [subsingleton_smul]; rfl)

/-- The pullback of the quaternionic Hopf bundle to `ℂP³` is the sum of the line bundles of the
vectors `s` and `j(s)`. -/
theorem pull_hopfCls : pullContinuousK lineHopf continuous_lineHopf hopfCls =
    fieldCls .self + fieldCls .quat := by
  have h (s t : UnitSphere HopfSpace) (h : ⟪(t : HopfSpace), (s : HopfSpace)⟫_ℂ = 0)
      (w : HopfSpace) : lineProjection t (lineProjection s w) = 0 := by
    rw [lineProjection_apply, lineProjection_apply, inner_smul_right, h, mul_zero, zero_smul]
  refine (pull_opBundle _ _ _ _ _ lineHopf continuous_lineHopf).trans ?_
  refine of_opBundle_add (1 : Representation ℂ OneElementGroup HopfSpace) _ _ _ _
    SphereField.self.continuous_proj SphereField.quat.continuous_proj _ SphereField.self.proj_idem
    SphereField.quat.proj_idem _ (fun g y v ↦ by rw [subsingleton_smul]; rfl)
    (fun g y v ↦ by rw [subsingleton_smul]; rfl) (fun y w ↦ ?_) (fun y w ↦ ?_) fun y w ↦ ?_
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    refine h _ _ ?_ w
    rw [← inner_conj_symm]
    exact (congrArg conj (inner_quat_self (s : HopfSpace))).trans (map_zero _)
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    exact h _ _ (inner_quat_self (s : HopfSpace)) w
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    refine Eq.trans ?_ (hopfProj_hopfPoint s w)
    exact congrArg (fun q ↦ hopfProj q w)
      ((onePointHomeomorph SignSpace).apply_symm_apply (hopfPoint s))

/-- The rank of a class at a point. -/
def rankC {X : Type} [TopologicalSpace X] [MulAction OneElementGroup X] (x : X) :
    ContinuousK OneElementGroup X →+* ℂ := fixedCharacter 1 x (one_smul _ x)

theorem rankC_pull {X Y : Type} [TopologicalSpace X] [MulAction OneElementGroup X]
    [TopologicalSpace Y] [MulAction OneElementGroup Y] (f : X →[OneElementGroup] Y)
    (hf : Continuous f) (x : X) (a : ContinuousK OneElementGroup Y) :
    rankC x (pullContinuousK f hf a) = rankC (f x) a := fixedCharacter_pull _ _ _ f hf a

/-- The unit vector `(1, 0, 0, 0)`. -/
def firstUnit : UnitSphere HopfSpace := UnitSphere.mk (basis 0) (basis.norm_eq_one 0)

theorem lineHopf_firstUnit : lineHopf (ProjSpace.mk firstUnit) = OnePoint.infty := by
  have h : hopfVec (basis 0) = (plusPole SignSpace).coords := by
    refine Prod.ext ?_ (SignSpace.ext ?_ ?_)
    · simp [hopfVec, coord_basis, coords_plusPole]
    · exact (by simp [hopfVec, coord_basis] : (hopfVec (basis 0)).2.fst = 0)
    · exact (by simp [hopfVec, coord_basis] : (hopfVec (basis 0)).2.snd = 0)
  have h1 : hopfPoint firstUnit = plusPole SignSpace :=
    (normalize_congr h (hopfVec_ne_zero firstUnit)).trans (normalize_coords _)
  exact ((onePointHomeomorph SignSpace).symm_apply_eq).2 h1

theorem rankC_hopfCls : rankC (OnePoint.infty : OnePoint PlaneSpace) hopfCls = 2 := by
  have h (s : UnitSphere HopfSpace) :
      LinearMap.trace ℂ HopfSpace (lineProjection s).toLinearMap = 1 :=
    (SphereField.trace_smulRight (s : HopfSpace) s).trans (inner_coe_self s)
  refine (fixedCharacter_opBundle _ _ _ _ _ _ _ _).trans ?_
  have h1 : hopfProj (onePointHomeomorph SignSpace OnePoint.infty) =
      lineProjection firstUnit + lineProjection (symmetry.toHomeomorph firstUnit) := by
    refine ContinuousLinearMap.ext fun w ↦ Eq.trans ?_ (hopfProj_hopfPoint firstUnit w)
    exact congrArg (fun q ↦ hopfProj q w)
      ((onePointHomeomorph SignSpace).symm_apply_eq.1 lineHopf_firstUnit).symm
  refine (congrArg (fun T : HopfSpace →L[ℂ] HopfSpace ↦
    LinearMap.trace ℂ HopfSpace T.toLinearMap) h1).trans ?_
  refine (map_add (LinearMap.trace ℂ HopfSpace) _ _).trans ?_
  rw [h, h]
  norm_num

/-- The class of the quaternionic Hopf bundle is `2 + m b` for an integer `m`. -/
theorem exists_hopfCls_eq : ∃ m : ℤ,
    hopfCls = 2 + (m : ContinuousK OneElementGroup (OnePoint PlaneSpace)) *
      repBottK OneElementGroup PlaneSpace := by
  let T := TrivialGSpace OneElementGroup PUnit.{1}
  have : Unique T := ⟨⟨PUnit.unit⟩, fun _ ↦ rfl⟩
  let i := constInfty (G := OneElementGroup) PlaneSpace T
  obtain ⟨c, hc⟩ := exists_eq_intCast_point (pullContinuousK i continuous_const hopfCls)
  have h1 : c = 2 := by
    have h2 := congrArg (rankC (default : T)) hc
    have h3 := (rankC_pull i continuous_const (default : T) hopfCls).symm.trans
      (h2.trans (map_intCast _ c))
    exact_mod_cast h3.symm.trans rankC_hopfCls
  obtain ⟨r, hr⟩ := exists_smul_repBottK_eq (V := PlaneSpace) (u := hopfCls - 2) (by
    refine (map_sub _ _ _).trans ?_
    refine (congrArg (· - _) hc).trans ?_
    rw [h1, map_ofNat, Int.cast_ofNat, sub_self])
  obtain ⟨m, rfl⟩ := exists_repRing_eq_intCast r
  refine ⟨m, ?_⟩
  rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul] at hr
  rw [← hr]
  ring

/-- `C(n + 5, 3) + C(n + 3, 3) = 2 C(n + 4, 3) + (n + 3)`. -/
theorem choose_second_difference (n : ℕ) :
    (n + 5).choose 3 + (n + 3).choose 3 = 2 * (n + 4).choose 3 + (n + 3) := by
  have h (k : ℕ) : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
  have h1 : (n + 4).choose 2 = (n + 3) + (n + 3).choose 2 := by
    rw [Nat.choose_succ_succ (n + 3) 1, Nat.choose_one_right]
  rw [h (n + 4), h (n + 3), h1]
  ring

/-- **The index of the Bott class along the quaternionic Hopf map.** There is an integer `m` such
that `m` times the index of the pullback of the Bott class of `S⁴` to `ℂP³` in degree `n` is `n + 2`
for all large `n`. -/
theorem exists_mul_indexK_bott : ∃ m : ℤ, ∀ (Y : Type) [TopologicalSpace Y]
    [MulAction OneElementGroup Y] [CompactSpace Y],
      indexK (UnitSphere HopfSpace) (m • pullLines Y (pullContinuousK lineHopf continuous_lineHopf
        (repBottK OneElementGroup PlaneSpace))) =
          Germ.ofFun (l := atTop) fun n ↦ ((n + 2 : ℕ) : ContinuousK OneElementGroup Y) := by
  obtain ⟨m, hm⟩ := exists_hopfCls_eq
  refine ⟨m, fun Y _ _ _ ↦ ?_⟩
  have h1 := congrArg (fun a ↦ pullLines Y (pullContinuousK lineHopf continuous_lineHopf a)) hm
  simp only [pull_hopfCls, map_add, map_mul, map_intCast, map_ofNat] at h1
  rw [zsmul_eq_mul, ← sub_eq_iff_eq_add'.2 h1, map_sub, map_add, indexK_self, indexK_quat]
  have h2 : indexK (UnitSphere HopfSpace)
      (2 : ContinuousK OneElementGroup (Y × ProjSpace HopfSpace)) =
        Germ.ofFun (l := atTop) fun n ↦ 2 * polyInt Y n := by
    rw [← one_add_one_eq_two, map_add, indexK_one]
    exact congrArg (Germ.ofFun (l := atTop)) (funext fun n ↦ (two_mul _).symm)
  rw [h2]
  refine Germ.coe_eq.2 ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h3 := congrArg (Nat.cast (R := ContinuousK OneElementGroup Y)) (choose_second_difference n)
  push_cast at h3
  change polyInt Y (n + 1 + 1) + polyInt Y (n + 1 - 1) - 2 * polyInt Y (n + 1) = _
  rw [Nat.add_sub_cancel, polyInt, polyInt, polyInt, sub_eq_iff_eq_add', h3]
  push_cast
  ring

end TopComb.RealSphereBundles
