import SphericalRips.RipsAttHomCover
import TauCeti.AlgebraicTopology.Singular.ProdThomPair
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The homology of a product of a base with a star-shaped disk pair

Let `F` be a real normed space of finite dimension `r` and let `μ` be a *disk gauge* on `F`: a
continuous function, positively homogeneous of degree one and positive off the origin
(`SphericalRips.AttHom.IsDiskGauge`). It defines the star-shaped disk `P = {μ ≤ 1}` with boundary
`∂P = {μ = 1}`. For a compact convex set with the origin in its interior, such as the balancing
pentagon `P_*` of the manuscript placed in its affine plane with its barycentre at the origin, the
Minkowski functional is such a gauge.

For a space `B`, the pair `B × (P, ∂P)` has the relative homology of the Thom pair
`(B × F, B × (F ∖ 0))` (`SphericalRips.AttHom.isIso_toThom`), so it vanishes below `r`
(`SphericalRips.AttHom.isZero_diskPair`), and for a path-connected `B` the inclusion of the fibre
pair `(P, ∂P)` over any point induces an isomorphism in degree `r`
(`SphericalRips.AttHom.isIso_fibreIncl`). The fibre group `Hᵣ(P, ∂P)` is infinite cyclic
(`SphericalRips.AttHom.fibreIso`), and a linear automorphism of `F` preserving `μ` acts on it by
the sign of its determinant (`SphericalRips.AttHom.singularHomologyMap_linPair`): this is the
orientation character of the manuscript's disk bundles.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti Topology

namespace SphericalRips.AttHom

/-! ### Disk gauges -/

/-- A disk gauge on a real normed space: continuous, positively homogeneous of degree one, and
positive off the origin. Its sublevel set `{μ ≤ 1}` is a star-shaped disk with boundary
`{μ = 1}`. -/
structure IsDiskGauge {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : F → ℝ) : Prop where
  continuous : Continuous μ
  smul : ∀ {t : ℝ}, 0 ≤ t → ∀ v, μ (t • v) = t * μ v
  pos : ∀ {v}, v ≠ 0 → 0 < μ v

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : F → ℝ}

/-- The disk `P = {μ ≤ 1}`. -/
def diskSet (μ : F → ℝ) : Set F := {v | μ v ≤ 1}

/-- The disk as a space. -/
abbrev Disk (μ : F → ℝ) := ↥(diskSet μ)

/-- The boundary `∂P = {μ = 1}`, as a subset of the disk. -/
def sphereIn (μ : F → ℝ) : Set (Disk μ) := {v | μ v.1 = 1}

namespace IsDiskGauge

variable (hμ : IsDiskGauge μ)
include hμ

theorem map_zero : μ 0 = 0 := by
  have := hμ.smul (le_refl 0) (0 : F)
  rwa [zero_smul, zero_mul] at this

theorem nonneg (v : F) : 0 ≤ μ v := by
  by_cases hv : v = 0
  · rw [hv, hμ.map_zero]
  · exact (hμ.pos hv).le

theorem ne_zero_of_eq_one {v : F} (hv : μ v = 1) : v ≠ 0 := by
  rintro rfl
  rw [hμ.map_zero] at hv
  exact zero_ne_one hv

/-- The radial projection onto the boundary, `v ↦ v / μ v`. -/
theorem radial_eq_one {v : F} (hv : v ≠ 0) : μ ((μ v)⁻¹ • v) = 1 := by
  rw [hμ.smul (inv_nonneg.2 (hμ.nonneg v)), inv_mul_cancel₀ (hμ.pos hv).ne']

theorem clamp_le_one (v : F) : μ ((max 1 (μ v))⁻¹ • v) ≤ 1 := by
  rw [hμ.smul (inv_nonneg.2 (le_max_of_le_left zero_le_one))]
  rw [inv_mul_le_iff₀ (lt_max_of_lt_left zero_lt_one), mul_one]
  exact le_max_right _ _

omit hμ in
theorem clamp_of_le {v : F} (hv : μ v ≤ 1) : (max 1 (μ v))⁻¹ • v = v := by
  rw [max_eq_left hv, inv_one, one_smul]

end IsDiskGauge

/-! ### The product pair and its comparison with the Thom pair -/

variable (hμ : IsDiskGauge μ) (B : Type) [TopologicalSpace B]

/-- The pair `B × (P, ∂P)`. -/
abbrev diskPair (μ : F → ℝ) : TopPair :=
  TopPair.ofSubset (X := _root_.TopCat.of (B × Disk μ)) {p | μ p.2.1 = 1}

/-- The map of the ambient spaces `B × P → B × F`. -/
def diskToThomFst : C(B × Disk μ, B × F) := ⟨fun p ↦ (p.1, p.2.1), by fun_prop⟩

include hμ in
theorem mapsTo_diskToThom : Set.MapsTo (_root_.TopCat.ofHom (diskToThomFst (μ := μ) B))
    {p : B × Disk μ | μ p.2.1 = 1} {p : B × F | p.2 ≠ 0} :=
  fun _ hp ↦ hμ.ne_zero_of_eq_one hp

/-- The comparison `B × (P, ∂P) → (B × F, B × (F ∖ 0))`. -/
def toThom : diskPair B μ ⟶ prodThomPair B F :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom (diskToThomFst B)) (mapsTo_diskToThom hμ B)

/-- The clamp `B × F → B × P`, `v ↦ v / max 1 (μ v)`. -/
def thomToDiskFst : C(B × F, B × Disk μ) :=
  ⟨fun p ↦ (p.1, ⟨(max 1 (μ p.2))⁻¹ • p.2, hμ.clamp_le_one p.2⟩), by
    have hc : Continuous fun v : F ↦ max 1 (μ v) := continuous_const.max hμ.continuous
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact ((hc.comp continuous_snd).inv₀ fun _ ↦ (lt_max_of_lt_left zero_lt_one).ne').smul
      continuous_snd⟩

/-- The ambient spaces `B × P` and `B × F` are homotopy equivalent. -/
def diskThomFstEquiv : ContinuousMap.HomotopyEquiv (B × Disk μ) (B × F) where
  toFun := diskToThomFst B
  invFun := thomToDiskFst hμ B
  left_inv := by
    have : (thomToDiskFst hμ B).comp (diskToThomFst B) = ContinuousMap.id _ := by
      ext p
      · rfl
      · exact congrArg Subtype.val (show (⟨_, _⟩ : Disk μ) = p.2 from
          Subtype.ext (IsDiskGauge.clamp_of_le p.2.2))
    rw [this]
  right_inv := by
    refine ⟨{ toFun := fun q ↦ (q.2.1, (1 - (q.1 : ℝ)) • (max 1 (μ q.2.2))⁻¹ • q.2.2 +
        (q.1 : ℝ) • q.2.2), continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
    · refine (continuous_fst.comp continuous_snd).prodMk ?_
      refine ((continuous_const.sub continuous_subtype_val.fst').smul ?_).add
        (continuous_subtype_val.fst'.smul (continuous_snd.comp continuous_snd))
      have hc : Continuous fun v : F ↦ max 1 (μ v) := continuous_const.max hμ.continuous
      exact ((hc.comp (continuous_snd.comp continuous_snd)).inv₀
        fun _ ↦ (lt_max_of_lt_left zero_lt_one).ne').smul (continuous_snd.comp continuous_snd)
    · intro p
      simp [thomToDiskFst, diskToThomFst]
    · intro p
      simp

/-- The subspace `B × ∂P`. -/
abbrev DiskSub (μ : F → ℝ) := ↥{p : B × Disk μ | μ p.2.1 = 1}

/-- The subspace `B × (F ∖ 0)`. -/
abbrev ThomSub := ↥{p : B × F | p.2 ≠ 0}

/-- The radial projection `B × (F ∖ 0) → B × ∂P`. -/
def thomToDiskSnd : C(ThomSub (F := F) B, DiskSub B μ) :=
  ⟨fun q ↦ ⟨(q.1.1, ⟨(μ q.1.2)⁻¹ • q.1.2, by
      show μ _ ≤ 1
      rw [hμ.radial_eq_one q.2]⟩), hμ.radial_eq_one q.2⟩, by
    refine Continuous.subtype_mk ((continuous_subtype_val.fst).prodMk
      (Continuous.subtype_mk ?_ _)) _
    refine Continuous.smul (Continuous.inv₀ (hμ.continuous.comp continuous_subtype_val.snd)
      fun q ↦ (hμ.pos q.2).ne') continuous_subtype_val.snd⟩

/-- The map of subspaces `B × ∂P → B × (F ∖ 0)`. -/
def diskToThomSnd : C(DiskSub B μ, ThomSub (F := F) B) :=
  ⟨(mapsTo_diskToThom hμ B).restrict, (diskToThomFst B).continuous.restrict _⟩

/-- The subspaces `B × ∂P` and `B × (F ∖ 0)` are homotopy equivalent. -/
def diskThomSndEquiv : ContinuousMap.HomotopyEquiv (DiskSub B μ) (ThomSub (F := F) B) where
  toFun := diskToThomSnd hμ B
  invFun := thomToDiskSnd hμ B
  left_inv := by
    have : (thomToDiskSnd hμ B).comp (diskToThomSnd hμ B) = ContinuousMap.id _ := by
      ext p
      · rfl
      · change (μ p.1.2.1)⁻¹ • p.1.2.1 = p.1.2.1
        rw [show μ p.1.2.1 = 1 from p.2, inv_one, one_smul]
    rw [this]
  right_inv := by
    refine ⟨{ toFun := fun q ↦ ⟨(q.2.1.1, ((1 - (q.1 : ℝ)) * (μ q.2.1.2)⁻¹ + q.1) • q.2.1.2),
        fun h ↦ q.2.2 ?_⟩, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
    · have hpos : 0 < (1 - (q.1 : ℝ)) * (μ q.2.1.2)⁻¹ + q.1 := by
        have h1 : 0 ≤ (q.1 : ℝ) := q.1.2.1
        have h2 : (q.1 : ℝ) ≤ 1 := q.1.2.2
        have h3 : 0 < (μ q.2.1.2)⁻¹ := inv_pos.2 (hμ.pos q.2.2)
        rcases h1.lt_or_eq with h1 | h1
        · positivity
        · rw [← h1]; simpa using h3
      exact (smul_eq_zero.1 h).resolve_left hpos.ne'
    · refine Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).fst.prodMk ?_) _
      refine Continuous.smul ?_ (continuous_subtype_val.comp continuous_snd).snd
      refine ((continuous_const.sub continuous_subtype_val.fst').mul ?_).add
        continuous_subtype_val.fst'
      exact Continuous.inv₀ (hμ.continuous.comp (continuous_subtype_val.comp continuous_snd).snd)
        fun q ↦ (hμ.pos q.2.2).ne'
    · intro p
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change ((1 - ((0 : unitInterval) : ℝ)) * (μ p.1.2)⁻¹ + ((0 : unitInterval) : ℝ)) • p.1.2 =
        (μ p.1.2)⁻¹ • p.1.2
      simp
    · intro p
      apply Subtype.ext
      simp

/-- **`B × (P, ∂P)` has the relative homology of the Thom pair of the product bundle.** -/
theorem isIso_toThom (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (toThom hμ B) R n) :=
  TopPair.isIso_singularHomologyMap_of_homotopyEquiv _ (diskThomFstEquiv hμ B)
    (diskThomSndEquiv hμ B) rfl rfl R n

variable [FiniteDimensional ℝ F]

include hμ in
/-- **`B × (P, ∂P)` has no relative homology below the rank.** -/
theorem isZero_diskPair (R : ModuleCat.{0} ℤ) {n : ℕ} (hn : n < finrank ℝ F) :
    IsZero ((diskPair B μ).singularHomology R n) :=
  have := isIso_toThom hμ B R n
  (isZero_singularHomology_prodThomPair R B F hn).of_iso
    (asIso (TopPair.singularHomologyMap (toThom hμ B) R n))

/-! ### Change of base and the fibre pair -/

variable {B} {B' : Type} [TopologicalSpace B']

/-- The map of pairs induced by a map of bases. -/
def diskPairMap (g : C(B, B')) : diskPair B μ ⟶ diskPair B' μ :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom (g.prodMap (ContinuousMap.id _))) fun _ hp ↦ hp

omit [FiniteDimensional ℝ F] in
theorem diskPairMap_toThom (g : C(B, B')) :
    diskPairMap g ≫ toThom hμ B' = toThom hμ B ≫ prodThomPairMap F g :=
  TopPair.hom_ext_of_fst _ (by ext; rfl)

/-- The fibre pair `(P, ∂P)`. -/
abbrev fibrePair (μ : F → ℝ) : TopPair :=
  TopPair.ofSubset (X := _root_.TopCat.of (Disk μ)) (sphereIn μ)

/-- The inclusion of the fibre pair over `b`. -/
def fibreIncl (b : B) : fibrePair μ ⟶ diskPair B μ :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom ⟨fun v ↦ (b, v), by fun_prop⟩) fun _ hv ↦ hv

/-- The fibre pair is the pair over a point. -/
def fibrePunitIso : fibrePair μ ≅ diskPair PUnit μ :=
  TopPair.ofSubsetIso (Homeomorph.punitProd (Disk μ)).symm fun _ ↦ Iff.rfl

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem fibreIncl_eq (b : B) :
    fibreIncl (μ := μ) b = (fibrePunitIso (μ := μ)).hom ≫
      diskPairMap (ContinuousMap.const PUnit b) :=
  TopPair.hom_ext_of_fst _ (by ext; rfl)

/-- A map out of a point induces an isomorphism on the zeroth homology of a path-connected space. -/
theorem isIso_singularHomology₀_const [PathConnectedSpace B] (R : ModuleCat.{0} ℤ) (b : B) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map
      (_root_.TopCat.ofHom (ContinuousMap.const PUnit.{1} b))) := by
  have h := singularHomologyMap_singularHomology₀ε R
    (_root_.TopCat.ofHom (ContinuousMap.const PUnit.{1} b))
  have : IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map
      (_root_.TopCat.ofHom (ContinuousMap.const PUnit.{1} b)) ≫
        (_root_.TopCat.of B).singularHomology₀ε R) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((_root_.TopCat.of B).singularHomology₀ε R)

include hμ in
/-- **For a path-connected base, the fibre inclusion induces an isomorphism on the relative
homology in the degree of the rank.** -/
theorem isIso_fibreIncl [PathConnectedSpace B] (R : ModuleCat.{0} ℤ) (b : B) :
    IsIso (TopPair.singularHomologyMap (fibreIncl (μ := μ) b) R (finrank ℝ F)) := by
  rw [fibreIncl_eq, TopPair.singularHomologyMap_comp]
  suffices IsIso (TopPair.singularHomologyMap (diskPairMap (μ := μ)
      (ContinuousMap.const PUnit.{1} b)) R (finrank ℝ F)) from inferInstance
  have h1 := isIso_toThom hμ PUnit.{1} R (finrank ℝ F)
  have h2 := isIso_toThom hμ B R (finrank ℝ F)
  have h3 := isIso_singularHomology₀_const R b
  have hsq := congrArg (fun f ↦ TopPair.singularHomologyMap f R (finrank ℝ F))
    (diskPairMap_toThom hμ (μ := μ) (ContinuousMap.const PUnit.{1} b))
  simp only [TopPair.singularHomologyMap_comp] at hsq
  have hT : IsIso (TopPair.singularHomologyMap (prodThomPairMap F
      (ContinuousMap.const PUnit.{1} b)) R (finrank ℝ F)) := by
    have := prodThomPairSingularHomologyIso_hom_naturality R PUnit.{1} F
      (ContinuousMap.const PUnit.{1} b) 0 (finrank ℝ F) (by simp)
    have : TopPair.singularHomologyMap (prodThomPairMap F (ContinuousMap.const PUnit.{1} b)) R
        (finrank ℝ F) = (prodThomPairSingularHomologyIso R PUnit.{1} F 0 (finrank ℝ F)).hom ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map
            (_root_.TopCat.ofHom (ContinuousMap.const PUnit.{1} b)) ≫
          (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)).inv := by
      rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have : IsIso (TopPair.singularHomologyMap (diskPairMap (μ := μ)
      (ContinuousMap.const PUnit.{1} b)) R (finrank ℝ F) ≫
        TopPair.singularHomologyMap (toThom hμ B) R (finrank ℝ F)) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right _ (TopPair.singularHomologyMap (toThom hμ B) R (finrank ℝ F))

/-- The fibre pair has the relative homology of `(F, F ∖ 0)`: the comparison map. -/
def fibreToCompl : fibrePair μ ⟶ TopPair.ofSubset (X := _root_.TopCat.of F) ({0}ᶜ : Set F) :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    fun _ hv ↦ hμ.ne_zero_of_eq_one hv

omit [FiniteDimensional ℝ F] in
theorem fibreToCompl_eq : fibreToCompl hμ = fibrePunitIso.hom ≫ toThom hμ PUnit.{1} ≫
    prodThomPairSnd PUnit.{1} F :=
  TopPair.hom_ext_of_fst _ (by ext; rfl)

omit [FiniteDimensional ℝ F] in
theorem isIso_fibreToCompl (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (fibreToCompl hμ) R n) := by
  have := isIso_toThom hμ PUnit.{1} R n
  have : IsIso (TopPair.singularHomologyMap (prodThomPairSnd PUnit.{1} F) R n) :=
    (TopPair.singularHomologyMapIso R (complZeroPairIsoProdThomPair F).symm n).isIso_hom
  rw [fibreToCompl_eq, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  have : IsIso (TopPair.singularHomologyMap (fibrePunitIso (μ := μ)).hom R n) :=
    (TopPair.singularHomologyMapIso R fibrePunitIso n).isIso_hom
  infer_instance

/-- **The fibre group `Hᵣ(P, ∂P)` is infinite cyclic.** -/
def fibreIso : (fibrePair μ).singularHomology Rz (finrank ℝ F) ≅ Rz :=
  have := isIso_toThom hμ PUnit.{1} Rz (finrank ℝ F)
  TopPair.singularHomologyMapIso Rz fibrePunitIso _ ≪≫
    asIso (TopPair.singularHomologyMap (toThom hμ PUnit.{1}) Rz (finrank ℝ F)) ≪≫
    prodThomPairSingularHomologyIso Rz PUnit.{1} F 0 (finrank ℝ F) (by simp) ≪≫
    asIso ((_root_.TopCat.of PUnit.{1}).singularHomology₀ε Rz)

/-! ### Linear automorphisms of the fibre -/

/-- The self-map of the disk induced by a linear automorphism preserving the gauge. -/
def linMap (A : F ≃L[ℝ] F) (hA : ∀ v, μ (A v) = μ v) : C(Disk μ, Disk μ) :=
  ⟨fun v ↦ ⟨A v.1, show μ (A v.1) ≤ 1 from (hA v.1).trans_le v.2⟩,
    Continuous.subtype_mk (A.continuous.comp continuous_subtype_val) _⟩

/-- The map of the fibre pair induced by a linear automorphism preserving the gauge. -/
def linPair (A : F ≃L[ℝ] F) (hA : ∀ v, μ (A v) = μ v) : fibrePair μ ⟶ fibrePair μ :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom (linMap A hA)) fun v hv ↦ by
    show μ (A v.1) = 1
    rw [hA]; exact hv

include hμ in
/-- **A linear automorphism preserving the gauge acts on `Hᵣ(P, ∂P)` by the sign of its
determinant.** -/
theorem singularHomologyMap_linPair (A : F ≃L[ℝ] F) (hA : ∀ v, μ (A v) = μ v) (R : ModuleCat.{0} ℤ)
    (n : ℕ) : TopPair.singularHomologyMap (linPair A hA) R n =
      (SignType.sign (A : F →L[ℝ] F).det : ℤ) • 𝟙 _ := by
  have hA0 : Set.MapsTo (A : F →L[ℝ] F) ({0}ᶜ : Set F) {0}ᶜ := fun v hv h ↦
    hv (A.injective (h.trans (map_zero A).symm))
  have hsq : linPair A hA ≫ fibreToCompl hμ = fibreToCompl hμ ≫
      TopPair.ofSubsetMap (_root_.TopCat.ofHom ((A : F →L[ℝ] F) : C(F, F))) hA0 :=
    TopPair.hom_ext_of_fst _ (by ext; rfl)
  have := isIso_fibreToCompl hμ R n
  rw [← cancel_mono (TopPair.singularHomologyMap (fibreToCompl hμ) R n),
    ← TopPair.singularHomologyMap_comp, hsq, TopPair.singularHomologyMap_comp,
    singularHomologyMap_continuousLinearMap_compl_zero, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

end SphericalRips.AttHom
