module

public import TopComb.CircleSigns.GenusVanishing
public import TopComb.GenusLocalization.FrameClasses
public import TopComb.GenusLocalization.Homogenization
public import TopComb.StageLocalization.Formula
public import TopComb.StageTangent.LiftedClass
public import TauCeti.AlgebraicTopology.Cohomology.Manifold

/-!
# The integral over a fixed point component

Let `F` be a set of fixed points of the circle in `Y` with an equivariant tube whose normal bundle
is the sum of complex bundles `ν_j` of the weights `k_j`. The integral over `F` of a class of a
stage `F_N = ℂℙᴺ × F` depends only on the restriction of the class to `F`, by a linear form on the
cohomology of `F` that does not depend on `N`.

* `TopComb.GenusLocalization.eq_zero_of_finrank_lt`: the complex cohomology of a compact manifold
  vanishes above the dimension;
* `TopComb.GenusLocalization.splitThom`: the class of the tube given by the splitting `⨁_j ν_j`;
* `TopComb.GenusLocalization.fiberThom_thom`: it is the restriction of the class of the tube over
  every stage;
* `TopComb.GenusLocalization.integralForm`: the linear form on `H^{ev}(F)`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction TauCeti Module Topology

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns ComplexProjectionBundle

/-- **The cohomology of a compact manifold vanishes above the dimension.** -/
theorem eq_zero_of_finrank_lt {X EA : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] {HA : Type}
    [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA) [IA.Boundaryless] [ChartedSpace HA X]
    {K : Type} [Field K] {n : ℕ} (hn : finrank ℝ EA < n) (a : CohomologyGroup K (TopCat.of X) n) :
    a = 0 := by
  have (V : ModuleCat.{0} K) : CategoryTheory.HasProjectiveDimensionLE V 1 :=
    ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing V
  have : Nonempty HA := ⟨IA.toHomeomorph.symm 0⟩
  let _ : ChartedSpace EA HA := IA.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let _ : ChartedSpace EA X := ChartedSpace.comp EA HA X
  have h := isZero_singularCohomology_of_compactSpace (E := EA) (M := X) (ModuleCat.of K K)
    (ModuleCat.of K K) rfl hn
  exact (ModuleCat.subsingleton_of_isZero h).elim _ _

section Tube

variable {Y F V ι : Type} [TopologicalSpace Y] [MulAction Circle Y] [TopologicalSpace F]
  [MulAction Circle F] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [Fintype ι] {τ : EquivariantTube Y F} {k : ι → ℕ} {ν : ι → ComplexProjectionBundle F V}
  (T : WeightModel τ k ν)

/-- The map of the total space of the tube to the bundle `⨁_j ν_j`. -/
def splitMap : C(τ.Total, (piSum ν).Tot) where
  toFun p := .of (τ.proj p) (WithLp.toLp 2 fun j ↦ T.map j p)
    (mem_fiber_piSum.2 fun j ↦ T.map_mem j p)
  continuous_toFun := Tot.continuous_iff.2 ⟨τ.proj.continuous,
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (T.map j).continuous)⟩

theorem mem_support_of_splitMap (p : τ.Total)
    (h : splitMap T p ∈ {z : (piSum ν).Tot | z.vec = 0}) : p ∈ τ.support :=
  T.mem_support_of_map_eq_zero fun j ↦ congrFun (congrArg WithLp.ofLp h) j

/-- **The class of the tube** given by the splitting `⨁_j ν_j` of the normal bundle. -/
def splitThom {r : ℕ} (hr : (piSum ν).HasRank r) (K : Type) [CommRing K] :
    τ.ThomGroup K (2 * r) :=
  supportPull (B := {z : (piSum ν).Tot | z.vec = 0}) (splitMap T) (mem_support_of_splitMap T)
    (2 * r) (hr.thomClass K)

variable (hF : ∀ (g : Circle) (x : F), g • x = x) {N : ℕ}

/-- The restriction of the bundle `⨁_j ν_j ⊗ L^{k_j}` over a stage to a fibre. -/
def splitFiberMap (k : ι → ℕ) (ν : ι → ComplexProjectionBundle F V) (z : ScalarSphere N) :
    FiberMap (fiberIncl F z) (piSum ν) (stageBundle hF ν k N) where
  op := ⟨fun x ↦ LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ tensorVec (powerCoord N (k j) F (z, x)) (v j)
      map_add' := fun v w ↦ by ext j l; exact smul_add _ _ _
      map_smul' := fun c v ↦ by ext j l; exact smul_comm _ _ _ },
    continuous_const (y := LinearMap.toContinuousLinearMap
      { toFun := fun v : PiLp 2 fun _ : ι ↦ V ↦ WithLp.toLp 2 fun j ↦
          tensorVec (powerCoord N (k j) PUnit.{1} (z, .unit)) (v j)
        map_add' := fun v w ↦ by ext j l; exact smul_add _ _ _
        map_smul' := fun c v ↦ by ext j l; exact smul_comm _ _ _ })⟩
  mem x v hv := mem_fiber_piSum.2 fun j ↦
    (mem_fiber_stageTwist hF (z := (z, x))).2 ⟨_, mem_fiber_piSum.1 hv j, rfl⟩
  inj x v _ h := by
    ext j : 1
    refine tensorVec_injective (powerCoord_ne_zero N (k j) (z, x)) ?_
    refine (congrFun (congrArg WithLp.ofLp h) j).trans ?_
    ext l
    exact (smul_zero _).symm

variable [ContinuousConstSMul Circle Y]

/-- **The restriction of the class of the tube over a stage** to a fibre does not depend on the
stage. -/
theorem fiberThom_thom {r : ℕ} (hr : (piSum ν).HasRank r)
    (hr' : (stageBundle hF ν k N).HasRank r) (K : Type) [CommRing K] (z : ScalarSphere N) :
    τ.fiberThom z (2 * r) (T.thom hF N hr' K) = splitThom T hr K := by
  let φ := splitFiberMap hF k ν z
  have h : supportPull (A := {z : (piSum ν).Tot | z.vec = 0})
      (B := {z : (stageBundle hF ν k N).Tot | z.vec = 0}) φ.totMap
        (fun a h ↦ φ.inj _ _ a.vec_mem h) (2 * r) (hr'.thomClass K) = hr.thomClass K := by
    rw [← φ.thomMap_thomClass hr K hr']
    refine congrArg (fun f ↦ PairLocalization.rel (ModuleCat.of K K) f (2 * r)
      (hr'.thomClass K)) ?_
    exact pair_hom_ext fun _ ↦ TopPair.ofSubsetMap_fst_apply _ _ _
  have hk (p : τ.Total) (hp : φ.totMap (splitMap T p) ∈
      {z : (stageBundle hF ν k N).Tot | z.vec = 0}) : p ∈ τ.support :=
    mem_support_of_splitMap T p (φ.inj _ _ (splitMap T p).vec_mem hp)
  rw [splitThom, ← h]
  refine (supportPull_comp (T.toBundle hF N) (T.mem_support_of_toBundle hF N) _ _
    (φ.totMap.comp (splitMap T)) hk (fun _ ↦ rfl) _ _).trans ?_
  exact (supportPull_comp φ.totMap _ (splitMap T) _ (φ.totMap.comp (splitMap T)) hk (fun _ ↦ rfl)
    _ _).symm

end Tube

/-- The component of the degree `n` of an element of the even cohomology. -/
def evenComponent (K : Type) [CommRing K] (X : TopCat.{0}) (n : ℕ) :
    EvenCohomology K X →ₗ[K] CohomologyGroup K X n where
  toFun x := x.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Form

variable {Y F V ι : Type} [TopologicalSpace Y] [MulAction Circle Y] [TopologicalSpace F]
  [MulAction Circle F] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [Fintype ι] {τ : EquivariantTube Y F} {k : ι → ℕ} {ν : ι → ComplexProjectionBundle F V}
  (T : WeightModel τ k ν) {K : Type} [CommRing K] {d f r : ℕ}
  (ε : CohomologyGroup K (TopCat.of Y) d →ₗ[K] K) (hr : (piSum ν).HasRank r)
  (hd : 2 * f + 2 * r = d)

/-- **The integral over** `F` as a linear form on the even cohomology of `F`, for a linear form `ε`
on `H^d(Y)`: the value of `ε` on the push-forward of the component of degree `2f`. -/
def integralForm : EvenCohomology K (TopCat.of F) →ₗ[K] K :=
  ε ∘ₗ Tube.push (τ := τ.toTube) (splitThom T hr K) hd ∘ₗ evenComponent K _ (2 * f)

theorem integralForm_eq_zero {n : ℕ} (hn : n ≠ f) {a : EvenCohomology K (TopCat.of F)}
    (ha : a ∈ evenDegree K (TopCat.of F) n) : integralForm T ε hr hd a = 0 := by
  obtain ⟨a, rfl⟩ := ha
  have h : evenComponent K (TopCat.of F) (2 * f) (evenClass (even_two_mul n) a) = 0 :=
    cohomologyOf_apply_of_ne (by omega) a
  rw [integralForm, LinearMap.comp_apply, LinearMap.comp_apply, h, map_zero, map_zero]

/-- The integral depends only on the component of degree `f`. -/
theorem integralForm_proj (x : EvenCohomology K (TopCat.of F)) :
    integralForm T ε hr hd (GradedRing.proj (evenDegree K (TopCat.of F)) f x) =
      integralForm T ε hr hd x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose (evenDegree K (TopCat.of F)) x, map_sum]
  rw [GradedRing.proj_apply]
  by_cases h : f ∈ (DirectSum.decompose (evenDegree K (TopCat.of F)) x).support
  · exact (Finset.sum_eq_single_of_mem f h fun n _ hn ↦
      integralForm_eq_zero T ε hr hd hn (SetLike.coe_mem _)).symm
  · rw [DFinsupp.notMem_support_iff.1 h, Finset.sum_eq_zero fun n hn ↦
      integralForm_eq_zero T ε hr hd (fun h' ↦ h (h' ▸ hn)) (SetLike.coe_mem _)]
    exact map_zero _

variable [ContinuousConstSMul Circle Y] (hF : ∀ (g : Circle) (x : F), g • x = x) {N : ℕ}
  (hr' : (stageBundle hF ν k N).HasRank r)

/-- **The integral over** `F` of a class of a stage is the value of the linear form on its
restriction to the fibre. -/
theorem integral_thom (z : ScalarSphere N)
    (b : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) F)) (2 * f)) :
    τ.integral ε z (T.thom hF N hr' K) hd b = integralForm T ε hr hd
      (evenMap (TopCat.ofHom (fiberIncl F z)) (evenClass (even_two_mul f) b)) := by
  rw [EquivariantTube.integral, fiberThom_thom T hF hr, evenMap_evenClass]
  exact congrArg (fun a ↦ ε (Tube.push (τ := τ.toTube) (splitThom T hr K) hd a))
    (cohomologyOf_apply_same _ _).symm

end Form

end TopComb.GenusLocalization
