module

public import TopComb.TransformationGroups.OrthogonalOrbitTypes
public import TopComb.TransformationGroups.OrthogonalAction
public import TopComb.CompactLie.LieBridge
public import PaperLib.Topology.Dimension.TotallyNormal
public import PaperLib.Topology.Dimension.EuclideanDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Representation spheres and the necessity part of the Mostow–Palais theorem

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.(2.6), p. 12:

* for a group acting linearly and isometrically on a finite-dimensional real inner product space
  `V`, the fixed set `V^H` of a subgroup is a linear subspace (`fixedSubspace`), and the fixed set
  `S(V)^H` of the unit sphere is homeomorphic to the unit sphere of `ℝᵏ`, `k = dim V^H`
  (`fixedSphereHomeomorph`);
* a `G`-space which embeds equivariantly in an orthogonal representation of a compact Lie group
  is separable and metrizable, of covering dimension at most the dimension of the representation,
  and has finitely many orbit types (`necessary_of_isEmbedding_orthogonal`): the direction
  "only if" of the Mostow–Palais theorem.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

section FixedSphere

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MulAction G V]
  (h : IsLinearIsometricAction G V) (hadd : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v)
  (H : Subgroup G)

/-- The fixed set `V^H = ⋂_{h ∈ H} ker(L_h − id)` of a linear action, as a linear subspace. -/
def fixedSubspace : Submodule ℝ V where
  carrier := {v | ∀ g ∈ H, g • v = v}
  add_mem' {u v} hu hv g hg := by rw [hadd, hu g hg, hv g hg]
  zero_mem' g _ := h.smul_zero g
  smul_mem' c v hv g hg := by
    change g • (c • v) = c • v
    rw [h.smul_real_smul, hv g hg]

theorem mem_fixedSubspace {v : V} : v ∈ fixedSubspace h hadd H ↔ ∀ g ∈ H, g • v = v :=
  Iff.rfl

/-- The fixed set `S(V)^H` of the unit sphere, as a subtype. -/
abbrev FixedSphere : Type _ :=
  {v : V // ‖v‖ = 1 ∧ ∀ g ∈ H, g • v = v}

/-- `S(V)^H` is the unit sphere of `V^H`. -/
def fixedSphereHomeomorphSubspace :
    FixedSphere (V := V) H ≃ₜ {w : fixedSubspace h hadd H // ‖w‖ = 1} where
  toFun v := ⟨⟨v.1, v.2.2⟩, v.2.1⟩
  invFun w := ⟨w.1.1, w.2, w.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [FiniteDimensional ℝ V]

/-- **`S(V)^H` is a sphere.** For a linear isometric action on a finite-dimensional real inner
product space, the fixed set of `H` in the unit sphere is homeomorphic to the unit sphere of
`ℝᵏ`, `k = dim V^H` (tom Dieck, *Transformation Groups*, I.(2.6)). -/
def fixedSphereHomeomorph :
    FixedSphere (V := V) H ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (fixedSubspace h hadd H)))) 1 :=
  (fixedSphereHomeomorphSubspace h hadd H).trans
    ((stdOrthonormalBasis ℝ (fixedSubspace h hadd H)).repr.toHomeomorph.subtype fun w => by
      simp)

theorem coe_fixedSphereHomeomorph_symm_apply (w) :
    ((fixedSphereHomeomorph h hadd H).symm w : V) =
      ((stdOrthonormalBasis ℝ (fixedSubspace h hadd H)).repr.symm w.1 : V) :=
  rfl

end FixedSphere

section MostowPalais

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X]

include I in
/-- **The Mostow–Palais theorem, direction "only if"** (tom Dieck, *Transformation Groups*,
I.(2.6)). If a `G`-space `X`, `G` a compact Lie group, embeds equivariantly in an orthogonal
representation `ℝᵐ`, then `X` is separable and metrizable, of covering dimension at most `m`,
and has only finitely many orbit types. -/
theorem necessary_of_isEmbedding_orthogonal {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
    (hρ : Continuous ρ) {f : X → EuclideanSpace ℝ (Fin m)} (hf : IsEmbedding f)
    (hfe : ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x)) :
    TopologicalSpace.MetrizableSpace X ∧ TopologicalSpace.SeparableSpace X ∧
      HasCoveringDimLE X m ∧ (range (orbitTypeOf G : X → OrbitType G)).Finite := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hsc : SecondCountableTopology X := hf.secondCountableTopology
  refine ⟨hf.metrizableSpace, inferInstance, ?_, ?_⟩
  · have hE : IsEmbedding ((EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph ∘ f) :=
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.isEmbedding.comp hf
    exact hE.hasCoveringDimLE (hasCoveringDimLE_pi_real m)
  · have hfin := finite_range_orbitTypeOf_of_isLinearIsometricAction
      (K := G) (F := EuclideanSpace ℝ (Fin m)) (isFiniteDimRealLieGroup_of_lieGroup I G)
      (isLinearIsometricAction_orthogonalMulAction ρ) fun g u v => map_add _ u v
    refine hfin.subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    change OrbitType.mk (stabilizer G (f x)) = OrbitType.mk (stabilizer G x)
    congr 1
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    change orthogonalOp ρ g (f x) = f x ↔ g • x = x
    rw [← hfe]
    exact hf.injective.eq_iff

end MostowPalais

end TopComb
