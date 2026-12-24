module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TopComb.CompactLie.RankOneAlgebra
public import TopComb.CompactLie.RankOneQuaternion

/-!
# The unit quaternions cover the identity component

Let `G` be a compact Lie group whose Lie algebra `𝔤` has a basis `e, Y, K` with
`⁅e, Y⁆ = 2K`, `⁅Y, K⁆ = 2e`, `⁅K, e⁆ = 2Y` (`TopComb.RankOne.IsQuaternionTriple`), the brackets
of `i, j, k` in the imaginary quaternions, where `e` is a circle generator of a maximal torus. Let
`L : ℍ → 𝔤` send `a + b i + c j + d k` to `b e + c Y + d K`.

* `TopComb.RankOne.conj_exp`: for pure imaginary `u`,
  `L (exp u * w * exp (-u)) = Ad (exp (L u)) (L w)`, from the linear differential equation that
  both sides solve.
* `TopComb.RankOne.exists_unitary_hom`: there is an injective continuous homomorphism
  `ψ : S³ → G` with `Ad (ψ q) (L w) = L (q w q⁻¹)` and `ψ (exp u) = exp (L u)`. It is the lift of
  `q ↦ L ∘ (w ↦ q w q⁻¹) ∘ L⁻¹` through `Ad : G → Ad(G)`, a covering map since its kernel is
  discrete (the centre of `𝔤` is `0`), from the simply connected group `S³`.
* `TopComb.RankOne.range_unitary_hom`: its image is the identity component of `G`.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open Set TauCeti TauCeti.Lie Quaternion NormedSpace
open Topology
open scoped ContDiff Manifold Real Topology

/-- The unit quaternions form a locally path-connected space. -/
theorem locallyPathConnectedSpace_unitary : LocallyPathConnectedSpace (unitary ℍ[ℝ]) := by
  have : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  have : LocallyPathConnectedSpace (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact Quaternion.unitaryHomeomorphSphere.symm.locallyPathConnectedSpace

/-- The exponential of a pure imaginary quaternion is a unit quaternion. -/
theorem exp_mem_unitary {u : ℍ[ℝ]} (hu : u.re = 0) : exp u ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_mem_sphere_zero_one, mem_sphere_zero_iff_norm, norm_exp, hu,
    exp_zero, norm_one]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

/-- **A quaternion triple** in the Lie algebra: `⁅e, Y⁆ = 2K`, `⁅Y, K⁆ = 2e`, `⁅K, e⁆ = 2Y`,
`e ≠ 0`, and `e, Y, K` span `𝔤`. -/
structure IsQuaternionTriple (e Y K : LeftInvariantDerivation I G) : Prop where
  lie_eY : ⁅e, Y⁆ = (2 : ℝ) • K
  lie_YK : ⁅Y, K⁆ = (2 : ℝ) • e
  lie_Ke : ⁅K, e⁆ = (2 : ℝ) • Y
  ne_zero : e ≠ 0
  span : ∀ X, ∃ a b c : ℝ, X = a • e + b • Y + c • K

namespace IsQuaternionTriple

variable {e Y K : LeftInvariantDerivation I G}

omit [FiniteDimensional ℝ E] [T2Space G] in
theorem K_ne_zero (h : IsQuaternionTriple e Y K) : K ≠ 0 := by
  intro hK
  have := h.lie_YK
  rw [hK, lie_zero, eq_comm, smul_eq_zero] at this
  exact h.ne_zero (this.resolve_left two_ne_zero)

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- **Independence** of `e, Y, K`. -/
theorem eq_zero (h : IsQuaternionTriple e Y K) {a b c : ℝ} (hX : a • e + b • Y + c • K = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hYe : ⁅Y, e⁆ = -(2 : ℝ) • K := by rw [← lie_skew, h.lie_eY, neg_smul]
  have hKY : ⁅K, Y⁆ = -(2 : ℝ) • e := by rw [← lie_skew, h.lie_YK, neg_smul]
  have heK : ⁅e, K⁆ = -(2 : ℝ) • Y := by rw [← lie_skew, h.lie_Ke, neg_smul]
  have h1 : b • K = c • Y := by
    have := congrArg (fun X => ⁅e, X⁆) hX
    simp only [lie_add, lie_smul, lie_self, h.lie_eY, heK, smul_zero, lie_zero, zero_add] at this
    have h3 : (2 : ℝ) • (b • K - c • Y) = 0 := by rw [← this]; module
    rw [← sub_eq_zero]
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have h2 : a • K = c • e := by
    have := congrArg (fun X => ⁅Y, X⁆) hX
    simp only [lie_add, lie_smul, lie_self, hYe, h.lie_YK, smul_zero, lie_zero, add_zero] at this
    have h3 : (2 : ℝ) • (c • e - a • K) = 0 := by rw [← this]; module
    rw [eq_comm, ← sub_eq_zero]
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have hK0 := h.K_ne_zero
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul] at h1 h2
    have hb := (smul_eq_zero.mp h1).resolve_right hK0
    have ha := (smul_eq_zero.mp h2).resolve_right hK0
    exact ⟨ha, hb, rfl⟩
  · exfalso
    have hY : Y = (b / c) • K := by
      rw [div_eq_inv_mul, ← smul_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have he : e = (a / c) • K := by
      rw [div_eq_inv_mul, ← smul_smul, h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have := h.lie_eY
    rw [hY, he, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, eq_comm, smul_eq_zero] at this
    exact hK0 (this.resolve_left two_ne_zero)

omit [T2Space G] [FiniteDimensional ℝ E] in
theorem linearIndependent (h : IsQuaternionTriple e Y K) : LinearIndependent ℝ ![e, Y, K] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  obtain ⟨h0, h1, h2⟩ := h.eq_zero (a := g 0) (b := g 1) (c := g 2) (by simpa using hg)
  intro i
  fin_cases i <;> simp [h0, h1, h2]

/-- The basis `e, Y, K` of the Lie algebra. -/
def basis (h : IsQuaternionTriple e Y K) : Module.Basis (Fin 3) ℝ (LeftInvariantDerivation I G) :=
  Module.Basis.mk h.linearIndependent fun X _ => by
    obtain ⟨a, b, c, rfl⟩ := h.span X
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

omit [T2Space G] [FiniteDimensional ℝ E] in
theorem basis_apply (h : IsQuaternionTriple e Y K) (i : Fin 3) : h.basis i = ![e, Y, K] i :=
  Module.Basis.mk_apply _ _ _

end IsQuaternionTriple

variable {e Y K : LeftInvariantDerivation I G}

/-- The linear map `ℍ → 𝔤`, `a + b i + c j + d k ↦ b e + c Y + d K`. -/
def quatLie (e Y K : LeftInvariantDerivation I G) : ℍ[ℝ] →ₗ[ℝ] LeftInvariantDerivation I G where
  toFun q := q.imI • e + q.imJ • Y + q.imK • K
  map_add' q r := by simp only [imI_add, imJ_add, imK_add, add_smul]; abel
  map_smul' c q := by simp only [imI_smul, imJ_smul, imK_smul, smul_eq_mul, mul_smul,
    RingHom.id_apply, smul_add]

omit [FiniteDimensional ℝ E] [T2Space G] in
theorem quatLie_apply (q : ℍ[ℝ]) : quatLie e Y K q = q.imI • e + q.imJ • Y + q.imK • K := rfl

/-- The coordinates `𝔤 → ℍ` of the basis `e, Y, K`, landing in the pure imaginary quaternions. -/
def lieQuat (h : IsQuaternionTriple e Y K) : LeftInvariantDerivation I G →ₗ[ℝ] ℍ[ℝ] where
  toFun X := ⟨0, h.basis.repr X 0, h.basis.repr X 1, h.basis.repr X 2⟩
  map_add' X X' := by ext <;> simp
  map_smul' c X := by ext <;> simp

omit [T2Space G] [FiniteDimensional ℝ E] in
theorem re_lieQuat (h : IsQuaternionTriple e Y K) (X : LeftInvariantDerivation I G) :
    (lieQuat h X).re = 0 := rfl

omit [T2Space G] [FiniteDimensional ℝ E] in
theorem quatLie_lieQuat (h : IsQuaternionTriple e Y K) (X : LeftInvariantDerivation I G) :
    quatLie e Y K (lieQuat h X) = X := by
  conv_rhs => rw [← h.basis.sum_repr X]
  rw [Fin.sum_univ_three, h.basis_apply, h.basis_apply, h.basis_apply]
  rfl

omit [T2Space G] [FiniteDimensional ℝ E] in
theorem eq_of_quatLie_eq (h : IsQuaternionTriple e Y K) {a b : ℍ[ℝ]} (ha : a.re = 0)
    (hb : b.re = 0) (hab : quatLie e Y K a = quatLie e Y K b) : a = b := by
  have h0 : (a.imI - b.imI) • e + (a.imJ - b.imJ) • Y + (a.imK - b.imK) • K = 0 := by
    rw [quatLie_apply, quatLie_apply] at hab
    rw [sub_smul, sub_smul, sub_smul, ← sub_eq_zero.mpr hab]
    abel
  obtain ⟨h1, h2, h3⟩ := h.eq_zero h0
  ext
  · rw [ha, hb]
  all_goals linarith

omit [T2Space G] [FiniteDimensional ℝ E] in
theorem lieQuat_quatLie (h : IsQuaternionTriple e Y K) {w : ℍ[ℝ]} (hw : w.re = 0) :
    lieQuat h (quatLie e Y K w) = w :=
  eq_of_quatLie_eq h (re_lieQuat h _) hw (quatLie_lieQuat h _)

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- **`L` is a Lie algebra map**: `L (u w - w u) = ⁅L u, L w⁆`. -/
theorem quatLie_commutator (h : IsQuaternionTriple e Y K) (u w : ℍ[ℝ]) :
    quatLie e Y K (u * w - w * u) = ⁅quatLie e Y K u, quatLie e Y K w⁆ := by
  have hYe : ⁅Y, e⁆ = -(2 : ℝ) • K := by rw [← lie_skew, h.lie_eY, neg_smul]
  have hKY : ⁅K, Y⁆ = -(2 : ℝ) • e := by rw [← lie_skew, h.lie_YK, neg_smul]
  have heK : ⁅e, K⁆ = -(2 : ℝ) • Y := by rw [← lie_skew, h.lie_Ke, neg_smul]
  simp only [quatLie_apply, lie_add, add_lie, lie_smul, smul_lie, lie_self, h.lie_eY, h.lie_YK,
    h.lie_Ke, hYe, hKY, heK, smul_zero, imI_sub, imJ_sub, imK_sub, imI_mul, imJ_mul, imK_mul]
  module

/-- The operator `X ↦ L (q * M X * q⋆)` on `𝔤`, where `M` is the inverse of `L`. -/
def conjLie (h : IsQuaternionTriple e Y K) (q : ℍ[ℝ]) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  LinearMap.toContinuousLinearMap
    (quatLie e Y K ∘ₗ ((LinearMap.mulLeft ℝ q ∘ₗ LinearMap.mulRight ℝ (star q)) ∘ₗ lieQuat h))

theorem conjLie_apply (h : IsQuaternionTriple e Y K) (q : ℍ[ℝ]) (X : LeftInvariantDerivation I G) :
    conjLie h q X = quatLie e Y K (q * lieQuat h X * star q) := by
  simp [conjLie, mul_assoc]

theorem re_mul_mul_star {w : ℍ[ℝ]} (hw : w.re = 0) (q : ℍ[ℝ]) : (q * w * star q).re = 0 := by
  rw [← star_eq_neg] at hw ⊢
  rw [star_mul, star_mul, star_star, hw]
  noncomm_ring

theorem conjLie_mul (h : IsQuaternionTriple e Y K) (q r : ℍ[ℝ]) :
    conjLie h (q * r) = conjLie h q * conjLie h r := by
  refine ContinuousLinearMap.ext fun X => ?_
  change conjLie h (q * r) X = conjLie h q (conjLie h r X)
  rw [conjLie_apply, conjLie_apply, conjLie_apply,
    lieQuat_quatLie h (re_mul_mul_star (re_lieQuat h X) r), star_mul]
  simp only [mul_assoc]

theorem conjLie_one (h : IsQuaternionTriple e Y K) : conjLie h 1 = 1 := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [conjLie_apply, star_one, one_mul, mul_one, quatLie_lieQuat]
  rfl

theorem continuous_conjLie (h : IsQuaternionTriple e Y K) : Continuous (conjLie h) := by
  refine continuous_clm_apply.mpr fun X => ?_
  simp only [conjLie_apply]
  exact (LinearMap.continuous_of_finiteDimensional (quatLie e Y K)).comp
    ((continuous_id.mul continuous_const).mul continuous_star)

/-- **Conjugation by exponentials**: for pure imaginary `u`,
`L (exp u * M X * exp u⋆) = Ad (exp (L u)) X`. -/
theorem conjLie_exp (h : IsQuaternionTriple e Y K) {u : ℍ[ℝ]} (hu : u.re = 0)
    (X : LeftInvariantDerivation I G) :
    conjLie h (exp u) X = Ad (I := I) (lieExp (quatLie e Y K u)) X := by
  have hstar : star (exp u) = exp (-u) := by rw [star_exp, star_eq_neg.mpr hu]
  set w := lieQuat h X
  set Lc : ℍ[ℝ] →L[ℝ] LeftInvariantDerivation I G :=
    LinearMap.toContinuousLinearMap (quatLie e Y K) with hLc
  let z : ℝ → LeftInvariantDerivation I G := fun t => Lc (exp (t • u) * w * exp (t • -u))
  have hd : ∀ t : ℝ, HasDerivAt z (adL (quatLie e Y K u) (z t)) t := by
    intro t
    refine (Lc.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_mul_mul_exp_neg u w t)).congr_deriv ?_
    simp only [hLc, LinearMap.coe_toContinuousLinearMap', adL_apply, z]
    exact quatLie_commutator h _ _
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h1 := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (A := adL (quatLie e Y K u)) (z := z) hc.continuousOn (fun t _ => (hd t).hasDerivWithinAt)
    zero_le_one
  have hz0 : z 0 = X := by
    simp only [z, zero_smul, exp_zero, one_mul, mul_one, hLc, LinearMap.coe_toContinuousLinearMap']
    exact quatLie_lieQuat h X
  rw [hz0] at h1
  rw [conjLie_apply, hstar, ← one_smul ℝ (quatLie e Y K u), Ad_lieExp_smul_apply, ← h1]
  simp [z, hLc, w]

/-- The adjoint representation as a homomorphism to the units of the operators on `𝔤`. -/
def AdUnits : G →* (LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)ˣ :=
  (continuousAdjointRepresentation (I := I) (G := G)).toMonoidHom.toHomUnits

theorem AdUnits_apply (g : G) (X : LeftInvariantDerivation I G) :
    ((AdUnits (I := I) g : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) X) =
      Ad (I := I) g X :=
  continuousAdjointRepresentation_apply g X

theorem continuous_AdUnits : Continuous (AdUnits (I := I) (G := G)) := by
  have hc : Continuous (continuousAdjointRepresentation (I := I) (G := G)) :=
    (contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  have : (fun g : G => (((AdUnits (I := I) g)⁻¹ : (LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G)ˣ) : LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G)) = fun g => continuousAdjointRepresentation (I := I) g⁻¹ := by
    funext g
    rw [← map_inv]
    rfl
  rw [this]
  exact hc.comp continuous_inv

/-- **The kernel of `Ad` is discrete** when `𝔤` has a quaternion triple: the centre of `𝔤` is
`0`. -/
theorem discreteTopology_ker_AdUnits (h : IsQuaternionTriple e Y K) :
    DiscreteTopology (AdUnits (I := I) (G := G)).ker := by
  have hcl : IsClosed ((AdUnits (I := I) (G := G)).ker : Set G) :=
    isClosed_singleton.preimage continuous_AdUnits
  rw [discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I) hcl, eq_bot_iff]
  intro X hX
  rw [mem_lieSubalgebraOfSubgroup hcl] at hX
  have hfix : ∀ (t : ℝ) (Z : LeftInvariantDerivation I G), exp (t • adL X) Z = Z := by
    intro t Z
    have h1 := congrArg (fun u : (LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G)ˣ => (u : LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G) Z) ((AdUnits (I := I) (G := G)).mem_ker.mp (hX t))
    simp only [AdUnits_apply, Units.val_one] at h1
    rw [Ad_lieExp_smul_apply] at h1
    exact h1
  have hcen : ∀ Z : LeftInvariantDerivation I G, ⁅X, Z⁆ = 0 := by
    intro Z
    have h1 : HasDerivAt (fun t : ℝ => exp (t • adL X) Z) (adL X Z) 0 := by
      have := HasDerivAt.clm_apply (hasDerivAt_exp_smul_const' (adL X) (0 : ℝ))
        (hasDerivAt_const (0 : ℝ) Z)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => exp (t • adL X) Z) 0 0 := by
      simp only [hfix]
      exact hasDerivAt_const _ _
    rw [← adL_apply]
    exact h1.unique h2
  obtain ⟨a, b, c, rfl⟩ := h.span X
  have hYe : ⁅Y, e⁆ = -(2 : ℝ) • K := by rw [← lie_skew, h.lie_eY, neg_smul]
  have hKY : ⁅K, Y⁆ = -(2 : ℝ) • e := by rw [← lie_skew, h.lie_YK, neg_smul]
  have h1 : (0 : ℝ) • e + (2 * c) • Y + (-(2 * b)) • K = 0 := by
    rw [← hcen e, add_lie, add_lie, smul_lie, smul_lie, smul_lie, lie_self, hYe, h.lie_Ke]
    module
  have h2 : (-(2 * c)) • e + (0 : ℝ) • Y + (2 * a) • K = 0 := by
    rw [← hcen Y, add_lie, add_lie, smul_lie, smul_lie, smul_lie, lie_self, h.lie_eY, hKY]
    module
  obtain ⟨-, hc, hb⟩ := h.eq_zero h1
  obtain ⟨-, -, ha⟩ := h.eq_zero h2
  have ha' : a = 0 := by linarith
  have hb' : b = 0 := by linarith
  have hc' : c = 0 := by linarith
  rw [ha', hb', hc', LieSubalgebra.mem_bot]
  simp

variable [CompactSpace G]

/-- **A homomorphism from the unit quaternions**: for a compact Lie group whose Lie algebra has a
quaternion triple `e, Y, K` with `e` a circle generator, there is an injective continuous
homomorphism `ψ : S³ → G` with `Ad (ψ q) X = L (q * M X * q⋆)` and `ψ (exp u) = exp (L u)` for pure
imaginary `u`. -/
theorem exists_unitary_hom {T : Subgroup G} (he : IsCircleGenerator T e)
    (h : IsQuaternionTriple e Y K) :
    ∃ ψ : unitary ℍ[ℝ] →* G, Continuous ψ ∧ Function.Injective ψ ∧
      (∀ (q : unitary ℍ[ℝ]) (X : LeftInvariantDerivation I G),
        Ad (I := I) (ψ q) X = conjLie h q X) ∧
      ∀ (u : ℍ[ℝ]) (hu : u.re = 0), ψ ⟨exp u, exp_mem_unitary hu⟩ = lieExp (quatLie e Y K u) := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := locallyPathConnectedSpace_unitary
  set A := AdUnits (I := I) (G := G) with hA
  let p : G →* A.range := A.rangeRestrict
  have hpc : Continuous p := continuous_AdUnits.subtype_mk _
  have hpq : IsQuotientMap p := hpc.isClosedMap.isQuotientMap hpc A.rangeRestrict_surjective
  have hdisc : IsDiscrete (p.ker : Set G) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact isDiscrete_iff_discreteTopology.mpr (discreteTopology_ker_AdUnits h)
  have hcov : IsCoveringMap p :=
    (hpq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap
  have hunit : ∀ q : unitary ℍ[ℝ], conjLie h q * conjLie h (star (q : ℍ[ℝ])) = 1 ∧
      conjLie h (star (q : ℍ[ℝ])) * conjLie h q = 1 := by
    intro q
    rw [← conjLie_mul, ← conjLie_mul, Unitary.mul_star_self_of_mem q.2,
      Unitary.star_mul_self_of_mem q.2, conjLie_one]
    exact ⟨rfl, rfl⟩
  let φU : unitary ℍ[ℝ] → (LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)ˣ :=
    fun q => ⟨conjLie h q, conjLie h (star (q : ℍ[ℝ])), (hunit q).1, (hunit q).2⟩
  have hφexp : ∀ (u : ℍ[ℝ]) (hu : u.re = 0),
      φU ⟨exp u, exp_mem_unitary hu⟩ = A (lieExp (quatLie e Y K u)) := by
    intro u hu
    apply Units.ext
    refine ContinuousLinearMap.ext fun X => ?_
    exact (conjLie_exp h hu X).trans (AdUnits_apply _ _).symm
  have hφR : ∀ q, φU q ∈ A.range := by
    intro q
    obtain ⟨u, hu, hq⟩ := exists_exp_eq_of_mem_unitary q.2
    have : q = ⟨exp u, exp_mem_unitary hu⟩ := Subtype.ext hq.symm
    rw [this, hφexp u hu]
    exact ⟨_, rfl⟩
  have hφc : Continuous φU := Units.continuous_iff.mpr
    ⟨(continuous_conjLie h).comp continuous_subtype_val,
      (continuous_conjLie h).comp (continuous_star.comp continuous_subtype_val)⟩
  let φ : C(unitary ℍ[ℝ], A.range) := ⟨fun q => ⟨φU q, hφR q⟩, hφc.subtype_mk _⟩
  have hφ1 : p 1 = φ 1 := by
    rw [map_one]
    apply Subtype.ext
    apply Units.ext
    exact (conjLie_one h).symm
  have hφmul : ∀ q r, φ (q * r) = φ q * φ r := by
    intro q r
    apply Subtype.ext
    apply Units.ext
    exact conjLie_mul h q r
  obtain ⟨F, ⟨hF1, hFp⟩, -⟩ := hcov.existsUnique_continuousMap_lifts φ 1 1 hφ1
  have hFp' : ∀ q, p (F q) = φ q := fun q => congrFun hFp q
  have hFmul : ∀ q r, F (q * r) = F q * F r := by
    have := hcov.eq_of_comp_eq (A := unitary ℍ[ℝ] × unitary ℍ[ℝ])
      (g₁ := fun x => F (x.1 * x.2)) (g₂ := fun x => F x.1 * F x.2)
      (F.continuous.comp (continuous_fst.mul continuous_snd))
      ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
      (by funext x; simp only [Function.comp_apply, map_mul, hFp', hφmul]) (1, 1)
      (by simp only [mul_one, hF1])
    intro q r
    exact congrFun this (q, r)
  let ψ : unitary ℍ[ℝ] →* G := { toFun := F, map_one' := hF1, map_mul' := hFmul }
  have hAd : ∀ q X, Ad (I := I) (ψ q) X = conjLie h q X := by
    intro q X
    have h2 := congrArg (fun r : A.range => ((r : (LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G)ˣ) : LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G) X) (hFp' q)
    rw [← AdUnits_apply]
    exact h2
  have hexp : ∀ (u : ℍ[ℝ]) (hu : u.re = 0),
      ψ ⟨exp u, exp_mem_unitary hu⟩ = lieExp (quatLie e Y K u) := by
    intro u hu
    have hsu : ∀ s : ℝ, (s • u).re = 0 := fun s => by simp [hu]
    have hce : Continuous fun s : ℝ => exp (s • u) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const u s).continuousAt
    have := hcov.eq_of_comp_eq (A := ℝ)
      (g₁ := fun s => F ⟨exp (s • u), exp_mem_unitary (hsu s)⟩)
      (g₂ := fun s => lieExp (s • quatLie e Y K u))
      (F.continuous.comp (hce.subtype_mk _)) (continuous_lieExp_smul _) ?_ 0 ?_
    · change F ⟨exp u, _⟩ = _
      simpa using congrFun this 1
    · funext s
      simp only [Function.comp_apply, hFp']
      apply Subtype.ext
      change φU _ = A _
      rw [hφexp _ (hsu s), map_smul]
    · simp only [zero_smul, lieExp_zero]
      rw [← hF1]
      congr 1
      exact Subtype.ext (exp_zero)
  refine ⟨ψ, F.continuous, ?_, hAd, hexp⟩
  rw [injective_iff_map_eq_one]
  intro q hq
  have hcomm : ∀ w : ℍ[ℝ], w.re = 0 → (q : ℍ[ℝ]) * w = w * q := by
    intro w hw
    have h1 : quatLie e Y K ((q : ℍ[ℝ]) * w * star (q : ℍ[ℝ])) = quatLie e Y K w := by
      have := hAd q (quatLie e Y K w)
      rw [hq, Ad_one, LieEquiv.refl_apply, conjLie_apply, lieQuat_quatLie h hw] at this
      exact this.symm
    have h2 := eq_of_quatLie_eq h (re_mul_mul_star hw _) hw h1
    calc (q : ℍ[ℝ]) * w = q * w * (star (q : ℍ[ℝ]) * q) := by
          rw [Unitary.star_mul_self_of_mem q.2, mul_one]
      _ = (q * w * star (q : ℍ[ℝ])) * q := by simp only [mul_assoc]
      _ = w * q := by rw [h2]
  have hI := hcomm ⟨0, 1, 0, 0⟩ rfl
  have hJ := hcomm ⟨0, 0, 1, 0⟩ rfl
  have hI2 := congrArg QuaternionAlgebra.imJ hI
  have hI3 := congrArg QuaternionAlgebra.imK hI
  have hJ3 := congrArg QuaternionAlgebra.imK hJ
  simp at hI2 hI3 hJ3
  have hb : (q : ℍ[ℝ]).imI = 0 := by linarith
  have hc : (q : ℍ[ℝ]).imJ = 0 := by linarith
  have hd : (q : ℍ[ℝ]).imK = 0 := by linarith
  have hn := normSq_eq_one_of_mem_unitary q.2
  rw [normSq_def', hb, hc, hd] at hn
  have hre : (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 := by
    have : ((q : ℍ[ℝ]).re - 1) * ((q : ℍ[ℝ]).re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  rcases hre with h' | h'
  · apply Subtype.ext
    ext <;> simp [h', hb, hc, hd]
  · exfalso
    have hq' : q = ⟨exp ((Real.pi : ℝ) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ])),
        exp_mem_unitary (by simp)⟩ := by
      apply Subtype.ext
      change (q : ℍ[ℝ]) = exp _
      rw [exp_pi_smul_i]
      ext <;> simp [h', hb, hc, hd]
    rw [hq', hexp _ (by simp)] at hq
    apply he.lieExp_pi_ne_one
    rw [← hq, quatLie_apply]
    simp

omit [CompactSpace G] in
/-- **The image of `ψ` is the identity component**, and the identity component lies in the image
of the exponential map. -/
theorem range_unitary_hom (h : IsQuaternionTriple e Y K) (ψ : unitary ℍ[ℝ] →* G)
    (hψ : Continuous ψ)
    (hexp : ∀ (u : ℍ[ℝ]) (hu : u.re = 0),
      ψ ⟨exp u, exp_mem_unitary hu⟩ = lieExp (quatLie e Y K u)) :
    Set.range ψ = connectedComponent (1 : G) ∧
      connectedComponent (1 : G) ⊆ Set.range (lieExp (I := I) (G := G)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hsub : Set.range (lieExp (I := I) (G := G)) ⊆ Set.range ψ := by
    rintro _ ⟨X, rfl⟩
    refine ⟨⟨exp (lieQuat h X), exp_mem_unitary (re_lieQuat h X)⟩, ?_⟩
    rw [hexp _ (re_lieQuat h X), quatLie_lieQuat]
  have hrange : Set.range ψ = (ψ.range : Set G) := (MonoidHom.coe_range ψ).symm
  have hopen : IsOpen (ψ.range : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset range_lieExp_mem_nhds_one (hrange ▸ hsub))
  have hclopen : IsClopen (ψ.range : Set G) := ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩
  have h1 : Set.range ψ = connectedComponent (1 : G) := by
    apply Set.Subset.antisymm
    · exact (isConnected_range hψ).isPreconnected.subset_connectedComponent ⟨1, map_one ψ⟩
    · rw [hrange]
      exact hclopen.connectedComponent_subset (one_mem _)
  refine ⟨h1, ?_⟩
  rw [← h1]
  rintro _ ⟨q, rfl⟩
  obtain ⟨u, hu, hq⟩ := exists_exp_eq_of_mem_unitary q.2
  have : q = ⟨exp u, exp_mem_unitary hu⟩ := Subtype.ext hq.symm
  rw [this, hexp _ hu]
  exact ⟨_, rfl⟩

end TopComb.RankOne
