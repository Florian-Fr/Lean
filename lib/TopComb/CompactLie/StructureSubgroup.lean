module

public import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Exponential.Trotter
public import TauCeti.Geometry.Lie.Exponential.Surjectivity
public import TauCeti.Geometry.Lie.Exponential.Smoothness

/-!
# Closed subgroups of a Lie group cut out by Lie-algebra conditions

Tools for the structure theorem of compact connected Lie groups (Bredon, *Introduction to Compact
Transformation Groups*, Theorem 0.6.9, p. 30). `𝔤` is the Lie algebra
`LeftInvariantDerivation I G` and `Lie(K)` is TauCeti's `lieSubalgebraOfSubgroup K`.

* `TopComb.CompactLieStructure.identityComponent`: the identity component `K₀` of a subgroup, as a
  subgroup; for closed `K` it is closed and connected with `Lie(K₀) = Lie(K)`, and it is normal
  when `K` is.
* `TopComb.CompactLieStructure.Ad_mem_of_mem`: in a compact connected Lie group, `Ad g` maps
  every ideal of `𝔤` into itself.
* `TopComb.CompactLieStructure.adFix`: the closed subgroup of the `g` with `Ad g X = X` for all
  `X` in a set `s`; its Lie algebra is the centralizer of `s`.
* `TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_center`: for connected `G`, the Lie algebra
  of the centre is the centre `𝔷` of `𝔤`.
* `TopComb.CompactLieStructure.lie_mem_of_commutator_le`: a closed subgroup containing all
  commutators has a Lie algebra containing all brackets.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.CompactLieStructure

section IdentityComponent

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The identity component of a subgroup.** For a subgroup `K` of a topological group, the
connected component of `1` in `K`, as a subgroup of `G`. -/
def identityComponent (K : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne K).map K.subtype

/-- The identity component of `K` is the connected component of `1` in `K`. -/
theorem coe_identityComponent (K : Subgroup G) :
    (identityComponent K : Set G) = connectedComponentIn (K : Set G) 1 := by
  rw [identityComponent, Subgroup.coe_map, connectedComponentIn_eq_image K.one_mem]
  rfl

theorem identityComponent_le (K : Subgroup G) : identityComponent K ≤ K := by
  intro x hx
  rw [← SetLike.mem_coe, coe_identityComponent] at hx
  exact connectedComponentIn_subset _ _ hx

/-- The identity component is connected. -/
theorem isConnected_identityComponent (K : Subgroup G) :
    IsConnected (identityComponent K : Set G) := by
  rw [coe_identityComponent]
  exact isConnected_connectedComponentIn_iff.2 K.one_mem

/-- The identity component of a closed subgroup is closed. -/
theorem isClosed_identityComponent {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    IsClosed (identityComponent K : Set G) := by
  rw [identityComponent, Subgroup.coe_map]
  exact hK.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_connectedComponent (x := (1 : K)))

/-- A connected set containing `1` inside `K` lies in the identity component of `K`. -/
theorem subset_identityComponent {K : Subgroup G} {s : Set G} (hs : IsPreconnected s)
    (h1 : (1 : G) ∈ s) (hsK : s ⊆ K) : s ⊆ identityComponent K := by
  rw [coe_identityComponent]
  exact hs.subset_connectedComponentIn h1 hsK

/-- The identity component of a normal subgroup is normal. -/
theorem identityComponent_normal {K : Subgroup G} (hK : K.Normal) :
    (identityComponent K).Normal := by
  constructor
  intro x hx g
  let c : G → G := fun y ↦ g * y * g⁻¹
  have hc : Continuous c := by fun_prop
  have hsub := subset_identityComponent (K := K)
    ((isConnected_identityComponent K).isPreconnected.image c hc.continuousOn)
    ⟨1, (identityComponent K).one_mem, by simp [c]⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact hK.conj_mem y (identityComponent_le K hy) g)
  exact hsub ⟨x, hx, rfl⟩

end IdentityComponent

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

/-- The Lie algebra of a finite-dimensional Lie group is finite-dimensional. -/
theorem finiteDimensional_lieAlgebra : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

attribute [local instance] finiteDimensional_lieAlgebra

/-- The one-parameter subgroup `t ↦ exp (t X)` is continuous. -/
theorem continuous_lieExp_smul (X : LeftInvariantDerivation I G) :
    Continuous fun t : ℝ ↦ lieExp (I := I) (t • X) :=
  (contMDiff_lieExp (I := I) (G := G)).continuous.comp (continuous_id.smul continuous_const)

/-- **The Lie algebra of the identity component.** For a closed subgroup `K`,
`Lie(K₀) = Lie(K)`: a one-parameter subgroup in `K` lies in `K₀`. -/
theorem lieSubalgebraOfSubgroup_identityComponent [IsTopologicalGroup G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    lieSubalgebraOfSubgroup (I := I) (identityComponent K) =
      lieSubalgebraOfSubgroup (I := I) K := by
  refine le_antisymm (lieSubalgebraOfSubgroup_mono (identityComponent_le K)) fun X hX ↦ ?_
  rw [mem_lieSubalgebraOfSubgroup hK] at hX
  refine mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_
  have hsub := subset_identityComponent (K := K)
    (isPreconnected_range (continuous_lieExp_smul (I := I) X)) ⟨0, by simp⟩
    (by rintro _ ⟨s, rfl⟩; exact hX s)
  exact hsub ⟨t, rfl⟩

/-- **`Ad g` preserves ideals** in a compact connected Lie group: `g = exp Y` and
`Ad (exp Y) = exp (ad Y)` maps every `ad Y`-invariant closed subspace into itself. -/
theorem Ad_mem_of_mem [CompactSpace G] [ConnectedSpace G]
    (J : LieIdeal ℝ (LeftInvariantDerivation I G)) (g : G) {X : LeftInvariantDerivation I G}
    (hX : X ∈ J) : Ad (I := I) g X ∈ J := by
  obtain ⟨Y, rfl⟩ := lieExp_surjective_of_compact_connected (I := I) (G := G) g
  have hAd := LeftInvariantDerivation.Ad_lieExp_apply (I := I) Y X
  simp only at hAd
  rw [hAd]
  set T := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) Y)
  let S : Submodule ℝ (LeftInvariantDerivation I G) := J.toSubmodule
  have hS : IsClosed (S : Set (LeftInvariantDerivation I G)) := S.isClosed_of_finiteDimensional
  have hpow : ∀ n : ℕ, (T ^ n) X ∈ S := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact hX
    | succ n ih =>
      rw [pow_succ']
      exact J.lie_mem ih
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T
  have hsum' : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • T ^ n) X) (NormedSpace.exp T X) :=
    hsum.mapL (ContinuousLinearMap.apply ℝ _ X)
  exact hS.mem_of_tendsto hsum'.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ S.sum_mem fun k _ ↦ S.smul_mem _ (hpow k))

/-- **The `Ad`-fixer of a set.** The subgroup of the `g ∈ G` with `Ad g X = X` for every `X` in
`s ⊆ 𝔤`. -/
def adFix (s : Set (LeftInvariantDerivation I G)) : Subgroup G where
  carrier := {g | ∀ X ∈ s, Ad (I := I) g X = X}
  mul_mem' {a b} ha hb X hX := by
    rw [Ad_mul, LieEquiv.trans_apply, hb X hX, ha X hX]
  one_mem' X _ := by rw [Ad_one]; rfl
  inv_mem' {a} ha X hX := by
    rw [Ad_inv, LieEquiv.symm_apply_eq, ha X hX]

omit [T2Space G] in
theorem mem_adFix {s : Set (LeftInvariantDerivation I G)} {g : G} :
    g ∈ adFix (I := I) s ↔ ∀ X ∈ s, Ad (I := I) g X = X := Iff.rfl

/-- The `Ad`-fixer of a set is closed. -/
theorem isClosed_adFix (s : Set (LeftInvariantDerivation I G)) :
    IsClosed (adFix (I := I) s : Set G) := by
  have hAd : Continuous fun p : G × LeftInvariantDerivation I G ↦ Ad (I := I) p.1 p.2 :=
    (contMDiff_Ad_apply (I := I) (G := G)).continuous
  have : (adFix (I := I) s : Set G) = ⋂ X ∈ s, {g | Ad (I := I) g X = X} := by
    ext g; simp [mem_adFix]
  rw [this]
  exact isClosed_biInter fun X _ ↦
    isClosed_eq (hAd.comp (continuous_id.prodMk continuous_const)) continuous_const

/-- **The Lie algebra of an `Ad`-fixer** is the centralizer: `Lie(adFix s)` consists of the `Y`
with `⁅Y, X⁆ = 0` for all `X ∈ s`. -/
theorem mem_lieSubalgebraOfSubgroup_adFix {s : Set (LeftInvariantDerivation I G)}
    {Y : LeftInvariantDerivation I G} :
    Y ∈ lieSubalgebraOfSubgroup (I := I) (adFix (I := I) s) ↔ ∀ X ∈ s, ⁅Y, X⁆ = 0 := by
  rw [mem_lieSubalgebraOfSubgroup (isClosed_adFix s)]
  constructor
  · intro h X hX
    have hd := hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) Y X
    have hconst : (fun s : ℝ ↦ Ad (I := I) (lieExp (I := I) (s • Y)) X) = fun _ ↦ X := by
      funext t; exact h t X hX
    rw [hconst] at hd
    exact (hd.unique (hasDerivAt_const 0 X)).symm ▸ rfl
  · intro h t X hX
    exact Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (h X hX) t

omit [T2Space G] in
/-- The `Ad`-fixer of a set invariant under every `Ad h` is normal. -/
theorem adFix_normal {s : Set (LeftInvariantDerivation I G)}
    (hs : ∀ h : G, ∀ X ∈ s, Ad (I := I) h X ∈ s) : (adFix (I := I) s).Normal := by
  constructor
  intro g hg h X hX
  have h1 : Ad (I := I) g (Ad (I := I) h⁻¹ X) = Ad (I := I) h⁻¹ X := hg _ (hs h⁻¹ X hX)
  simp only [Ad_mul, LieEquiv.trans_apply]
  rw [h1, Ad_inv, LieEquiv.apply_symm_apply]

/-- **Commutators and brackets.** If a closed subgroup `N` contains all commutators, then
`Ad g Y - Y ∈ Lie(N)` for all `g` and `Y`: by the Trotter formula, `exp (t (Ad g Y - Y))` is a
limit of products of the commutators `g exp (s Y) g⁻¹ exp (s Y)⁻¹`. -/
theorem Ad_sub_mem_of_commutator_le {N : Subgroup G} (hN : IsClosed (N : Set G))
    (hcomm : commutator G ≤ N) (g : G) (Y : LeftInvariantDerivation I G) :
    Ad (I := I) g Y - Y ∈ lieSubalgebraOfSubgroup (I := I) N := by
  rw [mem_lieSubalgebraOfSubgroup hN]
  intro t
  have hc : ∀ s : ℝ, lieExp (I := I) (s • Ad (I := I) g Y) * lieExp (I := I) (s • -Y) ∈ N := by
    intro s
    apply hcomm
    rw [← map_smul, ← conj_lieExp, smul_neg, lieExp_neg]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top _)
  have hlim := tendsto_lieExp_smul_mul_lieExp_smul_pow (I := I) (G := G)
    (Ad (I := I) g Y) (-Y) t
  rw [← sub_eq_add_neg] at hlim
  exact hN.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ N.pow_mem (hc _) n)

/-- **A closed subgroup containing all commutators has all brackets in its Lie algebra**: the
curve `s ↦ Ad (exp (s X)) Y - Y` lies in `Lie(N)` and has derivative `⁅X, Y⁆` at `0`. -/
theorem lie_mem_of_commutator_le {N : Subgroup G} (hN : IsClosed (N : Set G))
    (hcomm : commutator G ≤ N) (X Y : LeftInvariantDerivation I G) :
    ⁅X, Y⁆ ∈ lieSubalgebraOfSubgroup (I := I) N := by
  let S : Submodule ℝ (LeftInvariantDerivation I G) :=
    (lieSubalgebraOfSubgroup (I := I) N).toSubmodule
  have hS : IsClosed (S : Set (LeftInvariantDerivation I G)) := S.isClosed_of_finiteDimensional
  set φ : ℝ → LeftInvariantDerivation I G :=
    fun s ↦ Ad (I := I) (lieExp (I := I) (s • X)) Y - Y with hφ
  have hφmem : ∀ s, φ s ∈ S := fun s ↦ Ad_sub_mem_of_commutator_le hN hcomm _ Y
  have hd : HasDerivAt φ ⁅X, Y⁆ 0 :=
    (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) X Y).sub_const Y
  have hslope : ∀ s : ℝ, slope φ 0 s ∈ S := by
    intro s
    rw [slope_def_module]
    exact S.smul_mem _ (S.sub_mem (hφmem s) (hφmem 0))
  exact hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) (Eventually.of_forall hslope)

/-- **The adjoint action of a central element is trivial.** -/
theorem Ad_apply_eq_self_of_mem_center {g : G} (hg : g ∈ Subgroup.center G)
    (X : LeftInvariantDerivation I G) : Ad (I := I) g X = X := by
  rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top] at hg
  exact Ad_apply_eq_self_of_mem_centralizer hg (by simp)

/-- **The Lie algebra of the centre** of a compact connected Lie group is the centre `𝔷` of `𝔤`. -/
theorem lieSubalgebraOfSubgroup_center [CompactSpace G] [ConnectedSpace G] :
    lieSubalgebraOfSubgroup (I := I) (Subgroup.center G) =
      (LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)) := by
  apply le_antisymm
  · intro X hX
    rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top] at hX
    rw [LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule]
    intro Y
    rw [← lie_skew, lie_eq_zero_of_mem_lieSubalgebraOfSubgroup_centralizer hX (by simp),
      neg_zero]
  · intro X hX
    rw [LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule] at hX
    refine mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨Y, rfl⟩ := lieExp_surjective_of_compact_connected (I := I) (G := G) g
    refine (commute_lieExp_of_lie_eq_zero ?_).eq
    rw [lie_smul, hX Y, smul_zero]

end TopComb.CompactLieStructure
