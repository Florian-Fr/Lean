module

public import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
public import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
public import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups

/-!
# Automorphisms of tori and maximal tori of compact Lie groups

Facts on tori from G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter 0, Section 6, for Mathlib's model of a Lie group (`LieGroup I ∞ G`) and TauCeti's
tori (`TauCeti.Lie.IsTorus`, `TauCeti.Lie.IsMaximalTorus`):

* `exists_nhds_one_forall_eq_bot_pi_circle`, `exists_nhds_one_forall_eq_bot_of_lieGroup`: a
  product of circles, and hence a compact connected commutative Lie group, has a neighbourhood of
  `1` containing no nontrivial subgroup;
* `discreteTopology_setOf_map_mul`: for a compact commutative group without small subgroups, the
  continuous endomorphisms form a discrete subspace of `C(T, T)` with the compact-open topology
  (the argument of Lemma 0.6.1 of the book through small subgroups);
* `IsMaximalTorus.exists_mem_normalizer_forall_conj_eq`: a conjugation that carries a subset of a
  maximal torus `T` into `T` is realized on that subset by an element of the normalizer of `T`
  (Corollary 0.6.6);
* `IsTorus.exists_isMaximalTorus_le_mem_of_commute`: in a compact connected Lie group, a torus and
  an element commuting with it lie in a common maximal torus (Corollary 0.6.7).
-/

@[expose] public section

open Set Filter Topology Manifold

open scoped ContDiff

namespace TopComb

/-! ### Tori have no small subgroups -/

/-- A product of `n` circles has a neighbourhood of `1` containing no nontrivial subgroup. -/
theorem exists_nhds_one_forall_eq_bot_pi_circle (n : ℕ) :
    ∃ N ∈ 𝓝 (1 : Fin n → Circle),
      ∀ K : Subgroup (Fin n → Circle), (K : Set (Fin n → Circle)) ⊆ N → K = ⊥ := by
  let N : Set (Fin n → Circle) := {x | ∀ i, ‖((x i : Circle) : ℂ) - 1‖ < 1 / 2}
  have hN : IsOpen N := by
    simp only [N, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const
  refine ⟨N, hN.mem_nhds fun i => by simp, fun K hK => ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  funext i
  have h : ∀ m : ℕ, ‖((x i : Circle) : ℂ) ^ m - 1‖ ≤ 1 / 2 := fun m => by
    have := hK (K.pow_mem hx m) i
    simp only [Pi.pow_apply, Circle.coe_pow] at this
    exact this.le
  exact Circle.ext (by simpa using TauCeti.eq_one_of_forall_norm_pow_sub_one_le one_half_lt_one h)

/-- Having a neighbourhood of `1` without nontrivial subgroups passes along an isomorphism of
topological groups. -/
theorem exists_nhds_one_forall_eq_bot_of_continuousMulEquiv {T P : Type*} [Group T]
    [TopologicalSpace T] [Group P] [TopologicalSpace P] (e : T ≃ₜ* P)
    (hP : ∃ N ∈ 𝓝 (1 : P), ∀ K : Subgroup P, (K : Set P) ⊆ N → K = ⊥) :
    ∃ N ∈ 𝓝 (1 : T), ∀ K : Subgroup T, (K : Set T) ⊆ N → K = ⊥ := by
  obtain ⟨N, hN, hNK⟩ := hP
  refine ⟨e ⁻¹' N, e.continuous.continuousAt.preimage_mem_nhds (by simpa using hN),
    fun K hK => ?_⟩
  have hmap : K.map (e : T →* P) = ⊥ := hNK _ (by
    rintro _ ⟨k, hk, rfl⟩
    exact hK hk)
  rw [eq_bot_iff]
  intro k hk
  have hk' : (e : T →* P) k ∈ K.map (e : T →* P) := ⟨k, hk, rfl⟩
  rw [hmap, Subgroup.mem_bot] at hk'
  rw [Subgroup.mem_bot]
  exact e.injective (by simpa using hk')

/-- A compact connected commutative finite-dimensional real Lie group has a neighbourhood of `1`
containing no nontrivial subgroup. -/
theorem exists_nhds_one_forall_eq_bot_of_lieGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {T : Type*} [TopologicalSpace T] [ChartedSpace H T] [Group T]
    [LieGroup I ∞ T] [IsMulCommutative T] [CompactSpace T] [ConnectedSpace T] :
    ∃ N ∈ 𝓝 (1 : T), ∀ K : Subgroup T, (K : Set T) ⊆ N → K = ⊥ := by
  obtain ⟨e⟩ := TauCeti.nonempty_continuousMulEquiv_pi_circle (I := I) (G := T)
  exact exists_nhds_one_forall_eq_bot_of_continuousMulEquiv e
    (exists_nhds_one_forall_eq_bot_pi_circle _)

/-! ### Discreteness of the endomorphisms -/

/-- For a compact commutative topological group `T` with a neighbourhood of `1` containing no
nontrivial subgroup, the continuous endomorphisms of `T` form a discrete subspace of `C(T, T)`
with the compact-open topology. Two endomorphisms that are uniformly close differ by an
endomorphism with values near `1`, whose image is a small subgroup. -/
theorem discreteTopology_setOf_map_mul {T : Type*} [CommGroup T] [TopologicalSpace T]
    [IsTopologicalGroup T] [CompactSpace T]
    (hT : ∃ N ∈ 𝓝 (1 : T), ∀ K : Subgroup T, (K : Set T) ⊆ N → K = ⊥) :
    DiscreteTopology {f : C(T, T) | ∀ x y, f (x * y) = f x * f y} := by
  obtain ⟨N, hN, hNK⟩ := hT
  obtain ⟨V, hVN, hVo, h1V⟩ := mem_nhds_iff.1 hN
  refine discreteTopology_iff_isOpen_singleton.2 fun f => ?_
  let U : Set C(T, T) := (· * f.1⁻¹) ⁻¹' {g | MapsTo g univ V}
  have hU : IsOpen U :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hVo).preimage (continuous_mul_const _)
  refine isOpen_induced_iff.2 ⟨U, hU, ?_⟩
  ext g
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hg
    -- `g f⁻¹` is an endomorphism with values in `V`; its image is a subgroup, hence trivial.
    let k : T →* T :=
      { toFun := fun t => g.1 t * (f.1 t)⁻¹
        map_one' := by
          have h1 : g.1 1 = 1 := by
            have := g.2 1 1
            simpa using this
          have h2 : f.1 1 = 1 := by
            have := f.2 1 1
            simpa using this
          simp [h1, h2]
        map_mul' := fun x y => by
          rw [g.2 x y, f.2 x y, mul_inv]
          ac_rfl }
    have hk : k.range = ⊥ := hNK _ (by
      rintro _ ⟨t, rfl⟩
      exact hVN (hg (mem_univ t)))
    apply Subtype.ext
    ext t
    have ht : k t ∈ k.range := ⟨t, rfl⟩
    rw [hk, Subgroup.mem_bot] at ht
    exact mul_inv_eq_one.1 ht
  · rintro rfl t _
    simpa using h1V

namespace Lie

open TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable (I)
include I

/-! ### Conjugation into a maximal torus -/

/-- If a conjugation `x ↦ g x g⁻¹` carries a subset `A` of a maximal torus `T` of a compact Lie
group into `T`, then some element `k` of the normalizer of `T` acts on `A` as `g` does. -/
theorem IsMaximalTorus.exists_mem_normalizer_forall_conj_eq {T : Subgroup G}
    (hT : IsMaximalTorus T) {A : Set G} (hA : A ⊆ T) {g : G} (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ T) :
    ∃ k ∈ Subgroup.normalizer (T : Set G), ∀ a ∈ A, k * a * k⁻¹ = g * a * g⁻¹ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hcomm := hT.isTorus.isMulCommutative
  have hTc : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hcomm.is_comm.comm (⟨x, hx⟩ : T) ⟨y, hy⟩)
  -- The centralizer of `g A g⁻¹` contains `T` and `g T g⁻¹`.
  let B : Set G := (fun a => g * a * g⁻¹) '' A
  let K : Subgroup G := Subgroup.centralizer B
  have hK : IsClosed (K : Set G) := Set.isClosed_centralizer B
  have hTK : T ≤ K := by
    intro t ht
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact hTc _ (hg a ha) _ ht
  have hgK : T.map (MulAut.conj g).toMonoidHom ≤ K := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have := hTc a (hA ha) t ht
    calc g * a * g⁻¹ * (g * t * g⁻¹) = g * (a * t) * g⁻¹ := by group
      _ = g * (t * a) * g⁻¹ := by rw [this]
      _ = g * t * g⁻¹ * (g * a * g⁻¹) := by group
  obtain ⟨c, hc, hcg⟩ :=
    hT.exists_mem_connectedComponentIn_mul_mem_normalizer_of_le I hK hTK hgK
  have hcK : c ∈ K := connectedComponentIn_subset _ _ hc
  refine ⟨c * g, hcg, fun a ha => ?_⟩
  have := (Subgroup.mem_centralizer_iff.1 hcK) _ ⟨a, ha, rfl⟩
  calc c * g * a * (c * g)⁻¹ = (g * a * g⁻¹ * c) * c⁻¹ := by rw [this]; group
    _ = g * a * g⁻¹ := by group

/-! ### A common maximal torus -/

/-- In a compact connected Lie group, a torus `T` and an element `g` commuting with every element
of `T` lie in a common maximal torus. -/
theorem IsTorus.exists_isMaximalTorus_le_mem_of_commute [ConnectedSpace G] {T : Subgroup G}
    (hT : IsTorus T) {g : G} (hg : ∀ t ∈ T, g * t = t * g) :
    ∃ T' : Subgroup G, IsMaximalTorus T' ∧ T ≤ T' ∧ g ∈ T' := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  obtain ⟨T₀, hT₀, hgT₀⟩ := exists_isMaximalTorus_mem I g
  -- Both `T` and `T₀` lie in the centralizer `K` of `g`, a compact Lie group.
  let K : Subgroup G := Subgroup.centralizer {g}
  have hK : IsClosed (K : Set G) := Set.isClosed_centralizer {g}
  have hTK : T ≤ K := fun t ht => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hg t ht).symm
  have hT₀K : T₀ ≤ K := fun t ht => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hcomm := hT₀.isTorus.isMulCommutative
    exact congrArg Subtype.val (hcomm.is_comm.comm (⟨t, ht⟩ : T₀) ⟨g, hgT₀⟩)
  let L := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  obtain ⟨d⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
    (I := I) (K := K) hK
  let _ : ChartedSpace L K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, L) ∞ K := d.lieGroup
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  -- In `K`, the torus `T` lies in a maximal torus, which is conjugate in `K` to `T₀`.
  obtain ⟨S, hS, hTS⟩ := (hT.subgroupOf hTK).exists_isMaximalTorus_le 𝓘(ℝ, L)
  obtain ⟨c, hc⟩ := (hT₀.subgroupOf hT₀K).exists_map_conj_eq 𝓘(ℝ, L) hS
  refine ⟨T₀.map (MulAut.conj (c : G)).toMonoidHom, hT₀.map_conj (c : G), fun t ht => ?_, ?_⟩
  · have htS : (⟨t, hTK ht⟩ : K) ∈ S := hTS (Subgroup.mem_subgroupOf.2 ht)
    rw [← hc] at htS
    obtain ⟨s, hs, hst⟩ := htS
    refine ⟨s, Subgroup.mem_subgroupOf.1 hs, ?_⟩
    have := congrArg Subtype.val hst
    simpa using this
  · refine ⟨g, hgT₀, ?_⟩
    have hcg := Subgroup.mem_centralizer_singleton_iff.1 c.2
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hcg]
    group

end Lie

end TopComb
