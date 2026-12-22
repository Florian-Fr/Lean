module

public import KushkuleyBalanov.Chapter2.Topological
public import TopComb.TransformationGroups.FiniteManifold
public import TopComb.TransformationGroups.FiniteSubgroupModulus
public import TopComb.TransformationGroups.PrincipalOrbit
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Chapter 2. Comparison by restriction to finite subgroups

The group acts by homeomorphisms but carries no topology. A single homotopy
on the fixed points of all nonidentity elements of finite order suffices for
simultaneous comparison over every finite subgroup. For a faithful
action in which every element of finite order has a countable conjugacy
class, all these fixed points lie on nonprincipal orbits.
-/

@[expose] public section

open Set Topology TopologicalSpace Module Metric TauCeti unitInterval TopComb MulAction

namespace KushkuleyBalanov

/-- Each finite-order element of a principal stabilizer is trivial if
its conjugacy class is countable. Otherwise its conjugates have nowhere
dense fixed sets by Newman's theorem, and these would cover the manifold. -/
theorem eq_one_of_principal_of_countable_conjugacy {G M E : Type*} [Group G]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [MulAction G M]
    [ContinuousConstSMul G M] [FaithfulSMul G M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {x : M} (hp : IsPrincipalOrbit G x) {g : G} (hg : g • x = x)
    (hf : IsOfFinOrder g) (hc : (range fun a : G => MulAut.conj a g).Countable) :
    g = 1 := by
  by_contra hn
  let D := range fun a : G => MulAut.conj a g
  have : Countable D := hc.to_subtype
  let U (b : D) := {y : M | b.val • y = y}ᶜ
  have ho (b : D) : IsOpen (U b) :=
    (isClosed_eq (continuous_const_smul b.val) continuous_id).isOpen_compl
  have hd (b : D) : Dense (U b) := by
    apply interior_eq_empty_iff_dense_compl.mp
    obtain ⟨b, a, rfl⟩ := b
    apply interior_fixedPoints_smul_eq_empty (E := E)
    · exact (map_ne_one_iff (MulAut.conj a) (MulAut.conj a).injective).mpr hn
    · exact (MulAut.conj a).toMonoidHom.isOfFinOrder hf
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨y, hy⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  obtain ⟨a, ha⟩ := hp.2 y
  exact mem_iInter.mp hy ⟨_, a, rfl⟩ (mem_stabilizer_iff.mp (ha ⟨g, hg, rfl⟩))

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (hE : finrank ℝ E = m + 1)
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
  (o : HomologicalOrientation M E (m + 1))
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (ht : ∀ x ∉ N, ∀ g : G, IsOfFinOrder g → g • x = x → g = 1)

include hE hφ hψ hH h₀ h₁

include ht in
/-- **Corollary 2.9** (p. 39) under the assumption that stabilizers off N
have no nonidentity element of finite order. The modulus is the least common
multiple of all finite subgroup orders. -/
theorem corollary_2_9_of_no_torsion :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (finiteSubgroupModulus G : ℤ)] := by
  rw [Int.modEq_iff_dvd, finiteSubgroupModulus_dvd_iff]
  intro K hK
  exact Int.modEq_iff_dvd.mp (theorem_2_1_topological (G := K) hE φ ψ
    (fun g => hφ g) (fun g => hψ g) (fun g => hN g)
    (fun x hx g hg => Subtype.ext
      (ht x hx g (K.subtype.isOfFinOrder (isOfFinOrder_of_finite g)) hg))
    H (fun g => hH g) h₀ h₁ o oS)

include ht in
/-- The equality case of **Corollary 2.9**. It suffices for the abstract
group to contain a copy of an infinite compact Lie group. No continuity of
the embedding or joint continuity of the action is required. -/
theorem corollary_2_9_of_embedding {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [Infinite K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (f : K →* G) (hf : Function.Injective f) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  have h := finiteSubgroupModulus_dvd_of_injective f hf
  rw [finiteSubgroupModulus_eq_zero_iff.mpr (exists_large_finite_subgroup hK), zero_dvd_iff] at h
  have he := corollary_2_9_of_no_torsion hE φ ψ hφ hψ hN H hH h₀ h₁ o oS ht
  rwa [h, Nat.cast_zero, Int.modEq_zero_iff] at he

variable [FaithfulSMul G M] (hcomm : ∀ a b : G, a * b = b * a)
  (hp : ∀ x ∉ N, IsPrincipalOrbit G x)

include hcomm hp

/-- **Corollary 2.9** for a faithful action of an abelian group, with the
homotopy prescribed on all nonprincipal orbits. -/
theorem corollary_2_9_abelian :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (finiteSubgroupModulus G : ℤ)] := by
  apply corollary_2_9_of_no_torsion hE φ ψ hφ hψ hN H hH h₀ h₁ o oS
  intro x hx g _ hg
  have hb := IsPrincipalIsotropy.eq_bot_of_commute hcomm (hp x hx)
  exact Subgroup.mem_bot.mp (hb ▸ (mem_stabilizer_iff.mpr hg : g ∈ stabilizer G x))

/-- The degrees agree for faithful abelian actions if the abstract group is
isomorphic to an infinite compact Lie group. -/
theorem corollary_2_9_abelian_eq {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [Infinite K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (e : G ≃* K) : o.degree oS hE φ = o.degree oS hE ψ := by
  have he := corollary_2_9_abelian hE φ ψ hφ hψ hN H hH h₀ h₁ o oS hcomm hp
  rwa [finiteSubgroupModulus_congr e, finiteSubgroupModulus_eq_zero_iff.mpr
    (exists_large_finite_subgroup hK), Nat.cast_zero, Int.modEq_zero_iff] at he

variable (hcount : ∀ g : G, IsOfFinOrder g → (range fun a : G => MulAut.conj a g).Countable)

omit hcomm in
include hcount in
/-- **Corollary 2.9** for faithful actions when finite-order elements have
countable conjugacy classes. This includes every countable group. -/
theorem corollary_2_9_countable_conjugacy :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (finiteSubgroupModulus G : ℤ)] := by
  apply corollary_2_9_of_no_torsion hE φ ψ hφ hψ hN H hH h₀ h₁ o oS
  exact fun x hx g hf hg => eq_one_of_principal_of_countable_conjugacy (E := E)
    (hp x hx) hg hf (hcount g hf)

end KushkuleyBalanov
