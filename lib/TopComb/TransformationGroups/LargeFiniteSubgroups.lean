module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Lie.Exponential.Generation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Cyclic subgroups of compact Lie groups

Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Lemma 2.3, p. 39, for compact Lie groups. In an infinite compact Lie group the
identity component is nontrivial, so a maximal torus in it contains a circle.
-/

@[expose] public section

open Set TauCeti.Lie Topology
open scoped ContDiff Manifold

namespace TopComb

/-- The unit circle contains a primitive root of each positive order. -/
theorem exists_orderOf_circle_eq {n : ℕ} (hn : 0 < n) : ∃ z : Circle, orderOf z = n := by
  have h := Complex.isPrimitiveRoot_exp n hn.ne'
  let z : Circle := ⟨Complex.exp (2 * Real.pi * Complex.I / n), by
    exact mem_sphere_zero_iff_norm.2 (h.norm'_eq_one hn.ne')⟩
  refine ⟨z, IsPrimitiveRoot.iff_orderOf.mp ⟨Circle.ext h.pow_eq_one, fun m hm => ?_⟩⟩
  exact h.dvd_of_pow_eq_one m (congrArg (fun x : Circle => (x : ℂ)) hm)

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [Infinite G]

/-- Every infinite compact Lie group has elements of each positive finite order. -/
theorem exists_orderOf_eq_of_infinite_compactLieGroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ} (hn : 0 < n) :
    ∃ g : G, orderOf g = n := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨_, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (𝓡 d) (G := G)
  -- If T were trivial, the exponential image would make the identity isolated.
  have hnt : ∃ c : T, c ≠ 1 := by
    by_contra! h
    have hopen : IsOpen ({1} : Set G) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro _ rfl
      refine Filter.mem_of_superset (TauCeti.range_lieExp_mem_nhds_one (I := 𝓡 d) (G := G)) ?_
      rw [← hT.iUnion_map_conj_eq_range_lieExp]
      intro x hx
      obtain ⟨g, t, ht, rfl⟩ := mem_iUnion.mp hx
      have ht1 : t = 1 := congrArg Subtype.val (h ⟨t, ht⟩)
      simp [ht1]
    have := discreteTopology_of_isOpen_singleton_one hopen
    exact Infinite.not_finite (finite_of_compact_of_discrete (X := G))
  obtain ⟨c, hc⟩ := hnt
  obtain ⟨e⟩ := hT.isTorus.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
  obtain ⟨i, -⟩ := Function.ne_iff.mp (e.injective.ne hc)
  obtain ⟨z, hz⟩ := exists_orderOf_circle_eq hn
  let w : _ → Circle := Pi.mulSingle i z
  refine ⟨e.symm w, ?_⟩
  rw [Subgroup.orderOf_coe,
    show orderOf (e.symm w) = orderOf w from e.symm.toMulEquiv.orderOf_eq _]
  exact (orderOf_piMulSingle (M := fun _ => Circle) i z).trans hz

/-- Finite subgroups of an infinite compact Lie group have unbounded orders. -/
theorem exists_large_finite_subgroup (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (n : ℕ) :
    ∃ H : Subgroup G, Finite H ∧ n < Nat.card H := by
  obtain ⟨g, hg⟩ := exists_orderOf_eq_of_infinite_compactLieGroup hG (Nat.succ_pos n)
  have hcard : Nat.card (Subgroup.zpowers g) = n + 1 := (Nat.card_zpowers g).trans hg
  exact ⟨Subgroup.zpowers g, Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.succ_ne_zero n),
    by rw [hcard]; exact Nat.lt_succ_self n⟩

/-- The only common integral multiple of the orders of all finite subgroups of an
infinite compact Lie group is zero. -/
theorem eq_zero_of_forall_finite_subgroup_card_dvd (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {z : ℤ} (h : ∀ H : Subgroup G, Finite H → (Nat.card H : ℤ) ∣ z) : z = 0 := by
  obtain ⟨H, hfin, hlt⟩ := exists_large_finite_subgroup hG z.natAbs
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h H hfin) (by simpa using hlt)

end TopComb
