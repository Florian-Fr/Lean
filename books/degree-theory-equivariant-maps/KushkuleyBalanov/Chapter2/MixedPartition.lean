module

public import KushkuleyBalanov.Chapter1.FixedExtension
public import KushkuleyBalanov.Chapter2.BallExtension
public import TopComb.TransformationGroups.MixedCover
public import TopComb.TransformationGroups.MixedPieces

/-!
# Chapter 2, §2.1. Separating zeros over several orbit types

A small slice at x can have a nontrivial stabilizer. We choose all the
slices so that their translated frontiers meet each fixed set in dimension
at most its own bound minus one. This allows extension to the frontiers
without zeros, even when the stabilizers of neighbouring points differ.
The first slice orbit containing a zero then assigns a unique coset to it.
-/

@[expose] public section

open Set Topology TopologicalSpace Metric MulAction Pointwise TopComb TopComb.EquivHopf

namespace KushkuleyBalanov

/-- The zero set of the ball extension is partitioned by compact translates
of finitely many pieces, indexed within each family by the left cosets of a
stabilizer occurring off A. The bounds on X are one greater than the bounds
required for extension on the frontiers. -/
theorem exists_ball_map_mixed_partition {G X V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    (n : Subgroup G → ℕ)
    (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L X) (n L + 1))
    {A : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hy : ∀ x ∉ A, let L := stabilizer G x
      IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
      IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1)))
    (f : C(A, sphere (0 : V) 1)) (he : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (P : C(X, V)) (k : ℕ) (a : Fin k → X) (K : ∀ i, G ⧸ stabilizer G (a i) → Set X),
      (∀ x, ‖P x‖ ≤ 1) ∧ (∀ x : A, P x = (f x : V)) ∧
      (∀ (g : G) x, P (g • x) = radialHomeomorph (Homeomorph.smul g) (P x)) ∧
      (∀ i, a i ∉ A) ∧ (∀ i q, IsCompact (K i q)) ∧ (∀ i q, K i q ⊆ P ⁻¹' {0}) ∧
      (∀ i (g : G) x, g • x ∈ K i ↑g ↔ x ∈ K i ↑(1 : G)) ∧
      ∀ x ∈ P ⁻¹' {0}, ∃! b : Σ i, G ⧸ stabilizer G (a i), x ∈ K b.1 b.2 := by
  obtain ⟨R, hr, har, hir, v, hvG, hva⟩ :=
    exists_extension_near_fixed (fun L => n L + 1) hd ha hi (fun x hx => (hy x hx).1) f he
  obtain ⟨W, hw, haw', hwr, hwi⟩ := exists_invariant_closed_neighbourhood ha hr har hir
  have haw := haw'.trans interior_subset
  obtain ⟨k, a, U, haU, hu, hcov, hstab, huniq, hb, hj, hbDim⟩ :=
    exists_mixed_cover_small_frontier (isOpen_interior (s := W)).isClosed_compl.isCompact n hd
  let B := ⋃ i, (univ : Set G) • frontier (U i)
  let w : C(W, sphere (0 : V) 1) := v.comp ⟨inclusion hwr, continuous_inclusion _⟩
  obtain ⟨hiS, s, hsG, hsw⟩ := exists_extension_on_union_fixed n hw hwi
    (fun x hx => ⟨compactSpace_fixedSubMulAction _ _, hy x (fun h => hx (haw h))⟩)
    hb hj hbDim w (fun g x => hvG g (inclusion hwr x))
  have hS : IsClosed (W ∪ B) := hw.union hb
  have has : A ⊆ W ∪ B := haw.trans subset_union_left
  obtain ⟨T, ht, hst, hit, t, htG, hts⟩ := exists_extension_near_fixed (fun L => n L + 1)
    hd hS hiS (fun x hx => (hy x (fun h => hx (has h))).1) s hsG
  obtain ⟨P, hP, hp, hps, hnz, hiZ⟩ := exists_ball_map_of_near hS hiS ht hst hit t htG s hts
  obtain ⟨K, hc, hs, heq, hp'⟩ := exists_compact_coset_pieces (fun i => stabilizer G (a i))
    U hu hstab huniq (isClosed_singleton.preimage P.continuous).isCompact hiZ
    (fun x hx => hcov (fun h => hnz x hx (Or.inl (interior_subset h))))
    (disjoint_left.mpr (fun x hx h => hnz x hx (Or.inr h)))
  refine ⟨P, k, a, K, hp, ?_, hP, fun i h => haU i (haw' h), hc, hs, heq, hp'⟩
  intro x
  exact (hps (inclusion has x)).trans (congrArg Subtype.val
    ((hsw (inclusion haw x)).trans (hva x)))

end KushkuleyBalanov
