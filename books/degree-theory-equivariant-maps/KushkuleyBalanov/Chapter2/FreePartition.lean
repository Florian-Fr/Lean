module

public import KushkuleyBalanov.Chapter1.TopologicalSphere
public import TopComb.Dimension.SmallFrontier
public import TopComb.TransformationGroups.FreeCover
public import TopComb.TransformationGroups.FreePieces
public import KushkuleyBalanov.Chapter2.BallExtension

/-!
# Chapter 2, §2.1. Partitioning zeros on the free part of a topological manifold

For Lemma 2.2 the free part of the cylinder has the dimension of the ambient
representation space. Cover the complement of a neighbourhood of the prescribed
set by small coordinate balls whose translates are disjoint for each ball. The
union of their translated frontiers has dimension strictly less than the ambient
dimension. By Corollary 1.4 we may prescribe sphere values on that union before
extending to the ball. Every zero has a first covering ball, and this choice is
locally constant on the zero set.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Metric Module Pointwise TopComb TopComb.EquivHopf

namespace KushkuleyBalanov

variable {G : Type*} [Group G] [Finite G] {V X : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]

/-- Extension into the ball with a compact set of representatives for the zero
orbits. The sphere action is arbitrary and acts on the ball by radial extension. -/
theorem exists_ball_map_partition {n : ℕ} (hd : finrank ℝ V = n + 1)
    {A : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hl : ∀ x ∉ A, IsLocallyEuclideanAt x (n + 1))
    (hf : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1)
    (f : C(A, sphere (0 : V) 1)) (he : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (P : C(X, V)) (D : Set X), (∀ x, ‖P x‖ ≤ 1) ∧ (∀ a : A, P a = (f a : V)) ∧
      (∀ (g : G) x, P (g • x) = radialHomeomorph (Homeomorph.smul g) (P x)) ∧
      IsCompact D ∧ D ⊆ P ⁻¹' {0} ∧ ∀ x, P x = 0 → ∃! g : G, g⁻¹ • x ∈ D := by
  have hv : 0 < finrank ℝ V := by omega
  have hdim (S : Set X) (hs : IsClosed S) (has : A ⊆ S) :
      HasCoveringDimLE (Sᶜ : Set X) (n + 1) :=
    coveringDim_le_iff.mp (coveringDim_le_of_forall_isLocallyEuclideanAt fun x =>
      ⟨_, le_rfl, IsLocallyEuclideanAt.of_map hs.isOpen_compl.isOpenEmbedding_subtypeVal
        (hl x (fun h => x.2 (has h)))⟩)
  obtain ⟨R, hr, har, hir, v, hvG, hva⟩ :=
    exists_sphere_extension_near hv ha hi hf (hdim A ha Subset.rfl) f he
  obtain ⟨W, hw, haw', hwr, hwi⟩ := exists_invariant_closed_neighbourhood ha hr har hir
  have haw := haw'.trans interior_subset
  have hK : (interior W)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr haw'
  obtain ⟨k, U, hu, hcov, huniq, hb, hj, hbDim⟩ := exists_free_cover_small_frontier
    (isOpen_interior (s := W)).isClosed_compl.isCompact (fun x hx => hf x (hK hx))
    (fun x hx _ hw => (hl x (hK hx)).exists_open_small_frontier hw)
  let B := ⋃ i, (univ : Set G) • frontier (U i)
  let w : C(W, sphere (0 : V) 1) := v.comp ⟨inclusion hwr, continuous_inclusion _⟩
  obtain ⟨hiS, s, hsG, hsw⟩ := exists_extension_on_union_sphere (by omega : n < finrank ℝ V)
    hw hwi (fun x hx => hf x (fun h => hx (haw h))) hb hj hbDim w
    (fun g x => hvG g (inclusion hwr x))
  have hS : IsClosed (W ∪ B) := hw.union hb
  have has : A ⊆ W ∪ B := haw.trans subset_union_left
  obtain ⟨T, ht, hst, hit, t, htG, hts⟩ :=
    exists_sphere_extension_near hv hS hiS (fun x hx => hf x (fun h => hx (has h)))
      (hdim _ hS has) s hsG
  obtain ⟨P, hP, hp, hps, hnz, hiZ⟩ := exists_ball_map_of_near hS hiS ht hst hit t htG s hts
  obtain ⟨D, hc, hs, hpart⟩ := exists_compact_free_pieces U hu huniq
    (isClosed_singleton.preimage P.continuous).isCompact hiZ
    (fun x hx => hcov (fun h => hnz x hx (Or.inl (interior_subset h))))
    (disjoint_left.mpr (fun x hx h => hnz x hx (Or.inr h)))
  refine ⟨P, ⋃ i, D i, hp, ?_, hP, isCompact_iUnion hc, iUnion_subset hs, ?_⟩
  · intro a
    exact (hps (inclusion has a)).trans (congrArg Subtype.val
      ((hsw (inclusion haw a)).trans (hva a)))
  · intro x hx
    obtain ⟨⟨i,g⟩, hg, huniq⟩ := hpart x hx
    refine ⟨g, mem_iUnion.mpr ⟨i, hg⟩, fun g' hg' => ?_⟩
    obtain ⟨j,hj'⟩ := mem_iUnion.mp hg'
    exact congrArg Prod.snd (huniq (j,g') hj')

end KushkuleyBalanov
