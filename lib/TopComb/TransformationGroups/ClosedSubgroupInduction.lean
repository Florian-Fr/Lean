module

public import TopComb.TransformationGroups.SliceTheorem
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# Induction over closed subgroups of a compact Lie group

The proofs of Lemma II.6.1 and Theorem II.7.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), argue "by double induction over the dimension and
number of components" of a compact Lie group `G`: the statement is assumed for every proper closed
subgroup, in practice for the isotropy group `G_x` of a non-fixed point acting on a slice at `x`.
This file provides that induction for PaperLib's property
`TopologicalGroup.IsFiniteDimRealLieGroup`, together with the slice theorem in that form.

* `isFiniteDimRealLieGroup_subgroup_of_isClosed`: closed subgroups of compact Lie groups are Lie
  groups;
* `wellFounded_isClosed_lt`: the descending chain condition on closed subgroups. A faithful
  orthogonal representation `G → O(N)` (Corollary 0.4.5) turns closed subgroups into real algebraic
  subsets of `ℝ^{N²}` (Chevalley's theorem, vendored from PaperLib), so a strictly descending
  chain of closed subgroups gives a strictly ascending chain of vanishing ideals in the Noetherian
  ring `ℝ[x₁, …, x_{N²}]`. This replaces the book's induction on dimension and number of
  components;
* `closedSubgroup_induction`: induction over the closed subgroups of a fixed compact Lie group;
* `compactLieGroup_induction`: induction over compact Lie groups in a fixed universe, where the
  step for `K` may use the statement for every proper closed subgroup `L` of `K`, as a group `↥L`
  in its own right. The measure is the ordinal rank of `⊤` among the closed subgroups;
* `exists_isSlice_of_isFiniteDimRealLieGroup`, `exists_isTube_of_isFiniteDimRealLieGroup`: the
  slice theorem (Theorem II.5.4) for `IsFiniteDimRealLieGroup`, and
  `exists_isSlice_of_isClosed_subgroup` for a closed subgroup acting by restriction;
* `isFiniteDimRealLieGroup_stabilizer`, `compactSpace_stabilizer`: the isotropy groups are
  compact Lie groups; `map_subtype_stabilizer` compares the isotropy group of `x` in a subgroup
  `H` with `G_x` (Mathlib's `MulAction.stabilizer_subgroupOf` and
  `SubMulAction.stabilizer_of_subMul` give the other comparisons).
-/

@[expose] public section

open Set Topology MulAction Manifold

open scoped ContDiff

namespace TopComb

universe u

section Subgroups

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Closed subgroups of compact Lie groups are Lie groups**: a closed subgroup `H` of a compact
group `G` with `IsFiniteDimRealLieGroup G` satisfies `IsFiniteDimRealLieGroup H`. It has no small
subgroups and is compact, so it is a closed subgroup of some `O(n)` (Corollary 0.4.5 and
Theorem 0.5.1 of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem isFiniteDimRealLieGroup_subgroup_of_isClosed
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : TopologicalGroup.IsFiniteDimRealLieGroup H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact isFiniteDimRealLieGroup_iff_exists_orthogonal.mpr
    (hasNoSmallSubgroups_iff_exists_orthogonal.mp (hG.hasNoSmallSubgroups.subgroup H))

/-- **Descending chain condition on closed subgroups**: for a compact Lie group `G`, the relation
"`H` is a closed subgroup strictly contained in `K`" on the subgroups of `G` is well-founded. -/
theorem wellFounded_isClosed_lt (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    WellFounded fun H K : Subgroup G => IsClosed (H : Set G) ∧ H < K := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨N, φ, hφ, hinj⟩ := exists_orthogonalHom_injective hG.hasNoSmallSubgroups
  let c : Matrix.orthogonalGroup (Fin N) ℝ → (Fin (N * N) → ℝ) :=
    RealAlgebraic.matrixRealCoords N ∘ Subtype.val
  let V : Subgroup G → Set (Fin (N * N) → ℝ) := fun H => c '' (H.map φ : Set _)
  let I : Subgroup G → Ideal (MvPolynomial (Fin (N * N)) ℝ) := fun H =>
    MvPolynomial.vanishingIdeal ℝ (V H)
  refine Subrelation.wf (r := InvImage (· > ·) I) ?_ (InvImage.wf I wellFounded_gt)
  rintro H K ⟨hH, hlt⟩
  have hV : V H ⊆ V K := image_mono (Subgroup.map_mono hlt.le)
  refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono hV) fun heq => hlt.not_ge ?_
  have hcl : IsClosed (H.map φ : Set (Matrix.orthogonalGroup (Fin N) ℝ)) := by
    rw [Subgroup.coe_map]
    exact (hH.isCompact.image hφ).isClosed
  have halg := PaperLib.RealAlgebraic.isAlgebraicSet_of_isClosed_subgroup_orthogonal _ hcl
  have hKH : V K ⊆ V H := by
    calc V K ⊆ MvPolynomial.zariskiClosure ℝ (V K) := MvPolynomial.subset_zariskiClosure _
      _ = MvPolynomial.zeroLocus ℝ (I K) := MvPolynomial.zariskiClosure_def ℝ _
      _ = MvPolynomial.zeroLocus ℝ (I H) := by rw [heq]
      _ = V H := (MvPolynomial.zariskiClosure_def ℝ _).symm.trans halg.zariskiClosure_eq
  intro g hg
  obtain ⟨_, ⟨g', hg', rfl⟩, hgg'⟩ := hKH ⟨φ g, ⟨g, hg, rfl⟩, rfl⟩
  have : g' = g :=
    hinj (Subtype.val_injective (RealAlgebraic.matrixRealCoords_injective N hgg'))
  exact this ▸ hg'

/-- **Induction over closed subgroups** of a compact Lie group `G`: a property `P` of subgroups
holds for every closed subgroup if it holds for each closed `H` once it holds for every closed
`K < H`. -/
theorem closedSubgroup_induction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {P : Subgroup G → Prop}
    (step : ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ K : Subgroup G, IsClosed (K : Set G) → K < H → P K) → P H)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) : P H := by
  refine (wellFounded_isClosed_lt hG).induction (C := fun H => IsClosed (H : Set G) → P H) H
    (fun H ih hH => step H hH fun K hK hKH => ih K ⟨hK, hKH⟩ hK) hH

end Subgroups

/-! ### Induction over compact Lie groups -/

section Rank

/-- Ranks of accessible elements are compared along a map that sends `r` to `s`. -/
private theorem acc_rank_le {α β : Type u} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → s (f a) (f b)) {a : α} (ha : Acc r a) {b : β} (hb : Acc s b)
    (hab : f a = b) : ha.rank ≤ hb.rank := by
  subst hab
  induction ha with
  | intro a h ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun c => ?_
    rw [Order.succ_le_iff]
    exact (ih c c.2 (hb.inv (hf _ _ c.2))).trans_lt (hb.rank_lt_of_rel (hf _ _ c.2))

variable {K : Type u} [Group K] [TopologicalSpace K] [CompactSpace K]

/-- The rank of `⊤` for the descending chain condition on closed subgroups. -/
private noncomputable def closedSubgroupRank (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) :
    Ordinal.{u} :=
  ((wellFounded_isClosed_lt hK).apply ⊤).rank

private theorem closedSubgroupRank_lt (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (L : Subgroup K) (hL : IsClosed (L : Set K)) (hne : L ≠ ⊤) :
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
    closedSubgroupRank (isFiniteDimRealLieGroup_subgroup_of_isClosed hK L hL) <
      closedSubgroupRank hK := by
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  have hwf := wellFounded_isClosed_lt hK
  have hf : ∀ M M' : Subgroup L, IsClosed (M : Set L) ∧ M < M' →
      IsClosed ((M.map L.subtype : Subgroup K) : Set K) ∧
        M.map L.subtype < M'.map L.subtype := by
    rintro M M' ⟨hM, hMM'⟩
    refine ⟨?_, (Subgroup.map_lt_map_iff_of_injective L.subtype_injective).mpr hMM'⟩
    rw [Subgroup.coe_map]
    exact hL.isClosedEmbedding_subtypeVal.isClosedMap _ hM
  have htop : (⊤ : Subgroup L).map L.subtype = L := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact (acc_rank_le _ hf _ (hwf.apply L) htop).trans_lt
    (Acc.rank_lt_of_rel (hwf.apply ⊤) ⟨hL, lt_top_iff_ne_top.mpr hne⟩)

end Rank

/-- **Induction over compact Lie groups**: a property `P` of topological groups in a universe
`u` holds for every compact Lie group if, for each compact Lie group `K`, it holds for `K` once it
holds for every proper closed subgroup `L` of `K` (as the group `↥L`). This is the induction of
the proofs of Lemma II.6.1 and Theorem II.7.1 of Bredon, *Introduction to Compact Transformation
Groups*, applied to the isotropy group `K_x` of a non-fixed point acting on a slice at `x`. -/
theorem compactLieGroup_induction {P : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop}
    (step : ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
      [CompactSpace K], TopologicalGroup.IsFiniteDimRealLieGroup K →
        (∀ L : Subgroup K, IsClosed (L : Set K) → L ≠ ⊤ → P L) → P K)
    (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : P G := by
  suffices h : ∀ (o : Ordinal.{u}) (K : Type u) [Group K] [TopologicalSpace K] [CompactSpace K]
      (hK : TopologicalGroup.IsFiniteDimRealLieGroup K), closedSubgroupRank hK = o → P K from
    h _ G hG rfl
  intro o
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro K _ _ _ hK ho
    have := hK.isTopologicalGroup
    have := hK.t2Space
    refine step K hK fun L hL hne => ?_
    let _ : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
    exact ih _ ((closedSubgroupRank_lt hK L hL hne).trans_eq ho) L _ rfl

/-! ### The slice theorem for `IsFiniteDimRealLieGroup` -/

section Slice

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The slice theorem for `IsFiniteDimRealLieGroup`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.5.4 (p. 86)). For a compact Lie group `G` (PaperLib's
`IsFiniteDimRealLieGroup`) acting on a completely regular Hausdorff space `X`, there is a slice at
every point. -/
theorem exists_isSlice_of_isFiniteDimRealLieGroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompletelyRegularSpace X] [T2Space X]
    (x : X) : ∃ S : Set X, IsSlice G x S := by
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  exact exists_isSlice_of_lieGroup (𝓡 d) x

/-- **Tubes for `IsFiniteDimRealLieGroup`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem II.5.4 (p. 86)). For a compact Lie group `G` (PaperLib's
`IsFiniteDimRealLieGroup`) acting on a completely regular Hausdorff space `X`, there is a tube
`G ×_{G_x} T → X`, `[g, t] ↦ g t`, about every orbit `G(x)`. -/
theorem exists_isTube_of_isFiniteDimRealLieGroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompletelyRegularSpace X] [T2Space X]
    (x : X) :
    ∃ T : SubMulAction (stabilizer G x) X, IsTube (TwistedProduct.twistedSMul T) (orbit G x) := by
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  exact exists_isTube_of_lieGroup (𝓡 d) x

/-- **Slices for a closed subgroup**: a closed subgroup `H` of a compact Lie group `G`, acting by
restriction on a completely regular Hausdorff `G`-space `X`, has a slice at every point. -/
theorem exists_isSlice_of_isClosed_subgroup (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompletelyRegularSpace X] [T2Space X] (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) :
    ∃ S : Set X, IsSlice H x S :=
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exists_isSlice_of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH) x

omit [CompactSpace G] in
/-- The isotropy groups of a continuous action on a `T₁` space are closed. -/
theorem isClosed_stabilizer_of_continuousSMul [T1Space X] (x : X) :
    IsClosed (stabilizer G x : Set G) :=
  TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const)

/-- The isotropy groups of a continuous action of a compact group on a `T₁` space are compact. -/
theorem compactSpace_stabilizer [T1Space X] (x : X) : CompactSpace (stabilizer G x) :=
  isCompact_iff_compactSpace.mp (isClosed_stabilizer_of_continuousSMul x).isCompact

/-- **Isotropy groups are compact Lie groups**: for a compact Lie group `G` acting continuously on
a `T₁` space, every isotropy group `G_x` is `IsFiniteDimRealLieGroup`. -/
theorem isFiniteDimRealLieGroup_stabilizer (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [T1Space X] (x : X) : TopologicalGroup.IsFiniteDimRealLieGroup (stabilizer G x) :=
  isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ (isClosed_stabilizer_of_continuousSMul x)

end Slice

/-! ### Isotropy groups in a subgroup -/

section Stabilizer

variable {G X : Type*} [Group G] [MulAction G X]

/-- The isotropy group `G_x` is proper exactly when `x` is not a fixed point. -/
theorem stabilizer_ne_top_iff {x : X} : stabilizer G x ≠ ⊤ ↔ ∃ g : G, g • x ≠ x := by
  simp only [Ne, Subgroup.eq_top_iff', mem_stabilizer_iff, not_forall]

/-- The isotropy group of `x` in a subgroup `H` of `G`, as a subgroup of `G`, is `H ∩ G_x`. -/
theorem map_subtype_stabilizer (H : Subgroup G) (x : X) :
    (stabilizer H x).map H.subtype = H ⊓ stabilizer G x := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h.2, hh⟩
  · rintro ⟨hg, hgx⟩
    exact ⟨⟨g, hg⟩, hgx, rfl⟩

end Stabilizer

end TopComb
