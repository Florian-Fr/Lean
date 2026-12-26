module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TopComb.Connectivity.CompactSubsets
public import TopComb.Connectivity.Join
public import TopComb.Nerve.MappingCylinder

/-!
# Connectivity of joins of infinite simplicial complexes

`isConnBelow_join_of_infinite`: if the space of a simplicial complex `K` is `(a - 1)`-connected and
the space of a simplicial complex `L` is `(b - 1)`-connected, then the space of the join `K * L` is
`(a + b)`-connected. The complexes may be infinite; for finite complexes this is
`TopComb.isConnBelow_join`. The two proofs differ in the simple connectivity of the join
(`isConnBelow_two_join_of_nonempty`), which is reduced to a finite complex `L`, since a compact
subset of the space of `K * L` lies in the space of `K * R` for a finite subcomplex `R` of `L`.
-/

@[expose] public section

noncomputable section

open TauCeti TopologicalSpace AbstractSimplicialComplex

namespace TopComb.SimplicialTopology

variable {α β : Type} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- If the space of `K` is path-connected and `L` is nonempty, the space of `K * L` is simply
connected. -/
theorem isConnBelow_two_join_of_nonempty [Nonempty β] (hK : IsConnBelow 1 K.Realization) :
    IsConnBelow 2 (K.join L).Realization := by
  classical
  obtain ⟨b⟩ := ‹Nonempty β›
  have : Nonempty (K.join L).Realization := ⟨(K.join L).vertex (.inr b)⟩
  refine isConnBelow_of_isCompact_subset fun s hs => ?_
  obtain ⟨F, hF⟩ := exists_finset_support_subset_of_isCompact hs
  let F' : Finset β := insert b F.toRight
  let R : PreAbstractSimplicialComplex β := Nerve.fullSub L.toPreAbstractSimplicialComplex F'
  have hR {t : Finset β} : t ∈ R ↔ t ∈ L ∧ t ⊆ F' := by
    rw [Nerve.mem_fullSub, Finset.coe_subset]
    rfl
  have hRL : R ≤ L.toPreAbstractSimplicialComplex := fun t ht => (hR.1 ht).1
  have hfin : Finite {x : β // ({x} : Finset β) ∈ R} :=
    Set.Finite.to_subtype (s := {x : β | ({x} : Finset β) ∈ R}) (F'.finite_toSet.subset fun _ hx =>
      Finset.singleton_subset_iff.1 (hR.1 hx).2)
  have hne : Nonempty {x : β // ({x} : Finset β) ∈ R} :=
    ⟨⟨b, hR.2 ⟨L.singleton_mem b, Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)⟩⟩⟩
  refine ⟨poly (K.join L) (K.toPreAbstractSimplicialComplex.join R), fun x hx => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := AbstractSimplicialComplex.mem_join_iff.1 ((K.join L).support_mem x)
    refine (mem_poly _).2 (PreAbstractSimplicialComplex.mem_join_iff.2 ⟨h1, h2,
      h3.imp_right fun h =>
      hR.2 ⟨h, fun y hy => Finset.mem_insert_of_mem
        (Finset.mem_toRight.2 (hF x hx (Finset.mem_toRight.1 hy)))⟩⟩)
  · have hJ := isConnBelow_two_join_of_left (L := PreCx.toCx R) hK
    let f := Function.Embedding.sumMap (Function.Embedding.refl α)
      (Function.Embedding.subtype fun x : β => ({x} : Finset β) ∈ R)
    have hmap : (K.join (PreCx.toCx R)).toPreAbstractSimplicialComplex.map f =
        K.toPreAbstractSimplicialComplex.join R := by
      rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
      rw [show (⇑f : _ → α ⊕ β) = Sum.map id Subtype.val from rfl,
        PreAbstractSimplicialComplex.map_join]
      rw [show (Subtype.val : {x : β // ({x} : Finset β) ∈ R} → β) =
        ⇑(Function.Embedding.subtype _) from rfl, PreCx.toCx_map]
      congr 1
      exact SetLike.ext fun t => by simp
    have hPQ : K.toPreAbstractSimplicialComplex.join R ≤
        (K.join L).toPreAbstractSimplicialComplex := by
      rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
      exact PreAbstractSimplicialComplex.join_mono le_rfl hRL
    exact (IsConnBelow.homeomorph_iff (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (K.join (PreCx.toCx R)).toPreAbstractSimplicialComplex f hmap rfl hPQ) _).1 hJ

/-- **Connectivity of joins.** If `|K|` is `IsConnBelow a` and `|L|` is `IsConnBelow b`, then
`|K * L|` is `IsConnBelow (a + b + 1)`. No finiteness is assumed. -/
theorem isConnBelow_join_of_infinite {a b : ℕ} (hK : IsConnBelow a K.Realization)
    (hL : IsConnBelow b L.Realization) : IsConnBelow (a + b + 1) (K.join L).Realization := by
  have := nonempty_of_isConnBelow hK
  have := nonempty_of_isConnBelow hL
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · rw [hab]
    exact isConnBelow_one_join
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder β := IsWellOrder.linearOrder WellOrderingRel
  have : SimplyConnectedSpace (K.join L).Realization := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · exact ((IsConnBelow.homeomorph_iff (joinCommHomeomorph K L) 2).2
        (isConnBelow_two_join_of_nonempty (hL.mono (by omega)))).simplyConnectedSpace
    · exact (isConnBelow_two_join_of_nonempty (hK.mono (by omega))).simplyConnectedSpace
  obtain ⟨n, hn⟩ : ∃ n, a + b + 1 = n + 2 := ⟨a + b - 1, by omega⟩
  rw [hn]
  refine isConnBelow_add_two_of_homology fun j hj₂ hj => ?_
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact isZero_homology_join hK hL (by omega)

end TopComb.SimplicialTopology
