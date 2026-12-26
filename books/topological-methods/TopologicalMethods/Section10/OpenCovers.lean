module

public import TopComb.ConnectedMaps.HomotopyGroups
public import TopComb.HomotopyLemmas.Paracompact
public import TopComb.Index.Conn
public import TopComb.OpenCovers.Connectivity

/-!
# Section 10: the connectivity version of the nerve theorem for open covers

A. Björner, *Topological methods*, p. 1850, the remark on Theorem 10.7 and W.-T. Wu, *On a theorem
of Leray* (1962). The remark says that there is a similar `k`-connectivity version of Theorem 10.7
and does not state it. The theorems here are the counterparts of Theorem 10.6 (ii) and of the remark
on the homotopy groups for open covers of triangulable spaces. The family of open sets may be
infinite, and it need not be locally finite.
-/

public section

open Set TopologicalSpace AbstractSimplicialComplex TopComb TopComb.ConnectedMaps

universe u v

namespace TopologicalMethods

/-- **The connectivity version of Theorem 10.7 for open sets** (p. 1850): let a triangulable space
`X` be the union of a family of nonempty open subsets such that every nonempty intersection of `t`
of them is `(k - t + 1)`-connected. Then `X` is `k`-connected if and only if the nerve of the family
is `k`-connected. -/
theorem section_10_open_covers_connectivity {X : Type u} [TopologicalSpace X] {V : Type*}
    (Δ : AbstractSimplicialComplex V) (e : X ≃ₜ Δ.Realization) {I : Type v} (A : I → Set X)
    (hne : ∀ i, (A i).Nonempty) (hopen : ∀ i, IsOpen (A i)) (hcover : ⋃ i, A i = univ) {k : ℤ}
    (hconn : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ConnGE ↥(⋂ i ∈ J, A i) (k - J.card + 1)) :
    ConnGE X k ↔ ConnGE (nerve A hne).Realization k := by
  have := HomotopyLemmas.paracompactSpace_realization Δ
  have : ParacompactSpace X := e.isClosedEmbedding.paracompactSpace
  have : T2Space X := e.isEmbedding.t2Space
  refine forall₂_congr fun m hm => OpenCovers.isConnBelow_iff_nerve hne hopen hcover
    (fun J hJ hJ' => ?_) le_rfl
  rcases le_or_gt J.card (m + 1) with hle | hlt
  · exact hconn J hJ hJ' _ (by push_cast [Nat.cast_sub hle]; omega)
  · rw [show m + 1 - J.card = 0 by omega, isConnBelow_zero]
    exact hJ'.to_subtype

/-- **The homotopy groups in the connectivity version of Theorem 10.7 for open sets** (p. 1850): let
a triangulable space `X` be the union of a family of nonempty open subsets such that every nonempty
intersection of finitely many of them is `k`-connected; it is enough that every nonempty
intersection of `t` of them is `(k - t + 1)`-connected. Then there is a map from `X` to the nerve of
the family that induces isomorphisms of the homotopy groups `π_j` for `j ≤ k`, at all base
points. -/
theorem section_10_open_covers_homotopy_groups {X : Type u} [TopologicalSpace X] {V : Type*}
    (Δ : AbstractSimplicialComplex V) (e : X ≃ₜ Δ.Realization) {I : Type v} (A : I → Set X)
    (hne : ∀ i, (A i).Nonempty) (hopen : ∀ i, IsOpen (A i)) (hcover : ⋃ i, A i = univ) {k : ℕ}
    (hconn : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ConnGE ↥(⋂ i ∈ J, A i) (k - J.card + 1)) :
    ∃ f : C(X, (nerve A hne).Realization), ∀ x,
      (∀ j ≤ k, Function.Bijective (HomotopyGroup.map (N := Fin j) f (rfl : f x = f x))) ∧
      ∀ j, j + 1 ≤ k → ∃ φ : HomotopyGroup (Fin (j + 1)) X x ≃*
        HomotopyGroup (Fin (j + 1)) (nerve A hne).Realization (f x),
          ⇑φ = HomotopyGroup.map f rfl := by
  have := HomotopyLemmas.paracompactSpace_realization Δ
  have : ParacompactSpace X := e.isClosedEmbedding.paracompactSpace
  have : T2Space X := e.isEmbedding.t2Space
  obtain ⟨f, hf⟩ := OpenCovers.exists_isNConnected_nerve hne hopen hcover (d := k + 1)
    fun J hJ hJ' => by
      rcases le_or_gt J.card (k + 1 + 1) with hle | hlt
      · exact hconn J hJ hJ' _ (by push_cast [Nat.cast_sub hle]; omega)
      · rw [show k + 1 + 1 - J.card = 0 by omega, isConnBelow_zero]
        exact hJ'.to_subtype
  exact ⟨f, fun x => ⟨fun j hj => bijective_map_of_isNConnected hf (by omega) x,
    fun j hj => ⟨homotopyGroupMulEquiv hf (by omega) x, rfl⟩⟩⟩

end TopologicalMethods
