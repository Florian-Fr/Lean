module

public import TopComb.SelectionStructures.Expansion
public import TopComb.CohenMacaulay.Basic
public import TopComb.ConnectedMaps.Gluing
public import TopComb.Connectivity.NerveConn

/-!
# Selection structures from the connectivity of links

A complex `K` is called *link-connected up to `d`* (`IsLinkConnected d K`) if for every face `σ`
with at most `d` vertices, including `σ = ∅`, the link of `σ` is `(d - 1 - |σ|)`-connected. A pure
nonempty complex of dimension `d` has this property if and only if it is homotopy Cohen–Macaulay.

* `IsLinkConnected.of_deletion_link`: if the deletion of a vertex `v` is link-connected up to `d`
  and its link is link-connected up to `d - 1`, then `K` is link-connected up to `d`.
* `IsLinkConnected.of_isCone`: a cone is link-connected up to `d` if its base is link-connected up
  to `d - 1`.
* `IsLinkConnected.exists_card_eq`: every face with at most `d + 1` vertices is contained in a face
  with `d + 1` vertices.
* `isLinkConnected_parallelExpansion`: **all parallel expansions of a link-connected complex are
  link-connected.** In particular they are `(d - 1)`-connected.
* `isSelectionStructure_of_isLinkConnected`: **if the complexes `K[U]` for `U ∈ L` are
  link-connected up to `d`, then the `d`-skeleton of `K` and `L` form a `d`-admissible selection
  structure.**
* `isSelectionStructure_of_isHomotopyCohenMacaulay`: the criterion for pure homotopy Cohen–Macaulay
  complexes.

In the proof the parallel vertices are added one at a time. The vertex `(w, i)` adds a cone over its
link, and this link is equal to the link of any other vertex `(w, j)`. This is the argument of
P. Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832, Lemma 3, where
the complexes are vertex-decomposable.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopologicalSpace TopComb.NerveConn

namespace TopComb.SelectionStructures

section Links

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V} {d m : ℕ}
  {σ : Finset V} {v : V}

/-- The complex `K` is *link-connected up to `d`*: for every face `σ` with at most `d` vertices,
including the empty face, the link of `σ` is `(d - 1 - |σ|)`-connected. For `σ = ∅` this says that
`K` is `(d - 1)`-connected, and for `|σ| = d` it says that the link is not empty. -/
def IsLinkConnected (d : ℕ) (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ σ ∈ augFaces K, σ.card ≤ d → IsConnBelow (d - σ.card) (Nerve.Poly (link K σ))

omit [DecidableEq V] in
theorem exists_mem_of_isConnBelow (h : IsConnBelow m (Nerve.Poly K)) : ∃ σ, σ ∈ K := by
  obtain ⟨x⟩ := (isConnBelow_zero _).1 (h.mono (Nat.zero_le m))
  exact ⟨_, x.2⟩

/-- **Attaching a cone.** Let `K` be the union of `A` and a cone `B`. If `A` is `m`-connected and
`A ⊓ B` is `(m - 1)`-connected, then `K` is `m`-connected. -/
theorem isConnBelow_sup_of_isCone {A B : PreAbstractSimplicialComplex V}
    (hA : IsConnBelow (m + 1) (Nerve.Poly A)) (hB : B.IsCone v)
    (hAB : IsConnBelow m (Nerve.Poly (A ⊓ B))) : IsConnBelow (m + 1) (Nerve.Poly (A ⊔ B)) :=
  ConnectedMaps.isConnBelow_poly_sup ⊤ hA
    (isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top B) hB _) hAB

/-- **Adding a vertex.** Let `v` be a vertex of `K`. If the deletion of `v` is `m`-connected and the
link of `v` is `(m - 1)`-connected, then `K` is `m`-connected. -/
theorem isConnBelow_of_deletion_link (hv : {v} ∈ K)
    (hdel : IsConnBelow (m + 1) (Nerve.Poly (deletion K {v})))
    (hlink : IsConnBelow m (Nerve.Poly (link K {v}))) : IsConnBelow (m + 1) (Nerve.Poly K) := by
  have h := isConnBelow_sup_of_isCone hdel (isCone_closedStar hv (mem_singleton_self v))
    (by rwa [inf_comm, closedStar_inf_deletion_singleton])
  rwa [sup_comm, closedStar_sup_deletion] at h

theorem IsLinkConnected.isConnBelow (h : IsLinkConnected d K) :
    IsConnBelow d (Nerve.Poly K) := by
  have := h ∅ empty_mem_augFaces (Nat.zero_le d)
  rwa [link_empty, card_empty, Nat.sub_zero] at this

theorem isLinkConnected_zero_iff : IsLinkConnected 0 K ↔ ∃ σ, σ ∈ K := by
  refine ⟨fun h => exists_mem_of_isConnBelow h.isConnBelow, fun ⟨σ, hσ⟩ τ _ hτ => ?_⟩
  rw [card_eq_zero.1 (Nat.le_zero.1 hτ), link_empty, card_empty, isConnBelow_zero]
  exact nonempty_poly_of_mem hσ

/-- The link of a vertex loses one degree. -/
theorem IsLinkConnected.link_singleton (h : IsLinkConnected (d + 1) K) (hv : {v} ∈ K) :
    IsLinkConnected d (link K {v}) := by
  intro σ hσ hd
  rw [mem_augFaces_link (.inr hv)] at hσ
  rw [link_link hσ.1.symm, union_comm]
  have := h _ hσ.2 (by rw [card_union_of_disjoint hσ.1, card_singleton]; omega)
  rwa [card_union_of_disjoint hσ.1, card_singleton, Nat.add_sub_add_right] at this

/-- **Deletion and link of a vertex.** If the deletion of `v` is link-connected up to `d` and the
link of `v` is link-connected up to `d - 1`, then `K` is link-connected up to `d`. -/
theorem IsLinkConnected.of_deletion_link (hdel : IsLinkConnected d (deletion K {v}))
    (hlink : {v} ∈ K → ∀ e, d = e + 1 → IsLinkConnected e (link K {v})) : IsLinkConnected d K := by
  intro σ hσ hd
  by_cases hvσ : v ∈ σ
  · have hσK := (mem_augFaces_of_nonempty ⟨v, hvσ⟩).1 hσ
    have hpos := card_pos.2 ⟨v, hvσ⟩
    have hv := singleton_mem_of_mem hσK hvσ
    have := hlink hv (d - 1) (by omega) (σ.erase v) ?_ (by rw [card_erase_of_mem hvσ]; omega)
    · rw [link_link_singleton_erase hvσ, card_erase_of_mem hvσ] at this
      rwa [show d - 1 - (σ.card - 1) = d - σ.card by omega] at this
    · rw [mem_augFaces_link (.inr hv), union_singleton, insert_erase hvσ]
      exact ⟨disjoint_singleton_right.2 (notMem_erase v σ), hσ⟩
  · have hσ' : σ ∈ augFaces (deletion K {v}) :=
      hσ.imp_right fun h => mem_deletion.2 ⟨h, fun h' => hvσ (singleton_subset_iff.1 h')⟩
    have hdl : deletion (link K σ) {v} = link (deletion K {v}) σ := by
      refine SetLike.ext fun τ => ?_
      rw [mem_deletion, mem_link_nonempty, mem_link_nonempty, mem_deletion, singleton_subset_iff,
        singleton_subset_iff, mem_union]
      tauto
    have h₁ := hdel σ hσ' hd
    rw [← hdl] at h₁
    by_cases hv : {v} ∈ link K σ
    · rcases Nat.eq_zero_or_pos (d - σ.card) with h₀ | h₀
      · rw [h₀, isConnBelow_zero]
        exact nonempty_poly_of_mem hv
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 h₀
      rw [hm] at h₁ ⊢
      refine isConnBelow_of_deletion_link hv h₁ ?_
      obtain ⟨-, hdis, hvσK⟩ := mem_link_nonempty.1 hv
      have hvK := (mem_link.1 hv).1
      have := hlink hvK (d - 1) (by omega) σ
        ((mem_augFaces_link (.inr hvK)).2 ⟨hdis.symm, .inr (by rwa [union_comm])⟩) (by omega)
      rwa [link_link hdis, union_comm, ← link_link hdis.symm,
        show d - 1 - σ.card = m by omega] at this
    · rwa [deletion_singleton_eq_of_forall_notMem fun τ hτ hvτ =>
        hv (singleton_mem_of_mem hτ hvτ)] at h₁

/-- **Cones.** A cone with apex `v` is link-connected up to `d + 1` if the link of `v` is
link-connected up to `d`. -/
theorem IsLinkConnected.of_isCone (hK : K.IsCone v) (h : IsLinkConnected d (link K {v})) :
    IsLinkConnected (d + 1) K := by
  intro σ hσ hd
  by_cases hvσ : v ∈ σ
  · have hσK := (mem_augFaces_of_nonempty ⟨v, hvσ⟩).1 hσ
    have hpos := card_pos.2 ⟨v, hvσ⟩
    have := h (σ.erase v) ?_ (by rw [card_erase_of_mem hvσ]; omega)
    · rw [link_link_singleton_erase hvσ, card_erase_of_mem hvσ] at this
      rwa [show d - (σ.card - 1) = d + 1 - σ.card by omega] at this
    · rw [mem_augFaces_link (.inr hK.apex_mem), union_singleton, insert_erase hvσ]
      exact ⟨disjoint_singleton_right.2 (notMem_erase v σ), hσ⟩
  · refine isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) (v := v)
      ⟨mem_link_nonempty.2 ⟨singleton_nonempty v, disjoint_singleton_left.2 hvσ, ?_⟩,
        fun τ hτ => mem_link_nonempty.2 ⟨insert_nonempty _ _, ?_, ?_⟩⟩ _
    · rcases hσ with rfl | hσ
      · rw [union_empty]
        exact hK.apex_mem
      · exact hK.insert_mem hσ
    · exact disjoint_insert_left.2 ⟨hvσ, (mem_link_nonempty.1 hτ).2.1⟩
    · rw [insert_union]
      exact hK.insert_mem (mem_link_nonempty.1 hτ).2.2

/-- The property depends only on the faces with at most `d + 1` vertices. -/
theorem isLinkConnected_congr (h : ∀ σ : Finset V, σ.card ≤ d + 1 → (σ ∈ K ↔ σ ∈ L)) :
    IsLinkConnected d K ↔ IsLinkConnected d L := by
  refine forall_congr' fun σ => ⟨fun hK hσ hd => ?_, fun hL hσ hd => ?_⟩
  · refine (isConnBelow_poly_congr fun τ hτ => ?_).1
      (hK (hσ.imp_right (h σ (by omega)).2) hd)
    rw [mem_link_nonempty, mem_link_nonempty]
    refine and_congr_right fun _ => and_congr_right fun hdis => h _ ?_
    rw [card_union_of_disjoint hdis]
    omega
  · refine (isConnBelow_poly_congr fun τ hτ => ?_).2
      (hL (hσ.imp_right (h σ (by omega)).1) hd)
    rw [mem_link_nonempty, mem_link_nonempty]
    refine and_congr_right fun _ => and_congr_right fun hdis => h _ ?_
    rw [card_union_of_disjoint hdis]
    omega

theorem isLinkConnected_skeleton_iff : IsLinkConnected d (K.skeleton d) ↔ IsLinkConnected d K :=
  isLinkConnected_congr fun _ hσ => by rw [mem_skeleton, and_iff_left hσ]

theorem isLinkConnected_map_iff {V' : Type*} [DecidableEq V'] {f : V → V'}
    (hf : Function.Injective f) : IsLinkConnected d (K.map f) ↔ IsLinkConnected d K := by
  have key : ∀ (m : ℕ) (σ : Finset V), IsConnBelow m (Nerve.Poly (link K σ)) ↔
      IsConnBelow m (Nerve.Poly (link (K.map f) (σ.image f))) := fun m σ => by
    rw [← map_link f hf]
    exact IsConnBelow.homeomorph_iff (Nerve.relabelHomeomorph (link K σ) ⟨f, hf⟩) m
  constructor
  · intro h σ hσ hd
    rw [key]
    have := h (σ.image f) (mem_augFaces_map_iff.2 ⟨σ, hσ, rfl⟩)
    rw [card_image_of_injective _ hf] at this
    exact this hd
  · intro h σ hσ hd
    obtain ⟨σ, hσ', rfl⟩ := mem_augFaces_map_iff.1 hσ
    rw [card_image_of_injective _ hf] at hd ⊢
    exact (key _ _).1 (h σ hσ' hd)

/-- Pure homotopy Cohen–Macaulay complexes of dimension `d` are link-connected up to `d`. -/
theorem isLinkConnected_iff_isHomotopyCohenMacaulay (hK : K.IsPure d) (hne : K ≠ ⊥) :
    IsLinkConnected d K ↔ IsHomotopyCohenMacaulay K :=
  (isHomotopyCohenMacaulay_iff_of_isPure hK hne).symm

/-- **Completion.** In a complex that is link-connected up to `d` every face with at most `d + 1`
vertices, including the empty face, is contained in a face with `d + 1` vertices. -/
theorem IsLinkConnected.exists_card_eq (h : IsLinkConnected d K) (hσ : σ ∈ augFaces K)
    (hd : σ.card ≤ d + 1) : ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = d + 1 := by
  induction hn : d + 1 - σ.card generalizing σ with
  | zero =>
    have hσd : σ.card = d + 1 := by omega
    exact ⟨σ, (mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 hσ, Subset.rfl, hσd⟩
  | succ n ih =>
    obtain ⟨ρ, hρ⟩ := exists_mem_of_isConnBelow (h σ hσ (by omega))
    obtain ⟨v, hv⟩ := ((link K σ).isRelLowerSet_faces hρ).1
    obtain ⟨-, hdis, hvσ⟩ := mem_link_nonempty.1 (singleton_mem_of_mem hρ hv)
    rw [singleton_union] at hvσ
    have hcard := card_insert_of_notMem (disjoint_singleton_left.1 hdis)
    obtain ⟨τ, hτ, hστ, hτd⟩ := ih (.inr hvσ) (by omega) (by omega)
    exact ⟨τ, hτ, (subset_insert v σ).trans hστ, hτd⟩

end Links

/-! ### Parallel expansions and selection structures -/

variable {W : Type*} [DecidableEq W] {K : PreAbstractSimplicialComplex W} {d : ℕ}

/-- **Parallel expansions of link-connected complexes.** Let `U` be the set of all `w` with
`D w ≠ ∅`. If `K[U]` is link-connected up to `d`, then the parallel expansion of `K` by the sets
`D w` is link-connected up to `d`. This is the version of Lemma 3 of arXiv:2606.16832 for
link-connected complexes. -/
theorem isLinkConnected_parallelExpansion [Finite W] {U : Finset W} {D : W → Finset ℕ}
    (hU : ∀ w, (D w).Nonempty ↔ w ∈ U) (h : IsLinkConnected d (inducedComplex K U)) :
    IsLinkConnected d (parallelExpansion K D) := by
  refine parallelExpansion_induction (p := fun D => IsLinkConnected d (parallelExpansion K D))
    (fun D hU hD => ?_) (fun D w i j hU hi hj hij ih => ?_) D hU
  · obtain ⟨f, hf, he⟩ := parallelExpansion_eq_map (K := K) hU hD
    rw [he, isLinkConnected_map_iff hf]
    exact h
  · refine .of_deletion_link (v := (w, i)) (by rwa [deletion_parallelExpansion]) fun hw e he => ?_
    subst he
    rw [← link_parallelExpansion_update hi hj hij]
    refine ih.link_singleton (singleton_mem_parallelExpansion.2
      ⟨(singleton_mem_parallelExpansion.1 hw).1, ?_⟩)
    rw [Function.update_self]
    exact mem_erase.2 ⟨hij.symm, hj⟩

variable [Fintype W] {L : Set (Finset W)}

/-- **Selection structures from links.** Let `L` be a nonempty upward closed family of subsets of
`W`. If for every `U ∈ L` and every face `σ` of `K[U]` with at most `d` vertices, including the
empty face, the link of `σ` in `K[U]` is `(d - 1 - |σ|)`-connected, then the `d`-skeleton of `K` and
the family `L` form a `d`-admissible selection structure. -/
theorem isSelectionStructure_of_isLinkConnected (hne : L.Nonempty) (hL : IsUpperSet L)
    (h : ∀ U ∈ L, IsLinkConnected d (inducedComplex K U)) :
    IsSelectionStructure d (K.skeleton d) L where
  nonempty := hne
  isUpperSet := hL
  isConnBelow D hD := by
    have := isLinkConnected_parallelExpansion (D := D) (fun w => by simp) (h _ hD)
    rw [parallelExpansion_skeleton]
    exact (isLinkConnected_skeleton_iff.2 this).isConnBelow
  exists_facet U hU σ hσ hσU := by
    obtain ⟨hσK, hσd⟩ := mem_skeleton.1 hσ
    obtain ⟨τ, hτ, hστ, hτd⟩ := (h U hU).exists_card_eq (.inr ⟨hσK, hσU⟩) hσd
    refine ⟨τ, ⟨mem_skeleton.2 ⟨hτ.1, hτd.le⟩, fun ρ hρ hτρ => ?_⟩, hστ, hτ.2⟩
    exact (eq_of_subset_of_card_le hτρ ((mem_skeleton.1 hρ).2.trans hτd.ge)).ge

/-- **Selection structures from links**, for a complex `K` whose faces have at most `d + 1`
vertices. -/
theorem isSelectionStructure_of_card_le (hne : L.Nonempty) (hL : IsUpperSet L)
    (hK : ∀ σ ∈ K, σ.card ≤ d + 1) (h : ∀ U ∈ L, IsLinkConnected d (inducedComplex K U)) :
    IsSelectionStructure d K L := by
  have := isSelectionStructure_of_isLinkConnected hne hL h
  rwa [skeleton_eq_self_iff.2 hK] at this

/-- **Selection structures from homotopy Cohen–Macaulay complexes.** If for every `U ∈ L` the
complex `K[U]` is not empty, pure of dimension `d` and homotopy Cohen–Macaulay, then `K` and `L`
form a `d`-admissible selection structure. -/
theorem isSelectionStructure_of_isHomotopyCohenMacaulay (hne : L.Nonempty) (hL : IsUpperSet L)
    (hbot : ∀ U ∈ L, inducedComplex K U ≠ ⊥) (hpure : ∀ U ∈ L, (inducedComplex K U).IsPure d)
    (h : ∀ U ∈ L, IsHomotopyCohenMacaulay (inducedComplex K U)) : IsSelectionStructure d K L := by
  refine isSelectionStructure_of_card_le hne hL (fun σ hσ => ?_) fun U hU =>
    (isLinkConnected_iff_isHomotopyCohenMacaulay (hpure U hU) (hbot U hU)).2 (h U hU)
  obtain ⟨U, hU⟩ := hne
  exact (hpure univ (hL (subset_univ U) hU)).card_le ⟨hσ, subset_univ σ⟩

end TopComb.SelectionStructures
