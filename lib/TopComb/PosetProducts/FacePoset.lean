module

public import TopComb.CohenMacaulay.GeometricLatticeProperPart
public import TopComb.PosetProducts.ProductCohenMacaulay

/-!
# The poset of the chains of a Cohen–Macaulay poset

Let `X` be a finite poset. The nonempty chains of `X`, ordered by inclusion, are the faces of the
order complex of `X`; the order complex of the poset of these chains is the barycentric subdivision
of the order complex of `X`.

* `TopComb.PosetProducts.isAcyclicBelowDim_orderComplex_face_iff`: the homology of one of the two
  complexes vanishes below the dimension if and only if this holds for the other.
* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_face`,
  `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_face`: if `X` is Cohen–Macaulay, so
  is the poset of the nonempty chains of `X`.

## References

* A. Björner, V. Welker, *Segre and Rees products of posets, with ring-theoretic applications*,
  J. Pure Appl. Algebra 198 (2005), 43–55.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike
  TopologicalSpace

universe u w

namespace TopComb.PosetProducts

section Dimension

variable {X : Type u}

/-- A chain of faces has at most as many elements as its greatest face. -/
theorem exists_card_le_of_chain_face {K : PreAbstractSimplicialComplex X} {τ : Finset (Face K)}
    (hτ : τ ∈ (orderComplex (Face K)).toPreAbstractSimplicialComplex) :
    ∃ σ ∈ τ, τ.card ≤ σ.1.card := by
  classical
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hτ
  obtain ⟨m, hm, hmax⟩ := IsChain.exists_isGreatest hch τ.finite_toSet hne
  refine ⟨m, hm, ?_⟩
  have hinj : Set.InjOn (fun σ : Face K => σ.1.card) (τ : Set (Face K)) := by
    intro σ hσ ρ hρ h
    rcases hch.total hσ hρ with h' | h'
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le h' h.ge)
    · exact (Subtype.ext (Finset.eq_of_subset_of_card_le h' h.le)).symm
  calc τ.card = (τ.image fun σ : Face K => σ.1.card).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 m.1.card).card := Finset.card_le_card fun k hk => by
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 (K.isRelLowerSet_faces σ.2).1,
          Finset.card_le_card (hmax hσ)⟩
    _ = m.1.card := by simp

/-- Every nonempty finite set `σ` contains a chain of nonempty subsets with as many elements as
`σ`. -/
theorem exists_chain_finset (σ : Finset X) (hσ : σ.Nonempty) : ∃ C : Finset (Finset X),
    IsChain (· ≤ ·) (C : Set (Finset X)) ∧ (∀ ρ ∈ C, ρ.Nonempty ∧ ρ ⊆ σ) ∧ C.card = σ.card := by
  classical
  induction σ using Finset.induction_on with
  | empty => exact absurd hσ (by simp)
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨{{a}}, by simp, by simp, by simp⟩
    · obtain ⟨C, h₁, h₂, h₃⟩ := ih hs
      have hnot : insert a s ∉ C := fun h => ha ((h₂ _ h).2 (Finset.mem_insert_self a s))
      refine ⟨insert (insert a s) C, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact h₁.insert fun ρ hρ _ => .inr ((h₂ ρ hρ).2.trans (Finset.subset_insert a s))
      · intro ρ hρ
        rcases Finset.mem_insert.1 hρ with rfl | hρ
        · exact ⟨Finset.insert_nonempty _ _, le_rfl⟩
        · exact ⟨(h₂ ρ hρ).1, (h₂ ρ hρ).2.trans (Finset.subset_insert a s)⟩
      · rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem ha, h₃]

/-- Every face `σ` contains a chain of faces with as many elements as `σ`. -/
theorem exists_chain_face {K : PreAbstractSimplicialComplex X} {σ : Finset X} (hσ : σ ∈ K) :
    ∃ τ ∈ (orderComplex (Face K)).toPreAbstractSimplicialComplex,
      τ.card = σ.card ∧ ∀ ρ ∈ τ, ρ.1 ⊆ σ := by
  classical
  have hK := K.isRelLowerSet_faces hσ
  obtain ⟨C, h₁, h₂, h₃⟩ := exists_chain_finset σ hK.1
  have hmem (ρ : Finset X) (hρ : ρ ∈ C) : ρ ∈ K := hK.2 (h₂ ρ hρ).2 (h₂ ρ hρ).1
  have hcard : (C.subtype (· ∈ K)).card = σ.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hmem, h₃]
  refine ⟨C.subtype (· ∈ K), mem_orderComplex_iff.2 ⟨Finset.card_pos.1 ?_, ?_⟩, hcard,
    fun ρ hρ => (h₂ ρ.1 (Finset.mem_subtype.1 hρ)).2⟩
  · rw [hcard]
    exact Finset.card_pos.2 hK.1
  · exact fun x hx y hy h => h₁ (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hy)
      fun h' => h (Subtype.ext h')

end Dimension

section Subdivision

variable {X : Type u} [PartialOrder X] [Finite X]

variable (X) in
/-- The order complex of the poset of the chains has the same connectivity as the order complex. -/
theorem sameConnectivity_face : SameConnectivity.{u, u, w}
    (orderComplex
      (Face (orderComplex X).toPreAbstractSimplicialComplex)).toPreAbstractSimplicialComplex
    (orderComplex X).toPreAbstractSimplicialComplex :=
  sameConnectivity_of_contractible_fibers _ (contractibleSpace_chainSupremum_fiber id
    exists_isLUB_image_id fun x => ⟨x, le_rfl, fun _ h => .inl h⟩)

theorem isAcyclicBelowDim_orderComplex_face_iff {R : Type w} [CommRing R] :
    IsAcyclicBelowDim R (orderComplex
      (Face (orderComplex X).toPreAbstractSimplicialComplex)).toPreAbstractSimplicialComplex ↔
        IsAcyclicBelowDim R (orderComplex X).toPreAbstractSimplicialComplex :=
  ⟨(sameConnectivity_face X).isAcyclicBelowDim fun _ hσ =>
      have ⟨τ, hτ, h, _⟩ := exists_chain_face hσ
      ⟨τ, hτ, h.ge⟩,
    (sameConnectivity_face X).symm.isAcyclicBelowDim fun _ hτ =>
      have ⟨σ, _, h⟩ := exists_card_le_of_chain_face hτ
      ⟨σ.1, σ.2, h⟩⟩

theorem isConnBelowDim_orderComplex_face_iff :
    IsConnBelowDim (orderComplex
      (Face (orderComplex X).toPreAbstractSimplicialComplex)).toPreAbstractSimplicialComplex ↔
        IsConnBelowDim (orderComplex X).toPreAbstractSimplicialComplex :=
  ⟨(sameConnectivity_face.{u, 0} X).isConnBelowDim fun _ hσ =>
      have ⟨τ, hτ, h, _⟩ := exists_chain_face hσ
      ⟨τ, hτ, h.ge⟩,
    (sameConnectivity_face.{u, 0} X).symm.isConnBelowDim fun _ hτ =>
      have ⟨σ, _, h⟩ := exists_card_le_of_chain_face hτ
      ⟨σ.1, σ.2, h⟩⟩

end Subdivision

/-! ### Intervals in the poset of the chains -/

section Intervals

variable {X : Type u}

/-- The faces below a face: the sets strictly between `∅` and the face. -/
def iioFaceIso {K : PreAbstractSimplicialComplex X} (σ : Face K) :
    Set.Iio σ ≃o Set.Ioo (∅ : Finset X) σ.1 where
  toFun ρ := ⟨ρ.1.1, Finset.empty_ssubset.2 (K.isRelLowerSet_faces ρ.1.2).1, ρ.2⟩
  invFun ρ := ⟨⟨ρ.1, (K.isRelLowerSet_faces σ.2).2 ρ.2.2.le (Finset.empty_ssubset.1 ρ.2.1)⟩, ρ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The faces between two faces. -/
def iooFaceIso {K : PreAbstractSimplicialComplex X} (σ τ : Face K) :
    Set.Ioo σ τ ≃o Set.Ioo σ.1 τ.1 where
  toFun ρ := ⟨ρ.1.1, ρ.2⟩
  invFun ρ := ⟨⟨ρ.1, (K.isRelLowerSet_faces τ.2).2 ρ.2.2.le
    ((K.isRelLowerSet_faces σ.2).1.mono ρ.2.1.le)⟩, ρ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The intervals in the lattice of the finite subsets of a finite set, as intervals in the lattice
of all subsets. -/
noncomputable def iooFinsetIso [Finite X] (S T : Finset X) :
    Set.Ioo S T ≃o Set.Ioo (S : Set X) (T : Set X) where
  toFun ρ := ⟨ρ.1, Finset.coe_ssubset.2 ρ.2.1, Finset.coe_ssubset.2 ρ.2.2⟩
  invFun ρ := ⟨(Set.toFinite ρ.1).toFinset, Finset.coe_ssubset.1 (by simpa using ρ.2.1),
    Finset.coe_ssubset.1 (by simpa using ρ.2.2)⟩
  left_inv ρ := Subtype.ext (by simp)
  right_inv ρ := Subtype.ext (by simp)
  map_rel_iff' {ρ ρ'} := by
    change (ρ.1 : Set X) ⊆ ρ'.1 ↔ ρ.1 ⊆ ρ'.1
    exact Finset.coe_subset

/-- The open intervals of the lattice of the subsets of a finite set are connected up to the
dimension of their order complexes. -/
theorem isConnBelowDim_Ioo_finset [Finite X] (S T : Finset X) :
    IsConnBelowDim (orderComplex (Set.Ioo S T)).toPreAbstractSimplicialComplex := by
  classical
  rw [isConnBelowDim_orderComplex_congr (iooFinsetIso S T)]
  by_cases h : (S : Set X) < T
  · refine isHomotopyCohenMacaulay_orderComplex_Ioo_iff.1 ?_ _ _ h
    have h' := isHomotopyCohenMacaulay_orderComplex_geometricLattice (Set X)
    have he : {x : Set X | x ≠ ⊥ ∧ x ≠ ⊤} = Set.Ioo ⊥ ⊤ :=
      Set.ext fun _ => and_congr bot_lt_iff_ne_bot.symm lt_top_iff_ne_top.symm
    rw [← he]
    exact h'
  · intro τ hτ
    obtain ⟨x, -⟩ := (mem_orderComplex_iff.1 hτ).1
    exact absurd (x.2.1.trans x.2.2) h

variable [PartialOrder X]

open Classical in
/-- The faces of an order complex above a chain `σ` are the nonempty chains of the elements that are
comparable to, and different from, all elements of `σ`. -/
noncomputable def ioiFaceIso (σ : Face (orderComplex X).toPreAbstractSimplicialComplex) :
    Set.Ioi σ ≃o
      Face (orderComplex (strictlyComparable Set.univ σ.1)).toPreAbstractSimplicialComplex where
  toFun ρ := ⟨(ρ.1.1 \ σ.1).subtype (· ∈ strictlyComparable Set.univ σ.1), by
    have hch := (mem_orderComplex_iff.1 ρ.1.2).2
    have hle : σ.1 ⊆ ρ.1.1 := (show σ.1 ⊂ ρ.1.1 from ρ.2).subset
    obtain ⟨x, hx, hxσ⟩ := Finset.exists_of_ssubset (show σ.1 ⊂ ρ.1.1 from ρ.2)
    have key (y : X) (hy : y ∈ ρ.1.1) (hyσ : y ∉ σ.1) : y ∈ strictlyComparable Set.univ σ.1 :=
      ⟨trivial, fun z hz => by
        have hne : y ≠ z := fun h => hyσ (h ▸ hz)
        exact (hch hy (hle hz) hne).imp (lt_of_le_of_ne · hne) (lt_of_le_of_ne · hne.symm)⟩
    refine mem_orderComplex_iff.2 ⟨⟨⟨x, key x hx hxσ⟩, ?_⟩, ?_⟩
    · exact Finset.mem_subtype.2 (Finset.mem_sdiff.2 ⟨hx, hxσ⟩)
    · exact isChain_subtype (hch.mono (Finset.coe_subset.2 Finset.sdiff_subset))⟩
  invFun π := ⟨⟨π.1.map (Function.Embedding.subtype _) ∪ σ.1, by
      obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 π.2
      refine mem_orderComplex_iff'.2 ⟨(hne.map).mono Finset.subset_union_left, ?_⟩
      intro x hx y hy
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
        exact hch x hx' y hy'
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx
        exact (x.2.2 y hy).imp le_of_lt le_of_lt
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hy
        exact (y.2.2 x hx).symm.imp le_of_lt le_of_lt
      · exact (mem_orderComplex_iff'.1 σ.2).2 x hx y hy⟩, by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => ?_⟩
    obtain ⟨x, hx⟩ := (mem_orderComplex_iff'.1 π.2).1
    have hx' : x.1 ∈ σ.1 :=
      h.ge (Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, hx, rfl⟩))
    exact (x.2.2 _ hx').elim (lt_irrefl _) (lt_irrefl _)⟩
  left_inv ρ := by
    refine Subtype.ext (Subtype.ext ?_)
    have hle : σ.1 ⊆ ρ.1.1 := (show σ.1 ⊂ ρ.1.1 from ρ.2).subset
    have hch := (mem_orderComplex_iff.1 ρ.1.2).2
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_subtype, Finset.mem_sdiff,
      Function.Embedding.subtype_apply]
    constructor
    · rintro (⟨y, hy, rfl⟩ | hx)
      · exact hy.1
      · exact hle hx
    · intro hx
      by_cases hxσ : x ∈ σ.1
      · exact .inr hxσ
      · refine .inl ⟨⟨x, trivial, fun z hz => ?_⟩, ⟨hx, hxσ⟩, rfl⟩
        have hne : x ≠ z := fun h => hxσ (h ▸ hz)
        exact (hch hx (hle hz) hne).imp (lt_of_le_of_ne · hne) (lt_of_le_of_ne · hne.symm)
  right_inv π := by
    refine Subtype.ext ?_
    ext x
    simp only [Finset.mem_subtype, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
      Function.Embedding.subtype_apply]
    have hx : x.1 ∉ σ.1 := fun h => (x.2.2 _ h).elim (lt_irrefl _) (lt_irrefl _)
    constructor
    · rintro ⟨⟨y, hy, h⟩ | h, -⟩
      · rwa [← Subtype.ext h]
      · exact absurd h hx
    · exact fun h => ⟨.inl ⟨x, h, rfl⟩, hx⟩
  map_rel_iff' {ρ ρ'} := by
    have hle : σ.1 ⊆ ρ'.1.1 := (show σ.1 ⊂ ρ'.1.1 from ρ'.2).subset
    have hch := (mem_orderComplex_iff.1 ρ.1.2).2
    have hσρ : σ.1 ⊆ ρ.1.1 := (show σ.1 ⊂ ρ.1.1 from ρ.2).subset
    constructor
    · intro h x hx
      by_cases hxσ : x ∈ σ.1
      · exact hle hxσ
      · have hxc : x ∈ strictlyComparable Set.univ σ.1 := ⟨trivial, fun z hz => by
          have hne : x ≠ z := fun h => hxσ (h ▸ hz)
          exact (hch hx (hσρ hz) hne).imp (lt_of_le_of_ne · hne) (lt_of_le_of_ne · hne.symm)⟩
        have := h (Finset.mem_subtype.2 (Finset.mem_sdiff.2 ⟨hx, hxσ⟩) :
          (⟨x, hxc⟩ : strictlyComparable Set.univ σ.1) ∈ _)
        exact (Finset.mem_sdiff.1 (Finset.mem_subtype.1 this)).1
    · intro h x hx
      have hx' := Finset.mem_sdiff.1 (Finset.mem_subtype.1 hx)
      exact Finset.mem_subtype.2 (Finset.mem_sdiff.2 ⟨h hx'.1, hx'.2⟩)

end Intervals

/-! ### The Cohen–Macaulay property -/

section CohenMacaulay

variable {X : Type u} [PartialOrder X] [Finite X] [DecidableEq X]

/-- **Barycentric subdivision.** If the finite poset `X` is Cohen–Macaulay over `R`, the poset of
the nonempty chains of `X` is Cohen–Macaulay over `R`. -/
theorem isCohenMacaulay_orderComplex_face {R : Type w} [CommRing R]
    (h : IsCohenMacaulay R (orderComplex X).toPreAbstractSimplicialComplex) :
    IsCohenMacaulay R (orderComplex
      (Face (orderComplex X).toPreAbstractSimplicialComplex)).toPreAbstractSimplicialComplex := by
  have hb (S T : Finset X) :
      IsAcyclicBelowDim R (orderComplex (Set.Ioo S T)).toPreAbstractSimplicialComplex :=
    (isConnBelowDim_Ioo_finset S T).isAcyclicBelowDim
  have key (s : Finset X) (hs : s ∈ (orderComplex X).toPreAbstractSimplicialComplex) :
      IsAcyclicBelowDim R
        (orderComplex (strictlyComparable Set.univ s)).toPreAbstractSimplicialComplex := by
    have hσ : s ∈ augFaces (orderComplex X).toPreAbstractSimplicialComplex := .inr hs
    have h' := h s hσ
    rw [← fullSub_univ (orderComplex X).toPreAbstractSimplicialComplex] at hσ h'
    rw [link_fullSub_orderComplex_eq hσ] at h'
    exact isAcyclicBelowDim_orderComplex_coe_iff.2 h'
  refine isCohenMacaulay_orderComplex_of_intervals
    (isAcyclicBelowDim_orderComplex_face_iff.2 h.isAcyclicBelowDim)
    (fun σ => (isAcyclicBelowDim_orderComplex_congr (iioFaceIso σ)).2 (hb _ _))
    (fun σ => (isAcyclicBelowDim_orderComplex_congr (ioiFaceIso σ)).2
      (isAcyclicBelowDim_orderComplex_face_iff (X := strictlyComparable Set.univ σ.1) |>.2
        (key σ.1 σ.2)))
    fun σ τ _ => (isAcyclicBelowDim_orderComplex_congr (iooFaceIso σ τ)).2 (hb _ _)

/-- **Barycentric subdivision.** If the finite poset `X` is homotopy Cohen–Macaulay, the poset of
the nonempty chains of `X` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_face
    (h : IsHomotopyCohenMacaulay (orderComplex X).toPreAbstractSimplicialComplex) :
    IsHomotopyCohenMacaulay (orderComplex
      (Face (orderComplex X).toPreAbstractSimplicialComplex)).toPreAbstractSimplicialComplex := by
  have hb (S T : Finset X) :
      IsConnBelowDim (orderComplex (Set.Ioo S T)).toPreAbstractSimplicialComplex :=
    isConnBelowDim_Ioo_finset S T
  have key (s : Finset X) (hs : s ∈ (orderComplex X).toPreAbstractSimplicialComplex) :
      IsConnBelowDim
        (orderComplex (strictlyComparable Set.univ s)).toPreAbstractSimplicialComplex := by
    have hσ : s ∈ augFaces (orderComplex X).toPreAbstractSimplicialComplex := .inr hs
    have h' := h s hσ
    rw [← fullSub_univ (orderComplex X).toPreAbstractSimplicialComplex] at hσ h'
    rw [link_fullSub_orderComplex_eq hσ] at h'
    exact isConnBelowDim_orderComplex_coe_iff.2 h'
  refine isHomotopyCohenMacaulay_orderComplex_of_intervals
    (isConnBelowDim_orderComplex_face_iff.2 h.isConnBelowDim)
    (fun σ => (isConnBelowDim_orderComplex_congr (iioFaceIso σ)).2 (hb _ _))
    (fun σ => (isConnBelowDim_orderComplex_congr (ioiFaceIso σ)).2
      (isConnBelowDim_orderComplex_face_iff (X := strictlyComparable Set.univ σ.1) |>.2
        (key σ.1 σ.2)))
    fun σ τ _ => (isConnBelowDim_orderComplex_congr (iooFaceIso σ τ)).2 (hb _ _)

end CohenMacaulay

end TopComb.PosetProducts
