module

public import NeuralCodes.Basic
public import TopComb.Nerve.MappingCylinder
public import TopComb.Nerve.FiberLemma
public import TopComb.Connectivity.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Order complexes of codewords above a face

For a code `C` and a face `τ` of `Δ(C)`, let `Γ_τ = {σ ∈ C | τ ⊆ σ}`, ordered by inclusion. If `C`
contains its mandatory faces, the order complex `Δ(Γ_τ)` is contractible
(`NeuralCodes.contractibleSpace_oc_superCodewords`). This is the combinatorial content of
Proposition A.3 and of the Claim in its proof.

If `τ ∈ C`, then `τ` is the least element of `Γ_τ` and `Δ(Γ_τ)` is a cone. Otherwise the faces of
`Δ(C)` strictly containing `τ` form the face poset of `Lk_τ(Δ(C))`, whose order complex is the
barycentric subdivision of the link, contractible since `τ` is not mandatory. The faces `η ∉ C` are
removed from it one at a time, inclusion-maximal first: at that moment the points above `η` form
`Γ_η`, contractible by induction, so the link of `η` (a join with `Δ(Γ_η)`) is contractible and the
removal is a homotopy equivalence (Barmak, arXiv:1005.0538, Lemma 3.1).

The same removal argument shows that the order complex of the faces of a contractible complex
`K` outside a set `D` of faces with contractible links is contractible
(`NeuralCodes.contractibleSpace_oc_sdiff`, the core of Proposition A.3). There the faces of `D`
are removed inclusion-maximal first, so every face above a removed face is present and its link is
the subdivided link in `K`.

## Main results

* `NeuralCodes.contractibleSpace_oc_superCodewords`: `Δ(Γ_τ)` is contractible.
* `NeuralCodes.contractibleSpace_oc_sdiff`: the faces of a contractible complex outside a set of
  faces with contractible links have a contractible order complex.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb.Nerve

namespace NeuralCodes

/-! ### Order complexes of sets of finsets -/

section OrderComplex

variable {X : Type*} [PartialOrder X] [DecidableEq X]

/-- **A join with a contractible order complex, from below.** If every point of the finite set
`S₂` lies below every point of `S₁`, and the order complex of `S₁` is contractible, then so is the
order complex of `S₁ ∪ S₂`. The points of `S₂` are removed from the bottom up. -/
theorem contractibleSpace_fullSub_union_below {S₁ : Set X} (S₂ : Finset X)
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, b < a)
    [hc : ContractibleSpace (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex S₁))] :
    ContractibleSpace
      (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex (S₁ ∪ ↑S₂))) := by
  induction S₂ using Finset.strongInduction with
  | H S₂ ih =>
  classical
  rcases S₂.eq_empty_or_nonempty with rfl | hne
  · exact (congrHomeomorph (by rw [Finset.coe_empty, Set.union_empty])).contractibleSpace
  obtain ⟨b, hb⟩ := Finset.exists_minimal hne
  have hbS₂ : b ∈ S₂ := hb.prop
  have hbS₁ : b ∉ S₁ := fun hb₁ => lt_irrefl b (h b hb₁ b hbS₂)
  have hlink : {y | y ∈ S₁ ∪ ↑S₂ ∧ (y < b ∨ b < y)} = S₁ ∪ ↑(S₂.filter (b < ·)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hy | hy, hlt | hlt⟩
      · exact Or.inl hy
      · exact Or.inl hy
      · exact (lt_irrefl b (lt_of_le_of_lt (hb.2 hy hlt.le) hlt)).elim
      · exact Or.inr ⟨hy, hlt⟩
    · rintro (hy | ⟨hy, hlt⟩)
      · exact ⟨Or.inl hy, Or.inr (h y hy b hbS₂)⟩
      · exact ⟨Or.inr hy, Or.inr hlt⟩
  have hdel : (S₁ ∪ ↑S₂) \ {b} = S₁ ∪ ↑(S₂.erase b) := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff,
      Finset.mem_erase]
    constructor
    · rintro ⟨hy | hy, hyb⟩
      · exact Or.inl hy
      · exact Or.inr ⟨hyb, hy⟩
    · rintro (hy | ⟨hyb, hy⟩)
      · exact ⟨Or.inl hy, fun hyb => hbS₁ (hyb ▸ hy)⟩
      · exact ⟨Or.inr hy, hyb⟩
  have h₁ : S₂.filter (b < ·) ⊂ S₂ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
      have : b ∈ S₂.filter (b < ·) := by rw [heq]; exact hbS₂
      exact lt_irrefl b (Finset.mem_filter.1 this).2⟩
  have h₂ : S₂.erase b ⊂ S₂ := Finset.erase_ssubset hbS₂
  have : ContractibleSpace (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex
      {y | y ∈ S₁ ∪ ↑S₂ ∧ (y < b ∨ b < y)})) := by
    rw [hlink]
    exact ih _ h₁ fun a ha c hc' => h a ha c (Finset.mem_of_mem_filter c hc')
  have : ContractibleSpace (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex
      ((S₁ ∪ ↑S₂) \ {b}))) := by
    rw [hdel]
    exact ih _ h₂ fun a ha c hc' => h a ha c (Finset.mem_of_mem_erase hc')
  obtain ⟨e, -⟩ := inclusionHomotopyEquiv_fullSub_diff (S := S₁ ∪ ↑S₂)
    (Or.inr (Finset.mem_coe.2 hbS₂))
  exact e.symm.contractibleSpace

end OrderComplex

variable {ι : Type*} [DecidableEq ι]

/-- The order complex of a set of finsets, ordered by inclusion. -/
abbrev oc (S : Set (Finset ι)) : PreAbstractSimplicialComplex (Finset ι) :=
  fullSub (orderComplex (Finset ι)).toPreAbstractSimplicialComplex S

theorem range_orderEmbedding_subtype {α : Type*} [Preorder α] (S : Set α) :
    Set.range (OrderEmbedding.subtype (· ∈ S)) = S :=
  Set.ext fun _ => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨_, hx⟩, rfl⟩⟩

/-- Order complexes of order-isomorphic sets of finsets are homeomorphic. -/
def ocHomeomorph {κ : Type*} [DecidableEq κ] {S : Set (Finset ι)} {T : Set (Finset κ)}
    (e : S ≃o T) : Poly (oc S) ≃ₜ Poly (oc T) :=
  have hT : Set.range (e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ T))) = T :=
    Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ (e y).2, fun hx => ⟨e.symm ⟨x, hx⟩,
      show ((e (e.symm ⟨x, hx⟩) : T) : Finset κ) = x by rw [e.apply_symm_apply]⟩⟩
  (congrHomeomorph (by rw [range_orderEmbedding_subtype])).trans
    ((orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ S))).symm.trans
      ((orderComplexHomeomorph (e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ T)))).trans
        (congrHomeomorph (by rw [hT]))))

/-- The polyhedron of a precomplex is homeomorphic to the order complex of its faces (its
barycentric subdivision): the library's `TopComb.Nerve.orderComplexFaceHomeomorph`, with the face
poset written as a set of finsets. -/
def sdHomeomorph (L : PreAbstractSimplicialComplex ι) : Poly L ≃ₜ Poly (oc {σ | σ ∈ L}) :=
  (orderComplexFaceHomeomorph L).symm.trans
    ((orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ ({σ | σ ∈ L} : Set (Finset ι))))).trans
      (congrHomeomorph (by rw [range_orderEmbedding_subtype])))

/-! ### Faces above a face -/

/-- The faces of `K` strictly containing `τ`. -/
def facesAbove (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) : Set (Finset ι) :=
  {σ | σ ∈ K ∧ τ ⊆ σ ∧ σ ≠ τ}

/-- The faces of the link of `τ` correspond to the faces strictly containing `τ`. -/
def linkOrderIsoOf (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) :
    {η | η ∈ link K τ} ≃o facesAbove K τ where
  toFun η := ⟨τ ∪ η.1, by
    obtain ⟨hη, hdisj, hun⟩ := mem_link.mp η.2
    refine ⟨by rwa [Finset.union_comm], Finset.subset_union_left, fun heq => ?_⟩
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hη).1
    have hxτ : x ∈ τ := heq ▸ Finset.mem_union_right τ hx
    exact Finset.disjoint_left.mp hdisj hx hxτ⟩
  invFun σ := ⟨σ.1 \ τ, by
    obtain ⟨hσ, hτσ, hne⟩ := σ.2
    have hsd : (σ.1 \ τ).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
      hne (Finset.Subset.antisymm h hτσ)
    refine mem_link.mpr ⟨(K.isRelLowerSet_faces hσ).2 Finset.sdiff_subset hsd,
      Finset.sdiff_disjoint, ?_⟩
    rwa [Finset.sdiff_union_of_subset hτσ]⟩
  left_inv η := Subtype.ext (Finset.union_sdiff_cancel_left (mem_link.mp η.2).2.1.symm)
  right_inv σ := Subtype.ext (Finset.union_sdiff_of_subset σ.2.2.1)
  map_rel_iff' {η η'} := by
    change τ ∪ η.1 ⊆ τ ∪ η'.1 ↔ η.1 ⊆ η'.1
    refine ⟨fun h x hx => ?_, fun h => Finset.union_subset_union_right h⟩
    have hxτ : x ∉ τ := Finset.disjoint_left.mp (mem_link.mp η.2).2.1 hx
    rcases Finset.mem_union.mp (h (Finset.mem_union_right τ hx)) with h' | h'
    · exact (hxτ h').elim
    · exact h'

/-- The faces of the link of `τ` in `Δ(C)` correspond to the faces of `Δ(C)` strictly containing
`τ`. -/
@[deprecated linkOrderIsoOf +typeChanged (since := "2026-12-14")]
abbrev linkOrderIso {n : ℕ} (C : Code n) (τ : Finset (Fin n)) :
    {η | η ∈ link C.complex τ} ≃o facesAbove C.complex τ :=
  linkOrderIsoOf C.complex τ

/-- If the link of `τ` is contractible, so is the order complex of the faces strictly above `τ`
(the barycentric subdivision of the link). -/
theorem contractibleSpace_oc_facesAbove (K : PreAbstractSimplicialComplex ι) (τ : Finset ι)
    (h : IsContractible (link K τ)) : ContractibleSpace (Poly (oc (facesAbove K τ))) :=
  have : ContractibleSpace (Poly (link K τ)) := h
  ((sdHomeomorph _).trans (ocHomeomorph (linkOrderIsoOf K τ))).symm.contractibleSpace

/-! ### Codewords above a face -/

variable {n : ℕ}

/-- `Γ_τ`: the codewords containing `τ`. -/
def superCodewords (C : Code n) (τ : Finset (Fin n)) : Set (Finset (Fin n)) :=
  {σ | σ ∈ C ∧ τ ⊆ σ}

/-- The faces of `Δ(C)` strictly containing `τ`. -/
abbrev superFaces (C : Code n) (τ : Finset (Fin n)) : Set (Finset (Fin n)) :=
  facesAbove C.complex τ

/-- A face of `Δ(C)` that is not mandatory has a contractible link. -/
theorem isContractible_link_of_containsMandatory {C : Code n} (hC : C.ContainsMandatory)
    {τ : Finset (Fin n)} (hτ : τ ∈ C.complex) (hτC : τ ∉ C) :
    IsContractible (link C.complex τ) := by
  by_contra h
  exact hτC (hC ⟨hτ, h⟩)

/-- **The order complex of `Γ_τ` is contractible** if `C` contains its mandatory faces and `τ` is a
face of `Δ(C)`. -/
theorem contractibleSpace_oc_superCodewords {C : Code n} (hC : C.ContainsMandatory)
    (τ : Finset (Fin n)) (hτ : τ ∈ C.complex) :
    ContractibleSpace (Poly (oc (superCodewords C τ))) := by
  classical
  induction h : n - τ.card using Nat.strong_induction_on generalizing τ with
  | _ k ih =>
  by_cases hτC : τ ∈ C
  · exact contractibleSpace_poly_top_of_isCone
      (isCone_fullSub_orderComplex (c := τ) ⟨hτC, subset_rfl⟩ fun t ht => Or.inr ht.2)
  have hτne : τ.Nonempty := (Code.mem_complex.mp hτ).1
  -- The order complex of the faces strictly above `τ` is contractible.
  have hlink : IsContractible (link C.complex τ) :=
    isContractible_link_of_containsMandatory hC hτ hτC
  have hA : ContractibleSpace (Poly (oc (superFaces C τ))) :=
    contractibleSpace_oc_facesAbove _ τ hlink
  -- Codewords above a face strictly above `τ` have contractible order complexes.
  have ihη : ∀ η ∈ superFaces C τ, ContractibleSpace (Poly (oc (superCodewords C η))) := by
    rintro η ⟨hη, hτη, hne⟩
    have hlt : τ.card < η.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hτη,
      Ne.symm hne⟩)
    have hle : η.card ≤ n := (Finset.card_le_univ η).trans (Fintype.card_fin n).le
    exact ih (n - η.card) (by omega) η hη rfl
  -- Remove the faces that are not codewords, inclusion-maximal first.
  let D : Finset (Finset (Fin n)) := Finset.univ.filter fun σ => σ ∈ superFaces C τ ∧ σ ∉ C
  have hsub : superCodewords C τ ⊆ superFaces C τ := by
    rintro σ ⟨hσC, hτσ⟩
    exact ⟨Code.mem_complex.mpr ⟨hτne.mono hτσ, σ, hσC, subset_rfl⟩, hτσ,
      fun heq => hτC (heq ▸ hσC)⟩
  have hAD : superFaces C τ = superCodewords C τ ∪ ↑D := by
    ext σ
    simp only [Set.mem_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, D]
    constructor
    · intro hσ
      by_cases hσC : σ ∈ C
      · exact Or.inl ⟨hσC, hσ.2.1⟩
      · exact Or.inr ⟨hσ, hσC⟩
    · rintro (hσ | hσ)
      · exact hsub hσ
      · exact hσ.1
  have key : ∀ D' ⊆ D, ContractibleSpace (Poly (oc (superCodewords C τ ∪ ↑D'))) →
      ContractibleSpace (Poly (oc (superCodewords C τ))) := by
    intro D'
    induction D' using Finset.strongInduction with
    | H D' ihD =>
    intro hD' hc
    rcases D'.eq_empty_or_nonempty with rfl | hne
    · exact (congrHomeomorph (P := oc (superCodewords C τ))
        (Q := oc (superCodewords C τ ∪ ↑(∅ : Finset (Finset (Fin n)))))
        (by rw [Finset.coe_empty, Set.union_empty])).contractibleSpace
    obtain ⟨η, hη⟩ := Finset.exists_maximal hne
    have hηD : η ∈ D := hD' hη.prop
    obtain ⟨hηA, hηC⟩ := (Finset.mem_filter.mp hηD).2
    set S := superCodewords C τ ∪ ↑D'
    let B : Finset (Finset (Fin n)) := Finset.univ.filter fun y => y ∈ S ∧ y < η
    have hlinkS : {y | y ∈ S ∧ (y < η ∨ η < y)} = superCodewords C η ∪ ↑B := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.coe_filter, Finset.mem_univ, true_and,
        B]
      constructor
      · rintro ⟨hy, hlt | hlt⟩
        · exact Or.inr ⟨hy, hlt⟩
        · left
          rcases hy with hy | hy
          · exact ⟨hy.1, hlt.le⟩
          · exact ((hη.2 (Finset.mem_coe.mp hy) hlt.le).not_gt hlt).elim
      · rintro (⟨hyC, hηy⟩ | ⟨hy, hlt⟩)
        · refine ⟨Or.inl ⟨hyC, hηA.2.1.trans hηy⟩, Or.inr (lt_of_le_of_ne hηy ?_)⟩
          rintro rfl
          exact hηC hyC
        · exact ⟨hy, Or.inl hlt⟩
    have := ihη η hηA
    have : ContractibleSpace (Poly (oc {y | y ∈ S ∧ (y < η ∨ η < y)})) := by
      rw [hlinkS]
      exact contractibleSpace_fullSub_union_below B fun a ha b hb =>
        lt_of_lt_of_le (Finset.mem_filter.mp hb).2.2 ha.2
    obtain ⟨e, -⟩ := inclusionHomotopyEquiv_fullSub_diff (S := S) (Or.inr (Finset.mem_coe.2
      hη.prop))
    have hdel : S \ {η} = superCodewords C τ ∪ ↑(D'.erase η) := by
      ext y
      simp only [S, Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff,
        Finset.mem_erase]
      constructor
      · rintro ⟨hy | hy, hyη⟩
        · exact Or.inl hy
        · exact Or.inr ⟨hyη, hy⟩
      · rintro (hy | ⟨hyη, hy⟩)
        · exact ⟨Or.inl hy, fun h => hηC (h ▸ hy.1)⟩
        · exact ⟨Or.inr hy, hyη⟩
    have hc' : ContractibleSpace (Poly (oc (S \ {η}))) := e.contractibleSpace_iff.mpr hc
    rw [hdel] at hc'
    exact ihD _ (Finset.erase_ssubset hη.prop) ((Finset.erase_subset η D').trans hD') hc'
  rw [hAD] at hA
  exact key D subset_rfl hA

/-! ### Removing faces with contractible links -/

/-- **The order complex of the faces of `K` outside `D` is contractible** if `K` is contractible
and every face in `D` has a contractible link. This is the combinatorial content of Proposition
A.3 of arXiv:1803.11516. The faces of `D` are removed inclusion-maximal first: at that moment every
face strictly above the removed face `η` is present, so the link of `η` is the join of the
faces below `η` with the subdivided link `Lk_η(K)'`. -/
theorem contractibleSpace_oc_sdiff (K : PreAbstractSimplicialComplex ι) (hK : IsContractible K)
    (D : Finset (Finset ι)) (hD : ∀ σ ∈ D, σ ∈ K ∧ IsContractible (link K σ)) :
    ContractibleSpace (Poly (oc ({σ | σ ∈ K} \ ↑D))) := by
  classical
  induction D using Finset.strongInduction with
  | H D ih =>
  rcases D.eq_empty_or_nonempty with rfl | hne
  · have : ContractibleSpace (Poly K) := hK
    exact ((sdHomeomorph K).trans (congrHomeomorph (P := oc {σ | σ ∈ K})
      (Q := oc ({σ | σ ∈ K} \ ↑(∅ : Finset (Finset ι))))
      (by rw [Finset.coe_empty, Set.sdiff_empty]))).symm.contractibleSpace
  obtain ⟨η, hη⟩ := Finset.exists_maximal hne
  have hηD : η ∈ D := hη.prop
  obtain ⟨hηK, hηlk⟩ := hD η hηD
  set S : Set (Finset ι) := {σ | σ ∈ K} \ ↑(D.erase η)
  have hS : ContractibleSpace (Poly (oc S)) :=
    ih _ (Finset.erase_ssubset hηD) fun σ hσ => hD σ (Finset.mem_of_mem_erase hσ)
  have hηS : η ∈ S := ⟨hηK, fun h => (Finset.mem_erase.mp h).1 rfl⟩
  let B : Finset (Finset ι) := η.powerset.filter fun y => y ∈ S ∧ y < η
  have hlinkS : {y | y ∈ S ∧ (y < η ∨ η < y)} = facesAbove K η ∪ ↑B := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.coe_filter, Finset.mem_powerset, B,
      facesAbove]
    constructor
    · rintro ⟨hy, hlt | hlt⟩
      · exact Or.inr ⟨hlt.le, hy, hlt⟩
      · exact Or.inl ⟨hy.1, hlt.le, hlt.ne'⟩
    · rintro (⟨hyK, hηy, hne⟩ | ⟨-, hy, hlt⟩)
      · refine ⟨⟨hyK, fun hyD => ?_⟩, Or.inr (lt_of_le_of_ne hηy (Ne.symm hne))⟩
        have hyD' := (Finset.mem_erase.mp hyD).2
        exact hne (le_antisymm (hη.2 hyD' hηy) hηy)
      · exact ⟨hy, Or.inl hlt⟩
  have : ContractibleSpace (Poly (oc (facesAbove K η))) :=
    contractibleSpace_oc_facesAbove K η hηlk
  have : ContractibleSpace (Poly (oc {y | y ∈ S ∧ (y < η ∨ η < y)})) := by
    rw [hlinkS]
    exact contractibleSpace_fullSub_union_below B fun a ha b hb =>
      lt_of_lt_of_le (Finset.mem_filter.mp hb).2.2 ha.2.1
  obtain ⟨e, -⟩ := inclusionHomotopyEquiv_fullSub_diff (S := S) hηS
  have hc' : ContractibleSpace (Poly (oc (S \ {η}))) := e.contractibleSpace_iff.mpr hS
  have hdel : S \ {η} = {σ | σ ∈ K} \ ↑D := by
    ext y
    simp only [S, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hyK, hyD⟩, hyη⟩
      exact ⟨hyK, fun h => hyD ⟨hyη, h⟩⟩
    · rintro ⟨hyK, hyD⟩
      exact ⟨⟨hyK, fun h => hyD h.2⟩, fun h => hyD (h ▸ hηD)⟩
  rwa [hdel] at hc'

end NeuralCodes
