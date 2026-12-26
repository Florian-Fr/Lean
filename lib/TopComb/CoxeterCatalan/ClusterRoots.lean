module

public import TopComb.CoxeterCatalan.ClusterExtension
public import TopComb.CoxeterCatalan.RootSequence
public import TopComb.CoxeterCatalan.Shelling

/-!
# The cluster complex and the almost positive roots

Let `cs` be a finite Coxeter system, `ω` a word with every simple reflection once, and `E` the
bilinear form of the Coxeter element with the word `ω`. The almost positive roots are the positive
roots and the negatives `-e i` of the simple roots. Two almost positive roots are *compatible* if

* they are positive roots `β, γ` with `E β γ ≥ 0` and `E γ β ≥ 0`, or
* they are a positive root `β` and a vector `-e i`, and the coefficient of `e i` in `β` is zero, or
* they are both negative.

* `TopComb.CoxeterCatalan.IsCompatible`: compatibility.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff`: **the vertices of the
  cluster complex are the almost positive roots, and its faces are the nonempty sets of pairwise
  compatible almost positive roots.** Here the cluster complex is the subword complex of the word
  that consists of `ω` and the `ω`-sorting word of the longest element.

* `TopComb.CoxeterCatalan.mem_clusterComplex_iff_forall_pair`: cluster complexes are flag complexes.
* `TopComb.CoxeterCatalan.singleton_mem_clusterComplex`: every position is a vertex.

The theorem is due to C. Ceballos, J.-P. Labbé and C. Stump, who compare the subword complex with
the `c`-cluster complexes of N. Reading. In these the compatibility is defined by a recursion, and
`TopComb.CoxeterCatalan.IsOrthogonalRep.eq_isCompatible_of_recursion` compares it with the
description by the form `E`. The proof here is different: the product of the letters outside of a
set of positions is the longest element if and only if the product of the reflections at the roots
of the positions is the Coxeter element of the simple roots that are left, and these factorizations
are described by the form `E`.

## References

* C. Ceballos, J.-P. Labbé, C. Stump, *Subword complexes, cluster complexes, and generalized
  multi-associahedra*, J. Algebraic Combin. 39 (2014), 17–51.
* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*, Ann. of Math. 158 (2003),
  977–1018.
* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
-/

@[expose] public section

open Module Submodule CoxeterSystem TauCeti
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement SubwordComplex

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V}

/-! ### Compatibility -/

variable (ρ e) in
/-- **The almost positive roots**: the positive roots, and the negatives of the simple roots. The
element `Sum.inl i` stands for `-e i`. -/
abbrev AlmostPositiveRoot : Type _ :=
  B ⊕ {β : V // β ∈ roots ρ.range ∧ β ∈ span ℝ≥0 (Set.range e)}

/-- **Compatibility** of almost positive roots with respect to the Coxeter element of the word `ω`.
-/
def IsCompatible (ω : List B) : AlmostPositiveRoot ρ e → AlmostPositiveRoot ρ e → Prop
  | .inl _, .inl _ => True
  | .inl i, .inr β => β.1 ∈ span ℝ (e '' {i}ᶜ)
  | .inr β, .inl i => β.1 ∈ span ℝ (e '' {i}ᶜ)
  | .inr β, .inr γ => 0 ≤ coxForm (coxElt (ω.map e)) β.1 γ.1 ∧
      0 ≤ coxForm (coxElt (ω.map e)) γ.1 β.1

theorem isCompatible_comm {ω : List B} {β γ : AlmostPositiveRoot ρ e} :
    IsCompatible ω β γ ↔ IsCompatible ω γ β := by
  rcases β with i | β <;> rcases γ with j | γ
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact and_comm

/-- The product of the reflections in the opposite order. -/
theorem coxElt_reverse (l : List V) : coxElt l.reverse = (coxElt l)⁻¹ := by
  induction l with
  | nil => simp [coxElt]
  | cons v l ih =>
    rw [List.reverse_cons, coxElt_append, ih, coxElt_cons, coxElt_cons, mul_inv_rev, vrefl_inv]
    simp [coxElt]

/-! ### Roots of positions -/

section Positions

variable {ω : List B} {w₀ : G}

variable (cs e ω w₀) in
/-- The root of a position of the sorting word of the longest element. -/
noncomputable def sortingRoot (j : Fin (sortingWord cs ω w₀).length) : V :=
  (rootSeq e (sortingWord cs ω w₀)).getD j 0

theorem sortingRoot_eq_getElem (j : Fin (sortingWord cs ω w₀).length) :
    sortingRoot cs e ω w₀ j = (rootSeq e (sortingWord cs ω w₀))[(j : ℕ)]'(by simp) := by
  rw [sortingRoot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
    Option.getD_some]

/-- The condition on sets of positions that describes the faces: the positions `Tᶜ` of `ω` and the
positions `J` of the sorting word give pairwise compatible almost positive roots. -/
def IsCompatiblePair (cs : CoxeterSystem M G) (e : B → V)
    (ω : List B) (w₀ : G) (T : Finset (Fin ω.length))
    (J : Finset (Fin (sortingWord cs ω w₀).length)) : Prop :=
  (∀ j ∈ J, sortingRoot cs e ω w₀ j ∈ span ℝ {v | v ∈ (subword ω.get T).map e}) ∧
    ∀ a ∈ J, ∀ b ∈ J, 0 ≤ coxForm (coxElt (ω.map e)) (sortingRoot cs e ω w₀ a)
      (sortingRoot cs e ω w₀ b)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem sublist_subword (T : Finset (Fin ω.length)) :
    ((subword ω.get T).map e).Sublist (ω.map e) := by
  refine List.Sublist.map e ?_
  have := subword_sublist (q := ω.get) (Finset.subset_univ T)
  rwa [subword_get_univ] at this

theorem mem_reverse_subword {J : Finset (Fin (sortingWord cs ω w₀).length)} {v : V} :
    v ∈ (subword (sortingRoot cs e ω w₀) J).reverse ↔ ∃ j ∈ J, sortingRoot cs e ω w₀ j = v := by
  rw [List.mem_reverse, subword, List.mem_map]
  simp only [Finset.mem_sort]

end Positions

namespace IsOrthogonalRep

variable (h : IsOrthogonalRep cs ρ e) {ω : List B} {w₀ : G}
include h

/-- A vector in the span of all simple roots is in the span of a sublist if and only if the
coefficients of the other simple roots are zero. -/
theorem mem_span_subword_iff (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) (T : Finset (Fin ω.length)) (β : V) :
    β ∈ span ℝ {v | v ∈ (subword ω.get T).map e} ↔
      ∀ a ∉ T, β ∈ span ℝ (e '' {ω.get a}ᶜ) := by
  let b : Basis B ℝ V := Basis.mk h.linearIndependent h.span_eq_top.ge
  have hb : (b : B → V) = e := Basis.coe_mk _ _
  have h₁ : {v | v ∈ (subword ω.get T).map e} = e '' {i | i ∈ subword ω.get T} := by
    ext v
    exact List.mem_map
  have h₂ (i : B) : i ∈ subword ω.get T ↔ ∃ a ∈ T, ω.get a = i := by
    rw [subword, List.mem_map]
    simp only [Finset.mem_sort]
  rw [h₁, ← hb]
  simp only [Basis.mem_span_image]
  constructor
  · intro h₃ a ha i hi hia
    obtain ⟨a', ha', h₄⟩ := (h₂ i).1 (h₃ hi)
    exact ha (hω.injective_get (h₄.trans hia) ▸ ha')
  · intro h₃ i hi
    obtain ⟨a, rfl⟩ := List.get_of_mem (hω' i)
    by_contra h₄
    exact h₃ a (fun h₅ => h₄ ((h₂ _).2 ⟨a, h₅, rfl⟩)) hi rfl

variable [Finite G] [FiniteDimensional ℝ V] (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω)
  (hw : cs.IsLongest w₀)

include hω hω' hw

theorem sortingRoot_mem (j : Fin (sortingWord cs ω w₀).length) :
    sortingRoot cs e ω w₀ j ∈ roots ρ.range ∧
      sortingRoot cs e ω w₀ j ∈ span ℝ≥0 (Set.range e) := by
  rw [sortingRoot_eq_getElem]
  exact (h.mem_rootSeq_sortingWord_iff hω hω' hw).1 (List.getElem_mem _)

theorem sortingRoot_injective : Function.Injective (sortingRoot cs e ω w₀) := by
  intro a b hab
  rw [sortingRoot_eq_getElem, sortingRoot_eq_getElem] at hab
  exact Fin.ext ((h.nodup_rootSeq_sortingWord hω hω' hw).getElem_inj_iff.1 hab)

theorem exists_sortingRoot_eq {β : V} (hβ : β ∈ roots ρ.range)
    (hβP : β ∈ span ℝ≥0 (Set.range e)) : ∃ j, sortingRoot cs e ω w₀ j = β := by
  obtain ⟨n, hn, h₁⟩ := List.getElem_of_mem
    ((h.mem_rootSeq_sortingWord_iff hω hω' hw).2 ⟨hβ, hβP⟩)
  exact ⟨⟨n, by simpa using hn⟩, by rw [sortingRoot_eq_getElem]; exact h₁⟩

/-- The signs of the form on the roots of two positions. -/
theorem coxForm_sortingRoot {a b : Fin (sortingWord cs ω w₀).length} (hab : a < b) :
    coxForm (coxElt (ω.map e)) (sortingRoot cs e ω w₀ a) (sortingRoot cs e ω w₀ b) ≤ 0 ∧
      0 ≤ coxForm (coxElt (ω.map e)) (sortingRoot cs e ω w₀ b) (sortingRoot cs e ω w₀ a) := by
  rw [sortingRoot_eq_getElem, sortingRoot_eq_getElem]
  exact List.pairwise_iff_getElem.1 (h.pairwise_rootSeq_sortingWord hω hω' hw) _ _ _ _ hab

/-! ### Factorizations of Coxeter elements -/

/-- The signs of the form on the roots of a set of positions in decreasing order. -/
theorem pairwise_reverse_subword (J : Finset (Fin (sortingWord cs ω w₀).length)) :
    (subword (sortingRoot cs e ω w₀) J).reverse.Pairwise fun v w =>
      coxForm (coxElt (ω.map e)) w v ≤ 0 ∧ 0 ≤ coxForm (coxElt (ω.map e)) v w := by
  rw [List.pairwise_reverse, subword, List.pairwise_map]
  exact (Finset.sortedLT_sort J).pairwise.imp fun hab => h.coxForm_sortingRoot hω hω' hw hab

/-- Compatible positions give a cluster list. -/
theorem isClusterList_of_isCompatiblePair {T : Finset (Fin ω.length)}
    {J : Finset (Fin (sortingWord cs ω w₀).length)} (hTJ : IsCompatiblePair cs e ω w₀ T J) :
    IsClusterList ρ.range ((subword ω.get T).map e)
      (subword (sortingRoot cs e ω w₀) J).reverse := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨-, hs⟩ := h.isSimpleList hx hω hω'
  have hK := sublist_subword (e := e) (ω := ω) T
  have hsK := hs.of_sublist hK
  have hmem : ∀ v ∈ (subword (sortingRoot cs e ω w₀) J).reverse,
      v ∈ roots ρ.range ∧ v ∈ posCone ((subword ω.get T).map e) := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := mem_reverse_subword.1 hv
    obtain ⟨h₁, h₂⟩ := h.sortingRoot_mem hω hω' hw j
    refine ⟨h₁, hsK.mem_posCone _ h₁ ?_ (hTJ.1 j hj)⟩
    rw [← posCone_map hω'] at h₂
    exact inner_pos_of_mem_posCone hs.pos h₂ (ne_zero_of_mem_roots h₁)
  refine ⟨hmem, List.Pairwise.imp_of_mem (fun {v w} hv hw₁ h₁ => ?_)
    (h.pairwise_reverse_subword hω hω' hw J)⟩
  have hv' := hsK.mem_movedSpace_of_mem_posCone (hmem v hv).2
  have hw' := hsK.mem_movedSpace_of_mem_posCone (hmem w hw₁).2
  rw [(hs.absLE_of_sublist hK).coxForm_eq hv' hw', (hs.absLE_of_sublist hK).coxForm_eq hw' hv']
  obtain ⟨a, ha, rfl⟩ := mem_reverse_subword.1 hv
  obtain ⟨b, hb, rfl⟩ := mem_reverse_subword.1 hw₁
  exact ⟨le_antisymm h₁.1 (hTJ.2 b hb a ha), h₁.2⟩

/-- **Reduced words of the longest element and compatible roots.** Let `T` be a set of positions of
`ω` and `J` a set of positions of the sorting word of `w₀` with the same number of elements. The
word of `T` and of the complement of `J` is a word of `w₀` if and only if `Tᶜ` and `J` give pairwise
compatible almost positive roots. -/
theorem wordProd_eq_iff_isCompatiblePair {T : Finset (Fin ω.length)}
    {J : Finset (Fin (sortingWord cs ω w₀).length)} (hcard : T.card = J.card) :
    cs.wordProd (subword ω.get T ++ subword (sortingWord cs ω w₀).get Jᶜ) = w₀ ↔
      IsCompatiblePair cs e ω w₀ T J := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList hx hω hω'
  have hK := sublist_subword (e := e) (ω := ω) T
  have hsK := hs.of_sublist hK
  set m := (subword (sortingRoot cs e ω w₀) J).reverse with hm
  have hlen : ((subword ω.get T).map e).length = m.length := by
    rw [List.length_map, length_subword, hm, List.length_reverse, length_subword, hcard]
  have hmem : ∀ v ∈ m, v ∈ roots ρ.range ∧ v ∈ posCone (ω.map e) := fun v hv => by
    obtain ⟨j, -, rfl⟩ := mem_reverse_subword.1 hv
    rw [posCone_map hω']
    exact h.sortingRoot_mem hω hω' hw j
  have key : cs.wordProd (subword ω.get T ++ subword (sortingWord cs ω w₀).get Jᶜ) = w₀ ↔
      coxElt m = coxElt ((subword ω.get T).map e) := by
    rw [← h.injective.eq_iff, cs.wordProd_append, map_mul, h.map_wordProd_subword_compl,
      wordProd_sortingWord hω', h.map_wordProd, ← mul_assoc, mul_eq_right, hm, coxElt_reverse,
      mul_eq_one_iff_eq_inv]
    exact eq_comm
  rw [key]
  constructor
  · intro h₁
    have hrank : movedRank (coxElt m) = m.length := by
      rw [h₁, hsK.movedRank_coxElt, hlen]
    have hle : AbsLE (coxElt m) (coxElt (ω.map e)) := h₁ ▸ hs.absLE_of_sublist hK
    have hsp : movedSpace (coxElt m) = span ℝ {v | v ∈ m} :=
      movedSpace_prod_vrefl (movedRank_prod_eq_length_iff.1 hrank)
    have hcl : IsClusterList ρ.range (ω.map e) m := ⟨hmem,
      ((pairwise_coxForm_eq_zero (fun v hv => ne_zero_of_mem_roots (hmem v hv).1) hle hrank).and
        (h.pairwise_reverse_subword hω hω' hw J)).imp fun h₂ => ⟨h₂.1, h₂.2.2⟩⟩
    refine ⟨fun j hj => ?_, fun a ha b hb => hs.coxForm_nonneg_of_isClusterList hcl
      (mem_reverse_subword.2 ⟨a, ha, rfl⟩) (mem_reverse_subword.2 ⟨b, hb, rfl⟩)⟩
    rw [← hsK.movedSpace_coxElt, ← h₁, hsp]
    exact subset_span (mem_reverse_subword.2 ⟨j, hj, rfl⟩)
  · intro hTJ
    have hcl := h.isClusterList_of_isCompatiblePair hω hω' hw hTJ
    refine AbsLE.eq_of_movedRank_le (hcl.absLE hsK).1 ?_
    rw [hsK.movedRank_coxElt, hsK.movedRank_coxElt_isClusterList hcl, hlen]

/-- **Extension.** Compatible positions are contained in compatible positions of the largest
possible number. -/
theorem exists_isCompatiblePair_card_eq {T : Finset (Fin ω.length)}
    {J : Finset (Fin (sortingWord cs ω w₀).length)} (hTJ : IsCompatiblePair cs e ω w₀ T J) :
    ∃ T' ⊆ T, ∃ J', J ⊆ J' ∧ T'.card = J'.card ∧ IsCompatiblePair cs e ω w₀ T' J' := by
  classical
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList hx hω hω'
  have : Finite ρ.range := Set.finite_range ρ
  have hsK := hs.of_sublist (sublist_subword (e := e) (ω := ω) T)
  have hcl := h.isClusterList_of_isCompatiblePair hω hω' hw hTJ
  obtain ⟨k, m', hk, hm', hlen, hsub⟩ := hsK.exists_isClusterList_length_eq hxr hcl
  obtain ⟨k', hk', rfl⟩ := List.sublist_map_iff.1 hk
  obtain ⟨T', hT', rfl⟩ := sublist_subword_iff.1 hk'
  have hK' := sublist_subword (e := e) (ω := ω) T'
  have hsK' := hs.of_sublist hK'
  have hm'P : ∀ v ∈ m', v ∈ span ℝ≥0 (Set.range e) := fun v hv => by
    rw [← posCone_map hω']
    exact posCone_mono (fun u hu => mem_posCone_of_mem (hK'.subset hu)) (hm'.mem v hv).2
  let J' := Finset.univ.filter fun j => sortingRoot cs e ω w₀ j ∈ m'
  have hJ' : ∀ j, j ∈ J' ↔ sortingRoot cs e ω w₀ j ∈ m' := fun j => by simp [J']
  refine ⟨T', hT', J', fun j hj => (hJ' j).2 (hsub (mem_reverse_subword.2 ⟨j, hj, rfl⟩)), ?_, ?_⟩
  · have h₁ : J'.image (sortingRoot cs e ω w₀) = m'.toFinset := by
      ext v
      rw [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (hJ' j).1 hj
      · intro hv
        obtain ⟨j, rfl⟩ := h.exists_sortingRoot_eq hω hω' hw (hm'.mem v hv).1 (hm'P v hv)
        exact ⟨j, (hJ' j).2 hv, rfl⟩
    rw [← Finset.card_image_of_injective J' (h.sortingRoot_injective hω hω' hw), h₁,
      List.toFinset_card_of_nodup (hsK'.nodup_of_isClusterList hm'), hlen, List.length_map,
      length_subword]
  · refine ⟨fun j hj => posCone_le_span (hm'.mem _ ((hJ' j).1 hj)).2, fun a ha b hb => ?_⟩
    have ha' := (hJ' a).1 ha
    have hb' := (hJ' b).1 hb
    rw [← (hs.absLE_of_sublist hK').coxForm_eq
      (hsK'.mem_movedSpace_of_mem_posCone (hm'.mem _ ha').2)
      (hsK'.mem_movedSpace_of_mem_posCone (hm'.mem _ hb').2)]
    exact hsK'.coxForm_nonneg_of_isClusterList hm' ha' hb'

/-! ### The faces of the cluster complex -/

section Faces

open Finset

/-- The faces of the cluster complex in terms of the positions of the two words. -/
theorem mem_clusterComplex_iff_isCompatiblePair
    {F : Finset (Fin (multiclusterWord cs 1 ω w₀).length)} {T : Finset (Fin ω.length)}
    {J : Finset (Fin (sortingWord cs ω w₀).length)}
    (hT : ∀ a, a ∈ T ↔ leftPos cs ω w₀ a ∉ F) (hJ : ∀ b, b ∈ J ↔ rightPos cs ω w₀ b ∈ F) :
    F ∈ clusterComplex cs ω w₀ ↔ F.Nonempty ∧ IsCompatiblePair cs e ω w₀ T J := by
  rw [clusterComplex, multiclusterComplex, mem_subwordComplex_iff_exists]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨-, S, hS, hred, hprod⟩
    let T' : Finset (Fin ω.length) := univ.filter fun a => leftPos cs ω w₀ a ∈ S
    let J' : Finset (Fin (sortingWord cs ω w₀).length) :=
      univ.filter fun b => rightPos cs ω w₀ b ∉ S
    have hS' : S = T'.map (leftPos cs ω w₀).toEmbedding ∪
        J'ᶜ.map (rightPos cs ω w₀).toEmbedding := by
      ext p
      rw [Finset.mem_union]
      rcases eq_leftPos_or_eq_rightPos p with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have h₁ := mem_map' (leftPos cs ω w₀).toEmbedding (a := a) (s := T')
        constructor
        · exact fun h₂ => Or.inl (h₁.2 (mem_filter.2 ⟨mem_univ _, h₂⟩))
        · rintro (h₂ | h₂)
          · exact (mem_filter.1 (h₁.1 h₂)).2
          · obtain ⟨b, -, h₃⟩ := mem_map.1 h₂
            exact ((leftPos_lt_rightPos a b).ne h₃.symm).elim
      · have h₁ := mem_map' (rightPos cs ω w₀).toEmbedding (a := b) (s := J'ᶜ)
        constructor
        · exact fun h₂ => Or.inr (h₁.2 (Finset.mem_compl.2 fun h₃ => (mem_filter.1 h₃).2 h₂))
        · rintro (h₂ | h₂)
          · obtain ⟨a, -, h₃⟩ := mem_map.1 h₂
            exact ((leftPos_lt_rightPos a b).ne h₃).elim
          · by_contra h₃
            exact Finset.mem_compl.1 (h₁.1 h₂) (mem_filter.2 ⟨mem_univ _, h₃⟩)
    have hw' := hprod
    rw [hS', subword_union_map] at hprod
    have hcard : T'.card = J'.card := by
      have h₁ := card_eq_length hred
      have h₂ := length_subword (q := (multiclusterWord cs 1 ω w₀).get) S
      rw [hS', subword_union_map, List.length_append, length_subword, length_subword, ← hS', h₁,
        hw', card_compl, Fintype.card_fin, ← length_sortingWord hω' w₀] at h₂
      have h₃ := card_le_univ J'
      rw [Fintype.card_fin] at h₃
      omega
    obtain ⟨h₁, h₂⟩ := (h.wordProd_eq_iff_isCompatiblePair hω hω' hw hcard).1 hprod
    have hTT : T' ⊆ T := fun a ha =>
      (hT a).2 (mem_sdiff.1 (hS (mem_filter.1 ha).2)).2
    have hJJ : J ⊆ J' := fun b hb => mem_filter.2 ⟨mem_univ _, fun h₃ =>
      (mem_sdiff.1 (hS h₃)).2 ((hJ b).1 hb)⟩
    refine ⟨fun j hj => ?_, fun a ha b hb => h₂ a (hJJ ha) b (hJJ hb)⟩
    rw [h.mem_span_subword_iff hω hω']
    exact fun a ha => (h.mem_span_subword_iff hω hω' _ _).1 (h₁ j (hJJ hj)) a
      fun h₃ => ha (hTT h₃)
  · intro hTJ
    obtain ⟨T', hT', J', hJ', hcard, hTJ'⟩ := h.exists_isCompatiblePair_card_eq hω hω' hw hTJ
    have hprod := (h.wordProd_eq_iff_isCompatiblePair hω hω' hw hcard).2 hTJ'
    rw [← subword_union_map] at hprod
    refine ⟨subset_univ _, _, fun p hp => mem_sdiff.2 ⟨mem_univ _, ?_⟩,
      isReduced_of_card_eq ?_, hprod⟩
    · rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨a, ha, rfl⟩ := mem_map.1 hp
        exact (hT a).1 (hT' ha)
      · obtain ⟨b, hb, rfl⟩ := mem_map.1 hp
        exact fun h₁ => Finset.mem_compl.1 hb (hJ' ((hJ b).2 h₁))
    · rw [hprod, ← length_subword (q := (multiclusterWord cs 1 ω w₀).get), subword_union_map,
        List.length_append, length_subword, length_subword, card_compl, Fintype.card_fin,
        ← length_sortingWord hω' w₀]
      have h₃ := card_le_univ J'
      rw [Fintype.card_fin] at h₃
      omega

/-- **The vertices of the cluster complex are the almost positive roots**: a position of `ω` with
the letter `i` stands for `-e i`, and a position of the sorting word of the longest element stands
for its root. -/
theorem exists_equiv_almostPositiveRoot :
    ∃ φ : Fin (multiclusterWord cs 1 ω w₀).length ≃ AlmostPositiveRoot ρ e,
      (∀ a, φ (leftPos cs ω w₀ a) = Sum.inl (ω.get a)) ∧
      ∀ b, φ (rightPos cs ω w₀ b) =
        Sum.inr ⟨sortingRoot cs e ω w₀ b, h.sortingRoot_mem hω hω' hw b⟩ := by
  let f : Fin ω.length ⊕ Fin (sortingWord cs ω w₀).length →
      Fin (multiclusterWord cs 1 ω w₀).length :=
    Sum.elim (leftPos cs ω w₀) (rightPos cs ω w₀)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) hab
      · exact congrArg _ ((leftPos cs ω w₀).injective hab)
      · exact ((leftPos_lt_rightPos a b).ne hab).elim
      · exact ((leftPos_lt_rightPos b a).ne hab.symm).elim
      · exact congrArg _ ((rightPos cs ω w₀).injective hab)
    · intro p
      rcases eq_leftPos_or_eq_rightPos p with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr b, hb⟩
  let g : Fin ω.length ⊕ Fin (sortingWord cs ω w₀).length → AlmostPositiveRoot ρ e :=
    Sum.map ω.get fun b => ⟨sortingRoot cs e ω w₀ b, h.sortingRoot_mem hω hω' hw b⟩
  have hg : Function.Bijective g := by
    constructor
    · refine Function.Injective.sumMap hω.injective_get fun a b hab => ?_
      exact h.sortingRoot_injective hω hω' hw (congrArg Subtype.val hab)
    · refine Function.Surjective.sumMap (fun i => ?_) fun β => ?_
      · obtain ⟨a, ha⟩ := List.get_of_mem (hω' i)
        exact ⟨a, ha⟩
      · obtain ⟨b, hb⟩ := h.exists_sortingRoot_eq hω hω' hw β.2.1 β.2.2
        exact ⟨b, Subtype.ext hb⟩
  refine ⟨(Equiv.ofBijective f hf).symm.trans (Equiv.ofBijective g hg), fun a => ?_, fun b => ?_⟩
  · rw [Equiv.trans_apply]
    exact congrArg g ((Equiv.ofBijective f hf).symm_apply_apply (Sum.inl a))
  · rw [Equiv.trans_apply]
    exact congrArg g ((Equiv.ofBijective f hf).symm_apply_apply (Sum.inr b))

/-- **The cluster complex and compatible almost positive roots.** The vertices of the cluster
complex correspond to the almost positive roots, and its faces are the nonempty sets of pairwise
compatible almost positive roots. (C. Ceballos, J.-P. Labbé and C. Stump, *Subword complexes,
cluster complexes, and generalized multi-associahedra*, 2014, with the compatibility in the form
given by the bilinear form of the Coxeter element.) -/
theorem exists_mem_clusterComplex_iff :
    ∃ φ : Fin (multiclusterWord cs 1 ω w₀).length ≃ AlmostPositiveRoot ρ e,
      (∀ a, φ (leftPos cs ω w₀ a) = Sum.inl (ω.get a)) ∧
      ∀ F, F ∈ clusterComplex cs ω w₀ ↔
        F.Nonempty ∧ ∀ a ∈ F, ∀ b ∈ F, IsCompatible ω (φ a) (φ b) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h.exists_equiv_almostPositiveRoot hω hω' hw
  refine ⟨φ, hφ₁, fun F => ?_⟩
  rw [h.mem_clusterComplex_iff_isCompatiblePair hω hω' hw
    (T := univ.filter fun a => leftPos cs ω w₀ a ∉ F)
    (J := univ.filter fun b => rightPos cs ω w₀ b ∈ F) (by simp) (by simp)]
  refine and_congr_right' ?_
  unfold IsCompatiblePair
  simp only [h.mem_span_subword_iff hω hω', mem_filter, mem_univ, true_and, not_not]
  constructor
  · rintro ⟨h₁, h₂⟩ p hp q hq
    rcases eq_leftPos_or_eq_rightPos p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_leftPos_or_eq_rightPos q with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hφ₁, hφ₁]
      trivial
    · rw [hφ₁, hφ₂]
      exact h₁ b hq a hp
    · rw [hφ₁, hφ₂]
      exact h₁ a hp b hq
    · rw [hφ₂, hφ₂]
      exact ⟨h₂ a hp b hq, h₂ b hq a hp⟩
  · intro h₁
    refine ⟨fun b hb a ha => ?_, fun a ha b hb => ?_⟩
    · have h₂ := h₁ _ ha _ hb
      rw [hφ₁, hφ₂] at h₂
      exact h₂
    · have h₂ := h₁ _ ha _ hb
      rw [hφ₂, hφ₂] at h₂
      exact h₂.1

end Faces

end IsOrthogonalRep

section Flag

variable [Finite G] {ω : List B} {w₀ : G} (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω)
  (hw : cs.IsLongest w₀)
include hω hω' hw

/-- **Cluster complexes are flag complexes**: a nonempty set of positions is a face if and only if
all its subsets with one or two elements are faces. -/
theorem mem_clusterComplex_iff_forall_pair
    {F : Finset (Fin (multiclusterWord cs 1 ω w₀).length)} :
    F ∈ clusterComplex cs ω w₀ ↔
      F.Nonempty ∧ ∀ a ∈ F, ∀ b ∈ F, {a, b} ∈ clusterComplex cs ω w₀ := by
  classical
  let _ : Fintype B := ⟨ω.toFinset, fun i => List.mem_toFinset.2 (hω' i)⟩
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  obtain ⟨φ, -, hφ⟩ := h.exists_mem_clusterComplex_iff hω hω' hw
  rw [hφ F]
  refine and_congr_right' ⟨fun h₁ a ha b hb => (hφ _).2 ⟨Finset.insert_nonempty _ _, ?_⟩,
    fun h₁ a ha b hb => ((hφ _).1 (h₁ a ha b hb)).2 a (by simp) b (by simp)⟩
  have h₂ : ∀ p ∈ ({a, b} : Finset (Fin (multiclusterWord cs 1 ω w₀).length)), p ∈ F := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ha
    · exact Finset.mem_singleton.1 hp ▸ hb
  exact fun p hp q hq => h₁ p (h₂ p hp) q (h₂ q hq)

/-- Every position is a vertex of the cluster complex. The number of the vertices is therefore the
number of the reflections plus the number of the simple reflections. -/
theorem singleton_mem_clusterComplex (a : Fin (multiclusterWord cs 1 ω w₀).length) :
    {a} ∈ clusterComplex cs ω w₀ := by
  let _ : Fintype B := by
    classical exact ⟨ω.toFinset, fun i => List.mem_toFinset.2 (hω' i)⟩
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  obtain ⟨φ, -, hφ⟩ := h.exists_mem_clusterComplex_iff hω hω' hw
  refine (hφ _).2 ⟨Finset.singleton_nonempty a, fun p hp q hq => ?_⟩
  obtain rfl := Finset.mem_singleton.1 hp
  obtain rfl := Finset.mem_singleton.1 hq
  rcases φ q with i | β
  · trivial
  · obtain ⟨x, hx⟩ := h.exists_inner_eq_one
    obtain ⟨-, hs⟩ := h.isSimpleList hx hω hω'
    have h₁ := hs.coxForm_self β.2.1 (by rw [IsOrthogonalRep.posCone_map hω']; exact β.2.2)
    constructor <;> rw [h₁] <;> norm_num

end Flag

end TopComb.CoxeterCatalan
