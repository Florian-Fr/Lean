module

public import TopComb.Shelling.ConedComplexes

/-!
# Adding triangles to the base of a coned complex

Let `K` be a pure `d`-dimensional complex that is coned with respect to `A`, with base `Γ`. For a
set `T` of vertices that is disjoint from `A`, *adding `T` to the base* means to replace `K` by the
coning of `Γ ⊔ simplex T` by `A`.

* `TopComb.extendsTo_coning_sup_simplex`: if `T` contains exactly one minimal nonface `F` of `Γ`,
  and `F` has at most `k + 1` elements, then `T` can be added to the base one facet at a time while
  maintaining `k`-decomposability.
* `TopComb.extendsTo_coning_triangle`: **adding a triangle that has at least two edges in the base**
  (Lemma 3.1 of arXiv:2609.32721).
* `TopComb.extendsTo_coning_of_addsTriangle`: **adding a sequence of triangles** (Corollary 3.2 of
  arXiv:2609.32721).

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 3.1.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {V : Type*} [DecidableEq V] {K Γ Γ' : PreAbstractSimplicialComplex V}
  {A F T : Finset V} {𝓕 : Finset (Finset V)} {k d : ℕ}

/-- Adding a set to the base, for families of facets. The set `T` contains exactly one minimal
nonface `F` of `Γ`. -/
theorem FacetDecomposable.exists_extends_coning (h : FacetDecomposable k (d + 1) 𝓕)
    (hK : facetComplex 𝓕 = coning d Γ A) (hA : ∀ S ∈ Γ ⊔ simplex T, Disjoint S A)
    (hF : F.Nonempty) (hFk : #F ≤ k + 1) (hFT : F ⊆ T) (hFΓ : F ∉ Γ)
    (hT : ∀ R ⊆ T, ¬ F ⊆ R → R ∈ augFaces Γ) (hFd : #F ≤ d + 1) (hTA : d + 1 ≤ #T + #A) :
    ∃ 𝓖, FacetExtends (FacetDecomposable k (d + 1)) 𝓕 𝓖 ∧
      facetComplex 𝓖 = coning d (Γ ⊔ simplex T) A := by
  have hAΓ : ∀ S ∈ Γ, Disjoint S A := fun S hS => hA S (mem_sup.2 (.inl hS))
  have hTA' : Disjoint T A := hA T (mem_sup.2 (.inr (mem_simplex.2 ⟨hF.mono hFT, Subset.rfl⟩)))
  have hFA : Disjoint F A := hTA'.mono_left hFT
  obtain ⟨m, hm⟩ : ∃ m, m + #F = d + 1 := ⟨d + 1 - #F, by omega⟩
  set B := (T \ F) ∪ A with hB
  have hBF : Disjoint B F := disjoint_union_left.2 ⟨sdiff_disjoint, hFA.symm⟩
  have hmB : m ≤ #B := by
    rw [hB, card_union_of_disjoint (hTA'.mono_left sdiff_subset), card_sdiff_of_subset hFT]
    have := card_le_card hFT
    omega
  -- the faces that contain `F`
  have hKF : ∀ H ∈ 𝓕, ¬ F ⊆ H := fun H hH hFH => by
    have h1 : F ∈ coning d Γ A := hK ▸ (⟨hF, H, hH, hFH⟩ : F ∈ facetComplex 𝓕)
    have h2 := ((mem_coning hAΓ).1 h1).1.2
    rw [sdiff_eq_self_of_disjoint hFA] at h2
    exact hFΓ ((mem_augFaces_of_nonempty hF).1 h2)
  have hbd : ∀ G ∈ B.powersetCard m, ∀ f ∈ F, ∃ H ∈ 𝓕, G ∪ F.erase f ⊆ H := by
    intro G hG f hf
    obtain ⟨hGB, hGm⟩ := mem_powersetCard.1 hG
    have hfG : f ∉ G := fun h => disjoint_left.1 hBF (hGB h) hf
    rcases (G ∪ F.erase f).eq_empty_or_nonempty with h1 | h1
    · obtain ⟨H, hH⟩ := h.nonempty
      exact ⟨H, hH, h1 ▸ empty_subset H⟩
    have h2 : G ∪ F.erase f ∈ coning d Γ A := by
      refine (mem_coning hAΓ).2 ⟨⟨h1, hT _ ?_ ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
        rcases mem_union.1 hx with hx | hx
        · exact (mem_sdiff.1 ((mem_union.1 (hGB hx)).resolve_right hxA)).1
        · exact hFT (mem_of_mem_erase hx)
      · intro h3
        rcases mem_union.1 (mem_sdiff.1 (h3 hf)).1 with h4 | h4
        exacts [hfG h4, notMem_erase f F h4]
      · have h3 := card_union_le G (F.erase f)
        have := card_erase_le (a := f) (s := F)
        omega
    rw [← hK] at h2
    exact h2.2
  refine ⟨_, h.extends_glue hF hFk hm (facetDecomposable_powersetCard hmB) hKF
    (fun G hG => hBF.mono_left (mem_powersetCard.1 hG).1) hbd, SetLike.ext fun R => ?_⟩
  rw [mem_coning hA]
  constructor
  · rintro ⟨h1, H, h2, h3⟩
    rcases mem_union.1 h2 with h2 | h2
    · have h4 : R ∈ coning d Γ A := hK ▸ (⟨h1, H, h2, h3⟩ : R ∈ facetComplex 𝓕)
      obtain ⟨⟨-, h5⟩, h6⟩ := (mem_coning hAΓ).1 h4
      exact ⟨⟨h1, h5.imp id fun h => mem_sup.2 (.inl h)⟩, h6⟩
    · obtain ⟨G, hG, rfl⟩ := mem_image.1 h2
      obtain ⟨hGB, hGm⟩ := mem_powersetCard.1 hG
      refine ⟨⟨h1, (R \ A).eq_empty_or_nonempty.imp id fun h4 =>
        mem_sup.2 (.inr (mem_simplex.2 ⟨h4, fun x hx => ?_⟩))⟩, ?_⟩
      · obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
        rcases mem_union.1 (h3 hx) with hx | hx
        · exact (mem_sdiff.1 ((mem_union.1 (hGB hx)).resolve_right hxA)).1
        · exact hFT hx
      · rw [← hm, ← hGm]
        exact (card_le_card h3).trans (card_union_le _ _)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases h4 : R \ A ∈ augFaces Γ
    · have h5 : R ∈ facetComplex 𝓕 := hK ▸ (mem_coning hAΓ).2 ⟨⟨h1, h4⟩, h3⟩
      exact ⟨h1, h5.2.imp fun H hH => ⟨mem_union_left _ hH.1, hH.2⟩⟩
    · have h5 : R \ A ⊆ T := by
        rcases h2 with h2 | h2
        · exact absurd (.inl h2) h4
        · exact (mem_simplex.1 ((mem_sup.1 h2).resolve_left fun h => h4 (.inr h))).2
      have h6 : F ⊆ R := (not_imp_comm.1 (hT _ h5) h4).trans sdiff_subset
      have h7 : R \ F ⊆ B := fun x hx => by
        obtain ⟨hxR, hxF⟩ := mem_sdiff.1 hx
        by_cases hxA : x ∈ A
        · exact mem_union_right _ hxA
        · exact mem_union_left _ (mem_sdiff.2 ⟨h5 (mem_sdiff.2 ⟨hxR, hxA⟩), hxF⟩)
      obtain ⟨G, h8, h9, h10⟩ := exists_subsuperset_card_eq h7
        (by rw [card_sdiff_of_subset h6]; omega) hmB
      refine ⟨h1, G ∪ F, mem_union_right _ (mem_image_of_mem (· ∪ F)
        (mem_powersetCard.2 ⟨h9, h10⟩)), ?_⟩
      rw [← sdiff_union_of_subset h6]
      exact union_subset_union_left h8

/-- **Adding a set to the base.** Let `K` be a pure `d`-dimensional `k`-decomposable complex that is
the coning of `Γ` by `A`, and let `T` be a set that is disjoint from `A` and contains exactly one
minimal nonface `F` of `Γ`, where `F` has at most `k + 1` elements. If `d + 1 ≤ #T + #A`, then `K`
can be extended to the coning of `Γ ⊔ simplex T` one facet at a time while maintaining
`k`-decomposability. -/
theorem extendsTo_coning_sup_simplex (h : IsDecomposable k (coning d Γ A))
    (hK : (coning d Γ A).IsPure d) (hne : coning d Γ A ≠ ⊥)
    (hA : ∀ S ∈ Γ ⊔ simplex T, Disjoint S A) (hF : F.Nonempty) (hFk : #F ≤ k + 1) (hFT : F ⊆ T)
    (hFΓ : F ∉ Γ) (hT : ∀ R ⊆ T, ¬ F ⊆ R → R ∈ augFaces Γ) (hFd : #F ≤ d + 1)
    (hTA : d + 1 ≤ #T + #A) :
    ExtendsTo (IsDecomposable k) (coning d Γ A) (coning d (Γ ⊔ simplex T) A) := by
  obtain ⟨𝓕, h1, h2⟩ := h.exists_facetDecomposable hK hne
  obtain ⟨𝓖, h3, h4⟩ := h1.exists_extends_coning h2 hA hF hFk hFT hFΓ hT hFd hTA
  rw [← h2, ← h4]
  exact h3.extendsTo (fun X hX => hX.isDecomposable) h1.card_eq (h3.prop h1).card_eq

/-- The complex `Γ'` is obtained from the complex `Γ` by adding a triangle that is not a face of `Γ`
and has at least two edges in `Γ`: the triangle is `{u, v, w}`, and the edges are `{u, v}` and
`{v, w}`. -/
def AddsTriangle (Γ Γ' : PreAbstractSimplicialComplex V) : Prop :=
  ∃ u v w : V, #{u, v, w} = 3 ∧ {u, v} ∈ Γ ∧ {v, w} ∈ Γ ∧ {u, v, w} ∉ Γ ∧
    Γ' = Γ ⊔ simplex {u, v, w}

/-- A triangle with at least two edges in `Γ` contains exactly one minimal nonface. -/
theorem exists_minimal_of_triangle {u v w : V} (huv : {u, v} ∈ Γ) (hvw : {v, w} ∈ Γ)
    (h : {u, v, w} ∉ Γ) : ∃ F : Finset V, F.Nonempty ∧ F ⊆ {u, v, w} ∧ F ∉ Γ ∧
      ∀ R ⊆ ({u, v, w} : Finset V), ¬ F ⊆ R → R ∈ augFaces Γ := by
  have hsub : ∀ {R S : Finset V}, S ∈ Γ → R ⊆ S → R ∈ augFaces Γ := fun hS hR =>
    augFaces_down _ (.inr hS) _ hR
  by_cases huw : {u, w} ∈ Γ
  · refine ⟨{u, v, w}, insert_nonempty _ _, Subset.rfl, h, fun R hR hFR => ?_⟩
    obtain ⟨x, hx, hxR⟩ := not_subset.1 hFR
    have h1 : ∀ y ∈ R, y = u ∨ y = v ∨ y = w := fun y hy => by simpa using hR hy
    have h2 : ∀ y ∈ R, y ≠ x := fun y hy h => hxR (h ▸ hy)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hsub hvw fun y hy => by simpa using (h1 y hy).resolve_left (h2 y hy)
    · refine hsub huw fun y hy => ?_
      rcases h1 y hy with h | h | h
      exacts [by simp [h], absurd h (h2 y hy), by simp [h]]
    · refine hsub huv fun y hy => ?_
      rcases h1 y hy with h | h | h
      exacts [by simp [h], by simp [h], absurd h (h2 y hy)]
  · refine ⟨{u, w}, insert_nonempty _ _, by intro; simp; tauto, huw, fun R hR hFR => ?_⟩
    have h1 : ∀ y ∈ R, y = u ∨ y = v ∨ y = w := fun y hy => by simpa using hR hy
    by_cases hu : u ∈ R
    · have hw : w ∉ R := fun hw => hFR (insert_subset hu (singleton_subset_iff.2 hw))
      refine hsub huv fun y hy => ?_
      rcases h1 y hy with h | h | h
      exacts [by simp [h], by simp [h], absurd (h ▸ hy) hw]
    · exact hsub hvw fun y hy => by
        simpa using (h1 y hy).resolve_left fun h => hu (h ▸ hy)

theorem AddsTriangle.disjoint (h : AddsTriangle Γ Γ') (hA : ∀ S ∈ Γ, Disjoint S A) :
    ∀ S ∈ Γ', Disjoint S A := by
  obtain ⟨u, v, w, -, huv, hvw, -, rfl⟩ := h
  intro S hS
  refine (mem_sup.1 hS).elim (hA S) fun h => ?_
  have h1 := hA _ huv
  have h2 := hA _ hvw
  refine Disjoint.mono_left (mem_simplex.1 h).2 ?_
  simp only [disjoint_insert_left, disjoint_singleton_left] at h1 h2 ⊢
  exact ⟨h1.1, h2⟩

theorem FacetDecomposable.exists_extends_addsTriangle (h : FacetDecomposable k (d + 1) 𝓕)
    (hd : 2 ≤ d) (hk : 2 ≤ k) (hK : facetComplex 𝓕 = coning d Γ A) (hA : ∀ S ∈ Γ, Disjoint S A)
    (hAd : d - 2 ≤ #A) (hΓ : AddsTriangle Γ Γ') :
    ∃ 𝓖, FacetExtends (FacetDecomposable k (d + 1)) 𝓕 𝓖 ∧ facetComplex 𝓖 = coning d Γ' A := by
  have hA' := hΓ.disjoint hA
  obtain ⟨u, v, w, hc, huv, hvw, hT, rfl⟩ := hΓ
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_minimal_of_triangle huv hvw hT
  have h5 := card_le_card h2
  exact h.exists_extends_coning hK hA' h1 (by omega) h2 h3 h4 (by omega) (by omega)

/-- **Adding a triangle to the base** (Lemma 3.1 of arXiv:2609.32721). Let `d ≥ 2` and `k ≥ 2`, and
let `K` be a pure `d`-dimensional `k`-decomposable complex that is coned with respect to `A`, with
`#A ≥ d - 2` and base `Γ`. Let `{u, v, w}` be a triangle that is not a face of `Γ` such that at
least two of its edges are faces of `Γ`. Then `K` can be extended to the coning of
`Γ ⊔ simplex {u, v, w}` by `A` one facet at a time while maintaining `k`-decomposability. In
particular this coning is `k`-decomposable, and it is coned with respect to `A`. -/
theorem extendsTo_coning_triangle (hd : 2 ≤ d) (hk : 2 ≤ k) (hK : K.IsPure d) (hne : K ≠ ⊥)
    (h : IsDecomposable k K) (hcon : IsConed d K A) (hA : d - 2 ≤ #A)
    (hΓ : AddsTriangle (baseComplex K A) Γ') :
    ExtendsTo (IsDecomposable k) K (coning d Γ' A) ∧ IsDecomposable k (coning d Γ' A) ∧
      (coning d Γ' A).IsPure d ∧ IsConed d (coning d Γ' A) A := by
  obtain ⟨𝓕, h1, h2⟩ := h.exists_facetDecomposable hK hne
  obtain ⟨𝓖, h3, h4⟩ := h1.exists_extends_addsTriangle hd hk (h2.trans hcon)
    disjoint_of_mem_baseComplex hA hΓ
  have h5 := h3.prop h1
  refine ⟨?_, h4 ▸ h5.isDecomposable, h4 ▸ isPure_facetComplex h5.card_eq, ?_⟩
  · rw [← h4, ← h2]
    exact h3.extendsTo (fun X hX => hX.isDecomposable) h1.card_eq h5.card_eq
  · refine isConed_coning (hΓ.disjoint disjoint_of_mem_baseComplex) fun S hS => ?_
    obtain ⟨u, v, w, hc, -, -, -, rfl⟩ := hΓ
    rcases mem_sup.1 hS with hS | hS
    · exact hK.card_le hS.1
    · have := card_le_card (mem_simplex.1 hS).2
      omega

/-- **Adding a sequence of triangles to the base** (Corollary 3.2 of arXiv:2609.32721). Let `d ≥ 2`
and `k ≥ 2`, and let `K` be a pure `d`-dimensional `k`-decomposable complex that is coned with
respect to `A`, with `#A ≥ d - 2`. Let `Γ₁ ⊆ ⋯ ⊆ Γ_m` be a sequence of complexes that starts with
the base of `K`, where every member is obtained from the preceding one by adding a missing triangle
that has at least two edges in it. Then `K` can be extended to the coning of `Γ_m` by `A` one facet
at a time while maintaining `k`-decomposability. -/
theorem extendsTo_coning_of_addsTriangle (hd : 2 ≤ d) (hk : 2 ≤ k) (hK : K.IsPure d) (hne : K ≠ ⊥)
    (h : IsDecomposable k K) (hcon : IsConed d K A) (hA : d - 2 ≤ #A)
    (hΓ : Relation.ReflTransGen AddsTriangle (baseComplex K A) Γ') :
    ExtendsTo (IsDecomposable k) K (coning d Γ' A) := by
  obtain ⟨𝓕, h1, h2⟩ := h.exists_facetDecomposable hK hne
  suffices (∀ S ∈ Γ', Disjoint S A) ∧ ∃ 𝓖, FacetExtends (FacetDecomposable k (d + 1)) 𝓕 𝓖 ∧
      facetComplex 𝓖 = coning d Γ' A by
    obtain ⟨-, 𝓖, h3, h4⟩ := this
    rw [← h4, ← h2]
    exact h3.extendsTo (fun X hX => hX.isDecomposable) h1.card_eq (h3.prop h1).card_eq
  induction hΓ with
  | refl => exact ⟨disjoint_of_mem_baseComplex, 𝓕, .refl _ _, h2.trans hcon⟩
  | tail _ hstep ih =>
    obtain ⟨h3, 𝓖, h4, h5⟩ := ih
    obtain ⟨𝓖', h6, h7⟩ := (h4.prop h1).exists_extends_addsTriangle hd hk h5 h3 hA hstep
    exact ⟨hstep.disjoint h3, 𝓖', h4.trans h6, h7⟩

end TopComb
