module

public import TopComb.Combinatorics.Pseudomanifold.Stacking
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Rainbow facets and vertex degrees of the boundary

Let `K` be a finite weak `(n + 1)`-pseudomanifold whose boundary is a carried subdivision of a
closed `n`-pseudomanifold `B` (`n ≥ 1`), and let `c` be a Sperner coloring of `K` by the vertices
of `B`. The rainbow facets of `K` have at least

`f₀(B) + ⌈δ / (n + 1)⌉ - (n + 2)`

pairwise distinct color sets, where `f₀(B)` is the number of vertices of `B` and `δ` is the least
degree of a vertex in the graph of `B`. For triangulations of polytopes this is the bound of
F. Meunier, *Sperner labellings: a combinatorial approach*, J. Combin. Theory Ser. A 113 (2006),
1462-1475, in the form in which it is quoted by O. R. Musin, *Extensions of Sperner and Tucker's
lemma for manifolds*, arXiv:1212.1899, Theorem 1.3 (with `d = n + 1`: at least
`n + ⌈minᵢ dᵢ / d⌉ - d - 1` rainbow simplices with pairwise different color sets).

* `exists_card_biUnion_add_card_filter_le`: in a strongly connected family `D` of `(k + 1)`-sets
  there is a point `v` with `|⋃ D| + |{S ∈ D | v ∈ S}| ≤ |D| + k + 1`. Order the sets so that each
  one adds at most one point; the sets before the last added point `v` do not contain `v`.
* `even_card_filter_odd`: the mod 2 boundary of the mod 2 boundary of a family of `(k + 1)`-sets
  vanishes.
* `exists_stronglyConnected_subfamily`: if the mod 2 boundary of a family of `(n + 2)`-sets is the
  set of facets of a closed pseudomanifold `B`, then a strongly connected subfamily has the same
  boundary.
* `odd_card_filter_iff`: the color sets that occur on an odd number of rainbow facets form a
  family whose mod 2 boundary is the set of facets of `B`.
* `exists_numVertices_add_degree_le_rainbowColorSets`,
  `numVertices_add_le_rainbowColorSets`: the bound.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace TopComb.Pseudomanifold

variable {ι β : Type*} [DecidableEq β]

/-! ### Strongly connected families of sets -/

section Family

variable {k : ℕ}

/-- Two members of the family `D` with at least `k` common points. -/
def FamilyAdj (D : Finset (Finset β)) (k : ℕ) (S T : Finset β) : Prop :=
  S ∈ D ∧ T ∈ D ∧ k ≤ (S ∩ T).card

/-- **Covering by a strongly connected family.** Let `D` be a nonempty finite family of
`(k + 1)`-element sets such that any two members are joined by a chain of members in which
consecutive sets share at least `k` points. Then some point `v` of the union satisfies
`|⋃ D| + |{S ∈ D | v ∈ S}| ≤ |D| + k + 1`. -/
theorem exists_card_biUnion_add_card_filter_le {D : Finset (Finset β)}
    (hcard : ∀ S ∈ D, S.card = k + 1) (hne : D.Nonempty)
    (hconn : ∀ S ∈ D, ∀ T ∈ D, Relation.ReflTransGen (FamilyAdj D k) S T) :
    ∃ v ∈ D.biUnion id, (D.biUnion id).card + (D.filter (v ∈ ·)).card ≤ D.card + k + 1 := by
  classical
  obtain ⟨S₀, hS₀⟩ := hne
  set V := D.biUnion id with hV
  let 𝒞 := D.powerset.filter fun C =>
    S₀ ∈ C ∧ (C.biUnion id).card ≤ C.card + k ∧ C.biUnion id ≠ V
  by_cases hC : 𝒞.Nonempty
  · obtain ⟨C, hC𝒞, hmax⟩ := 𝒞.exists_max_image Finset.card hC
    obtain ⟨hCD, hS₀C, hCc, hCV⟩ : C ⊆ D ∧ S₀ ∈ C ∧ (C.biUnion id).card ≤ C.card + k ∧
        C.biUnion id ≠ V := by simpa [𝒞] using hC𝒞
    obtain ⟨T, hTD, hTC⟩ : ∃ T ∈ D, T ∉ C := by
      by_contra h
      push Not at h
      exact hCV (by rw [hV, Finset.Subset.antisymm hCD h])
    obtain ⟨S, T, hST, hSC, hTC⟩ :=
      exists_step_of_reflTransGen (p := (· ∈ C)) (hconn S₀ hS₀ T hTD) hS₀C hTC
    have hsub : (insert T C).biUnion id ⊆ C.biUnion id ∪ (T \ S) := by
      intro x hx
      rw [Finset.biUnion_insert, Finset.mem_union] at hx
      rcases hx with hx | hx
      · by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSC, hxS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      · exact Finset.mem_union_left _ hx
    have h1 : (T \ S).card ≤ 1 := by
      have h2 := Finset.card_sdiff_add_card_inter T S
      have h3 := hST.2.2
      rw [Finset.inter_comm] at h3
      have h4 := hcard T hST.2.1
      omega
    have h5 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h6 : (insert T C).card = C.card + 1 := Finset.card_insert_of_notMem hTC
    have h7 : (insert T C).biUnion id = V := by
      by_contra h
      have hmem : insert T C ∈ 𝒞 := by
        simp only [𝒞, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hST.2.1 hCD, Finset.mem_insert_of_mem hS₀C, by omega, h⟩
      have := hmax _ hmem
      omega
    rw [h7] at h5
    obtain ⟨v, hvV, hvC⟩ : ∃ v ∈ V, v ∉ C.biUnion id := by
      by_contra h
      push Not at h
      exact hCV (Finset.Subset.antisymm (Finset.biUnion_subset_biUnion_of_subset_left _ hCD) h)
    refine ⟨v, hvV, ?_⟩
    have h8 : Disjoint C (D.filter (v ∈ ·)) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      exact hvC (Finset.mem_biUnion.mpr ⟨S, hS, (Finset.mem_filter.mp hS').2⟩)
    have h9 := Finset.card_le_card (Finset.union_subset hCD (Finset.filter_subset (v ∈ ·) D))
    rw [Finset.card_union_of_disjoint h8] at h9
    omega
  · have h1 : S₀ = V := by
      by_contra h
      refine hC ⟨{S₀}, ?_⟩
      simp only [𝒞, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
        Finset.mem_singleton, Finset.singleton_biUnion, id, Finset.card_singleton, true_and]
      exact ⟨hS₀, by rw [hcard S₀ hS₀]; omega, h⟩
    have h2 := hcard S₀ hS₀
    obtain ⟨v, hv⟩ : S₀.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨v, h1 ▸ hv, ?_⟩
    have := Finset.card_filter_le D (v ∈ ·)
    rw [← h1]
    omega

/-- If every point of `N` lies with `v` in a common member of the family `D` of `(k + 1)`-sets,
then `|N| ≤ k |{S ∈ D | v ∈ S}|`. -/
theorem card_le_mul_card_filter {D : Finset (Finset β)} (hcard : ∀ S ∈ D, S.card = k + 1) {v : β}
    {N : Finset β} (hN : ∀ x ∈ N, x ≠ v ∧ ∃ S ∈ D, v ∈ S ∧ x ∈ S) :
    N.card ≤ k * (D.filter (v ∈ ·)).card := by
  have hsub : N ⊆ (D.filter (v ∈ ·)).biUnion fun S => S.erase v := by
    intro x hx
    obtain ⟨hxv, S, hS, hvS, hxS⟩ := hN x hx
    exact Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_filter.mpr ⟨hS, hvS⟩, Finset.mem_erase.mpr ⟨hxv, hxS⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun S hS => ?_
  obtain ⟨hSD, hvS⟩ := Finset.mem_filter.mp hS
  rw [Finset.card_erase_of_mem hvS, hcard S hSD]
  omega

/-- The `(k + 1)`-element sets between a `k`-element set and a `(k + 2)`-element set: there are
two. -/
theorem card_filter_between {V ρ S : Finset β} (hSV : S ⊆ V) (hρS : ρ ⊆ S)
    (hρ : ρ.card = k) (hS : S.card = k + 2) :
    ((V.powersetCard (k + 1)).filter fun σ => ρ ⊆ σ ∧ σ ⊆ S).card = 2 := by
  have h : ((V.powersetCard (k + 1)).filter fun σ => ρ ⊆ σ ∧ σ ⊆ S) = (S \ ρ).image S.erase := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨-, hσ⟩, hρσ, hσS⟩
      obtain ⟨x, hxS, hxσ⟩ : ∃ x ∈ S, x ∉ σ := by
        by_contra h
        push Not at h
        have := Finset.card_le_card (show S ⊆ σ from h)
        omega
      refine ⟨x, ⟨hxS, fun h => hxσ (hρσ h)⟩, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · exact Finset.subset_erase.mpr ⟨hσS, hxσ⟩
      · rw [Finset.card_erase_of_mem hxS]
        omega
    · rintro ⟨x, ⟨hxS, hxρ⟩, rfl⟩
      exact ⟨⟨(Finset.erase_subset _ _).trans hSV, by rw [Finset.card_erase_of_mem hxS]; omega⟩,
        Finset.subset_erase.mpr ⟨hρS, hxρ⟩, Finset.erase_subset _ _⟩
  rw [h, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hρS]
  · omega
  · exact (Finset.erase_injOn S).mono (by simp)

/-- **The mod 2 boundary has mod 2 boundary zero.** Let `D` be a finite family of `(k + 2)`-sets
and `ρ` a `k`-set. The number of `(k + 1)`-sets that contain `ρ` and lie in an odd number of
members of `D` is even. -/
theorem even_card_filter_odd {D : Finset (Finset β)} (hcard : ∀ S ∈ D, S.card = k + 2)
    {ρ : Finset β} (hρ : ρ.card = k) :
    Even (((D.biUnion id).powersetCard (k + 1)).filter fun σ =>
      ρ ⊆ σ ∧ Odd (D.filter (σ ⊆ ·)).card).card := by
  classical
  set P := ((D.biUnion id).powersetCard (k + 1)).filter (ρ ⊆ ·) with hP
  have h1 : Even (∑ σ ∈ P, (D.filter (σ ⊆ ·)).card) := by
    have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := D) (r := fun σ S => σ ⊆ S)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h2
    rw [h2]
    refine Finset.even_sum _ fun S hS => ?_
    rw [hP, Finset.filter_filter]
    by_cases hρS : ρ ⊆ S
    · rw [card_filter_between (V := D.biUnion id) (S := S)
        (Finset.subset_biUnion_of_mem id hS) hρS hρ (hcard S hS)]
      exact even_two
    · rw [Finset.filter_eq_empty_iff.mpr fun σ _ h => hρS (h.1.trans h.2)]
      simp
  rw [← Finset.filter_filter, ← Nat.not_odd_iff_even, ← hP, ← Finset.odd_sum_iff_odd_card_odd,
    Nat.not_odd_iff_even]
  exact h1

end Family

/-! ### A strongly connected family with the same boundary -/

section Boundary

variable {B : PreAbstractSimplicialComplex β} {n : ℕ}

/-- **A strongly connected family with boundary `B`.** Let `B` be a closed `n`-pseudomanifold,
`n ≥ 1`, and `D` a finite family of `(n + 2)`-sets such that an `(n + 1)`-set lies in an odd
number of members of `D` if and only if it is a facet of `B`. Then there is a nonempty strongly
connected subfamily `D'` of `D` such that every facet of `B` lies in a member of `D'`. -/
theorem exists_stronglyConnected_subfamily (hn : 1 ≤ n) (hB : IsClosedPseudomanifold B n)
    (hne : ∃ σ ∈ B, σ.card = n + 1) {D : Finset (Finset β)} (hcard : ∀ S ∈ D, S.card = n + 2)
    (hD : ∀ σ : Finset β, σ.card = n + 1 → (Odd (D.filter (σ ⊆ ·)).card ↔ σ ∈ B)) :
    ∃ D' ⊆ D, D'.Nonempty ∧
      (∀ S ∈ D', ∀ T ∈ D', Relation.ReflTransGen (FamilyAdj D' (n + 1)) S T) ∧
      ∀ σ ∈ B, σ.card = n + 1 → ∃ S ∈ D', σ ⊆ S := by
  classical
  obtain ⟨σ₀, hσ₀, hσ₀c⟩ := hne
  have hex : ∀ σ ∈ B, σ.card = n + 1 → ∃ S ∈ D, σ ⊆ S := by
    intro σ hσ hσc
    obtain ⟨S, hS⟩ := Finset.card_pos.mp ((hD σ hσc).mpr hσ).pos
    exact ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
  obtain ⟨S₀, hS₀, hσS₀⟩ := hex σ₀ hσ₀ hσ₀c
  set D' := D.filter fun S => Relation.ReflTransGen (FamilyAdj D (n + 1)) S₀ S with hD'
  have hS₀' : S₀ ∈ D' := Finset.mem_filter.mpr ⟨hS₀, Relation.ReflTransGen.refl⟩
  have hsymm : ∀ {S T}, FamilyAdj D' (n + 1) S T → FamilyAdj D' (n + 1) T S := fun h =>
    ⟨h.2.1, h.1, by rw [Finset.inter_comm]; exact h.2.2⟩
  have hreach : ∀ S ∈ D', Relation.ReflTransGen (FamilyAdj D' (n + 1)) S₀ S := by
    intro S hS
    have h := (Finset.mem_filter.mp hS).2
    clear hS
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail T U hT hTU ih =>
      exact ih.tail ⟨Finset.mem_filter.mpr ⟨hTU.1, hT⟩,
        Finset.mem_filter.mpr ⟨hTU.2.1, hT.tail hTU⟩, hTU.2.2⟩
  -- a set on a member of `D'` lies in the same members of `D` and of `D'`
  have hsame : ∀ σ : Finset β, σ.card = n + 1 → (∃ S ∈ D', σ ⊆ S) →
      D'.filter (σ ⊆ ·) = D.filter (σ ⊆ ·) := by
    rintro σ hσ ⟨S, hS, hσS⟩
    refine Finset.Subset.antisymm (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) ?_
    intro T hT
    obtain ⟨hTD, hσT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hSD, hSr⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hTD, hSr.tail ⟨hSD, hTD, ?_⟩⟩, hσT⟩
    rw [← hσ]
    exact Finset.card_le_card (Finset.subset_inter hσS hσT)
  have hodd : ∀ σ : Finset β, σ.card = n + 1 →
      (Odd (D'.filter (σ ⊆ ·)).card ↔ σ ∈ B ∧ ∃ S ∈ D', σ ⊆ S) := by
    intro σ hσ
    constructor
    · intro h
      obtain ⟨S, hS⟩ := Finset.card_pos.mp h.pos
      have hSex : ∃ S ∈ D', σ ⊆ S := ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
      rw [hsame σ hσ hSex, hD σ hσ] at h
      exact ⟨h, hSex⟩
    · rintro ⟨h, hSex⟩
      rwa [hsame σ hσ hSex, hD σ hσ]
  refine ⟨D', Finset.filter_subset _ _, ⟨S₀, hS₀'⟩, fun S hS T hT => ?_, fun σ hσ hσc => ?_⟩
  · refine Relation.ReflTransGen.trans ?_ (hreach T hT)
    have : Std.Symm (FamilyAdj D' (n + 1)) := ⟨fun _ _ => hsymm⟩
    exact symm (hreach S hS)
  · by_contra hσD'
    have hpath := ((isPseudomanifold_def B n).mp hB.isPseudomanifold).2 ⟨σ₀, hσ₀, hσ₀c⟩
      ⟨σ, hσ, hσc⟩
    obtain ⟨⟨σ₁, hσ₁, hσ₁c⟩, ⟨σ₂, hσ₂, hσ₂c⟩, hadj, h1, h2⟩ :=
      exists_step_of_reflTransGen (p := fun σ => ∃ S ∈ D', σ.1 ⊆ S) hpath ⟨S₀, hS₀', hσS₀⟩ hσD'
    simp only at h1 h2
    obtain ⟨hne12, hint⟩ : σ₁ ≠ σ₂ ∧ (σ₁ ∩ σ₂).card = n :=
      ridgeAdjacent_iff_card_inter.mp hadj
    have hρ : B.IsRidge n (σ₁ ∩ σ₂) := isRidge_iff.mpr
      ⟨mem_of_mem_of_subset hσ₁ Finset.inter_subset_left (Finset.card_pos.mp (by omega)), hint⟩
    have h3 := (isInteriorRidge_iff_ncard_of_finite hB.finite).mp
      (isInteriorRidge_of_closed hB.isWeakPseudomanifold hB.2 hρ)
    have hinc : ({σ₁, σ₂} : Set (Finset β)) = B.incidentFacets n (σ₁ ∩ σ₂) := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
        (finite_incidentFacets_of_finite_faces hB.finite _ _)
      · rintro x (rfl | rfl)
        · exact mem_incidentFacets_iff.mpr ⟨hσ₁, Finset.inter_subset_left, hσ₁c⟩
        · exact mem_incidentFacets_iff.mpr ⟨hσ₂, Finset.inter_subset_right, hσ₂c⟩
      · rw [h3.2, Set.ncard_pair hne12]
    have h4 := even_card_filter_odd (D := D') (fun S hS => hcard S (Finset.mem_filter.mp hS).1)
      hint
    have h5 : (((D'.biUnion id).powersetCard (n + 1)).filter fun σ =>
        σ₁ ∩ σ₂ ⊆ σ ∧ Odd (D'.filter (σ ⊆ ·)).card) = {σ₁} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨-, hc⟩, hsub, ho⟩
        obtain ⟨hσB, hσD⟩ := (hodd σ hc).mp ho
        have : σ ∈ ({σ₁, σ₂} : Set (Finset β)) := by
          rw [hinc]
          exact mem_incidentFacets_iff.mpr ⟨hσB, hsub, hc⟩
        rcases this with h | h
        · exact h
        · exact absurd (h ▸ hσD) h2
      · rintro rfl
        obtain ⟨S, hS, hσS⟩ := h1
        exact ⟨⟨hσS.trans (Finset.subset_biUnion_of_mem id hS), hσ₁c⟩, Finset.inter_subset_left,
          (hodd σ hσ₁c).mpr ⟨hσ₁, S, hS, hσS⟩⟩
    rw [h5, Finset.card_singleton] at h4
    exact Nat.not_even_one h4

end Boundary

/-! ### Color sets of rainbow facets -/

section Sperner

variable {K : PreAbstractSimplicialComplex ι} {B : PreAbstractSimplicialComplex β}
  {κ : ι → Finset β} {c : ι → β} {n : ℕ}

/-- **Door counting.** Let `K` be a finite weak `(n + 1)`-pseudomanifold with a coloring `c` of its
vertices and let `σ` be a set of `n + 1` colors. The number of rainbow facets of `K` whose colors
contain `σ` and the number of boundary ridges with color set `σ` have the same parity. -/
theorem ncard_rainbowFacet_superset_mod_two (hK : K.IsWeakPseudomanifold (n + 1))
    (hKfin : K.faces.Finite) (c : ι → β) {σ : Finset β} (hσ : σ.card = n + 1) :
    Set.ncard {F | IsRainbowFacet K (n + 1) c F ∧ σ ⊆ F.image c} % 2 =
      Set.ncard {ρ | K.IsBoundaryRidge (n + 1) ρ ∧ ρ.image c = σ} % 2 := by
  have hpar := ncard_isPanchromatic_mod_two_eq (by omega) hK hKfin (recolor σ hσ ∘ c)
  have h1 : {F | F ∈ K ∧ IsPanchromatic (n + 1) (recolor σ hσ ∘ c) F} =
      {F | IsRainbowFacet K (n + 1) c F ∧ σ ⊆ F.image c} := by
    ext F
    simp only [Set.mem_ofPred_eq, isPanchromatic_iff, IsRainbowFacet, coe_image_comp_recolor]
    rw [← Finset.coe_univ, Finset.coe_inj]
    constructor
    · rintro ⟨hF, hFc, himg⟩
      have h2 : σ ⊆ F.image c := by
        intro b hb
        have hmem : recolor σ hσ b ∈ (F.image c).image (recolor σ hσ) := himg ▸ Finset.mem_univ _
        obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp hmem
        have hyσ : y ∈ σ := by
          by_contra hyσ
          exact recolor_ne_last hσ hb (hyb ▸ recolor_of_notMem hσ hyσ)
        rwa [← recolor_injOn hσ hyσ hb hyb]
      have h3 := Finset.card_image_le (s := F.image c) (f := recolor σ hσ)
      have h4 := Finset.card_image_le (s := F) (f := c)
      rw [himg, Finset.card_univ, Fintype.card_fin] at h3
      exact ⟨⟨hF, hFc, by omega⟩, h2⟩
    · rintro ⟨⟨hF, hFc, hic⟩, hsub⟩
      refine ⟨hF, hFc, ?_⟩
      obtain ⟨u, hu, huσ⟩ : ∃ u ∈ F.image c, u ∉ σ := by
        by_contra h
        push Not at h
        have := Finset.card_le_card (show F.image c ⊆ σ from h)
        omega
      have h2 : insert u σ = F.image c := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hu hsub) (by rw [Finset.card_insert_of_notMem huσ]; omega)
      exact (image_recolor_eq_univ_iff hσ huσ h2.ge).mpr h2.symm
  have h2 : {ρ | K.IsBoundaryRidge (n + 1) ρ ∧ IsSpernerDoor (n + 1) (recolor σ hσ ∘ c) ρ} =
      {ρ | K.IsBoundaryRidge (n + 1) ρ ∧ ρ.image c = σ} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, isSpernerDoor_iff]
    have hdoor : (recolor σ hσ ∘ c) '' (ρ : Set ι) = Set.univ \ {Fin.last (n + 1)} ↔
        ρ.image c = σ := by
      rw [coe_image_comp_recolor, ← image_recolor_eq_erase_iff hσ, ← Finset.coe_inj,
        Finset.coe_erase, Finset.coe_univ]
    rw [hdoor]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (isRidge_iff.mp (isBoundaryRidge_iff.mp h.1).1).2,
      h.2⟩⟩
  rwa [h1, h2] at hpar

/-- **The boundary of the family of color sets.** Let `∂K` be a carried subdivision of the pure
`n`-dimensional complex `B`, with a Sperner coloring `c`. A set `σ` of `n + 1` colors is contained
in the color sets of an odd number of rainbow facets of `K` if and only if it is a facet of `B`. -/
theorem odd_ncard_rainbowFacet_superset_iff (hK : K.IsWeakPseudomanifold (n + 1))
    (hKfin : K.faces.Finite) (hB : B.IsPure n)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ c) {σ : Finset β}
    (hσ : σ.card = n + 1) :
    Odd (Set.ncard {F | IsRainbowFacet K (n + 1) c F ∧ σ ⊆ F.image c}) ↔ σ ∈ B := by
  rw [Nat.odd_iff, ncard_rainbowFacet_superset_mod_two hK hKfin c hσ, ← Nat.odd_iff]
  have hτ : ∀ {ρ}, K.IsBoundaryRidge (n + 1) ρ → ρ.image c = σ →
      σ ∈ B ∧ ρ ∈ carriedSub (K.pseudomanifoldBoundary (n + 1)) κ σ := by
    intro ρ hb himg
    have hρ := mem_pseudomanifoldBoundary_of_isBoundaryRidge hb
    obtain ⟨τ, hτ, hsub⟩ := hL.exists_carrier ρ hρ
    have hστ : σ ⊆ τ := himg ▸ hc.image_subset ⟨hρ, hsub⟩
    have hτσ : τ = σ := (Finset.eq_of_subset_of_card_le hστ
      (by rw [hσ]; exact hB.card_le hτ)).symm
    subst hτσ
    exact ⟨hτ, hρ, hsub⟩
  constructor
  · intro h
    obtain ⟨ρ, hb, himg⟩ := Set.nonempty_of_ncard_ne_zero (fun h0 => by
      rw [h0] at h
      exact Nat.not_odd_zero h)
    exact (hτ hb himg).1
  · intro hσB
    have h := hL.odd_ncard_rainbow hc hσB
    convert h using 3
    ext ρ
    constructor
    · rintro ⟨hb, himg⟩
      exact ⟨(hτ hb himg).2, by rw [(isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1).2, hσ], himg⟩
    · rintro ⟨hρ, hcard, himg⟩
      exact ⟨isBoundaryRidge_of_mem_pseudomanifoldBoundary hρ.1 (by rw [hcard, hσ]), himg⟩

/-- The color sets that occur on an odd number of rainbow facets. A set of `n + 1` colors lies in
an odd number of them if and only if it lies in the color sets of an odd number of rainbow
facets. -/
theorem exists_family_odd_card_filter_iff (hKfin : K.faces.Finite) (c : ι → β) :
    ∃ D : Finset (Finset β), (D : Set (Finset β)) ⊆ rainbowColorSets K (n + 1) c ∧
      ∀ σ : Finset β, Odd (D.filter (σ ⊆ ·)).card ↔
        Odd (Set.ncard {F | IsRainbowFacet K (n + 1) c F ∧ σ ⊆ F.image c}) := by
  classical
  set 𝓕 := hKfin.toFinset.filter fun F => IsRainbowFacet K (n + 1) c F with h𝓕
  have hmem : ∀ F, F ∈ 𝓕 ↔ IsRainbowFacet K (n + 1) c F := fun F => by
    rw [h𝓕, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  refine ⟨(𝓕.image fun F => F.image c).filter fun S =>
    Odd (𝓕.filter fun F => F.image c = S).card, ?_, fun σ => ?_⟩
  · intro S hS
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).1
    exact ⟨F, (hmem F).mp hF, rfl⟩
  · have h1 : {F | IsRainbowFacet K (n + 1) c F ∧ σ ⊆ F.image c} =
        ((𝓕.filter fun F => σ ⊆ F.image c : Finset _) : Set (Finset ι)) := by
      ext F
      simp [hmem]
    have hmaps : ∀ F ∈ 𝓕.filter fun F => σ ⊆ F.image c,
        F.image c ∈ (𝓕.image fun F : Finset ι => F.image c).filter (σ ⊆ ·) := fun F hF =>
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hF).1,
        (Finset.mem_filter.mp hF).2⟩
    have h2 : ((𝓕.image fun F : Finset ι => F.image c).filter fun S =>
        Odd (𝓕.filter fun F => F.image c = S).card).filter (σ ⊆ ·) =
        ((𝓕.image fun F : Finset ι => F.image c).filter (σ ⊆ ·)).filter fun S =>
          Odd ((𝓕.filter fun F => σ ⊆ F.image c).filter fun F => F.image c = S).card := by
      rw [Finset.filter_comm]
      refine Finset.filter_congr fun S hS => ?_
      have hσS := (Finset.mem_filter.mp hS).2
      refine iff_of_eq (congrArg (fun s : Finset (Finset ι) => Odd s.card) ?_)
      ext F
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hσS⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h1, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.odd_sum_iff_odd_card_odd, h2]

/-- **Meunier's lower bound for the number of rainbow facets.** Let `K` be a finite weak
`(n + 1)`-pseudomanifold, `n ≥ 1`, whose boundary is a carried subdivision of a closed
`n`-pseudomanifold `B`, and let `c` be a Sperner coloring of `K` by the vertices of `B`. For some
vertex `v` of `B`, the rainbow facets of `K` have at least
`f₀(B) + ⌈deg v / (n + 1)⌉ - (n + 2)` pairwise distinct color sets
(F. Meunier, *Sperner labellings: a combinatorial approach*, J. Combin. Theory Ser. A 113
(2006)). -/
theorem exists_numVertices_add_degree_le_rainbowColorSets (hn : 1 ≤ n)
    (hK : K.IsWeakPseudomanifold (n + 1)) (hKfin : K.faces.Finite)
    (hB : IsClosedPseudomanifold B n) (hne : ∃ σ, σ ∈ B)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ c)
    (hcB : ∀ x, ({x} : Finset ι) ∈ K → ({c x} : Finset β) ∈ B) :
    ∃ v, ({v} : Finset β) ∈ B ∧
      Set.ncard {x | ({x} : Finset β) ∈ B} + degree B v ⌈/⌉ (n + 1) ≤
        (rainbowColorSets K (n + 1) c).ncard + (n + 2) := by
  classical
  have hpure := isPure_iff.mp hB.isWeakPseudomanifold.isPure
  obtain ⟨D, hDsub, hD⟩ := exists_family_odd_card_filter_iff (n := n) hKfin c
  have hDcard : ∀ S ∈ D, S.card = n + 2 := by
    intro S hS
    obtain ⟨F, hF, rfl⟩ := hDsub (Finset.mem_coe.mpr hS)
    exact hF.2.2
  obtain ⟨D', hD'D, hD'ne, hconn, hcov⟩ := exists_stronglyConnected_subfamily hn hB
    (by obtain ⟨σ, hσ⟩ := hne; obtain ⟨τ, hτ, -, hτc⟩ := hpure σ hσ; exact ⟨τ, hτ, hτc⟩) hDcard
    (fun σ hσ => (hD σ).trans (odd_ncard_rainbowFacet_superset_iff hK hKfin
      hB.isWeakPseudomanifold.isPure hL hc hσ))
  have hV : ((D'.biUnion id : Finset β) : Set β) = {x | ({x} : Finset β) ∈ B} := by
    ext x
    simp only [Finset.coe_biUnion, id, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, hx⟩
      obtain ⟨F, hF, rfl⟩ := hDsub (Finset.mem_coe.mpr (hD'D hS))
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hcB y (singleton_mem_of_mem hF.1 hy)
    · intro hx
      obtain ⟨τ, hτ, hxτ, hτc⟩ := hpure _ hx
      obtain ⟨S, hS, hτS⟩ := hcov τ hτ hτc
      exact ⟨S, hS, hτS (Finset.singleton_subset_iff.mp hxτ)⟩
  obtain ⟨v, hv, hle⟩ := exists_card_biUnion_add_card_filter_le
    (fun S hS => hDcard S (hD'D hS)) hD'ne hconn
  have hvB : ({v} : Finset β) ∈ B := by
    have : v ∈ ((D'.biUnion id : Finset β) : Set β) := hv
    rwa [hV] at this
  refine ⟨v, hvB, ?_⟩
  have hNfin : {x | ({x} : Finset β) ∈ link B {v}}.Finite := by
    refine ((D'.biUnion id).finite_toSet).subset fun x hx => ?_
    rw [hV]
    exact (mem_link_nonempty.mp hx).2.2 |> fun h =>
      mem_of_mem_of_subset h Finset.subset_union_left (Finset.singleton_nonempty x)
  have hdeg : degree B v ≤ (n + 1) * (D'.filter (v ∈ ·)).card := by
    unfold degree
    rw [Set.ncard_eq_toFinset_card _ hNfin]
    refine card_le_mul_card_filter (fun S hS => hDcard S (hD'D hS)) fun x hx => ?_
    obtain ⟨-, hdisj, hmem⟩ := mem_link_nonempty.mp (hNfin.mem_toFinset.mp hx)
    obtain ⟨τ, hτ, hsub, hτc⟩ := hpure _ hmem
    obtain ⟨S, hS, hτS⟩ := hcov τ hτ hτc
    refine ⟨fun h => ?_, S, hS, hτS (hsub (by simp)), hτS (hsub (by simp))⟩
    subst h
    simp at hdisj
  have h1 : degree B v ⌈/⌉ (n + 1) ≤ (D'.filter (v ∈ ·)).card :=
    (ceilDiv_le_iff_le_smul (Nat.succ_pos n)).mpr hdeg
  have h2 : (D'.card : ℕ) ≤ (rainbowColorSets K (n + 1) c).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard ((Finset.coe_subset.mpr hD'D).trans hDsub)
      (finite_rainbowColorSets hKfin c)
  rw [← hV, Set.ncard_coe_finset]
  omega

/-- **Meunier's lower bound, minimal degree.** In the situation of
`exists_numVertices_add_degree_le_rainbowColorSets`, if every vertex of `B` lies on at least `δ`
edges, the rainbow facets of `K` have at least `f₀(B) + ⌈δ / (n + 1)⌉ - (n + 2)` pairwise distinct
color sets. -/
theorem numVertices_add_le_rainbowColorSets (hn : 1 ≤ n)
    (hK : K.IsWeakPseudomanifold (n + 1)) (hKfin : K.faces.Finite)
    (hB : IsClosedPseudomanifold B n) (hne : ∃ σ, σ ∈ B)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ c)
    (hcB : ∀ x, ({x} : Finset ι) ∈ K → ({c x} : Finset β) ∈ B) {δ : ℕ}
    (hδ : ∀ v, ({v} : Finset β) ∈ B → δ ≤ degree B v) :
    Set.ncard {x | ({x} : Finset β) ∈ B} + δ ⌈/⌉ (n + 1) ≤
      (rainbowColorSets K (n + 1) c).ncard + (n + 2) := by
  obtain ⟨v, hv, h⟩ :=
    exists_numVertices_add_degree_le_rainbowColorSets hn hK hKfin hB hne hL hc hcB
  have h1 : δ ⌈/⌉ (n + 1) ≤ degree B v ⌈/⌉ (n + 1) := by
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_le_div_right (by have := hδ v hv; omega)
  omega

end Sperner

end TopComb.Pseudomanifold
