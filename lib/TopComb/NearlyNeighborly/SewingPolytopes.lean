module

public import TopComb.NearlyNeighborly.Sewing
public import TopComb.Polytopes.SimplicialFacetLists

/-!
# Sewing a new vertex onto a simplicial polytope

Let `P` be a simplicial polytope with a system `𝓕` of facets, and let `e₁, …, e_k` be pairs of
vertices that satisfy the condition `TopComb.NearlyNeighborly.IsSewable`. Then some point `x` lies
beyond the facets in `sewSet [e₁, …, e_k] 𝓕` and beneath all other facets, and the convex hull of
`P` and `x` is a simplicial polytope whose boundary complex is the complex `sewComplex`.

* `TopComb.NearlyNeighborly.exists_beyond`: the point `x`. If `y` lies beyond exactly the facets in
  a set `𝒰` of facets that contain the face `F`, and if `b` is a point in the relative interior of
  `F`, then `b + ε (b - y)` lies beyond exactly the facets that contain `F` and are not in `𝒰`.
* `TopComb.NearlyNeighborly.isSimplicialFacetSystem_sewFacets`: the facets of the convex hull of a
  simplicial polytope and a point.
* `TopComb.NearlyNeighborly.exists_isSewable_option`: **sewing**. A `k`-neighborly
  `(2k + 1)`-polytope with `n` vertices whose missing faces have `k + 1` elements, with a sequence
  of `k` pairs as above, gives such a polytope with `n + 1` vertices.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 7.
* I. Shemer, *Neighborly polytopes*, Israel J. Math. 43 (1982), 291–314.
-/

@[expose] public section

open Finset Convex TopComb.Leray TopComb.Polytope TopComb.Polytopes

namespace TopComb.NearlyNeighborly

/-! ### Pairs and relabeling -/

section Combinatorics

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem link_link {Γ : Set (Finset α)} {s t : Finset α} (h : Disjoint t s) :
    link (link Γ s) t = link Γ (s ∪ t) := by
  ext r
  simp only [mem_link, disjoint_union_right, disjoint_union_left]
  rw [union_assoc, union_comm t s]
  tauto

theorem link_image_map (f : α ↪ β) (𝓕 : Set (Finset α)) (s : Finset α) :
    link ((fun W => W.map f) '' 𝓕) (s.map f) = (fun W => W.map f) '' link 𝓕 s := by
  ext t
  constructor
  · rintro ⟨h1, W, hW, h2⟩
    have h3 : t ⊆ W.map f := fun x hx => by
      have : x ∈ W.map f := by
        rw [show W.map f = _ from h2]
        exact mem_union_left _ hx
      exact this
    obtain ⟨r, -, rfl⟩ := subset_map_iff.1 h3
    rw [disjoint_map] at h1
    refine ⟨r, ⟨h1, ?_⟩, rfl⟩
    rw [← map_union] at h2
    rwa [← map_injective f h2]
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨(disjoint_map f).2 h1, _, h2, map_union _ _⟩

theorem sewSet_image_map (f : α ↪ β) (E : List (α × α)) : ∀ 𝓕 : Set (Finset α),
    sewSet (E.map fun e => (f e.1, f e.2)) ((fun W => W.map f) '' 𝓕) =
      (fun W => W.map f) '' sewSet E 𝓕 := by
  induction E with
  | nil => exact fun 𝓕 => (Set.image_empty _).symm
  | cons e E ih =>
    intro 𝓕
    have hpair : ({f e.1, f e.2} : Finset β) = ({e.1, e.2} : Finset α).map f := by
      rw [map_insert, map_singleton]
    have h1 : ∀ (T : Finset α) (𝓖 : Set (Finset α)),
        T.map f ∈ (fun W => W.map f) '' 𝓖 ↔ T ∈ 𝓖 := fun T 𝓖 =>
      (map_injective f).mem_set_image
    rw [List.map_cons]
    ext t
    constructor
    · rintro ⟨⟨W, hW, rfl⟩, h2, h3⟩
      rw [hpair] at h2 h3
      rw [link_image_map, ih, ← Finset.map_sdiff, h1] at h3
      exact ⟨W, ⟨hW, map_subset_map.1 h2, h3⟩, rfl⟩
    · rintro ⟨W, ⟨hW, h2, h3⟩, rfl⟩
      refine ⟨⟨W, hW, rfl⟩, ?_, ?_⟩
      · rw [hpair]
        exact map_subset_map.2 h2
      · rw [hpair, link_image_map, ih, ← Finset.map_sdiff, h1]
        exact h3

omit [DecidableEq α] [DecidableEq β] in
theorem map_mem_facesOf_image (f : α ↪ β) {𝓕 : Set (Finset α)} {t : Finset α} :
    t.map f ∈ facesOf ((fun W => W.map f) '' 𝓕) ↔ t ∈ facesOf 𝓕 :=
  ⟨fun ⟨_, ⟨W, hW, h⟩, ht⟩ => ⟨W, hW, map_subset_map.1 (ht.trans h.symm.subset)⟩,
    fun ⟨W, hW, ht⟩ => ⟨_, ⟨W, hW, rfl⟩, map_subset_map.2 ht⟩⟩

/-- Some facet in `sewSet E 𝓕` shares a ridge with a facet that is not in `sewSet E 𝓕`. -/
theorem IsSewable.exists_ridge {E : List (α × α)} (hE : E ≠ []) : ∀ {𝓕 : Set (Finset α)}
    {V : Finset α} {d : ℕ}, IsSewable E (facesOf 𝓕) V → HasNeighbors 𝓕 → (∀ W ∈ 𝓕, #W = d) →
      ∃ W ∈ sewSet E 𝓕, ∃ W' ∈ 𝓕 \ sewSet E 𝓕, ∃ R, R ⊆ W ∧ R ⊆ W' ∧ #R + 1 = d := by
  induction E with
  | nil => exact absurd rfl hE
  | cons e E ih =>
    intro 𝓕 V d h h𝓕 hd
    obtain ⟨he, -, -, hL⟩ := h
    rw [← facesOf_link] at hL
    have key : ∀ {T : Finset α}, T ∈ link 𝓕 {e.1, e.2} →
        (T ∪ {e.1, e.2} ∈ sewSet (e :: E) 𝓕 ↔ T ∉ sewSet E (link 𝓕 {e.1, e.2})) :=
      fun {T} hT => by
        have h1 : (T ∪ {e.1, e.2}) \ {e.1, e.2} = T := by
          rw [union_sdiff_right, sdiff_eq_self_of_disjoint hT.1]
        constructor
        · intro h
          have := h.2.2
          rwa [h1] at this
        · exact fun h => ⟨hT.2, subset_union_right, by rwa [h1]⟩
    have hc : ∀ {T : Finset α}, Disjoint T {e.1, e.2} → #(T ∪ {e.1, e.2}) = #T + 2 :=
      fun h => by rw [card_union_of_disjoint h, card_pair he]
    by_cases hE' : E = []
    · subst hE'
      obtain ⟨T, hT, -⟩ := hL
      have h0 : e.1 ∈ T ∪ {e.1, e.2} := by simp
      obtain ⟨W', hW', h1, h2⟩ := h𝓕 _ hT.2 e.1 h0
      exact ⟨_, (key hT).2 (Set.notMem_empty T), W', ⟨hW', fun h => h2 (h.2.1 (by simp))⟩, _,
        erase_subset _ _, h1, by rw [card_erase_add_one h0, hd _ hT.2]⟩
    · have h0 : ∀ T ∈ link 𝓕 {e.1, e.2}, #T = d - 2 := fun T hT => by
        rw [← hd _ hT.2, hc hT.1, Nat.add_sub_cancel]
      obtain ⟨T, hT, T', hT', R, h1, h2, h3⟩ := ih hE' hL (h𝓕.link _) h0
      have hT1 := sewSet_subset E _ hT
      refine ⟨T' ∪ {e.1, e.2}, (key hT'.1).2 hT'.2, T ∪ {e.1, e.2},
        ⟨hT1.2, fun h => (key hT1).1 h hT⟩, R ∪ {e.1, e.2}, union_subset_union_left h2,
        union_subset_union_left h1, ?_⟩
      rw [hc (disjoint_of_subset_left h1 hT1.1), ← hd _ hT1.2, hc hT1.1, h0 T hT1]
      omega

/-- **Boundary ridges come in pairs.** Let every member of `𝓕` have `d` elements, and let every
ridge lie in exactly two members of `𝓕`. If the ridge `R` lies in a member of `𝒟` and in a member of
`𝓕` that is not in `𝒟`, then for `l ∈ R` there is another such ridge that contains `R \ {l}` but
not `l`. -/
theorem exists_boundary_ridge {𝓕 𝒟 : Finset (Finset α)} {d : ℕ} (h𝒟 : 𝒟 ⊆ 𝓕)
    (hd : ∀ W ∈ 𝓕, #W = d) (hN : ∀ W ∈ 𝓕, ∀ i ∈ W, ∃ W' ∈ 𝓕, W.erase i ⊆ W' ∧ i ∉ W')
    (h2 : ∀ W ∈ 𝓕, ∀ i ∈ W, ∀ W₁ ∈ 𝓕, ∀ W₂ ∈ 𝓕, W.erase i ⊆ W₁ → W.erase i ⊆ W₂ → i ∉ W₁ →
      i ∉ W₂ → W₁ = W₂) {W W' R : Finset α} (hW : W ∈ 𝒟) (hW' : W' ∈ 𝓕 \ 𝒟) (hR : R ⊆ W)
    (hR' : R ⊆ W') (hRd : #R + 1 = d) {l : α} (hl : l ∈ R) :
    ∃ W₁ ∈ 𝒟, ∃ W₂ ∈ 𝓕 \ 𝒟, ∃ R₁, R₁ ⊆ W₁ ∧ R₁ ⊆ W₂ ∧ #R₁ + 1 = d ∧ R.erase l ⊆ R₁ ∧ l ∉ R₁ := by
  -- a ridge and a facet that contains it
  have hrid : ∀ {S U : Finset α}, U ∈ 𝓕 → S ⊆ U → #S + 1 = d → ∃ i ∈ U, U.erase i = S := by
    intro S U hU hS hSd
    have h1 : #(U \ S) = 1 := by rw [card_sdiff_of_subset hS, hd U hU]; omega
    obtain ⟨i, hi⟩ := card_eq_one.1 h1
    have h3 : i ∈ U \ S := by rw [hi]; exact mem_singleton_self i
    refine ⟨i, (mem_sdiff.1 h3).1, ?_⟩
    rw [← sdiff_singleton_eq_erase, ← hi, Finset.sdiff_sdiff_eq_self hS]
  -- the facets that contain a ridge
  have htwo : ∀ {S U₁ U₂ U₃ : Finset α}, U₁ ∈ 𝓕 → U₂ ∈ 𝓕 → U₃ ∈ 𝓕 → #S + 1 = d → S ⊆ U₁ →
      S ⊆ U₂ → S ⊆ U₃ → U₁ ≠ U₂ → U₃ = U₁ ∨ U₃ = U₂ := by
    intro S U₁ U₂ U₃ h₁ h₂ h₃ hSd hS₁ hS₂ hS₃ h12
    obtain ⟨i, hi, rfl⟩ := hrid h₁ hS₁ hSd
    have h4 : ∀ {U : Finset α}, U ∈ 𝓕 → U₁.erase i ⊆ U → U₁ ≠ U → i ∉ U := fun {U} hU h h' hiU =>
      h' (eq_of_subset_of_card_le (fun x hx => by
        by_cases hxi : x = i
        · exact hxi ▸ hiU
        · exact h (mem_erase.2 ⟨hxi, hx⟩)) (by rw [hd _ hU, hd _ h₁]))
    by_cases h5 : U₁ = U₃
    · exact Or.inl h5.symm
    · exact Or.inr (h2 U₁ h₁ i hi U₃ h₃ U₂ h₂ hS₃ hS₂ (h4 h₃ hS₃ h5) (h4 h₂ hS₂ h12))
  set S := R.erase l
  have hS : #S + 2 = d := by rw [← hRd, ← card_erase_add_one hl]
  set 𝒜 := {U ∈ 𝒟 | S ⊆ U}
  set A : Finset α := 𝒜.biUnion id \ S
  have hRS : insert l S = R := insert_erase hl
  have hWW' : W ≠ W' := fun h => (mem_sdiff.1 hW').2 (h ▸ hW)
  -- the number of pairs of a facet in `𝒜` and an element outside of `S`
  have hsum : ∑ a ∈ A, #{U ∈ 𝒜 | a ∈ U} = 2 * #𝒜 := by
    have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := 𝒜)
      (fun a U => a ∈ U)
    rw [show ∑ a ∈ A, #{U ∈ 𝒜 | a ∈ U} = ∑ U ∈ 𝒜, #{a ∈ A | a ∈ U} from h3]
    rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
    intro U hU
    obtain ⟨hU1, hU2⟩ := mem_filter.1 hU
    have h4 : {a ∈ A | a ∈ U} = U \ S := by
      ext a
      simp only [A, mem_filter, mem_sdiff, mem_biUnion, id]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨U, hU, h.1⟩, h.2⟩, h.1⟩⟩
    rw [h4, card_sdiff_of_subset hU2, hd U (h𝒟 hU1)]
    omega
  have hlA : l ∈ A := mem_sdiff.2 ⟨mem_biUnion.2 ⟨W, mem_filter.2 ⟨hW, (erase_subset _ _).trans hR⟩,
    hR hl⟩, notMem_erase _ _⟩
  -- the ridge `R` contributes one pair
  have hone : #{U ∈ 𝒜 | l ∈ U} = 1 := by
    rw [card_eq_one]
    refine ⟨W, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨hW,
      (erase_subset _ _).trans hR⟩, hR hl⟩, fun U hU => ?_⟩⟩
    obtain ⟨hU1, hU2⟩ := mem_filter.1 hU
    obtain ⟨hU3, hU4⟩ := mem_filter.1 hU1
    have h5 : R ⊆ U := hRS ▸ insert_subset hU2 hU4
    refine (htwo (h𝒟 hW) (mem_sdiff.1 hW').1 (h𝒟 hU3) hRd hR hR' h5 hWW').resolve_right fun h => ?_
    exact (mem_sdiff.1 hW').2 (h ▸ hU3)
  obtain ⟨a, haA, hal, hodd⟩ : ∃ a ∈ A, a ≠ l ∧ ¬Even #{U ∈ 𝒜 | a ∈ U} := by
    by_contra! hall
    have h5 : Even (∑ a ∈ A.erase l, #{U ∈ 𝒜 | a ∈ U}) := even_sum _ fun a ha =>
      hall a (mem_of_mem_erase ha) (ne_of_mem_erase ha)
    rw [← add_sum_erase _ _ hlA, hone] at hsum
    obtain ⟨m, hm⟩ := h5
    omega
  obtain ⟨W₁, hW₁⟩ : {U ∈ 𝒜 | a ∈ U}.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    exact hodd (by rw [h]; exact ⟨0, rfl⟩)
  obtain ⟨h3, haW⟩ := mem_filter.1 hW₁
  obtain ⟨hW₁𝒟, hSW⟩ := mem_filter.1 h3
  have haS : a ∉ S := (mem_sdiff.1 haA).2
  have hR₁ : insert a S ⊆ W₁ := insert_subset haW hSW
  have hR₁d : #(insert a S) + 1 = d := by rw [card_insert_of_notMem haS]; omega
  obtain ⟨j, hj, hjS⟩ := hrid (h𝒟 hW₁𝒟) hR₁ hR₁d
  obtain ⟨W₂, hW₂, h6, h7⟩ := hN W₁ (h𝒟 hW₁𝒟) j hj
  rw [hjS] at h6
  refine ⟨W₁, hW₁𝒟, W₂, mem_sdiff.2 ⟨hW₂, fun hW₂𝒟 => hodd ?_⟩, insert a S, hR₁, h6, hR₁d,
    subset_insert _ _, ?_⟩
  · have h8 : W₁ ≠ W₂ := fun h => h7 (h ▸ hj)
    have h9 : {U ∈ 𝒜 | a ∈ U} = {W₁, W₂} := by
      ext U
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hU, haU⟩
        obtain ⟨hU1, hU2⟩ := mem_filter.1 hU
        exact htwo (h𝒟 hW₁𝒟) hW₂ (h𝒟 hU1) hR₁d hR₁ h6 (insert_subset haU hU2) h8
      · rintro (rfl | rfl)
        · exact ⟨h3, haW⟩
        · exact ⟨mem_filter.2 ⟨hW₂𝒟, (subset_insert _ _).trans h6⟩, h6 (mem_insert_self _ _)⟩
    rw [h9, card_pair h8]
    exact ⟨1, rfl⟩
  · rw [mem_insert, not_or]
    exact ⟨hal.symm, notMem_erase _ _⟩

end Combinatorics

/-! ### The new vertex -/

section Polytopes

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ι → E}

omit [NormedSpace ℝ E] in
private theorem affineMap_centroid [NormedSpace ℝ E] (g : E →ᵃ[ℝ] ℝ) {F : Finset ι}
    (hF : F.Nonempty) : g (F.centroid ℝ p) = ∑ i ∈ F, (#F : ℝ)⁻¹ * g (p i) := by
  rw [centroid_def, map_affineCombination _ _ _
    (F.sum_centroidWeights_eq_one_of_nonempty ℝ hF),
    affineCombination_eq_linear_combination _ _ _
      (F.sum_centroidWeights_eq_one_of_nonempty ℝ hF)]
  simp

variable [DecidableEq ι]

/-- **A point beyond given facets.** Let `𝓕` be the facets of a simplicial polytope with the
supporting functions `g W`, and let `F` and the pairs in `Q` satisfy the condition `IsSewable`.
Then some point that lies on no facet hyperplane is beyond the facets `W ⊇ F` for which `W \ F` is
in the set `sewSet Q` of the link of `F`, and beneath all other facets. -/
theorem exists_beyond [Fintype ι] [Nonempty ι] {𝓕 : Finset (Finset ι)} {g : Finset ι → E →ᵃ[ℝ] ℝ}
    (h0 : ∀ W ∈ 𝓕, ∀ i ∈ W, g W (p i) = 0) (h1 : ∀ W ∈ 𝓕, ∀ i ∉ W, 0 < g W (p i))
    (hne : ∀ W ∈ 𝓕, ∃ j, j ∉ W) (Q : List (ι × ι)) : ∀ (F V : Finset ι),
      IsSewable Q (link (facesOf (𝓕 : Set (Finset ι))) F) V →
      ∃ y, ∀ W ∈ 𝓕, g W y ≠ 0 ∧
        (g W y < 0 ↔ F ⊆ W ∧ W \ F ∈ sewSet Q (link (𝓕 : Set (Finset ι)) F)) := by
  have hnn : ∀ W ∈ 𝓕, ∀ i, 0 ≤ g W (p i) := fun W hW i => by
    by_cases hi : i ∈ W
    · exact (h0 W hW i hi).ge
    · exact (h1 W hW i hi).le
  have hpos : ∀ (S : Finset ι), S.Nonempty → ∀ W ∈ 𝓕, ¬S ⊆ W → 0 < g W (S.centroid ℝ p) := by
    intro S hS W hW hSW
    obtain ⟨i, hi, hiW⟩ := not_subset.1 hSW
    have hc : (0 : ℝ) < (#S : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hS.card_pos)
    rw [affineMap_centroid _ hS]
    exact sum_pos' (fun j _ => mul_nonneg hc.le (hnn W hW j)) ⟨i, hi, mul_pos hc (h1 W hW i hiW)⟩
  have hzero : ∀ (S : Finset ι), S.Nonempty → ∀ W ∈ 𝓕, S ⊆ W → g W (S.centroid ℝ p) = 0 := by
    intro S hS W hW hSW
    rw [affineMap_centroid _ hS]
    exact sum_eq_zero fun i hi => by rw [h0 W hW i (hSW hi), mul_zero]
  induction Q with
  | nil =>
    intro F V _
    refine ⟨univ.centroid ℝ p, fun W hW => ?_⟩
    have h2 := hpos univ univ_nonempty W hW fun h => by
      obtain ⟨j, hj⟩ := hne W hW
      exact hj (h (mem_univ j))
    exact ⟨h2.ne', fun h => absurd h h2.not_gt, fun h => absurd h.2 (Set.notMem_empty _)⟩
  | cons e Q ih =>
    intro F V hS
    obtain ⟨he, -, -, hL⟩ := hS
    have hdis : Disjoint ({e.1, e.2} : Finset ι) F := by
      have h2 := hL.isNeighborlyOn ∅ (empty_subset _) (by simp)
      rw [mem_link, empty_union] at h2
      exact h2.2.1
    rw [link_link hdis] at hL
    obtain ⟨y, hy⟩ := ih _ _ hL
    set S := F ∪ {e.1, e.2}
    have hSne : S.Nonempty := ⟨e.1, by simp [S]⟩
    set b := S.centroid ℝ p
    have hval : ∀ (W : Finset ι) (ε : ℝ), g W (AffineMap.lineMap b y (-ε)) =
        g W b - ε * (g W y - g W b) := fun W ε => by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module']
      simp only [smul_eq_mul]
      ring
    -- for small `ε` the sign at a facet that does not contain `S` is the sign at `b`
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ W ∈ 𝓕, ¬S ⊆ W →
        0 < g W b - ε * (g W y - g W b) := by
      rw [Filter.eventually_all_finset]
      intro W hW
      by_cases hSW : S ⊆ W
      · exact Filter.Eventually.of_forall fun _ h => absurd hSW h
      · have h2 : Filter.Tendsto (fun ε : ℝ => g W b - ε * (g W y - g W b)) (nhds 0)
            (nhds (g W b - 0 * (g W y - g W b))) := by
          exact (Continuous.tendsto (by fun_prop) 0)
        rw [zero_mul, sub_zero] at h2
        exact ((h2.eventually (lt_mem_nhds (hpos S hSne W hW hSW))).filter_mono
          nhdsWithin_le_nhds).mono fun _ h _ => h
    obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hε0 : (0 : ℝ) < ε := hε0
    refine ⟨AffineMap.lineMap b y (-ε), fun W hW => ?_⟩
    rw [hval]
    obtain ⟨hy1, hy2⟩ := hy W hW
    have hR : (F ⊆ W ∧ W \ F ∈ sewSet (e :: Q) (link (𝓕 : Set (Finset ι)) F)) ↔
        S ⊆ W ∧ W \ S ∉ sewSet Q (link (𝓕 : Set (Finset ι)) S) := by
      have h3 : (W \ F) \ {e.1, e.2} = W \ S := by rw [sdiff_sdiff_left]
      constructor
      · rintro ⟨h4, -, h5, h6⟩
        rw [link_link hdis, h3] at h6
        exact ⟨union_subset h4 (h5.trans sdiff_subset), h6⟩
      · rintro ⟨h4, h5⟩
        have h6 : F ⊆ W := subset_union_left.trans h4
        refine ⟨h6, ⟨sdiff_disjoint, ?_⟩, subset_sdiff.2 ⟨subset_union_right.trans h4, hdis⟩, ?_⟩
        · rw [sdiff_union_of_subset h6]
          exact hW
        · rwa [link_link hdis, h3]
    rw [hR]
    by_cases hSW : S ⊆ W
    · rw [show g W b = 0 from hzero S hSne W hW hSW]
      have h4 : (0 : ℝ) - ε * (g W y - 0) = -(ε * g W y) := by ring
      rw [h4, neg_ne_zero, neg_neg_iff_pos, mul_pos_iff_of_pos_left hε0]
      refine ⟨mul_ne_zero hε0.ne' hy1, fun h => ⟨hSW, fun h' => ?_⟩, fun h => ?_⟩
      · exact absurd (hy2.2 ⟨hSW, h'⟩) h.not_gt
      · exact lt_of_le_of_ne (not_lt.1 fun h' => h.2 (hy2.1 h').2) hy1.symm
    · have h4 := hε W hW hSW
      exact ⟨h4.ne', fun h => absurd h h4.not_gt, fun h => absurd h.1 hSW⟩

/-! ### The facets of the new polytope -/

/-- The facets of the convex hull of a simplicial polytope with the facets `𝓕` and a point beyond
the facets in `𝒟` and beneath the others: the other facets, and the cones over the ridges that lie
in a member of `𝒟` and in another facet. -/
def sewFacets [Fintype ι] (𝓕 𝒟 : Finset (Finset ι)) : Finset (Finset (Option ι)) :=
  (𝓕 \ 𝒟).image (Finset.map Function.Embedding.some) ∪
    ({R | (∃ W ∈ 𝒟, R ⊆ W ∧ #R + 1 = #W) ∧ ∃ W ∈ 𝓕 \ 𝒟, R ⊆ W ∧ #R + 1 = #W} :
      Finset (Finset ι)).image Finset.insertNone

/-- In a system of facets every ridge lies in only two facets. -/
theorem _root_.TopComb.Polytopes.IsSimplicialFacetSystem.eq_of_erase_subset [Finite ι]
    [FiniteDimensional ℝ E]
    {𝓕 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕) (hd : 2 ≤ Module.finrank ℝ E)
    {W W₁ W₂ : Finset ι} {i : ι} (hW : W ∈ 𝓕) (hi : i ∈ W) (h₁ : W₁ ∈ 𝓕) (h₂ : W₂ ∈ 𝓕)
    (hs₁ : W.erase i ⊆ W₁) (hs₂ : W.erase i ⊆ W₂) (hi₁ : i ∉ W₁) (hi₂ : i ∉ W₂) : W₁ = W₂ := by
  have hd1 : 1 ≤ Module.finrank ℝ E := by omega
  have hP := isPolytope_convexHull_range p
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 2 := ⟨_, (Nat.sub_add_cancel hd).symm⟩
  have hc : #(W.erase i) = m + 1 := by rw [card_erase_of_mem hi, h.card_eq W hW, hm]; rfl
  have hsub : p '' (W.erase i : Set ι) ⊆ p '' (W : Set ι) :=
    Set.image_mono (coe_subset.2 (erase_subset _ _))
  have hK0 : IsFace (convexHull ℝ (p '' (W : Set ι))) (convexHull ℝ (p '' (W.erase i : Set ι))) :=
    isExposed_convexHull_subset (h.coe_image_affineIndependent hW) hsub
  have hK := (h.isFace hW).trans hP hK0
  have hKd : affineDim (convexHull ℝ (p '' (W.erase i : Set ι))) = m := by
    classical
    have h3 := finrank_vectorSpan_convexHull (τ := (W.erase i).image p) (m := m)
      (by
        rw [coe_image]
        exact (h.coe_image_affineIndependent hW).mono hsub)
      (by rw [card_image_of_injective _ h.injective, hc])
    rwa [coe_image] at h3
  have hKne : (convexHull ℝ (p '' (W.erase i : Set ι))).Nonempty := by
    obtain ⟨j, hj⟩ : (W.erase i).Nonempty := card_pos.1 (by omega)
    exact ⟨_, subset_convexHull ℝ _ ⟨j, hj, rfl⟩⟩
  have hr : faceRank (convexHull ℝ (p '' (W.erase i : Set ι))) + 2 =
      faceRank (convexHull ℝ (Set.range p)) := by
    rw [faceRank_of_nonempty hKne, faceRank_of_nonempty (hKne.mono hK.subset), hKd,
      h.affineDim_eq hd1, hm]
  have hne : ∀ {U : Finset ι}, U ∈ 𝓕 → i ∉ U →
      convexHull ℝ (p '' (W : Set ι)) ≠ convexHull ℝ (p '' (U : Set ι)) := fun hU hiU heq =>
    hiU (h.injOn_convexHull hW hU heq ▸ hi)
  rcases facet_eq_or_eq_of_ridge hP hK hr (h.isFacet hd1 hW) (h.isFacet hd1 h₁) (h.isFacet hd1 h₂)
    (hne h₁ hi₁) (convexHull_mono hsub) (convexHull_mono (Set.image_mono (coe_subset.2 hs₁)))
    (convexHull_mono (Set.image_mono (coe_subset.2 hs₂))) with h3 | h3
  · exact absurd h3.symm (hne h₂ hi₂)
  · exact (h.injOn_convexHull h₂ h₁ h3).symm

theorem insertNone_mem_sewFacets [Fintype ι] {𝓕 𝒟 : Finset (Finset ι)} {W W' R : Finset ι}
    (hW : W ∈ 𝒟) (hW' : W' ∈ 𝓕 \ 𝒟) (h : R ⊆ W) (h' : R ⊆ W') (hc : #R + 1 = #W)
    (hc' : #R + 1 = #W') : insertNone R ∈ sewFacets 𝓕 𝒟 :=
  mem_union_right _ (mem_image_of_mem _
    (mem_filter.2 ⟨mem_univ _, ⟨W, hW, h, hc⟩, W', hW', h', hc'⟩))

/-- **The facets of the convex hull of a simplicial polytope and a point.** The point `x` lies
beyond the facets in `𝒟` and beneath the other facets, every vertex lies in a facet that is not in
`𝒟`, and some ridge lies in a facet in `𝒟` and in another facet. -/
theorem isSimplicialFacetSystem_sewFacets [Fintype ι] [FiniteDimensional ℝ E]
    {𝓕 𝒟 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕) (hd : 2 ≤ Module.finrank ℝ E)
    {g : Finset ι → E →ᵃ[ℝ] ℝ} (h0 : ∀ W ∈ 𝓕, ∀ i ∈ W, g W (p i) = 0)
    (h1 : ∀ W ∈ 𝓕, ∀ i ∉ W, 0 < g W (p i)) (h𝒟 : 𝒟 ⊆ 𝓕) {x : E}
    (hx : ∀ W ∈ 𝓕, g W x ≠ 0 ∧ (g W x < 0 ↔ W ∈ 𝒟)) (hv : ∀ i, ∃ W ∈ 𝓕 \ 𝒟, i ∈ W)
    (hR : ∃ W ∈ 𝒟, ∃ W' ∈ 𝓕 \ 𝒟, ∃ R, R ⊆ W ∧ R ⊆ W' ∧ #R + 1 = Module.finrank ℝ E) :
    IsSimplicialFacetSystem (fun o : Option ι => o.elim x p) (sewFacets 𝓕 𝒟) := by
  have hneg : ∀ W ∈ 𝒟, g W x < 0 := fun W hW => (hx W (h𝒟 hW)).2.2 hW
  have hpos : ∀ W ∈ 𝓕 \ 𝒟, 0 < g W x := fun W hW => by
    obtain ⟨h2, h3⟩ := mem_sdiff.1 hW
    exact lt_of_le_of_ne (not_lt.1 fun h => h3 ((hx W h2).2.1 h)) (hx W h2).1.symm
  have hN : ∀ W ∈ 𝓕, ∀ i ∈ W, ∃ W' ∈ 𝓕, W.erase i ⊆ W' ∧ i ∉ W' := fun W hW i hi => by
    obtain ⟨W', hW', h2, h3⟩ := h.exists_ridge W hW i hi
    exact ⟨W', hW', fun j hj => h2 j (mem_of_mem_erase hj) (ne_of_mem_erase hj), h3⟩
  refine ⟨?_, fun U hU => ?_, fun U hU => ?_, fun U hU o ho => ?_, fun o => ?_⟩
  · obtain ⟨W, hW, W', hW', R, h2, h3, h4⟩ := hR
    exact ⟨_, insertNone_mem_sewFacets hW hW' h2 h3 (by rw [h4, h.card_eq _ (h𝒟 hW)])
      (by rw [h4, h.card_eq _ (mem_sdiff.1 hW').1])⟩
  · rcases mem_union.1 hU with hU | hU
    · obtain ⟨W, hW, rfl⟩ := mem_image.1 hU
      rw [card_map, h.card_eq W (mem_sdiff.1 hW).1]
    · obtain ⟨R, hR, rfl⟩ := mem_image.1 hU
      obtain ⟨-, ⟨W, hW, -, h2⟩, -⟩ := mem_filter.1 hR
      rw [card_insertNone, h2, h.card_eq W (h𝒟 hW)]
  · rcases mem_union.1 hU with hU | hU
    · obtain ⟨W, hW, rfl⟩ := mem_image.1 hU
      have hW1 := (mem_sdiff.1 hW).1
      refine ⟨g W, fun o ho => ?_, fun o ho => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_map.1 ho
        exact h0 W hW1 i hi
      · cases o with
        | none => exact hpos W hW
        | some i => exact h1 W hW1 i fun hi => ho (mem_map_of_mem _ hi)
    · obtain ⟨R, hR, rfl⟩ := mem_image.1 hU
      obtain ⟨-, ⟨W, hW, hRW, hcW⟩, W', hW', hRW', hcW'⟩ := mem_filter.1 hR
      have hW1 := h𝒟 hW
      have hW1' := (mem_sdiff.1 hW').1
      have hle : ∀ U ∈ 𝓕, ∀ i, 0 ≤ g U (p i) := fun U hU i => by
        by_cases hi : i ∈ U
        · exact (h0 U hU i hi).ge
        · exact (h1 U hU i hi).le
      refine ⟨g W' x • g W - g W x • g W', fun o ho => ?_, fun o ho => ?_⟩
      · cases o with
        | none =>
          change g W' x * g W x - g W x * g W' x = 0
          ring
        | some i =>
          rw [some_mem_insertNone] at ho
          change g W' x * g W (p i) - g W x * g W' (p i) = 0
          rw [h0 W hW1 i (hRW ho), h0 W' hW1' i (hRW' ho)]
          ring
      · cases o with
        | none => exact absurd none_mem_insertNone ho
        | some i =>
          rw [some_mem_insertNone] at ho
          change 0 < g W' x * g W (p i) - g W x * g W' (p i)
          have h2 := hneg W hW
          have h3 := hpos W' hW'
          by_cases hi : i ∈ W
          · have hi' : i ∉ W' := fun hi' => by
              have h4 : insert i R ⊆ W := insert_subset hi hRW
              have h5 : insert i R ⊆ W' := insert_subset hi' hRW'
              have h6 : #(insert i R) = #R + 1 := card_insert_of_notMem ho
              have h7 := (eq_of_subset_of_card_le h4 (by omega)).symm.trans
                (eq_of_subset_of_card_le h5 (by omega))
              exact (mem_sdiff.1 hW').2 (h7 ▸ hW)
            rw [h0 W hW1 i hi, mul_zero, zero_sub, neg_pos]
            exact mul_neg_of_neg_of_pos h2 (h1 W' hW1' i hi')
          · have h4 := mul_pos h3 (h1 W hW1 i hi)
            have h5 := mul_nonpos_of_nonpos_of_nonneg h2.le (hle W' hW1' i)
            linarith
  · rcases mem_union.1 hU with hU | hU
    · obtain ⟨W, hW, rfl⟩ := mem_image.1 hU
      obtain ⟨i, hi, rfl⟩ := mem_map.1 ho
      have hW1 := (mem_sdiff.1 hW).1
      obtain ⟨W', hW', h2, h3⟩ := hN W hW1 i hi
      have h4 := card_erase_add_one hi
      by_cases h5 : W' ∈ 𝒟
      · refine ⟨_, insertNone_mem_sewFacets h5 hW h2 (erase_subset _ _)
          (by rw [h4, h.card_eq _ hW1, h.card_eq _ hW']) h4, fun j hj hji => ?_, ?_⟩
        · obtain ⟨j, hj', rfl⟩ := mem_map.1 hj
          exact some_mem_insertNone.2 (mem_erase.2 ⟨fun h => hji (h ▸ rfl), hj'⟩)
        · exact fun h => notMem_erase i W (some_mem_insertNone.1 h)
      · refine ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hW', h5⟩)),
          fun j hj hji => ?_, fun h => h3 ?_⟩
        · obtain ⟨j, hj', rfl⟩ := mem_map.1 hj
          exact mem_map_of_mem _ (h2 (mem_erase.2 ⟨fun h => hji (h ▸ rfl), hj'⟩))
        · obtain ⟨j, hj, h4⟩ := mem_map.1 h
          exact Option.some.inj h4 ▸ hj
    · obtain ⟨R, hR, rfl⟩ := mem_image.1 hU
      obtain ⟨-, ⟨W, hW, hRW, hcW⟩, W', hW', hRW', hcW'⟩ := mem_filter.1 hR
      cases o with
      | none =>
        refine ⟨_, mem_union_left _ (mem_image_of_mem _ hW'), fun o ho hne => ?_, by simp⟩
        cases o with
        | none => exact absurd rfl hne
        | some j => exact mem_map_of_mem _ (hRW' (some_mem_insertNone.1 ho))
      | some l =>
        rw [some_mem_insertNone] at ho
        obtain ⟨W₁, hW₁, W₂, hW₂, R₁, h2, h3, h4, h5, h6⟩ := exists_boundary_ridge h𝒟
          h.card_eq hN (fun W hW i hi W₁ h₁ W₂ h₂ hs₁ hs₂ hi₁ hi₂ =>
            h.eq_of_erase_subset hd hW hi h₁ h₂ hs₁ hs₂ hi₁ hi₂) hW hW' hRW hRW'
          (hcW.trans (h.card_eq W (h𝒟 hW))) ho
        refine ⟨_, insertNone_mem_sewFacets hW₁ hW₂ h2 h3 (by rw [h4, h.card_eq _ (h𝒟 hW₁)])
          (by rw [h4, h.card_eq _ (mem_sdiff.1 hW₂).1]), fun o ho hne => ?_,
          fun h => h6 (some_mem_insertNone.1 h)⟩
        cases o with
        | none => exact none_mem_insertNone
        | some j => exact some_mem_insertNone.2 (h5 (mem_erase.2 ⟨fun h => hne (h ▸ rfl),
            some_mem_insertNone.1 ho⟩))
  · cases o with
    | none =>
      obtain ⟨W, hW, W', hW', R, h2, h3, h4⟩ := hR
      exact ⟨_, insertNone_mem_sewFacets hW hW' h2 h3 (by rw [h4, h.card_eq _ (h𝒟 hW)])
        (by rw [h4, h.card_eq _ (mem_sdiff.1 hW').1]), none_mem_insertNone⟩
    | some i =>
      obtain ⟨W, hW, hi⟩ := hv i
      exact ⟨_, mem_union_left _ (mem_image_of_mem _ hW), mem_map_of_mem _ hi⟩

/-- **The faces of the new polytope**: the complex `sewComplex`. -/
theorem facesOf_sewFacets [Fintype ι] [FiniteDimensional ℝ E]
    {𝓕 𝒟 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E)
    {g : Finset ι → E →ᵃ[ℝ] ℝ} (h0 : ∀ W ∈ 𝓕, ∀ i ∈ W, g W (p i) = 0)
    (h1 : ∀ W ∈ 𝓕, ∀ i ∉ W, 0 < g W (p i)) (h𝒟 : 𝒟 ⊆ 𝓕) {x : E}
    (hx : ∀ W ∈ 𝓕, g W x ≠ 0 ∧ (g W x < 0 ↔ W ∈ 𝒟))
    (h' : IsSimplicialFacetSystem (fun o : Option ι => o.elim x p) (sewFacets 𝓕 𝒟)) :
    facesOf (sewFacets 𝓕 𝒟 : Set (Finset (Option ι))) =
      sewComplex (facesOf ((fun W => W.map Function.Embedding.some) '' (𝒟 : Set (Finset ι))))
        (facesOf ((fun W => W.map Function.Embedding.some) '' (𝓕 \ 𝒟 : Set (Finset ι)))) none := by
  classical
  have hcoe : ∀ t : Finset (Option ι), none ∉ t → ∃ s : Finset ι, t = s.map .some := by
    intro t ht
    refine ⟨eraseNone t, ?_⟩
    rw [map_some_eraseNone, erase_eq_of_notMem ht]
  ext t
  constructor
  · rintro ⟨U, hU, htU⟩
    rcases mem_union.1 hU with hU | hU
    · obtain ⟨W, hW, rfl⟩ := mem_image.1 hU
      exact Or.inl ⟨fun h => by simpa using htU h, _, ⟨W, mem_sdiff.1 hW, rfl⟩, htU⟩
    · obtain ⟨R, hR, rfl⟩ := mem_image.1 hU
      obtain ⟨-, ⟨W, hW, hRW, -⟩, W', hW', hRW', -⟩ := mem_filter.1 hR
      have h2 : t.erase none ⊆ R.map .some := fun o ho => by
        obtain ⟨h3, h4⟩ := mem_erase.1 ho
        cases o with
        | none => exact absurd rfl h3
        | some i => exact mem_map_of_mem _ (some_mem_insertNone.1 (htU h4))
      have h3 : t.erase none ∈ facesOf ((fun W => W.map Function.Embedding.some) ''
          (𝓕 \ 𝒟 : Set (Finset ι))) :=
        ⟨_, ⟨W', mem_sdiff.1 hW', rfl⟩, h2.trans (map_subset_map.2 hRW')⟩
      by_cases hn : none ∈ t
      · exact Or.inr ⟨hn, ⟨_, ⟨W, hW, rfl⟩, h2.trans (map_subset_map.2 hRW)⟩, h3⟩
      · rw [erase_eq_of_notMem hn] at h3
        exact Or.inl ⟨hn, h3⟩
  · rintro (⟨-, U, ⟨W, hW, rfl⟩, htU⟩ | ⟨hn, ⟨U, ⟨W, hW, rfl⟩, htW⟩, U', ⟨W', hW', rfl⟩, htW'⟩)
    · exact ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_sdiff.2 hW)), htU⟩
    · -- a function that vanishes at the new point and at the points of `t`
      have hW1 : W ∈ 𝓕 := h𝒟 hW
      have h2 : g W x < 0 := (hx W hW1).2.2 hW
      have h3 : 0 < g W' x :=
        lt_of_le_of_ne (not_lt.1 fun h => hW'.2 ((hx W' hW'.1).2.1 h)) (hx W' hW'.1).1.symm
      have hle : ∀ U ∈ 𝓕, ∀ i, 0 ≤ g U (p i) := fun U hU i => by
        by_cases hi : i ∈ U
        · exact (h0 U hU i hi).ge
        · exact (h1 U hU i hi).le
      set f : E →ᵃ[ℝ] ℝ := g W x • g W' - g W' x • g W
      have hf : ∀ y, f y = g W x * g W' y - g W' x * g W y := fun _ => rfl
      set q : Option ι → E := fun o => o.elim x p
      have hP := isPolytope_convexHull_range q
      let f' : E →ᴬ[ℝ] ℝ := ⟨f, f.continuous_of_finiteDimensional⟩
      have hf' : ∀ y, f' y = f y := fun _ => rfl
      have hle' : ∀ y ∈ convexHull ℝ (Set.range q), f' y ≤ 0 := by
        intro y hy
        refine convexHull_min (t := f ⁻¹' Set.Iic 0) ?_ ((convex_Iic (0 : ℝ)).affine_preimage f) hy
        rintro _ ⟨o, rfl⟩
        change f (q o) ≤ 0
        rw [hf]
        cases o with
        | none => exact (by ring : g W x * g W' x - g W' x * g W x = 0).le
        | some i =>
          have h4 := mul_nonpos_of_nonpos_of_nonneg h2.le (hle W' hW'.1 i)
          have h5 := mul_nonneg h3.le (hle W hW1 i)
          change g W x * g W' (p i) - g W' x * g W (p i) ≤ 0
          linarith
      have hF := isFace_setOf_eq_zero f' hle'
      obtain ⟨j, hj⟩ := h.exists_notMem hd hW1
      have hbd : t.image q ∈ boundaryComplex (convexHull ℝ (Set.range q)) := by
        refine ⟨⟨_, mem_image_of_mem q hn⟩, ?_, _, hF, fun heq => ?_, ?_⟩
        · rw [h'.extremePoints_eq, coe_image]
          exact Set.image_subset_range _ _
        · have h4 : q (some j) ∈ {y ∈ convexHull ℝ (Set.range q) | f' y = 0} := by
            rw [heq]
            exact subset_convexHull ℝ _ ⟨_, rfl⟩
          have h5 : g W x * g W' (p j) - g W' x * g W (p j) = 0 := h4.2
          have h6 := mul_nonpos_of_nonpos_of_nonneg h2.le (hle W' hW'.1 j)
          have h7 := mul_pos h3 (h1 W hW1 j hj)
          linarith
        · rw [coe_image]
          rintro _ ⟨o, ho, rfl⟩
          refine ⟨subset_convexHull ℝ _ ⟨o, rfl⟩, ?_⟩
          rw [hf', hf]
          cases o with
          | none =>
            change g W x * g W' x - g W' x * g W x = 0
            ring
          | some i =>
            have h4 : some i ∈ t.erase none := mem_erase.2 ⟨by simp, ho⟩
            have h5 := (mem_map' Function.Embedding.some).1 (htW h4)
            have h6 := (mem_map' Function.Embedding.some).1 (htW' h4)
            change g W x * g W' (p i) - g W' x * g W (p i) = 0
            rw [h0 W hW1 i h5, h0 W' hW'.1 i h6]
            ring
      exact ((h'.image_mem_boundaryComplex_iff hd).1 hbd).2

/-- **Sewing.** If the vertices of a simplicial polytope with `n` vertices have a sequence of pairs
as in `IsSewable`, then there is a simplicial polytope of the same dimension with `n + 1` vertices
and such a sequence of the same length. If all missing faces of the first polytope have `k + 1`
elements, where `k` is the length of the sequence, then this holds for the second one. -/
theorem exists_isSewable_option [Fintype ι] [FiniteDimensional ℝ E]
    {𝓕 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕) (hd : 2 ≤ Module.finrank ℝ E)
    {Q : List (ι × ι)} (hQ : Q ≠ []) (hS : IsSewable Q (facesOf (𝓕 : Set (Finset ι))) univ)
    (hM : HasMissingFacesOfCard Q.length (facesOf (𝓕 : Set (Finset ι))) univ) :
    ∃ (q : Option ι → E) (𝓕' : Finset (Finset (Option ι))) (Q' : List (Option ι × Option ι)),
      IsSimplicialFacetSystem q 𝓕' ∧ Q'.length = Q.length ∧
      IsSewable Q' (facesOf (𝓕' : Set (Finset (Option ι)))) univ ∧
      HasMissingFacesOfCard Q'.length (facesOf (𝓕' : Set (Finset (Option ι)))) univ := by
  classical
  have hN : HasNeighbors (𝓕 : Set (Finset ι)) := fun W hW i hi => by
    obtain ⟨W', hW', h2, h3⟩ := h.exists_ridge W hW i hi
    exact ⟨W', hW', fun j hj => h2 j (mem_of_mem_erase hj) (ne_of_mem_erase hj), h3⟩
  choose! g h0 h1 using h.exists_support
  have hlink : ∀ Γ : Set (Finset ι), link Γ ∅ = Γ := fun Γ => by
    ext t
    simp
  have : Nonempty ι := by
    obtain ⟨W, hW⟩ := h.nonempty
    exact ⟨(h.exists_notMem (by omega) hW).choose⟩
  obtain ⟨x, hx⟩ := exists_beyond h0 h1 (fun W hW => h.exists_notMem (by omega) hW) Q ∅ univ
    (by rwa [hlink])
  set 𝒟 : Finset (Finset ι) := {W ∈ 𝓕 | W ∈ sewSet Q (𝓕 : Set (Finset ι))}
  have h𝒟c : (𝒟 : Set (Finset ι)) = sewSet Q (𝓕 : Set (Finset ι)) := by
    ext W
    rw [mem_coe, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨sewSet_subset _ _ h, h⟩⟩
  have hx' : ∀ W ∈ 𝓕, g W x ≠ 0 ∧ (g W x < 0 ↔ W ∈ 𝒟) := fun W hW => by
    have h2 := hx W hW
    rw [hlink, sdiff_empty] at h2
    exact ⟨h2.1, h2.2.trans ⟨fun h => mem_filter.2 ⟨hW, h.2⟩,
      fun h => ⟨empty_subset _, (mem_filter.1 h).2⟩⟩⟩
  have hbal := hS.isBalancedPair (fun W _ => subset_univ W) hN
  have hlen : 1 ≤ Q.length := List.length_pos_of_ne_nil hQ
  have h' : IsSimplicialFacetSystem (fun o : Option ι => o.elim x p) (sewFacets 𝓕 𝒟) := by
    refine isSimplicialFacetSystem_sewFacets h hd h0 h1 (filter_subset _ _) hx' (fun i => ?_) ?_
    · obtain ⟨W, hW, hi⟩ := hbal.mem_right {i}
        (hS.isNeighborlyOn _ (subset_univ _) (by simpa using hlen)) (by simpa using hlen)
      exact ⟨W, mem_sdiff.2 ⟨hW.1, fun h => hW.2 (mem_filter.1 h).2⟩, singleton_subset_iff.1 hi⟩
    · obtain ⟨W, hW, W', hW', R, h2⟩ := hS.exists_ridge hQ hN h.card_eq
      exact ⟨W, mem_filter.2 ⟨sewSet_subset _ _ hW, hW⟩, W',
        mem_sdiff.2 ⟨hW'.1, fun h => hW'.2 (mem_filter.1 h).2⟩, R, h2⟩
  have hF := facesOf_sewFacets h (by omega) h0 h1 (filter_subset _ _) hx' h'
  -- the combinatorial statement for the images of the facets
  set 𝓖 : Set (Finset (Option ι)) := (fun W => W.map Function.Embedding.some) ''
    (𝓕 : Set (Finset ι))
  set Q₁ := Q.map fun e => ((some e.1 : Option ι), (some e.2 : Option ι))
  have hS₁ : IsSewable Q₁ (facesOf 𝓖) (univ.map Function.Embedding.some) :=
    hS.map Function.Embedding.some fun t => map_mem_facesOf_image _
  have hV : ∀ W ∈ 𝓖, W ⊆ (univ : Finset ι).map Function.Embedding.some := by
    rintro _ ⟨W, -, rfl⟩
    exact map_subset_map.2 (subset_univ W)
  have hN₁ : HasNeighbors 𝓖 := by
    rintro _ ⟨W, hW, rfl⟩ o ho
    obtain ⟨i, hi, rfl⟩ := mem_map.1 ho
    obtain ⟨W', hW', h2, h3⟩ := hN W hW i hi
    refine ⟨_, ⟨W', hW', rfl⟩, ?_, fun h => h3 ((mem_map' _).1 h)⟩
    rw [← map_erase]
    exact map_subset_map.2 h2
  have hnone : (none : Option ι) ∉ (univ : Finset ι).map Function.Embedding.some := by simp
  have huniv : insert none ((univ : Finset ι).map Function.Embedding.some) = univ := by
    ext o
    cases o <;> simp
  have hsew : sewSet Q₁ 𝓖 = (fun W => W.map Function.Embedding.some) '' (𝒟 : Set (Finset ι)) := by
    rw [h𝒟c]
    exact sewSet_image_map Function.Embedding.some Q _
  have hsew' : 𝓖 \ sewSet Q₁ 𝓖 =
      (fun W => W.map Function.Embedding.some) '' (𝓕 \ 𝒟 : Set (Finset ι)) := by
    rw [hsew]
    exact (Set.image_sdiff (map_injective _) _ _).symm
  rw [← hsew, ← hsew'] at hF
  have hlen₁ : (sewPairs Q₁ none).length = Q.length := by rw [length_sewPairs, List.length_map]
  have hM₁ : HasMissingFacesOfCard Q.length (facesOf 𝓖) (univ.map Function.Embedding.some) := by
    intro t ht htF
    obtain ⟨s, hs, rfl⟩ := subset_map_iff.1 ht
    obtain ⟨r, hr, hc, hrF⟩ := hM s hs fun h => htF ((map_mem_facesOf_image _).2 h)
    exact ⟨r.map _, map_subset_map.2 hr, by rw [card_map, hc],
      fun h => hrF ((map_mem_facesOf_image _).1 h)⟩
  refine ⟨_, _, sewPairs Q₁ none, h', hlen₁, ?_, ?_⟩
  · rw [hF, ← huniv]
    exact hS₁.sew hV hN₁ hnone
  · have h2 := hS₁.isBalancedPair hV hN₁
    rw [List.length_map] at h2
    rw [hF, ← huniv, hlen₁]
    exact h2.hasMissingFacesOfCard (facesOf_mono Set.sdiff_subset) hM₁ hnone

end Polytopes

end TopComb.NearlyNeighborly
