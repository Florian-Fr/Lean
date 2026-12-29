module

public import TopComb.NearlyNeighborly.Crosspolytopal
public import TopComb.NearlyNeighborly.Eulerian
public import TopComb.NearlyNeighborly.NineVertices
public import TopComb.Polytope.BoundarySphere
public import TopComb.PolytopeTverberg.Neighborly

/-!
# Neighborly polytopes of odd dimension with all missing faces in the middle dimension

For every odd `k ≥ 1` and every `n ≥ 2k + 4`, and for `k = 2` and every `n ≥ 9`, there is a
`k`-neighborly simplicial polytope of dimension `2k + 1` with `n` vertices all of whose missing
faces have dimension `k`, that is, `k + 1` elements. For `k = 1` these are flag simplicial
`3`-polytopes. The polytopes are obtained from a polytope with `2k + 4` vertices, or with nine
vertices for `k = 2`, by sewing.

* `TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_dim_eq`: **the theorem**.
* `TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_eq_zero`: the statement for
  the numbers `m_i` of the missing faces of the boundary complexes.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Theorem 6.2.
-/

@[expose] public section

open Finset Convex TopComb.Leray TopComb.Polytope TopComb.Polytopes

namespace TopComb.NearlyNeighborly

/-! ### The cyclic polytope with three more vertices than its dimension -/

section Cyclic

variable {m : ℕ}

/-- The points `(l, l², …, l^{2m})` with `l < 2m + 3` on the moment curve. -/
def momentPoint (m : ℕ) (l : Fin (2 * m + 3)) : Fin (2 * m) → ℝ := fun j => (l : ℝ) ^ ((j : ℕ) + 1)

/-- The facets of the cyclic polytope of dimension `2m` with `2m + 3` vertices: the complements of
the sets `{a, b, c}` with `a < b < c` whose parities alternate. -/
noncomputable def alternatingFacets (m : ℕ) : Finset (Finset (Fin (2 * m + 3))) := by
  classical
  exact {K | ∃ a b c : Fin (2 * m + 3), IsAlternating a b c ∧ K = {a, b, c}ᶜ}

theorem mem_alternatingFacets {K : Finset (Fin (2 * m + 3))} : K ∈ alternatingFacets m ↔
    ∃ a b c : Fin (2 * m + 3), IsAlternating a b c ∧ K = {a, b, c}ᶜ := by
  classical
  simp [alternatingFacets]

theorem IsAlternating.card_compl {a b c : Fin (2 * m + 3)} (h : IsAlternating a b c) :
    #({a, b, c} : Finset (Fin (2 * m + 3)))ᶜ = 2 * m := by
  obtain ⟨h1, h2, -, -⟩ := h
  have hab : a ≠ b := fun h => by rw [h] at h1; omega
  have hac : a ≠ c := fun h => by rw [h] at h1; omega
  have hbc : b ≠ c := fun h => by rw [h] at h2; omega
  rw [Finset.card_compl, Fintype.card_fin, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  omega

/-- The product of `x - t` over a set of numbers `t`, up to a sign. -/
private theorem prod_sub_sign (K : Finset (Fin (2 * m + 3))) (x : Fin (2 * m + 3)) (hx : x ∉ K) :
    0 < (-1 : ℝ) ^ #{j ∈ K | x < j} * ∏ j ∈ K, ((x : ℝ) - (j : ℝ)) := by
  have h1 : (-1 : ℝ) ^ #{j ∈ K | x < j} = ∏ j ∈ K, if x < j then (-1 : ℝ) else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [h1, ← prod_mul_distrib]
  refine prod_pos fun j hj => ?_
  split_ifs with h
  · have : (x : ℝ) < j := by exact_mod_cast h
    linarith
  · have h2 : j < x := lt_of_le_of_ne (not_lt.1 h) fun h => hx (h ▸ hj)
    have : (j : ℝ) < x := by exact_mod_cast h2
    linarith

private theorem card_filter_lt {a b c x : Fin (2 * m + 3)} (h : IsAlternating a b c)
    (hx : x = a ∨ x = b ∨ x = c) :
    #{j ∈ ({a, b, c} : Finset (Fin (2 * m + 3)))ᶜ | x < j} % 2 = (c : ℕ) % 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : {j ∈ ({a, b, c} : Finset (Fin (2 * m + 3)))ᶜ | x < j} =
      Ioi x \ {j ∈ ({a, b, c} : Finset (Fin (2 * m + 3))) | x < j} := by
    ext j
    simp only [mem_filter, mem_compl, mem_sdiff, mem_Ioi]
    tauto
  have h6 : {j ∈ ({a, b, c} : Finset (Fin (2 * m + 3))) | x < j} ⊆ Ioi x := fun j hj =>
    mem_Ioi.2 (mem_filter.1 hj).2
  rw [h5, card_sdiff_of_subset h6, Fin.card_Ioi]
  have hab : a < b := h1
  have hbc : b < c := h2
  have hc := c.2
  rcases hx with rfl | rfl | rfl
  · have : {j ∈ ({x, b, c} : Finset (Fin (2 * m + 3))) | x < j} = {b, c} := by
      ext j
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h | h, h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨by simp, hab⟩
        · exact ⟨by simp, hab.trans hbc⟩
    rw [this, card_pair hbc.ne]
    omega
  · have : {j ∈ ({a, x, c} : Finset (Fin (2 * m + 3))) | x < j} = {c} := by
      ext j
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | h, h'⟩
        · exact absurd h' hab.not_gt
        · exact absurd h' (lt_irrefl _)
        · exact h
      · rintro rfl
        exact ⟨by simp, hbc⟩
    rw [this, card_singleton]
    omega
  · have : {j ∈ ({a, b, x} : Finset (Fin (2 * m + 3))) | x < j} = ∅ := by
      ext j
      simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl) h'
      · exact absurd h' (hab.trans hbc).not_gt
      · exact absurd h' hbc.not_gt
      · exact absurd h' (lt_irrefl _)
    rw [this, card_empty]
    omega

/-- The supporting functions of the facets. -/
theorem exists_support_momentPoint {K : Finset (Fin (2 * m + 3))} (hK : K ∈ alternatingFacets m) :
    ∃ g : (Fin (2 * m) → ℝ) →ᵃ[ℝ] ℝ, (∀ i ∈ K, g (momentPoint m i) = 0) ∧
      ∀ i ∉ K, 0 < g (momentPoint m i) := by
  obtain ⟨a, b, c, h, rfl⟩ := mem_alternatingFacets.1 hK
  set K : Finset (Fin (2 * m + 3)) := {a, b, c}ᶜ
  let q : Polynomial ℝ := ∏ j ∈ K, (Polynomial.X - Polynomial.C (j : ℝ))
  have hq : q.natDegree = 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    exact h.card_compl
  let G : (Fin (2 * m) → ℝ) →ᵃ[ℝ] ℝ :=
    (∑ j : Fin (2 * m), q.coeff (j + 1) • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).toAffineMap +
      AffineMap.const ℝ _ (q.coeff 0)
  have hG : ∀ i, G (momentPoint m i) = ∏ j ∈ K, ((i : ℝ) - (j : ℝ)) := by
    intro i
    have h1 : q.eval (i : ℝ) = ∏ j ∈ K, ((i : ℝ) - (j : ℝ)) := by
      simp [q, Polynomial.eval_prod]
    rw [← h1, Polynomial.eval_eq_sum_range, hq, sum_range_succ', ← Fin.sum_univ_eq_sum_range
      (fun j => q.coeff (j + 1) * (i : ℝ) ^ (j + 1))]
    simp [G, momentPoint]
  refine ⟨(-1 : ℝ) ^ (c : ℕ) • G, fun i hi => ?_, fun i hi => ?_⟩
  · change (-1 : ℝ) ^ (c : ℕ) * G (momentPoint m i) = 0
    rw [hG, prod_eq_zero hi (sub_self _), mul_zero]
  · change 0 < (-1 : ℝ) ^ (c : ℕ) * G (momentPoint m i)
    have h2 := prod_sub_sign K i hi
    have h3 := card_filter_lt h (x := i) (by
      simpa only [K, mem_compl, mem_insert, mem_singleton, not_not] using hi)
    rw [hG, neg_one_pow_eq_pow_mod_two, ← h3, ← neg_one_pow_eq_pow_mod_two]
    exact h2

theorem exists_ridge_alternatingFacets {K : Finset (Fin (2 * m + 3))}
    (hK : K ∈ alternatingFacets m) {l : Fin (2 * m + 3)} (hl : l ∈ K) :
    ∃ K' ∈ alternatingFacets m, (∀ j ∈ K, j ≠ l → j ∈ K') ∧ l ∉ K' := by
  obtain ⟨a, b, c, h, rfl⟩ := mem_alternatingFacets.1 hK
  suffices H : ∃ a' b' c' : Fin (2 * m + 3), IsAlternating a' b' c' ∧
      (l = a' ∨ l = b' ∨ l = c') ∧ ∀ x, x = a' ∨ x = b' ∨ x = c' → x = a ∨ x = b ∨ x = c ∨ x = l by
    obtain ⟨a', b', c', h1, h2, h3⟩ := H
    refine ⟨_, mem_alternatingFacets.2 ⟨a', b', c', h1, rfl⟩, fun j hj hjl => ?_, ?_⟩
    · simp only [mem_compl, mem_insert, mem_singleton] at hj ⊢
      intro h4
      have := h3 j h4
      tauto
    · simpa only [mem_compl, mem_insert, mem_singleton, not_not] using h2
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hla : (l : ℕ) ≠ a := fun h => by simp [Fin.ext h] at hl
  have hlb : (l : ℕ) ≠ b := fun h => by simp [Fin.ext h] at hl
  have hlc : (l : ℕ) ≠ c := fun h => by simp [Fin.ext h] at hl
  unfold IsAlternating
  rcases (by omega : (l : ℕ) % 2 = a % 2 ∨ (l : ℕ) % 2 = b % 2) with hp | hp
  · by_cases hlb' : (l : ℕ) < b
    · exact ⟨l, b, c, by omega, by simp, by tauto⟩
    · exact ⟨a, b, l, by omega, by simp, by tauto⟩
  · by_cases h5 : (l : ℕ) < a
    · exact ⟨l, a, b, by omega, by simp, by tauto⟩
    · by_cases h6 : (l : ℕ) < c
      · exact ⟨a, l, c, by omega, by simp, by tauto⟩
      · exact ⟨b, c, l, by omega, by simp, by tauto⟩

theorem facesOf_doubledFacets_alternating (m : ℕ) :
    facesOf (doubledFacets (alternatingFacets m) : Set (Finset (Fin (2 * m + 3) × Bool))) =
      alternatingComplex m := by
  ext t
  rw [mem_facesOf_doubledFacets]
  constructor
  · rintro ⟨K, hK, h⟩
    obtain ⟨a, b, c, h1, rfl⟩ := mem_alternatingFacets.1 hK
    refine ⟨a, b, c, h1, fun x hx h2 => ?_⟩
    have := h x h2.1 h2.2
    simp only [mem_compl, mem_insert, mem_singleton] at this
    exact this hx
  · rintro ⟨a, b, c, h1, h⟩
    refine ⟨_, mem_alternatingFacets.2 ⟨a, b, c, h1, rfl⟩, fun x h2 h3 => ?_⟩
    simp only [mem_compl, mem_insert, mem_singleton]
    exact fun hx => h x hx ⟨h2, h3⟩

theorem isSimplicialFacetSystem_doubled_momentPoint (m : ℕ) :
    IsSimplicialFacetSystem (doubledPoint (momentPoint m))
      (doubledFacets (alternatingFacets m)) := by
  refine isSimplicialFacetSystem_doubled ?_ (fun K hK => ?_)
    (fun K hK => exists_support_momentPoint hK)
    fun K hK i hi => exists_ridge_alternatingFacets hK hi
  · exact ⟨_, mem_alternatingFacets.2 ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      ⟨by simp, by simp, by simp, by simp⟩, rfl⟩⟩
  · obtain ⟨a, b, c, h, rfl⟩ := mem_alternatingFacets.1 hK
    rw [h.card_compl, Module.finrank_fin_fun]

end Cyclic

/-! ### The families -/

/-- **Repeated sewing.** -/
theorem exists_facetSystem_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → E}
    {𝓕 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕) (hd : 2 ≤ Module.finrank ℝ E)
    {Q : List (ι × ι)} (hQ : Q ≠ []) (hS : IsSewable Q (facesOf (𝓕 : Set (Finset ι))) univ)
    (hM : HasMissingFacesOfCard Q.length (facesOf (𝓕 : Set (Finset ι))) univ) (j : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (q : κ → E) (𝓖 : Finset (Finset κ))
      (Q' : List (κ × κ)), Fintype.card κ = Fintype.card ι + j ∧ IsSimplicialFacetSystem q 𝓖 ∧
      Q'.length = Q.length ∧ IsSewable Q' (facesOf (𝓖 : Set (Finset κ))) univ ∧
      HasMissingFacesOfCard Q'.length (facesOf (𝓖 : Set (Finset κ))) univ := by
  induction j with
  | zero => exact ⟨ι, inferInstance, inferInstance, p, 𝓕, Q, rfl, h, rfl, hS, hM⟩
  | succ j ih =>
    obtain ⟨κ, _, _, q, 𝓖, Q', h1, h2, h3, h4, h5⟩ := ih
    have hQ' : Q' ≠ [] := fun h => hQ (List.length_eq_zero_iff.1 (by rw [← h3, h]; rfl))
    obtain ⟨q', 𝓖', Q'', h6, h7, h8, h9⟩ := exists_isSewable_option h2 hd hQ' h4 h5
    exact ⟨Option κ, inferInstance, inferInstance, q', 𝓖', Q'',
      by rw [Fintype.card_option, h1]; rfl, h6, h7.trans h3, h8, h9⟩

/-- Linear isomorphisms preserve systems of facets. -/
theorem _root_.TopComb.Polytopes.IsSimplicialFacetSystem.comp_linearEquiv {ι E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {p : ι → E} {𝓕 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕) (L : E ≃ₗ[ℝ] E') :
    IsSimplicialFacetSystem (L ∘ p) 𝓕 := by
  refine ⟨h.nonempty, fun W hW => (h.card_eq W hW).trans L.finrank_eq, fun W hW => ?_,
    h.exists_ridge, h.exists_mem⟩
  obtain ⟨g, h0, h1⟩ := h.exists_support W hW
  refine ⟨g.comp L.symm.toLinearMap.toAffineMap, fun i hi => ?_, fun i hi => ?_⟩
  · simpa using h0 i hi
  · simpa using h1 i hi

section Polytopes

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ι → E} {𝓕 : Finset (Finset ι)}

private theorem exists_image_eq [DecidableEq E] (h : IsSimplicialFacetSystem p 𝓕) {S : Finset E}
    (hS : (S : Set E) ⊆ (convexHull ℝ (Set.range p)).extremePoints ℝ) :
    ∃ s : Finset ι, s.image p = S := by
  classical
  rw [h.extremePoints_eq] at hS
  refine ⟨univ.filter fun i => p i ∈ S, ?_⟩
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (mem_filter.1 hi).2
  · intro hx
    obtain ⟨i, rfl⟩ := hS hx
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩

/-- The hull of the points is `j`-neighborly if all sets of at most `j` indices are faces. -/
theorem isNeighborly_of_isNeighborlyOn (h : IsSimplicialFacetSystem p 𝓕)
    (hd : 1 ≤ Module.finrank ℝ E) {j : ℕ}
    (hN : IsNeighborlyOn j (facesOf (𝓕 : Set (Finset ι))) univ) :
    PolytopeTverberg.IsNeighborly (convexHull ℝ (Set.range p)) j := by
  classical
  intro S hS hc
  obtain ⟨s, rfl⟩ := exists_image_eq h hS
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [image_empty, coe_empty, convexHull_empty]
    exact isFace_empty _
  · rw [card_image_of_injective _ h.injective] at hc
    exact (isFace_convexHull (isPolytope_convexHull_range p) (h.isSimplicial hd)
      ((h.image_mem_boundaryComplex_iff hd).2 ⟨hne, hN s (subset_univ s) hc⟩)).1

/-- The missing faces of the boundary complex have `j + 1` vertices if every set of indices that is
not a face contains such a set with `j + 1` elements. -/
theorem card_eq_of_isMinimalNonFace [DecidableEq E] (h : IsSimplicialFacetSystem p 𝓕)
    (hd : 1 ≤ Module.finrank ℝ E) {j : ℕ}
    (hM : HasMissingFacesOfCard j (facesOf (𝓕 : Set (Finset ι))) univ) {σ : Finset E}
    (hσ : (σ : Set E) ⊆ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (hmin : (boundaryComplex (convexHull ℝ (Set.range p))).IsMinimalNonFace σ) : #σ = j + 1 := by
  classical
  obtain ⟨s, rfl⟩ := exists_image_eq h hσ
  obtain ⟨hne, hnf, hsub⟩ := PreAbstractSimplicialComplex.isMinimalNonFace_iff.1 hmin
  obtain ⟨r, hr, hc, hrF⟩ := hM s (subset_univ s) fun h' =>
    hnf ((h.image_mem_boundaryComplex_iff hd).2 ⟨image_nonempty.1 hne, h'⟩)
  have h1 : r = s := by
    by_contra hrs
    refine hrF ((h.image_mem_boundaryComplex_iff hd).1 (hsub ?_ ?_)).2
    · exact image_nonempty.2 (card_pos.1 (by omega))
    · exact (image_ssubset_image h.injective).2 (ssubset_of_subset_of_ne hr hrs)
  rw [card_image_of_injective _ h.injective, ← h1, hc]

end Polytopes

/-- The polytopes of the theorem, given by their systems of facets. -/
theorem exists_facetSystem_missing {k n : ℕ} (h : Odd k ∧ 2 * k + 4 ≤ n ∨ k = 2 ∧ 9 ≤ n) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (q : κ → (Fin (2 * k + 1) → ℝ))
      (𝓖 : Finset (Finset κ)) (Q : List (κ × κ)), Fintype.card κ = n ∧
      IsSimplicialFacetSystem q 𝓖 ∧ Q.length = k ∧
      IsSewable Q (facesOf (𝓖 : Set (Finset κ))) univ ∧
      HasMissingFacesOfCard Q.length (facesOf (𝓖 : Set (Finset κ))) univ := by
  rcases h with ⟨⟨m, rfl⟩, hn⟩ | ⟨rfl, hn⟩
  · obtain ⟨Q, hQ, hS⟩ := exists_isSewable_doubled m
    have hdim : Module.finrank ℝ ((Fin (2 * m) → ℝ) × (Fin (2 * m + 3) → ℝ)) =
        2 * (2 * m + 1) + 1 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
      ring
    rw [← facesOf_doubledFacets_alternating] at hS
    obtain ⟨κ, i₁, i₂, q, 𝓖, Q', h1, h2, h3, h4, h5⟩ := exists_facetSystem_add
      (isSimplicialFacetSystem_doubled_momentPoint m) (by rw [hdim]; omega)
      (fun h => by rw [h] at hQ; simp at hQ) hS
      (by
        rw [hQ, facesOf_doubledFacets_alternating]
        exact hasMissingFacesOfCard_alternatingComplex m _) (n - (2 * (2 * m + 1) + 4))
    have hdim' : Module.finrank ℝ ((Fin (2 * m) → ℝ) × (Fin (2 * m + 3) → ℝ)) =
        Module.finrank ℝ (Fin (2 * (2 * m + 1) + 1) → ℝ) := by
      rw [hdim, Module.finrank_fin_fun]
    refine ⟨κ, i₁, i₂, _, 𝓖, Q', ?_, h2.comp_linearEquiv (LinearEquiv.ofFinrankEq _ _ hdim'),
      h3.trans hQ, h4, h5⟩
    rw [h1, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · obtain ⟨κ, i₁, i₂, q, 𝓖, Q', h1, h2, h3, h4, h5⟩ := exists_facetSystem_add
      isSimplicialFacetSystem_ninePoints (by rw [Module.finrank_fin_fun]; omega)
      (by simp) isSewable_ninePoints hasMissingFacesOfCard_ninePoints (n - 9)
    refine ⟨κ, i₁, i₂, q, 𝓖, Q', ?_, h2, h3, h4, h5⟩
    rw [h1, Fintype.card_fin]
    omega

/-- **Neighborly polytopes with missing faces of one dimension** (arXiv:2505.20699, Theorem 6.2).
Let `k` be odd and `n ≥ 2k + 4`, or let `k = 2` and `n ≥ 9`. Then there is a simplicial polytope of
dimension `2k + 1` with `n` vertices that is `k`-neighborly and all of whose missing faces have
`k + 1` vertices, that is, dimension `k`. -/
theorem exists_neighborly_polytope_missing_dim_eq {k n : ℕ}
    (h : Odd k ∧ 2 * k + 4 ≤ n ∨ k = 2 ∧ 9 ≤ n) :
    ∃ P : Set (Fin (2 * k + 1) → ℝ), IsPolytope P ∧ affineDim P = 2 * k + 1 ∧ IsSimplicial P ∧
      (P.extremePoints ℝ).ncard = n ∧ PolytopeTverberg.IsNeighborly P k ∧
      ∀ σ : Finset (Fin (2 * k + 1) → ℝ), (σ : Set _) ⊆ P.extremePoints ℝ →
        (boundaryComplex P).IsMinimalNonFace σ → #σ = k + 1 := by
  obtain ⟨κ, _, _, q, 𝓖, Q, hcard, hsys, hlen, hS, hM⟩ := exists_facetSystem_missing h
  have hd : 1 ≤ Module.finrank ℝ (Fin (2 * k + 1) → ℝ) := by rw [Module.finrank_fin_fun]; omega
  refine ⟨convexHull ℝ (Set.range q), isPolytope_convexHull_range q, ?_, hsys.isSimplicial hd, ?_,
    isNeighborly_of_isNeighborlyOn hsys hd (hlen ▸ hS.isNeighborlyOn), fun σ hσ hmin => ?_⟩
  · rw [hsys.affineDim_eq hd, Module.finrank_fin_fun]
  · rw [hsys.ncard_extremePoints, Nat.card_eq_fintype_card, hcard]
  · rw [card_eq_of_isMinimalNonFace hsys hd hM hσ hmin, hlen]

/-- **Neighborly spheres with missing faces of one dimension.** For `k` and `n` as in the theorem
there is a combinatorial `2k`-sphere with `n` vertices that is `k`-neighborly and has no missing
faces of a positive dimension different from `k`. In particular `m_{k+1} = 0`. For `k = 2` this is
the case `m = 0` of Theorem 6.3 in arXiv:2505.20699. -/
theorem exists_neighborly_sphere_missingFaceCount_eq_zero {k n : ℕ}
    (h : Odd k ∧ 2 * k + 4 ≤ n ∨ k = 2 ∧ 9 ≤ n) :
    ∃ K : PreAbstractSimplicialComplex (Fin (2 * k + 1) → ℝ), K.IsCombinatorialSphere (2 * k) ∧
      K.faceCount 0 = n ∧ IsNeighborlyComplex K k ∧
      ∀ i, 1 ≤ i → i ≠ k → missingFaceCount K i = 0 := by
  classical
  obtain ⟨κ, _, _, q, 𝓖, Q, hcard, hsys, hlen, hS, hM⟩ := exists_facetSystem_missing h
  have hd : 1 ≤ Module.finrank ℝ (Fin (2 * k + 1) → ℝ) := by rw [Module.finrank_fin_fun]; omega
  have hP := isPolytope_convexHull_range q
  have hk : 1 ≤ k := by
    rcases h with ⟨⟨m, rfl⟩, -⟩ | ⟨rfl, -⟩ <;> omega
  have hdim : affineDim (convexHull ℝ (Set.range q)) = 2 * k + 1 := by
    rw [hsys.affineDim_eq hd, Module.finrank_fin_fun]
  -- the numbers of small faces
  have hcount : ∀ j, j + 1 ≤ k →
      (boundaryComplex (convexHull ℝ (Set.range q))).augFaceCount (j + 1) = n.choose (j + 1) := by
    intro j hj
    rw [hsys.augFaceCount_succ_eq hd, ← hcard, ← card_univ, ← card_powersetCard,
      ← Set.ncard_coe_finset]
    congr 1
    ext s
    rw [mem_coe, mem_powersetCard]
    exact ⟨fun h => ⟨subset_univ s, h.1⟩, fun h => ⟨h.2, hS.isNeighborlyOn s h.1 (by
      rw [h.2, hlen]
      exact hj)⟩⟩
  have h0 : (boundaryComplex (convexHull ℝ (Set.range q))).faceCount 0 = n := by
    rw [← PreAbstractSimplicialComplex.augFaceCount_succ, hcount 0 hk, Nat.choose_one_right]
  refine ⟨boundaryComplex (convexHull ℝ (Set.range q)),
    isCombinatorialSphere_boundaryComplex hP (hsys.isSimplicial hd) (by omega) hdim, h0, ?_,
    fun i hi hik => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [IsNeighborlyComplex, h0, hcount j le_rfl]
  · have hempty : {σ : Finset (Fin (2 * k + 1) → ℝ) |
        (boundaryComplex (convexHull ℝ (Set.range q))).IsMinimalNonFace σ ∧ #σ = i + 1} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro σ ⟨hσ, hc⟩
      have hsub := (PreAbstractSimplicialComplex.isMinimalNonFace_iff.1 hσ).2.2
      have hV : (σ : Set _) ⊆ (convexHull ℝ (Set.range q)).extremePoints ℝ := fun x hx => by
        have h1 : {x} ⊂ σ := by
          refine ssubset_of_subset_of_ne (singleton_subset_iff.2 hx) fun h => ?_
          rw [← h, card_singleton] at hc
          omega
        exact (hsub (singleton_nonempty x) h1).2.1 (by simp)
      have h2 := card_eq_of_isMinimalNonFace hsys hd hM hV hσ
      omega
    rw [missingFaceCount, hempty, Set.ncard_empty]

end TopComb.NearlyNeighborly
