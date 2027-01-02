module

public import SqueezedShellings.Definitions
public import TopComb.Rigidity.Pseudomanifold
public import TopComb.Shelling.PrefixReplacement
public import TopComb.Shelling.Reversal
public import TopComb.Shelling.ReversedRestrictionSets

/-!
# Shellings and restriction faces

The general statements on shellings in Section 2.2 and Appendix A of arXiv:2607.20717, for
simplicial balls and spheres in the topological sense.

* `SqueezedShellings.isShellingOrder_iff_intersections`: the definition of a shelling by the
  intersections with the previous facets agrees with `PreAbstractSimplicialComplex.IsShellingOrder`.
* `SqueezedShellings.lemma_2_2`: the restriction face criterion;
  `SqueezedShellings.added_iff_mem_interval`, `SqueezedShellings.hNumber_eq_card`: the interval of
  the added faces and the `h`-numbers.
* `SqueezedShellings.lemma_A_1`: **prefix replacement.**
* `SqueezedShellings.lemma_A_2`: **reversibility** of the shellings of spheres.
-/

@[expose] public section

open Finset Metric PreAbstractSimplicialComplex TopComb

namespace SqueezedShellings

variable {ι : Type*} [DecidableEq ι] {d m : ℕ}

/-- **The definition of a shelling.** Let `F_1, …, F_m` be distinct sets with `d + 1 ≥ 2` elements.
They form a shelling order if and only if for every facet except the first one, the intersection of
the simplex on `F_j` with the complex of the previous facets is a nonempty pure complex of
dimension `d - 1`. -/
theorem isShellingOrder_iff_intersections (hd : 1 ≤ d) {F : Fin m → Finset ι}
    (hcard : ∀ j, (F j).card = d + 1) (hinj : Function.Injective F) :
    IsShellingOrder d F ↔ ∀ j : Fin m, 0 < (j : ℕ) →
      (∃ ρ : Finset ι, ρ.Nonempty ∧ ρ ⊆ F j ∧ ∃ i < j, ρ ⊆ F i) ∧
      ∀ σ : Finset ι, σ.Nonempty → σ ⊆ F j → (∃ i < j, σ ⊆ F i) →
        ∃ ρ : Finset ι, σ ⊆ ρ ∧ ρ.card = d ∧ ρ ⊆ F j ∧ ∃ i < j, ρ ⊆ F i := by
  constructor
  · intro hF j hj
    obtain ⟨-, h⟩ := isShellingOrder_iff_finset.1 hF
    have key : ∀ i < j, ∃ ρ : Finset ι, F i ∩ F j ⊆ ρ ∧ ρ.card = d ∧ ρ ⊆ F j ∧
        ∃ k < j, ρ ⊆ F k := fun i hij => by
      obtain ⟨k, x, hk, hx, h1, h2⟩ := h i j hij
      refine ⟨F k ∩ F j, h1, ?_, inter_subset_right, k, hk, inter_subset_left⟩
      rw [h2, card_erase_of_mem hx, hcard, Nat.add_sub_cancel]
    refine ⟨?_, fun σ _ hσ ⟨i, hij, hi⟩ => ?_⟩
    · obtain ⟨ρ, -, h1, h2, h3⟩ := key ⟨0, hj.trans j.isLt⟩ (Fin.lt_def.2 hj)
      exact ⟨ρ, card_pos.1 (by omega), h2, h3⟩
    · obtain ⟨ρ, h0, h1⟩ := key i hij
      exact ⟨ρ, (subset_inter hi hσ).trans h0, h1⟩
  · intro h
    refine isShellingOrder_iff_finset.2 ⟨hcard, fun i j hij => ?_⟩
    obtain ⟨⟨τ, hτ, hτj, hτi⟩, h1⟩ := h j ((Nat.zero_le _).trans_lt (Fin.lt_def.1 hij))
    obtain ⟨ρ, h2, h3, h4, k, hk, h5⟩ : ∃ ρ : Finset ι, F i ∩ F j ⊆ ρ ∧ ρ.card = d ∧ ρ ⊆ F j ∧
        ∃ k < j, ρ ⊆ F k := by
      rcases (F i ∩ F j).eq_empty_or_nonempty with h0 | h0
      · obtain ⟨ρ, -, h2⟩ := h1 τ hτ hτj hτi
        exact ⟨ρ, h0 ▸ empty_subset ρ, h2⟩
      · exact h1 _ h0 inter_subset_right ⟨i, hij, inter_subset_left⟩
    have h6 : ρ = F k ∩ F j := by
      refine eq_of_subset_of_card_le (subset_inter h5 h4) ?_
      rw [h3, ← Nat.lt_succ_iff, Nat.succ_eq_add_one, ← hcard j]
      refine card_lt_card ⟨inter_subset_right, fun h7 => hk.ne (hinj ?_)⟩
      exact (eq_of_subset_of_card_le (h7.trans inter_subset_left) (by rw [hcard, hcard])).symm
    obtain ⟨x, hx⟩ : ∃ x, F j \ ρ = {x} := card_eq_one.1 (by
      rw [card_sdiff_of_subset h4, hcard, h3, Nat.add_sub_cancel_left])
    have hx1 := mem_sdiff.1 (hx ▸ mem_singleton_self x : x ∈ F j \ ρ)
    refine ⟨k, x, hk, hx1.1, h6 ▸ h2, ?_⟩
    rw [← h6, ← sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self h4]

/-- **Lemma 2.2. Restriction face criterion.** Let `F_1, …, F_m` be an ordering of the facets of a
pure simplicial complex of dimension `d`. Every `F_j` has a restriction face `X_j` if and only if
`F_1, …, F_m` is a shelling order. -/
theorem lemma_2_2 {F : Fin m → Finset ι} (hcard : ∀ j, (F j).card = d + 1) :
    (∀ j, ∃ X, Shelling.IsRestrictionFace F j X) ↔ IsShellingOrder d F :=
  (Shelling.isShellingOrder_iff_forall_exists_isRestrictionFace hcard).symm

/-- **The faces that are added at step `j`** of a shelling are the members of the interval
`[X_j, F_j]`, where `X_j` is the restriction face of `F_j`. -/
theorem added_iff_mem_interval {F : Fin m → Finset ι} (hF : IsShellingOrder d F) {j : Fin m}
    {X : Finset ι} (hX : Shelling.IsRestrictionFace F j X) {σ : Finset ι} :
    (σ ⊆ F j ∧ ∀ i < j, ¬ σ ⊆ F i) ↔ X ⊆ σ ∧ σ ⊆ F j := by
  rw [hX.eq_restrictionSet]
  exact Shelling.subset_and_forall_not_subset_iff hF

/-- **The `h`-numbers of a shelling.** The number `h_i` is the number of the restriction faces with
`i` elements. -/
theorem hNumber_eq_card {K : PreAbstractSimplicialComplex ι} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOf K d F) {X : Fin m → Finset ι}
    (hX : ∀ j, Shelling.IsRestrictionFace F j (X j)) (i : ℕ) :
    K.hNumber (d + 1) i = ((univ.filter fun j => (X j).card = i).card : ℤ) := by
  rw [hF.2, hF.1.hNumber_ofFacets hm]
  simp only [fun j => (hX j).eq_restrictionSet]

/-! ### Balls and spheres -/

/-- Simplicial balls and spheres are weak pseudomanifolds with connected links. -/
private theorem isWeakPseudomanifold_and_hasConnectedLinks {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (h : IsSimplicialBall K d ∨ IsSimplicialSphere K d) :
    K.IsWeakPseudomanifold d ∧ ComplexClasses.HasConnectedLinks K := by
  rcases h with ⟨-, ⟨e⟩⟩ | ⟨hpure, ⟨e⟩⟩
  · exact ⟨LocalHomology.isWeakPseudomanifold_of_homeomorph_closedBall hfin e,
      LocalHomology.hasConnectedLinks_of_homeomorph_closedBall hfin e⟩
  · refine ⟨?_, (FaceNumbers.isCohenMacaulay_of_homeomorph_sphere (R := ℤ)
      hfin e).hasConnectedLinks⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine isWeakPseudomanifold_iff.2 ⟨hpure, fun ρ hρ => ?_⟩
      obtain ⟨h1, h2⟩ := isRidge_iff.1 hρ
      exact absurd h2 (card_pos.2 (K.isRelLowerSet_faces h1).1).ne'
    · exact (Rigidity.isNormalPseudomanifold_of_homeomorph_sphere hd hfin e).isWeakPseudomanifold

omit [DecidableEq ι] in
theorem ofFacets_append {k n : ℕ} (F : Fin k → Finset ι) (G : Fin n → Finset ι) :
    ofFacets (Fin.append F G) = ofFacets F ⊔ ofFacets G := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_sup, mem_ofFacets_iff, mem_ofFacets_iff,
    mem_ofFacets_iff, ← and_or_left]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left i => exact .inl ⟨i, by rwa [Fin.append_left] at hj⟩
    | right i => exact .inr ⟨i, by rwa [Fin.append_right] at hj⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd n i, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd k i, by rwa [Fin.append_right]⟩

/-- **Lemma A.1. Prefix replacement.** Let `Δ` be a simplicial sphere or a simplicial ball with a
shelling order `F_1, …, F_{m+n}`, where `m ≥ 1`, and let `Δ₁` be the simplicial ball generated by
`F_1, …, F_m`. Let `Δ₂` be a simplicial ball with a shelling order `G_1, …, G_r`. Suppose that
`∂Δ₂ = ∂Δ₁` and that `Δ' = Δ₂ ∪ (Δ ∖ Δ₁)` is a simplicial ball or sphere in which no facet of `Δ₂`
is a facet of `Δ ∖ Δ₁`. Then `G_1, …, G_r, F_{m+1}, …, F_{m+n}` is a shelling order of `Δ'`. The
hypotheses `_hΔ₁` and `_hΔ₂`, that `Δ₁` and `Δ₂` are balls, are not used. -/
theorem lemma_A_1 {n r : ℕ} {Δ Δ₁ Δ₂ Δ' : PreAbstractSimplicialComplex ι}
    {F : Fin (m + n) → Finset ι} {G : Fin r → Finset ι} (hm : 1 ≤ m)
    (hΔ : IsSimplicialSphere Δ d ∨ IsSimplicialBall Δ d) (hF : IsShellingOf Δ d F)
    (_hΔ₁ : IsSimplicialBall Δ₁ d) (h₁ : Δ₁ = ofFacets fun i => F (Fin.castAdd n i))
    (_hΔ₂ : IsSimplicialBall Δ₂ d) (hG : IsShellingOf Δ₂ d G)
    (hbd : Δ₂.pseudomanifoldBoundary d = Δ₁.pseudomanifoldBoundary d)
    (h' : Δ' = Δ₂ ⊔ ofFacets fun j => F (Fin.natAdd m j))
    (hΔ' : IsSimplicialBall Δ' d ∨ IsSimplicialSphere Δ' d)
    (hne : ∀ i j, G i ≠ F (Fin.natAdd m j)) :
    IsShellingOf Δ' d (Fin.append G fun j => F (Fin.natAdd m j)) := by
  obtain ⟨hF, rfl⟩ := hF
  obtain ⟨hG, rfl⟩ := hG
  subst h₁ h'
  rw [← ofFacets_append] at hΔ' ⊢
  obtain ⟨h1, h2⟩ := isWeakPseudomanifold_and_hasConnectedLinks (finite_faces_ofFacets _) hΔ.symm
  obtain ⟨h3, h4⟩ := isWeakPseudomanifold_and_hasConnectedLinks (finite_faces_ofFacets _) hΔ'
  exact ⟨Shelling.IsShellingOrder.replace_prefix hF hG hm h1 h2 h3 h4 hne hbd, rfl⟩

/-- **Lemma A.2. Reversibility.** If `F_1, …, F_s` is a shelling order of a simplicial sphere, then
so is the reverse order `F_s, …, F_1`. -/
theorem lemma_A_2 {Δ : PreAbstractSimplicialComplex ι} {F : Fin m → Finset ι}
    (hΔ : IsSimplicialSphere Δ d) (hF : IsShellingOf Δ d F) :
    IsShellingOf Δ d fun j => F j.rev := by
  obtain ⟨hF, rfl⟩ := hF
  obtain ⟨-, ⟨e⟩⟩ := hΔ
  refine ⟨Shelling.IsShellingOrder.comp_rev hF
    (FaceNumbers.isEulerianSphere_of_homeomorph_sphere (finite_faces_ofFacets F) e), ?_⟩
  refine SetLike.ext fun σ => ?_
  rw [mem_ofFacets_iff, mem_ofFacets_iff]
  exact and_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ⟨j.rev, by rwa [Fin.rev_rev]⟩,
    fun ⟨j, hj⟩ => ⟨j.rev, hj⟩⟩

end SqueezedShellings
