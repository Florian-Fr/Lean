module

public import TopComb.FaceRing.CohenMacaulayRing
public import TopComb.FaceRingLocalCohomology.TypeOne
public import TopComb.LocalHomology.GorensteinStar

/-!
# Gorenstein face rings

Let `K` be a simplicial complex on a finite set of `n` vertices, `k` a field and `S` the polynomial
ring in the vertices. The face ring `k[K]` is Gorenstein if it is a Cohen–Macaulay ring and its last
Betti number `dim Tor_i^S(k[K], k)` is one; this number is the type of the ring. The file
`TopComb.FaceRingLocalCohomology.Socle` shows that it is the dimension of the socle of each quotient
by a linear system of parameters.

* `TopComb.FaceRingLocalCohomology.finrank_koszulHomology_eq_sum_avoidRank`: the last Betti number
  of a Cohen–Macaulay face ring as a sum over sets of vertices.
* `TopComb.FaceRingLocalCohomology.FaceRingIsGorenstein`: the definition.
* `TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff`: **Stanley's theorem**: `k[K]` is
  Gorenstein if and only if `K` is the join of a simplex, possibly empty, with a complex that is
  empty or Gorenstein* over `k`.
* `TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_of_forall_exists`: if no vertex is in
  all maximal faces, `k[K]` is Gorenstein if and only if `K` is empty or Gorenstein*.

## References

* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, 1996, Chapter II.
* M. Hochster, *Cohen–Macaulay rings, combinatorics, and simplicial complexes*, 1977.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRing TopComb.MonomialIdeals

universe u w

namespace TopComb.FaceRingLocalCohomology

variable {ι : Type w} [Fintype ι] [LinearOrder ι] {k : Type u} [Field k]
  {K : PreAbstractSimplicialComplex ι} {D : ℕ}

/-! ### The last Betti number -/

variable (k K) in
/-- **Hochster's formula for the type.** The dimension of `Tor_i(k[K], k)` for `i = n - D`, where
`n` is the number of the vertices, is the sum over the sets `U` with at most `D` elements of the
dimensions of the reduced homology of the deletion of `U` on the chains with `D - |U|` vertices. -/
theorem finrank_koszulHomology_eq_sum_avoidRank (hD : D ≤ Fintype.card ι) :
    Module.finrank k (koszulHomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k)
      (Fintype.card ι - D)) =
        ∑ U : Finset ι with U.card ≤ D, avoidRank k (augFaces K) D ∅ U := by
  rw [finrank_koszulHomology]
  refine sum_nbij' (fun W => Wᶜ) (fun U => Uᶜ) (fun W hW => ?_) (fun U hU => ?_)
    (fun W _ => compl_compl W) (fun U _ => compl_compl U) fun W hW => ?_
  · have h1 := (mem_filter.mp hW).2
    have h2 := card_compl_add_card W
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  · have h1 := (mem_filter.mp hU).2
    have h2 := card_compl_add_card U
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  · have h1 := (mem_filter.mp hW).2
    have h2 := card_compl_add_card W
    rw [avoidRank, linkAvoiding_empty_compl, card_empty,
      show D - 0 - Wᶜ.card = W.card - (Fintype.card ι - D) by omega]

/-- The number `D` of a Cohen–Macaulay complex: one more than its dimension, and `0` for the empty
complex. -/
theorem exists_forall_acyc_of_isCohenMacaulay (h : IsCohenMacaulay k K) :
    ∃ D, D ≤ Fintype.card ι ∧ (∀ σ ∈ augFaces K, σ.card ≤ D) ∧
      ∀ σ ∈ augFaces K, ∀ j, j + σ.card < D → Acyc k (Leray.link (augFaces K) σ) j := by
  rcases eq_bot_or_exists_card_eq K with rfl | ⟨d, hd, σ, hσ, hc⟩
  · refine ⟨0, Nat.zero_le _, fun σ hσ => ?_, fun σ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    rcases hσ with rfl | hσ
    · exact card_empty.le
    · exact (notMem_bot hσ).elim
  · refine ⟨d + 1, hc ▸ card_le_univ σ, fun τ hτ => ?_, fun τ hτ j hj => ?_⟩
    · rcases hτ with rfl | hτ
      · exact Nat.zero_le _
      · exact hd τ hτ
    · have h1 := (isCohenMacaulay_iff_of_isPure
        (LocalHomology.isPure_of_isCohenMacaulay h hd ⟨σ, hσ, hc⟩)
        fun h0 => notMem_bot (h0 ▸ hσ)).mp h τ hτ
      rw [← augFaces_link hτ]
      exact isAcyclicBelow_iff.mp h1 j (by omega)

omit [Fintype ι] in
theorem isCohenMacaulay_of_forall_acyc (hD : ∀ σ ∈ augFaces K, σ.card ≤ D)
    (hac : ∀ σ ∈ augFaces K, ∀ j, j + σ.card < D → Acyc k (Leray.link (augFaces K) σ) j) :
    IsCohenMacaulay k K := by
  rcases D with _ | d
  · have : K = ⊥ := by
      by_contra hne
      obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot hne
      have := (K.isRelLowerSet_faces hτ).1.card_pos
      have := hD τ (Or.inr hτ)
      omega
    subst this
    exact isCohenMacaulay_bot
  · refine isCohenMacaulay_of_isAcyclicBelow_link (fun σ hσ => hD σ (Or.inr hσ)) fun σ hσ =>
      isAcyclicBelow_iff.mpr fun j hj => ?_
    rw [augFaces_link hσ]
    exact hac σ hσ j (by omega)

/-- The Betti numbers of a Cohen–Macaulay face ring above the last one vanish. -/
theorem subsingleton_koszulHomology_of_lt
    (hac : ∀ σ ∈ augFaces K, ∀ j, j + σ.card < D → Acyc k (Leray.link (augFaces K) σ) j) {j : ℕ}
    (hj : Fintype.card ι - D < j) :
    Subsingleton (koszulHomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) j) := by
  rcases le_or_gt j (Fintype.card ι) with hjn | hjn
  · refine (koszulExact_iff (i := Fintype.card ι - j) _ _ (by omega)).mp
      ((forall_koszulExact_iff (r := D)).mpr (fun σ hσ => isAcyclicBelow_iff.mpr fun j hj => ?_) _
        (by omega))
    rw [augFaces_link hσ]
    exact hac σ hσ j (by omega)
  · refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr fun f hf => ?_)
    have : f = 0 := funext fun τ => hf.1 τ (by have := card_le_univ τ; omega)
    rw [this]
    exact zero_mem _

/-! ### Gorenstein face rings -/

variable (k K) in
/-- The face ring `k[K]` is **Gorenstein**: it is a Cohen–Macaulay ring, and the last Betti number
`dim Tor_i(k[K], k)` over the polynomial ring in the vertices, that is, the type of the ring, is
one. -/
def FaceRingIsGorenstein : Prop :=
  TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) ∧
    ∃ i, Module.finrank k (koszulHomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) =
        1 ∧
      ∀ j, i < j →
        Subsingleton (koszulHomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) j)

/-- The definition for a complex whose links have homology in the top degree only. -/
theorem faceRingIsGorenstein_iff_sum (hDn : D ≤ Fintype.card ι) (hD : ∀ σ ∈ augFaces K, σ.card ≤ D)
    (hac : ∀ σ ∈ augFaces K, ∀ j, j + σ.card < D → Acyc k (Leray.link (augFaces K) σ) j) :
    FaceRingIsGorenstein k K ↔
      ∑ U : Finset ι with U.card ≤ D, avoidRank k (augFaces K) D ∅ U = 1 := by
  rw [← finrank_koszulHomology_eq_sum_avoidRank k K hDn]
  constructor
  · rintro ⟨-, i, hi, hlt⟩
    have hpos : Module.finrank k (koszulHomology (X : ι → MvPolynomial ι k)
        (K.StanleyReisnerRing k) (Fintype.card ι - D)) ≠ 0 := by
      rw [finrank_koszulHomology_eq_sum_avoidRank k K hDn]
      obtain ⟨U, hU, h0⟩ := exists_avoidRank_pos (isLowerSet_augFaces K) empty_mem_augFaces hD hac
      exact fun h => h0 (sum_eq_zero_iff.mp h U (mem_filter.mpr ⟨mem_univ U, hU⟩))
    have h1 : i = Fintype.card ι - D := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hlt _ h
        exact hpos Module.finrank_zero_of_subsingleton
      · have := subsingleton_koszulHomology_of_lt hac h
        rw [Module.finrank_zero_of_subsingleton] at hi
        exact zero_ne_one hi
    rwa [← h1]
  · exact fun h => ⟨(ringIsCohenMacaulay_stanleyReisnerRing_iff k K).mpr
      (isCohenMacaulay_of_forall_acyc hD hac), _, h, fun j hj =>
        subsingleton_koszulHomology_of_lt hac hj⟩

/-! ### Gorenstein* complexes and spheres -/

/-- A complex is Gorenstein* of dimension `d` if and only if its faces, including the empty face,
are a family whose links have the homology of spheres. -/
theorem isSphereLike_augFaces_iff {d : ℕ} :
    IsSphereLike k (augFaces K) (d + 1) ↔ IsGorensteinStar k K d := by
  constructor
  · intro h
    refine ⟨fun σ hσ => h.card_le σ (Or.inr hσ), fun σ hσ => ?_⟩
    have hd : ∀ σ ∈ K, σ.card ≤ d + 1 := fun σ hσ => h.card_le σ (Or.inr hσ)
    have h1 : IsAcyclicBelow k (link K σ) (d + 1 - σ.card) := isAcyclicBelow_iff.mpr fun j hj => by
      rw [augFaces_link hσ]
      exact h.acyc σ hσ j (by omega)
    have hfin := link_faces_finite (K := K) σ
    have hcard := fun τ hτ => card_add_card_le_of_mem_link hd (σ := σ) (τ := τ) hτ
    have h2 := finrank_cyclesOfCard_eq_eulerChar hfin hcard h1
    rw [augFaces_link hσ, h.finrank_cycles σ hσ] at h2
    refine ⟨h1, fun o => ?_⟩
    have h3 := @finrank_cyclesOfCard_eq_eulerChar k _ ι o _ hfin _ hcard h1
    exact_mod_cast h3.trans h2.symm
  · intro h
    refine ⟨isLowerSet_augFaces K, empty_mem_augFaces, fun σ hσ => ?_, fun σ hσ j hj => ?_,
      fun σ hσ => ?_⟩
    · rcases hσ with rfl | hσ
      · exact Nat.zero_le _
      · exact h.1 σ hσ
    · rw [← augFaces_link hσ]
      exact isAcyclicBelow_iff.mp (h.2 σ hσ).1 j (by omega)
    · rw [← augFaces_link hσ]
      exact (h.2 σ hσ).2 _

omit [Fintype ι] in
theorem isSphereLike_zero_iff : IsSphereLike k (augFaces K) 0 ↔ K = ⊥ := by
  have hbot : augFaces (⊥ : PreAbstractSimplicialComplex ι) = {∅} :=
    Set.ext fun s => ⟨fun h => h.elim id fun h => (notMem_bot h).elim, Or.inl⟩
  constructor
  · intro h
    by_contra hne
    obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot hne
    have := (K.isRelLowerSet_faces hτ).1.card_pos
    have := h.card_le τ (Or.inr hτ)
    omega
  · rintro rfl
    refine ⟨isLowerSet_augFaces _, empty_mem_augFaces, fun σ hσ => ?_,
      fun σ _ j hj => absurd hj (Nat.not_lt_zero _), fun σ hσ => ?_⟩
    · rw [hbot] at hσ
      rw [Set.mem_singleton_iff.mp hσ, card_empty]
    · rw [hbot] at hσ ⊢
      rw [Set.mem_singleton_iff.mp hσ, Leray.link_empty, card_empty, Nat.sub_zero,
        ← finrank_homologyOfCard_top fun σ hσ => by rw [Set.mem_singleton_iff.mp hσ, card_empty]]
      exact finrank_homologyOfCard_singleton_empty

theorem exists_isSphereLike_augFaces_iff :
    (∃ D, IsSphereLike k (augFaces K) D) ↔ K = ⊥ ∨ ∃ d, IsGorensteinStar k K d := by
  constructor
  · rintro ⟨_ | d, h⟩
    · exact Or.inl (isSphereLike_zero_iff.mp h)
    · exact Or.inr ⟨d, isSphereLike_augFaces_iff.mp h⟩
  · rintro (h | ⟨d, h⟩)
    · exact ⟨0, isSphereLike_zero_iff.mpr h⟩
    · exact ⟨d + 1, isSphereLike_augFaces_iff.mpr h⟩

/-! ### Joins with a simplex -/

section Join

variable {S : Set (Finset ι)} {T : Finset ι}

/-- The link of a member `σ` of a family that is a join with the simplex on `T`. -/
theorem acyc_link_of_join (hS : IsLowerSet S) (hT : ∀ σ ∈ S, σ ∪ T ∈ S)
    (h : IsSphereLike k (Leray.link S T) D) {σ : Finset ι} (hσ : σ ∈ S) {j : ℕ}
    (hj : j + σ.card < D + T.card) : Acyc k (Leray.link S σ) j := by
  by_cases hTσ : T ⊆ σ
  · have h1 : σ \ T ∈ Leray.link S T := ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset hTσ]⟩
    have h2 := h.acyc _ h1 j (by rw [card_sdiff_of_subset hTσ]; have := card_le_card hTσ; omega)
    rwa [link_link sdiff_disjoint, sdiff_union_of_subset hTσ] at h2
  · obtain ⟨v, hvT, hvσ⟩ := not_subset.mp hTσ
    refine acyc_of_cone k (v := v) (fun s hs => ?_) j
    refine ⟨disjoint_insert_left.mpr ⟨hvσ, hs.1⟩, hS ?_ (hT _ hs.2)⟩
    rw [insert_union]
    exact insert_subset (mem_union_right _ hvT) subset_union_left

/-- The sum of the numbers `t(∅, U)` for the join of the simplex on `T` with a sphere. -/
theorem avoidRank_of_join (hS : IsLowerSet S) (hT : ∀ σ ∈ S, σ ∪ T ∈ S)
    (h : IsSphereLike k (Leray.link S T) D) {U : Finset ι} (hU : U.card ≤ D + T.card) :
    avoidRank k S (D + T.card) ∅ U = if U = T then 1 else 0 := by
  split_ifs with hUT
  · subst hUT
    have h1 : linkAvoiding S ∅ U = Leray.link S U := by
      ext s
      rw [mem_linkAvoiding, Leray.mem_link, union_empty]
      exact ⟨fun hs => ⟨hs.2, hT _ hs.1.2⟩, fun hs =>
        ⟨⟨disjoint_empty_right _, hS subset_union_left hs.2⟩, hs.1⟩⟩
    rw [avoidRank, h1, card_empty, show D + U.card - 0 - U.card = D by omega,
      finrank_homologyOfCard_top h.card_le]
    have h2 := h.finrank_cycles ∅ h.empty_mem
    rwa [Leray.link_empty, card_empty, Nat.sub_zero] at h2
  · refine avoidRank_eq_zero ?_
    by_cases hTU : T ⊆ U
    · have h1 : linkAvoiding S ∅ U = linkAvoiding (Leray.link S T) ∅ (U \ T) := by
        ext s
        rw [mem_linkAvoiding, mem_linkAvoiding, Leray.mem_link, union_empty]
        constructor
        · intro hs
          exact ⟨⟨disjoint_empty_right _, hs.2.mono_right hTU, hT _ hs.1.2⟩,
            hs.2.mono_right sdiff_subset⟩
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩
          refine ⟨⟨h1, hS subset_union_left h3⟩, ?_⟩
          rw [← sdiff_union_of_subset hTU]
          exact disjoint_union_right.mpr ⟨h4, h2⟩
      have h2 : (U \ T).Nonempty := sdiff_nonempty.mpr fun h0 => hUT (h0.antisymm hTU)
      have h3 := card_sdiff_add_card_eq_card hTU
      have h4 := h.acyc_linkAvoiding h2 ∅ (by rw [card_empty]; omega)
      rw [card_empty] at h4 ⊢
      rwa [h1, show D + T.card - 0 - U.card = D - 0 - (U \ T).card by omega]
    · obtain ⟨v, hvT, hvU⟩ := not_subset.mp hTU
      refine acyc_of_cone k (v := v) (fun s hs => ?_) _
      rw [mem_linkAvoiding, union_empty] at hs ⊢
      refine ⟨⟨disjoint_empty_right _, hS ?_ (hT _ hs.1.2)⟩,
        disjoint_insert_left.mpr ⟨hvU, hs.2⟩⟩
      exact insert_subset (mem_union_right _ hvT) subset_union_left

end Join

/-! ### Stanley's theorem -/

/-- **Gorenstein face rings** (R. P. Stanley, *Combinatorics and commutative algebra*, Chapter II).
Let `K` be a complex on a finite set of vertices and `k` a field. The face ring `k[K]` is Gorenstein
if and only if there is a set `T`, a face of `K` or empty, such that the union of each face with `T`
is a face, so that `K` is the join of the simplex on `T` with the link of `T`, and this link is
empty or Gorenstein* over `k`. -/
theorem faceRingIsGorenstein_iff : FaceRingIsGorenstein k K ↔
    ∃ T ∈ augFaces K, (∀ σ ∈ augFaces K, σ ∪ T ∈ augFaces K) ∧
      (link K T = ⊥ ∨ ∃ d, IsGorensteinStar k (link K T) d) := by
  constructor
  · intro h
    obtain ⟨D, hDn, hD, hac⟩ := exists_forall_acyc_of_isCohenMacaulay
      ((ringIsCohenMacaulay_stanleyReisnerRing_iff k K).mp h.1)
    obtain ⟨T, hT, hcone, hsph⟩ := exists_isSphereLike_of_sum_eq_one (isLowerSet_augFaces K)
      empty_mem_augFaces hD hac ((faceRingIsGorenstein_iff_sum hDn hD hac).mp h)
    rw [← augFaces_link hT] at hsph
    exact ⟨T, hT, hcone, exists_isSphereLike_augFaces_iff.mp ⟨_, hsph⟩⟩
  · rintro ⟨T, hT, hcone, h⟩
    obtain ⟨D, h⟩ := exists_isSphereLike_augFaces_iff.mpr h
    rw [augFaces_link hT] at h
    have hS := isLowerSet_augFaces K
    have hle : ∀ σ ∈ augFaces K, σ.card ≤ D + T.card := by
      intro σ hσ
      have h1 := h.card_le (σ \ T) ⟨sdiff_disjoint,
        sdiff_union_self_eq_union (s := σ) (t := T) ▸ hcone σ hσ⟩
      have h2 := card_le_card (subset_union_left.trans (sdiff_union_self_eq_union (s := σ)
        (t := T)).symm.subset : σ ⊆ σ \ T ∪ T)
      have h3 := card_union_le (σ \ T) T
      omega
    have hDn : D + T.card ≤ Fintype.card ι := by
      -- There is a member with `D` vertices: the space of the cycles is not zero.
      have h1 := h.finrank_cycles ∅ h.empty_mem
      rw [Leray.link_empty, card_empty, Nat.sub_zero] at h1
      have := Module.nontrivial_of_finrank_pos (h1 ▸ Nat.one_pos)
      obtain ⟨⟨z, hz⟩, hz0⟩ := exists_ne (0 : cyclesOfCard k (Leray.link (augFaces K) T) D)
      obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp fun h0 : z = 0 => hz0 (Subtype.ext h0)
      obtain ⟨h2, h3⟩ := (supp_iff k).mp hz.1 s hs
      rw [← h3, ← card_union_of_disjoint h2.1]
      exact card_le_univ _
    refine (faceRingIsGorenstein_iff_sum hDn hle fun σ hσ j hj =>
      acyc_link_of_join hS hcone h hσ hj).mpr ?_
    rw [sum_congr rfl fun U hU => avoidRank_of_join hS hcone h (mem_filter.mp hU).2, sum_ite_eq',
      ite_eq_left (mem_filter.mpr ⟨mem_univ T, by omega⟩)]

omit [Fintype ι] in
/-- In the situation of `faceRingIsGorenstein_iff` the complex is the join of the simplex on `T`
with the link of `T`: a set is a face or empty if and only if this holds for its part outside `T` in
the link. -/
theorem mem_augFaces_iff_sdiff_mem_link {T : Finset ι} (hT : T ∈ augFaces K)
    (hcone : ∀ σ ∈ augFaces K, σ ∪ T ∈ augFaces K) {σ : Finset ι} :
    σ ∈ augFaces K ↔ σ \ T ∈ augFaces (link K T) := by
  rw [augFaces_link hT, Leray.mem_link, sdiff_union_self_eq_union, and_iff_right sdiff_disjoint]
  exact ⟨hcone σ, fun h => isLowerSet_augFaces K subset_union_left h⟩

/-- If no vertex is contained in all maximal faces, that is, if `K` is not a cone, the face ring is
Gorenstein if and only if `K` is empty or Gorenstein*. -/
theorem faceRingIsGorenstein_iff_of_forall_exists
    (hK : ∀ v, ∃ σ ∈ augFaces K, insert v σ ∉ augFaces K) :
    FaceRingIsGorenstein k K ↔ K = ⊥ ∨ ∃ d, IsGorensteinStar k K d := by
  rw [faceRingIsGorenstein_iff]
  constructor
  · rintro ⟨T, -, hcone, h⟩
    have : T = ∅ := by
      by_contra hT
      obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hT
      obtain ⟨σ, hσ, hvσ⟩ := hK v
      exact hvσ (isLowerSet_augFaces K
        (insert_subset (mem_union_right _ hv) subset_union_left) (hcone σ hσ))
    subst this
    rwa [link_empty] at h
  · intro h
    exact ⟨∅, empty_mem_augFaces, fun σ hσ => by rwa [union_empty], by rwa [link_empty]⟩

/-- The face ring of a Gorenstein* complex is Gorenstein. -/
theorem _root_.TopComb.IsGorensteinStar.faceRingIsGorenstein {d : ℕ}
    (h : IsGorensteinStar k K d) : FaceRingIsGorenstein k K :=
  faceRingIsGorenstein_iff.mpr ⟨∅, empty_mem_augFaces, fun σ hσ => by rwa [union_empty],
    Or.inr ⟨d, by rwa [link_empty]⟩⟩

end TopComb.FaceRingLocalCohomology
