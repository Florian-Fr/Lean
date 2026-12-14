module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.Convex.Kirchberger

/-!
# Intersecting tetrahedra

Proposition 3.6 of arXiv:1602.04131: if the convex hulls of two finite sets `𝒜`, `ℬ` in a space of
dimension at most `3` intersect, then one hull contains the other, or a triangle with vertices in
one set meets a segment with vertices in the other.

The formal proof goes through two facts. The multipartite Kirchberger theorem of the library
(Carathéodory's theorem after Sarkaria's lift) gives subsets
`𝒜' ⊆ 𝒜`, `ℬ' ⊆ ℬ` with intersecting hulls and at most `dim E + 2` points in all
(`exists_subsets_card_add_le`), which settles every case but a point `b ∈ ℬ` inside `conv 𝒜`.
In that case either `conv ℬ ⊆ conv 𝒜`, or a segment `b b'` leaves `conv 𝒜`, through a point of
the frontier, which lies in the hull of three points of `𝒜`
(`exists_card_le_three_meet_segment`). The bound `|𝒜|, |ℬ| ≤ 4` of the paper is not needed
(`convexHull_inter_cases`).
-/

@[expose] public section

noncomputable section

open Set

namespace EuclideanRips

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A nonempty finite set with at most three points is `{A, B, C}` for three of its points. -/
private theorem exists_eq_triple {α : Type*} {t : Finset α} (hne : t.Nonempty) (h : t.card ≤ 3) :
    ∃ A ∈ t, ∃ B ∈ t, ∃ C ∈ t, (t : Set α) = {A, B, C} := by
  classical
  have hpos := hne.card_pos
  rcases (show t.card = 1 ∨ t.card = 2 ∨ t.card = 3 by omega) with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    exact ⟨a, by simp, a, by simp, a, by simp, by ext; simp⟩
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h2
    exact ⟨a, by simp, b, by simp, b, by simp, by ext; simp⟩
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h3
    exact ⟨a, by simp, b, by simp, c, by simp, by simp⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A nonempty finite set with at most two points is `{P, Q}` for two of its points. -/
private theorem exists_eq_pair {α : Type*} {t : Finset α} (hne : t.Nonempty) (h : t.card ≤ 2) :
    ∃ P ∈ t, ∃ Q ∈ t, (t : Set α) = {P, Q} := by
  classical
  have hpos := hne.card_pos
  rcases (show t.card = 1 ∨ t.card = 2 by omega) with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    exact ⟨a, by simp, a, by simp, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h2
    exact ⟨a, by simp, b, by simp, by simp⟩

variable [FiniteDimensional ℝ E]
/-- Two finite sets with intersecting convex hulls have nonempty subsets with intersecting convex
hulls and at most `dim E + 2` points in all: the case `r = 2` of the multipartite Kirchberger
theorem `TopComb.exists_isTverbergTuple_card_le`, for the two index sets `S`, `T` in `E ⊕ E`. -/
theorem exists_subsets_card_add_le {S T : Finset E}
    (h : (convexHull ℝ (S : Set E) ∩ convexHull ℝ (T : Set E)).Nonempty) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, S'.Nonempty ∧ T'.Nonempty ∧
      S'.card + T'.card ≤ Module.finrank ℝ E + 2 ∧
      (convexHull ℝ (S' : Set E) ∩ convexHull ℝ (T' : Set E)).Nonempty := by
  classical
  let x : E ⊕ E → E := Sum.elim id id
  let U : Fin 2 → Finset (E ⊕ E) := ![S.map Function.Embedding.inl, T.map Function.Embedding.inr]
  have himg : ∀ (A : Finset (E ⊕ E)), x '' (A : Set (E ⊕ E)) = (A.image x : Set E) := by
    intro A
    simp
  have hU0 : x '' (U 0 : Set (E ⊕ E)) = S := by
    rw [himg]
    ext a
    simp [U, x]
  have hU1 : x '' (U 1 : Set (E ⊕ E)) = T := by
    rw [himg]
    ext a
    simp [U, x]
  have hTv : TopComb.IsTverbergTuple x U := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [U, Finset.disjoint_left]
      · simp [U, Finset.disjoint_left]
      · exact absurd rfl hij
    · obtain ⟨p, hpS, hpT⟩ := h
      refine ⟨p, Set.mem_iInter.2 fun j => ?_⟩
      fin_cases j
      · simpa [hU0] using hpS
      · simpa [hU1] using hpT
  obtain ⟨V, hVU, hV, hcard⟩ := TopComb.exists_isTverbergTuple_card_le x hTv
  obtain ⟨p, hp⟩ := hV.2
  rw [Set.mem_iInter] at hp
  have hp0 := hp 0
  have hp1 := hp 1
  rw [himg] at hp0 hp1
  have hsub : ∀ j, (V j).image x ⊆ (U j).image x := fun j => Finset.image_subset_image (hVU j)
  have hS : (V 0).image x ⊆ S := by
    intro a ha
    have : a ∈ ((U 0).image x : Set E) := hsub 0 ha
    rwa [← himg, hU0] at this
  have hT : (V 1).image x ⊆ T := by
    intro a ha
    have : a ∈ ((U 1).image x : Set E) := hsub 1 ha
    rwa [← himg, hU1] at this
  have hne : ∀ j, ((V j).image x).Nonempty := fun j => by
    rcases ((V j).image x).eq_empty_or_nonempty with h0 | h0
    · have := hp j
      rw [himg, h0] at this
      simp at this
    · exact h0
  refine ⟨_, hS, _, hT, hne 0, hne 1, ?_, p, hp0, hp1⟩
  have h2 : ∑ j, (V j).card = (V 0).card + (V 1).card := Fin.sum_univ_two _
  have c0 := Finset.card_image_le (s := V 0) (f := x)
  have c1 := Finset.card_image_le (s := V 1) (f := x)
  simp only [Nat.add_one_sub_one, one_mul] at hcard
  omega

/-- In a space of dimension at most `3`, a point of the convex hull of a finite set `𝒜` that is not
in its interior lies in the convex hull of at most three points of `𝒜`. -/
theorem exists_card_le_three_of_notMem_interior (hE : Module.finrank ℝ E ≤ 3) {𝒜 : Finset E}
    {y : E} (hy : y ∈ convexHull ℝ (𝒜 : Set E))
    (hint : y ∉ interior (convexHull ℝ (𝒜 : Set E))) :
    ∃ t ⊆ 𝒜, t.card ≤ 3 ∧ y ∈ convexHull ℝ (t : Set E) := by
  classical
  rw [convexHull_eq_union] at hy
  simp only [mem_iUnion, exists_prop] at hy
  obtain ⟨t, ht𝒜, hind, hyt⟩ := hy
  have ht𝒜' : t ⊆ 𝒜 := by exact_mod_cast ht𝒜
  have hind' : AffineIndependent ℝ ((↑) : t → E) := hind
  have h1 := AffineIndependent.card_le_finrank_succ hind'
  have h2 : Module.finrank ℝ (vectorSpan ℝ (range ((↑) : t → E))) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  simp only [Fintype.card_coe] at h1
  by_cases h3 : t.card ≤ 3
  · exact ⟨t, ht𝒜', h3, hyt⟩
  have htop : affineSpan ℝ (range ((↑) : t → E)) = ⊤ :=
    hind'.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp only [Fintype.card_coe]; omega)
  let b : AffineBasis t ℝ E := ⟨(↑), hind', htop⟩
  have hb : ∀ i, b i = (i : E) := fun _ => rfl
  have hrange : range b = (t : Set E) := by
    ext z
    simp [hb]
  rw [← hrange] at hyt
  have hnonneg := b.convexHull_eq_nonneg_coord ▸ hyt
  have hnotint : y ∉ interior (convexHull ℝ (range b)) := fun h =>
    hint (interior_mono (convexHull_mono (by rw [hrange]; exact_mod_cast ht𝒜')) h)
  rw [b.interior_convexHull] at hnotint
  simp only [mem_ofPred_eq, not_forall, not_lt] at hnotint hnonneg
  obtain ⟨i, hi⟩ := hnotint
  have hi0 : b.coord i y = 0 := le_antisymm hi (hnonneg i)
  have hsum := b.linear_combination_coord_eq_self y
  have hone := b.sum_coord_apply_eq_one y
  rw [← Finset.sum_erase Finset.univ (f := fun j => b.coord j y • b j) (a := i)
    (by simp [hi0])] at hsum
  rw [← Finset.sum_erase Finset.univ (f := fun j => b.coord j y) (a := i) hi0] at hone
  refine ⟨t.erase i, (Finset.erase_subset _ _).trans ht𝒜', ?_, ?_⟩
  · rw [Finset.card_erase_of_mem i.2]
    omega
  · rw [← hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => hnonneg j) hone fun j hj => ?_
    refine subset_convexHull ℝ _ ?_
    rw [hb, Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h => Finset.ne_of_mem_erase hj (Subtype.ext h), j.2⟩

/-- In a space of dimension at most `3`, a segment from a point of the convex hull of a finite
set `𝒜` to a point outside it meets the convex hull of at most three points of `𝒜`. -/
theorem exists_card_le_three_meet_segment (hE : Module.finrank ℝ E ≤ 3) {𝒜 : Finset E}
    {p q : E} (hp : p ∈ convexHull ℝ (𝒜 : Set E)) (hq : q ∉ convexHull ℝ (𝒜 : Set E)) :
    ∃ t ⊆ 𝒜, t.card ≤ 3 ∧ (convexHull ℝ (t : Set E) ∩ segment ℝ p q).Nonempty := by
  set K := convexHull ℝ (𝒜 : Set E)
  have hK : IsClosed K := (𝒜.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  suffices h : ∃ y ∈ segment ℝ p q, y ∈ K ∧ y ∉ interior K by
    obtain ⟨y, hyseg, hyK, hyint⟩ := h
    obtain ⟨t, ht, htc, hyt⟩ := exists_card_le_three_of_notMem_interior hE hyK hyint
    exact ⟨t, ht, htc, y, hyt, hyseg⟩
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  obtain ⟨z, -, hzu, hzv⟩ := (convex_segment (𝕜 := ℝ) p q).isPreconnected (interior K) Kᶜ
    isOpen_interior hK.isOpen_compl (fun y hy => by
      by_cases hyK : y ∈ K
      · exact Or.inl (hno y hy hyK)
      · exact Or.inr hyK)
    ⟨p, left_mem_segment ℝ p q, hno p (left_mem_segment ℝ p q) hp⟩
    ⟨q, right_mem_segment ℝ p q, hq⟩
  exact hzv (interior_subset hzu)

/-- If a point of `ℬ` lies in `conv 𝒜`, then `conv ℬ ⊆ conv 𝒜`, or a triangle with vertices in
`𝒜` meets a segment with vertices in `ℬ`. -/
private theorem cases_of_mem (hE : Module.finrank ℝ E ≤ 3) {𝒜 ℬ : Finset E} {b : E}
    (hb : b ∈ ℬ) (hb𝒜 : b ∈ convexHull ℝ (𝒜 : Set E)) :
    convexHull ℝ (ℬ : Set E) ⊆ convexHull ℝ (𝒜 : Set E) ∨
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ C ∈ 𝒜, ∃ P ∈ ℬ, ∃ Q ∈ ℬ,
        (convexHull ℝ {A, B, C} ∩ convexHull ℝ {P, Q}).Nonempty := by
  by_cases hall : ∀ b' ∈ ℬ, b' ∈ convexHull ℝ (𝒜 : Set E)
  · exact Or.inl (convexHull_min hall (convex_convexHull ℝ _))
  simp only [not_forall] at hall
  obtain ⟨b', hb', hb'𝒜⟩ := hall
  obtain ⟨t, ht, htc, y, hyt, hyseg⟩ := exists_card_le_three_meet_segment hE hb𝒜 hb'𝒜
  have htne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp at hyt
    · exact h
  obtain ⟨A, hA, B, hB, C, hC, hABC⟩ := exists_eq_triple htne htc
  refine Or.inr ⟨A, ht hA, B, ht hB, C, ht hC, b, hb, b', hb', y, ?_, ?_⟩
  · rwa [← hABC]
  · rwa [convexHull_pair]

/-- Proposition 3.6 of arXiv:1602.04131 for finite sets of any size: in a space of dimension at
most `3`, if `conv 𝒜 ∩ conv ℬ ≠ ∅`, then one hull contains the other, or a triangle with vertices
in one set meets a segment with vertices in the other. -/
theorem convexHull_inter_cases (hE : Module.finrank ℝ E ≤ 3) {𝒜 ℬ : Finset E}
    (hmeet : (convexHull ℝ (𝒜 : Set E) ∩ convexHull ℝ (ℬ : Set E)).Nonempty) :
    (convexHull ℝ (𝒜 : Set E) ⊆ convexHull ℝ (ℬ : Set E) ∨
        convexHull ℝ (ℬ : Set E) ⊆ convexHull ℝ (𝒜 : Set E)) ∨
      (∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ C ∈ 𝒜, ∃ P ∈ ℬ, ∃ Q ∈ ℬ,
        (convexHull ℝ {A, B, C} ∩ convexHull ℝ {P, Q}).Nonempty) ∨
      (∃ P ∈ 𝒜, ∃ Q ∈ 𝒜, ∃ A ∈ ℬ, ∃ B ∈ ℬ, ∃ C ∈ ℬ,
        (convexHull ℝ {P, Q} ∩ convexHull ℝ {A, B, C}).Nonempty) := by
  obtain ⟨S, hS, T, hT, hSne, hTne, hcard, hST⟩ := exists_subsets_card_add_le hmeet
  have hS1 := hSne.card_pos
  have hT1 := hTne.card_pos
  by_cases hb : S.card ≤ 3 ∧ T.card ≤ 2
  · obtain ⟨A, hA, B, hB, C, hC, hABC⟩ := exists_eq_triple hSne hb.1
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := exists_eq_pair hTne hb.2
    refine Or.inr (Or.inl ⟨A, hS hA, B, hS hB, C, hS hC, P, hT hP, Q, hT hQ, ?_⟩)
    rwa [← hABC, ← hPQ]
  by_cases hc : S.card ≤ 2 ∧ T.card ≤ 3
  · obtain ⟨P, hP, Q, hQ, hPQ⟩ := exists_eq_pair hSne hc.1
    obtain ⟨A, hA, B, hB, C, hC, hABC⟩ := exists_eq_triple hTne hc.2
    refine Or.inr (Or.inr ⟨P, hS hP, Q, hS hQ, A, hT hA, B, hT hB, C, hT hC, ?_⟩)
    rwa [← hABC, ← hPQ]
  rcases (show T.card = 1 ∨ S.card = 1 by omega) with h1 | h1
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h1
    have hb𝒜 : b ∈ convexHull ℝ (𝒜 : Set E) := by
      obtain ⟨y, hyS, hyb⟩ := hST
      rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hyb
      exact hyb ▸ convexHull_mono (by exact_mod_cast hS) hyS
    rcases cases_of_mem hE (hT (Finset.mem_singleton_self b)) hb𝒜 with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    have haℬ : a ∈ convexHull ℝ (ℬ : Set E) := by
      obtain ⟨y, hya, hyT⟩ := hST
      rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hya
      exact hya ▸ convexHull_mono (by exact_mod_cast hT) hyT
    rcases cases_of_mem hE (hS (Finset.mem_singleton_self a)) haℬ with h | h
    · exact Or.inl (Or.inl h)
    · obtain ⟨A, hA, B, hB, C, hC, P, hP, Q, hQ, hm⟩ := h
      exact Or.inr (Or.inr ⟨P, hP, Q, hQ, A, hA, B, hB, C, hC, by rwa [inter_comm]⟩)

/-- Proposition 3.6 of arXiv:1602.04131: if `𝒜`, `ℬ` are sets of at most four points in a space
of dimension at most `3` (in particular in `ℝ³`) whose convex hulls intersect, then (a) one hull
contains the other, or (b) `conv{A, B, C} ∩ conv{P, Q} ≠ ∅` for some `A, B, C ∈ 𝒜` and
`P, Q ∈ ℬ`, or (c) the same with the roles of `𝒜` and `ℬ` exchanged. The points need not be
distinct. -/
theorem proposition_3_6 (hE : Module.finrank ℝ E ≤ 3) {𝒜 ℬ : Finset E} (_h𝒜 : 𝒜.card ≤ 4)
    (_hℬ : ℬ.card ≤ 4)
    (hmeet : (convexHull ℝ (𝒜 : Set E) ∩ convexHull ℝ (ℬ : Set E)).Nonempty) :
    (convexHull ℝ (𝒜 : Set E) ⊆ convexHull ℝ (ℬ : Set E) ∨
        convexHull ℝ (ℬ : Set E) ⊆ convexHull ℝ (𝒜 : Set E)) ∨
      (∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ C ∈ 𝒜, ∃ P ∈ ℬ, ∃ Q ∈ ℬ,
        (convexHull ℝ {A, B, C} ∩ convexHull ℝ {P, Q}).Nonempty) ∨
      (∃ P ∈ 𝒜, ∃ Q ∈ 𝒜, ∃ A ∈ ℬ, ∃ B ∈ ℬ, ∃ C ∈ ℬ,
        (convexHull ℝ {P, Q} ∩ convexHull ℝ {A, B, C}).Nonempty) :=
  convexHull_inter_cases hE hmeet

end EuclideanRips
