module

public import TopComb.ColorfulCaratheodory.AvoidingComplex
public import TopComb.Leray.MatroidCollapsible

/-!
# Very colorful Helly and Carathéodory theorems

Let finitely many convex sets in a real vector space of dimension `d` be colored with `r` colors.
Let `1 ≤ m ≤ k ≤ min (m + d, r)`, and let there be at least `m + d` sets. Suppose that for any
`d + m` of the sets `A₁, …, A_d, B₁, …, B_m` with at least `k` different colors one of the
subfamilies `{A₁, …, A_d, B_i}` has a common point. Then there are `r - k + 1` color classes such
that all sets in these classes have a common point
(`TopComb.Leray.exists_colorClasses_nonempty_iInter`). This is a theorem of M. Kim and A. Lew
(arXiv:2305.12360). It contains

* the colorful Helly theorem of L. Lovász (`TopComb.Leray.exists_colorClass_nonempty_iInter`),
* the very colorful Helly theorem of J. L. Arocha, I. Bárány, J. Bracho, R. Fabila and L. Montejano
  (`TopComb.Leray.exists_colorClasses_nonempty_iInter_of_card`),
* the semi-intersecting colorful Helly theorem of L. Montejano and R. Karasev
  (`TopComb.Leray.exists_colorClass_nonempty_iInter_of_card_filter_le_one`).

The theorem holds for all `d`-collapsible complexes (`IsCollapsible.exists_colorClasses_mem`). It
follows from `IsCollapsible.exists_mem_eRk_compl_le` for the matroid in which the rank of a set is
the number of its colors, and from Wegner's theorem.

The dual statement for points is `TopComb.Leray.exists_zero_mem_convexHull_insert`: if `0` lies in
the convex hull of the union of any `r - k + 1` color classes of at least `m + d` points, then there
are points `u₁, …, u_d, v₁, …, v_m` with at least `k` different colors such that `0` lies in the
convex hull of `{u₁, …, u_d, v_i}` for all `i`. It is obtained from the half-spaces
`{φ | φ p > 0}` in the dual space.

## References

* M. Kim, A. Lew, *Extensions of the colorful Helly theorem for `d`-collapsible and `d`-Leray
  complexes*, arXiv:2305.12360.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40 (1982), 141–152.
* J. L. Arocha, I. Bárány, J. Bracho, R. Fabila, L. Montejano, *Very colorful theorems*, Discrete
  Comput. Geom. 42 (2009), 142–154.
* L. Montejano, R. N. Karasev, *Topological transversals to a family of convex sets*, Discrete
  Comput. Geom. 46 (2011), 283–300.
-/

@[expose] public section

noncomputable section

open Finset Module TopComb.SetChain

namespace TopComb.Leray

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The very colorful Helly theorem for `d`-collapsible complexes** (after Theorems 1.6 and 1.8 of
arXiv:2305.12360). Color the vertices of a nonempty `d`-collapsible complex `X` with `r` colors.
Let `1 ≤ m ≤ k ≤ min (m + d, r)`, and let there be at least `m + d` vertices. Suppose that for all
disjoint sets `A` and `B` with `d` and `m` vertices and at least `k` colors in `A ∪ B` there is some
`v ∈ B` with `A ∪ {v} ∈ X`. Then there are `r - k + 1` colors such that all vertices of these colors
together form a face of `X`. -/
theorem IsCollapsible.exists_colorClasses_mem {d m k : ℕ} {X : Set (Finset ι)} (hX : IsLowerSet X)
    (hne : X.Nonempty) (h : IsCollapsible d X) (c : ι → κ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hkd : k ≤ m + d) (hkr : k ≤ Fintype.card κ) (hcard : m + d ≤ Fintype.card ι)
    (hU : ∀ A B : Finset ι, #A = d → #B = m → Disjoint A B → k ≤ #((A ∪ B).image c) →
      ∃ v ∈ B, insert v A ∈ X) :
    ∃ K : Finset κ, #K = Fintype.card κ + 1 - k ∧ univ.filter (fun i => c i ∈ K) ∈ X := by
  -- it suffices to find a face whose complement has fewer than `k` colors
  suffices hmain : ∃ τ ∈ X, #(τᶜ.image c) < k by
    obtain ⟨τ, hτ, hlt⟩ := hmain
    obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq
      (show Fintype.card κ + 1 - k ≤ #(τᶜ.image c)ᶜ by rw [card_compl]; omega)
    refine ⟨K, hKc, hX (fun i hi => ?_) hτ⟩
    by_contra hcon
    exact mem_compl.1 (hK (mem_filter.1 hi).2) (mem_image_of_mem c (mem_compl.2 hcon))
  by_cases hk : k ≤ #(univ.image c)
  · let M : Matroid ι := (Matroid.freeOn Set.univ).comap c
    have hρ : ∀ A : Finset ι, M.eRk (A : Set ι) = #(A.image c) := fun A => by
      rw [Matroid.eRk_comap, Matroid.eRk_freeOn (Set.subset_univ _), ← coe_image,
        Set.encard_coe_eq_coe_finsetCard]
    have hr : M.eRank = #(univ.image c) := by rw [← hρ, coe_univ, M.eRk_univ_eq]
    obtain ⟨τ, hτ, -, h2⟩ := h.exists_mem_eRk_compl_le hX M hr hm hmk hkd hk hcard
      fun A B hA hB hAB h1 => hU A B hA hB hAB (by rw [hρ] at h1; exact_mod_cast h1)
    refine ⟨τ, hτ, ?_⟩
    rw [← coe_compl, hρ] at h2
    have h3 : #(τᶜ.image c) ≤ k - 1 := by exact_mod_cast h2
    omega
  · obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, (card_le_card (image_subset_image (subset_univ _))).trans_lt (not_le.1 hk)⟩

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **A very colorful Helly theorem** (Theorem 1.8 of arXiv:2305.12360). Let finitely many convex
sets `U i` in a real vector space of dimension `d` be colored with `r` colors. Let
`1 ≤ m ≤ k ≤ min (m + d, r)`, and let there be at least `m + d` sets. Suppose that for all disjoint
index sets `A` and `B` with `d` and `m` elements and at least `k` colors in `A ∪ B` there is some
`v ∈ B` such that the sets `U i`, `i ∈ A ∪ {v}`, have a common point. Then there are `r - k + 1`
colors such that all sets of these colors have a common point.

The paper states the theorem for `d ≥ 1` and `r ≥ d + 1`; neither condition is needed. Color classes
may be empty. -/
theorem exists_colorClasses_nonempty_iInter {U : ι → Set E} (hconv : ∀ i, Convex ℝ (U i))
    (c : ι → κ) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hkd : k ≤ m + finrank ℝ E)
    (hkr : k ≤ Fintype.card κ) (hcard : m + finrank ℝ E ≤ Fintype.card ι)
    (hU : ∀ A B : Finset ι, #A = finrank ℝ E → #B = m → Disjoint A B → k ≤ #((A ∪ B).image c) →
      ∃ v ∈ B, (⋂ i ∈ insert v A, U i).Nonempty) :
    ∃ K : Finset κ, #K = Fintype.card κ + 1 - k ∧ (⋂ (i : ι) (_ : c i ∈ K), U i).Nonempty := by
  obtain ⟨K, hK, h⟩ := (isCollapsible_nerveFaces_of_convex hconv).exists_colorClasses_mem
    (isLowerSet_nerveFaces U) ⟨∅, by simp [mem_nerveFaces]⟩ c hm hmk hkd hkr hcard hU
  refine ⟨K, hK, ?_⟩
  simpa [mem_nerveFaces] using h

/-- **The very colorful Helly theorem** (J. L. Arocha, I. Bárány, J. Bracho, R. Fabila, L.
Montejano, *Very colorful theorems* (2009), Theorem 10; Theorem 1.4 of arXiv:2305.12360). Let at
least `d + 1` convex sets in a real vector space of dimension `d` be colored with `d + 1` colors,
and let `1 ≤ k ≤ d + 1`. If any `d + 1` of the sets with at least `k` different colors have a common
point, then there are `d + 2 - k` colors such that all sets of these colors have a common point. -/
theorem exists_colorClasses_nonempty_iInter_of_card {U : ι → Set E}
    (hconv : ∀ i, Convex ℝ (U i)) (c : ι → κ) (hκ : Fintype.card κ = finrank ℝ E + 1) {k : ℕ}
    (hk : 1 ≤ k) (hkd : k ≤ finrank ℝ E + 1) (hcard : finrank ℝ E + 1 ≤ Fintype.card ι)
    (hU : ∀ T : Finset ι, #T = finrank ℝ E + 1 → k ≤ #(T.image c) → (⋂ i ∈ T, U i).Nonempty) :
    ∃ K : Finset κ, #K = finrank ℝ E + 2 - k ∧ (⋂ (i : ι) (_ : c i ∈ K), U i).Nonempty := by
  have h := exists_colorClasses_nonempty_iInter hconv c le_rfl hk (by omega) (by omega) (by omega)
    fun A B hA hB hAB h1 => by
      obtain ⟨v, rfl⟩ := card_eq_one.1 hB
      rw [union_comm, ← insert_eq] at h1
      exact ⟨v, mem_singleton_self v, hU _ (by
        rw [card_insert_of_notMem (disjoint_singleton_right.1 hAB), hA]) h1⟩
  rwa [hκ] at h

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] in
/-- A family with one color `j` whose sets have a common point, from a set of colors with one
element. -/
private theorem exists_colorClass_of_card_eq_one {U : ι → Set E} {c : ι → κ} {n : ℕ} (hn : n = 1)
    (h : ∃ K : Finset κ, #K = n ∧ (⋂ (i : ι) (_ : c i ∈ K), U i).Nonempty) :
    ∃ j, (⋂ (i : ι) (_ : c i = j), U i).Nonempty := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨j, rfl⟩ := card_eq_one.1 (hK.trans hn)
  exact ⟨j, by simpa using h⟩

omit [DecidableEq ι] [DecidableEq κ] [FiniteDimensional ℝ E] [Module ℝ E] in
/-- If there are fewer sets than colors, then one of the color classes is empty. -/
private theorem exists_colorClass_of_card_lt (U : ι → Set E) (c : ι → κ)
    (h : Fintype.card ι < Fintype.card κ) : ∃ j, (⋂ (i : ι) (_ : c i = j), U i).Nonempty := by
  obtain ⟨j, hj⟩ := not_forall.1 fun hc : Function.Surjective c =>
    not_le.2 h (Fintype.card_le_of_surjective c hc)
  exact ⟨j, 0, Set.mem_iInter₂.2 fun i hi => absurd ⟨i, hi⟩ hj⟩

/-- **The colorful Helly theorem** (L. Lovász, see I. Bárány, *A generalization of Carathéodory's
theorem* (1982), Theorem 3.1; Theorem 1.1 of arXiv:2305.12360). Let finitely many convex sets in a
real vector space of dimension `d` be colored with `d + 1` colors. If any `d + 1` of the sets with
`d + 1` different colors have a common point, then for some color all sets of this color have a
common point. -/
theorem exists_colorClass_nonempty_iInter {U : ι → Set E} (hconv : ∀ i, Convex ℝ (U i))
    (c : ι → κ) (hκ : Fintype.card κ = finrank ℝ E + 1)
    (hU : ∀ T : Finset ι, #T = finrank ℝ E + 1 → T.image c = univ → (⋂ i ∈ T, U i).Nonempty) :
    ∃ j, (⋂ (i : ι) (_ : c i = j), U i).Nonempty := by
  rcases lt_or_ge (Fintype.card ι) (Fintype.card κ) with hlt | hle
  · exact exists_colorClass_of_card_lt U c hlt
  · exact exists_colorClass_of_card_eq_one (by omega) <|
      exists_colorClasses_nonempty_iInter_of_card hconv c hκ (k := finrank ℝ E + 1) (by omega)
        le_rfl (by omega) fun T hT h => hU T hT <| (card_eq_iff_eq_univ _).1 <|
          (card_le_univ _).antisymm (by omega)

/-- **The semi-intersecting colorful Helly theorem** (L. Montejano, R. N. Karasev, *Topological
transversals to a family of convex sets* (2011), Lemma 2; Theorem 1.5 of arXiv:2305.12360). Let
finitely many convex sets in a real vector space of dimension `d` be colored with `d + 2` colors. If
among any `d + 2` of the sets with `d + 2` different colors there is at most one choice of `d + 1`
sets without a common point, then for some color all sets of this color have a common point. -/
theorem exists_colorClass_nonempty_iInter_of_card_filter_le_one {U : ι → Set E}
    [DecidablePred fun S : Finset ι => (⋂ i ∈ S, U i).Nonempty]
    (hconv : ∀ i, Convex ℝ (U i)) (c : ι → κ) (hκ : Fintype.card κ = finrank ℝ E + 2)
    (hU : ∀ T : Finset ι, #T = finrank ℝ E + 2 → T.image c = univ →
      #{S ∈ powersetCard (finrank ℝ E + 1) T | ¬ (⋂ i ∈ S, U i).Nonempty} ≤ 1) :
    ∃ j, (⋂ (i : ι) (_ : c i = j), U i).Nonempty := by
  rcases lt_or_ge (Fintype.card ι) (Fintype.card κ) with hlt | hle
  · exact exists_colorClass_of_card_lt U c hlt
  · refine exists_colorClass_of_card_eq_one (by omega) <|
      exists_colorClasses_nonempty_iInter hconv c (m := 2) (k := finrank ℝ E + 2) (by omega)
        (by omega) (by omega) (by omega) (by omega) fun A B hA hB hAB h => ?_
    classical
    refine exists_insert_mem_of_card_filter_lt (X := nerveFaces U) hA hB hAB
      (Nat.lt_succ_of_le ?_)
    convert hU (A ∪ B) (by rw [card_union_of_disjoint hAB, hA, hB]) <|
      (card_eq_iff_eq_univ _).1 <| (card_le_univ _).antisymm (by omega)
    exact Iff.rfl

/-- **A very colorful Carathéodory theorem** (Theorem 6.1 of arXiv:2305.12360). Let finitely many
points `p i` in a real vector space of dimension `d` be colored with `r` colors. Let
`1 ≤ m ≤ k ≤ min (m + d, r)`, and let there be at least `m + d` points. If `0` lies in the convex
hull of the points of any `r - k + 1` colors, then there are disjoint index sets `A` and `B` with
`d` and `m` elements and at least `k` colors in `A ∪ B` such that `0` lies in the convex hull of the
points `p i`, `i ∈ A ∪ {v}`, for every `v ∈ B`.

The paper states the theorem for `d ≥ 1` and `r ≥ d + 1`; neither condition is needed. -/
theorem exists_zero_mem_convexHull_insert (p : ι → E) (c : ι → κ) {m k : ℕ} (hm : 1 ≤ m)
    (hmk : m ≤ k) (hkd : k ≤ m + finrank ℝ E) (hkr : k ≤ Fintype.card κ)
    (hcard : m + finrank ℝ E ≤ Fintype.card ι)
    (hp : ∀ K : Finset κ, #K = Fintype.card κ + 1 - k →
      (0 : E) ∈ convexHull ℝ (p '' {i | c i ∈ K})) :
    ∃ A B : Finset ι, #A = finrank ℝ E ∧ #B = m ∧ Disjoint A B ∧ k ≤ #((A ∪ B).image c) ∧
      ∀ v ∈ B, (0 : E) ∈ convexHull ℝ (p '' (insert v A : Finset ι)) := by
  by_contra! hcon
  have hconv : ∀ i, Convex ℝ {φ : Dual ℝ E | 0 < φ (p i)} := fun i =>
    convex_halfSpace_gt ((Dual.eval ℝ E (p i)).isLinear) 0
  have hiff : ∀ s : Finset ι, (⋂ i ∈ s, {φ : Dual ℝ E | 0 < φ (p i)}).Nonempty ↔
      (0 : E) ∉ convexHull ℝ (p '' s) := fun s => by
    rw [zero_notMem_convexHull_iff]
    simp [Set.Nonempty]
  rw [← Subspace.dual_finrank_eq (K := ℝ) (V := E)] at hkd hcard hcon
  obtain ⟨K, hK, φ, hφ⟩ := exists_colorClasses_nonempty_iInter hconv c hm hmk hkd hkr hcard
    fun A B hA hB hAB h => by
      obtain ⟨v, hv, h0⟩ := hcon A B hA hB hAB h
      exact ⟨v, hv, (hiff _).2 h0⟩
  refine (hiff (univ.filter fun i => c i ∈ K)).1 ⟨φ, ?_⟩ (by simpa using hp K hK)
  simpa using hφ

/-- **A colorful Carathéodory theorem with a common part** (Theorem 6.2 of arXiv:2305.12360). Let
finitely many points `p i` in a real vector space of dimension `d` be colored with `d + m` colors,
`m ≥ 1`, such that `0` lies in the convex hull of the points of each color. Then there are disjoint
index sets `A` and `B` with `d` and `m` elements that together contain one index of every color,
such that `0` lies in the convex hull of the points `p i`, `i ∈ A ∪ {v}`, for every `v ∈ B`. For
`m = 1` this is the colorful Carathéodory theorem of I. Bárány.

A version for families of finite sets of vectors is `TopComb.exists_universal_center`. -/
theorem exists_zero_mem_convexHull_insert_of_forall_color (p : ι → E) (c : ι → κ) {m : ℕ}
    (hm : 1 ≤ m) (hκ : Fintype.card κ = finrank ℝ E + m)
    (hp : ∀ j, (0 : E) ∈ convexHull ℝ (p '' {i | c i = j})) :
    ∃ A B : Finset ι, #A = finrank ℝ E ∧ #B = m ∧ Disjoint A B ∧
      Set.BijOn c (↑(A ∪ B) : Set ι) Set.univ ∧
      ∀ v ∈ B, (0 : E) ∈ convexHull ℝ (p '' (insert v A : Finset ι)) := by
  have hsurj : Function.Surjective c := fun j => by
    obtain ⟨-, i, hi, -⟩ := convexHull_nonempty_iff.1 ⟨_, hp j⟩
    exact ⟨i, hi⟩
  have hle := Fintype.card_le_of_surjective c hsurj
  obtain ⟨A, B, hA, hB, hAB, hk, h⟩ := exists_zero_mem_convexHull_insert p c hm
    (k := finrank ℝ E + m) (by omega) (by omega) (by omega) (by omega) fun K hK => by
      obtain ⟨j, rfl⟩ := card_eq_one.1 (show #K = 1 by omega)
      simpa using hp j
  have hun : #(A ∪ B) = finrank ℝ E + m := by rw [card_union_of_disjoint hAB, hA, hB]
  have himg : (A ∪ B).image c = univ :=
    (card_eq_iff_eq_univ _).1 <| (card_le_univ _).antisymm (by omega)
  refine ⟨A, B, hA, hB, hAB, ⟨fun _ _ => Set.mem_univ _, ?_, fun j _ => ?_⟩, h⟩
  · exact card_image_iff.1 (by rw [himg, card_univ]; omega)
  · rw [← coe_image, himg]
    exact mem_coe.2 (mem_univ j)

end Convex

end TopComb.Leray
