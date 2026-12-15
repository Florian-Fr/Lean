module

public import TopComb.ColoredTverberg.Bertrand
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Convex.Tverberg

@[expose] public section

/-!
# Tverberg partitions of finite point sets and the affine colored Tverberg theorem

`exists_tverberg_partition_finset`: a finite set of at least `(r − 1)(d + 1) + 1` points of
`ℝ^d` is the union of `r` pairwise disjoint subsets whose convex hulls have a common point
(`Convex.tverberg_partition` for the family of the points; Tverberg's theorem, Theorem 6.4.1 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*, and Radon's theorem, Theorem 5.1.3, for `r = 2`).

`colored_tverberg_two_mul` gives, for `d + 1` color classes of size at least `2r − 2` and a
continuous map to `ℝ^d`, `r` pairwise disjoint rainbow faces (at most one vertex of each color)
whose images meet. For points in `ℝ^d` (the affine map of the simplex spanned by the points) the
faces can be padded with unused points to rainbow sets with exactly one point of each color; the
convex hulls only grow.

* `exists_injective_extend_of_card_le`: an injective partial map into a finite set `T` extends to
  an injective map when the domain has at most `|T|` elements.
* `exists_rainbow_completion`: pairwise disjoint rainbow sets extend to pairwise disjoint sets with
  exactly one element of each color, if every color class has at least `r` elements.
* `colored_tverberg_affine`: for `r ≥ 2` and `d + 1` pairwise disjoint sets `C₀, …, C_d ⊆ ℝ^d` of
  at least `2r − 2` points each, there are pairwise disjoint sets `A₁, …, A_r` of these points with
  `|Aᵢ ∩ Cⱼ| = 1` for all `i`, `j` whose convex hulls have a common point.

The last result is Theorem 6.8.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext,
Springer, 2003), p. 175 (Bárány–Füredi–Lovász, Živaljević–Vrećica), with `t = 2r − 2` points per
color; the book derives `t = 4r − 1` from Theorem 6.8.2.
-/

noncomputable section

open Finset

namespace TopComb

/-- An injective map on `U ⊆ ι` with values in a finite set `T` extends to an injective map
`ι → T` when `|ι| ≤ |T|`. -/
theorem exists_injective_extend_of_card_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (U : Finset ι) (g : ι → β) (hg : Set.InjOn g U) (T : Finset β)
    (hgT : ∀ i ∈ U, g i ∈ T) (hcard : Fintype.card ι ≤ T.card) :
    ∃ f : ι → β, Function.Injective f ∧ (∀ i, f i ∈ T) ∧ ∀ i ∈ U, f i = g i := by
  set F := T \ U.image g with hF
  have hsub : U.image g ⊆ T := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    exact hgT i hi
  have hFcard : F.card = T.card - U.card := by
    rw [hF, card_sdiff_of_subset hsub, card_image_of_injOn hg]
  have hle : Fintype.card ↥(univ \ U) ≤ Fintype.card ↥F := by
    rw [Fintype.card_coe, Fintype.card_coe, card_univ_sdiff, hFcard]
    have := card_le_univ U
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  have hcompl (i : ι) (h : i ∉ U) : i ∈ univ \ U := mem_sdiff.2 ⟨mem_univ i, h⟩
  have heF (i : ι) (h : i ∉ U) : (e ⟨i, hcompl i h⟩).1 ∈ F := (e ⟨i, hcompl i h⟩).2
  refine ⟨fun i => if h : i ∈ U then g i else (e ⟨i, hcompl i h⟩).1, ?_, ?_, ?_⟩
  · intro i i' hii'
    by_cases hi : i ∈ U <;> by_cases hi' : i' ∈ U <;>
      simp only [hi, hi', dite_true, dite_false] at hii'
    · exact hg hi hi' hii'
    · exact absurd (hii' ▸ heF i' hi') fun h => (mem_sdiff.1 h).2 (mem_image_of_mem g hi)
    · exact absurd (hii' ▸ heF i hi) fun h => (mem_sdiff.1 h).2 (mem_image_of_mem g hi')
    · have := e.injective (Subtype.ext hii')
      simpa using this
  · intro i
    by_cases hi : i ∈ U
    · simpa [hi] using hgT i hi
    · simpa [hi] using (mem_sdiff.1 (heF i hi)).1
  · intro i hi
    simp [hi]

/-- Pairwise disjoint sets on which a coloring is injective extend to pairwise disjoint sets with
exactly one element of each color, if every color class has at least `r` elements. -/
theorem exists_rainbow_completion {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    [DecidableEq κ] (col : α → κ) {r : ℕ}
    (hcard : ∀ c, r ≤ (univ.filter fun v => col v = c).card) (σ : Fin r → Finset α)
    (hinj : ∀ i, Set.InjOn col (σ i : Set α)) (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ∃ τ : Fin r → Finset α, (∀ i, σ i ⊆ τ i) ∧ (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧
      ∀ i c, ((τ i).filter fun v => col v = c).card = 1 := by
  have hpick : ∀ c : κ, ∃ f : Fin r → α, Function.Injective f ∧ (∀ i, col (f i) = c) ∧
      ∀ i v, v ∈ σ i → col v = c → f i = v := by
    intro c
    rcases (univ.filter fun v => col v = c).eq_empty_or_nonempty with h0 | ⟨v₀, -⟩
    · have hr : r = 0 := by simpa [h0] using hcard c
      subst hr
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have : Nonempty α := ⟨v₀⟩
    let U : Finset (Fin r) := univ.filter fun i => ∃ v ∈ σ i, col v = c
    have hex : ∀ i ∈ U, ∃ v ∈ σ i, col v = c := fun i hi => (mem_filter.1 hi).2
    choose! g hgσ hgc using hex
    have hginj : Set.InjOn g (U : Set (Fin r)) := by
      intro i hi i' hi' h
      by_contra hne
      exact disjoint_left.1 (hdisj i i' hne) (hgσ i hi) (h ▸ hgσ i' hi')
    obtain ⟨f, hf, hfT, hfg⟩ := exists_injective_extend_of_card_le U g hginj
      (univ.filter fun v => col v = c) (fun i hi => mem_filter.2 ⟨mem_univ _, hgc i hi⟩)
      (by simpa using hcard c)
    refine ⟨f, hf, fun i => (mem_filter.1 (hfT i)).2, fun i v hv hvc => ?_⟩
    have hi : i ∈ U := mem_filter.2 ⟨mem_univ _, v, hv, hvc⟩
    rw [hfg i hi]
    exact hinj i (hgσ i hi) hv ((hgc i hi).trans hvc.symm)
  choose f hf hfc hfσ using hpick
  refine ⟨fun i => univ.image fun c => f c i, ?_, ?_, ?_⟩
  · intro i v hv
    exact mem_image.2 ⟨col v, mem_univ _, hfσ (col v) i v hv rfl⟩
  · intro i j hij
    rw [disjoint_left]
    intro v hvi hvj
    obtain ⟨c, -, rfl⟩ := mem_image.1 hvi
    obtain ⟨c', -, hc'⟩ := mem_image.1 hvj
    have hcc : c' = c := by rw [← hfc c' j, hc', hfc c i]
    subst hcc
    exact hij (hf c' hc'.symm)
  · intro i c
    rw [card_eq_one]
    refine ⟨f c i, ?_⟩
    ext v
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨c', rfl⟩, hc⟩
      rw [hfc] at hc
      rw [hc]
    · rintro rfl
      exact ⟨⟨c, rfl⟩, hfc c i⟩

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- **Tverberg's theorem** for a finite set of points: a set `X ⊆ ℝ^d` of at least
`(r − 1)(d + 1) + 1` points is the union of `r` pairwise disjoint subsets whose convex hulls have
a common point. -/
theorem exists_tverberg_partition_finset {d r : ℕ} (hr : 1 ≤ r) (X : Finset (E d))
    (hX : (r - 1) * (d + 1) + 1 ≤ X.card) :
    ∃ A : Fin r → Set (E d), (⋃ i, A i) = ↑X ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (⋂ i, convexHull ℝ (A i)).Nonempty := by
  obtain ⟨P, hdisj, -, hU, y, hy⟩ := Convex.tverberg_partition (I := X) hr
    (by rw [finrank_euclideanSpace_fin, Fintype.card_coe]; exact hX) (Subtype.val : X → E d)
  refine ⟨fun i => Subtype.val '' P i, ?_, fun i j hij => ?_, y, hy⟩
  · rw [← Set.image_iUnion, hU, Set.image_univ]
    ext x
    simp
  · exact (Set.disjoint_image_iff Subtype.val_injective).2 (hdisj hij)

/-- **The colored Tverberg theorem** (Theorem 6.8.1 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*, with `2r − 2` points per color): for `r ≥ 2` and pairwise disjoint sets
`C₀, …, C_d ⊆ ℝ^d` of at least `2r − 2` points each, there are pairwise disjoint sets
`A₁, …, A_r` of these points with `|Aᵢ ∩ Cⱼ| = 1` for all `i`, `j`, whose convex hulls have a
common point. -/
theorem colored_tverberg_affine {r d : ℕ} (hr : 2 ≤ r) (C : Fin (d + 1) → Finset (E d))
    (hC : ∀ j j', j ≠ j' → Disjoint (C j) (C j')) (hcard : ∀ j, 2 * r - 2 ≤ (C j).card) :
    ∃ A : Fin r → Finset (E d), (∀ i, A i ⊆ univ.biUnion C) ∧
      (∀ i i', i ≠ i' → Disjoint (A i) (A i')) ∧ (∀ i j, (A i ∩ C j).card = 1) ∧
      (⋂ i, convexHull ℝ (A i : Set (E d))).Nonempty := by
  classical
  set S := univ.biUnion C with hSdef
  have hSpos : S.card ≠ 0 := by
    have : (C 0).card ≤ S.card := card_le_card (subset_biUnion_of_mem C (mem_univ 0))
    have := hcard 0
    omega
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hSpos
  let e : Fin (N + 1) ≃ S := (finCongr hN.symm).trans S.equivFin.symm
  let P : Fin (N + 1) → E d := fun v => (e v).1
  have hPinj : Function.Injective P := fun a b h => e.injective (Subtype.ext h)
  have hPS (v : Fin (N + 1)) : P v ∈ S := (e v).2
  have hex (v : Fin (N + 1)) : ∃ j, P v ∈ C j := by
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 (hPS v)
    exact ⟨j, hj⟩
  choose col hcol using hex
  have hcol_iff (v : Fin (N + 1)) (j : Fin (d + 1)) : P v ∈ C j ↔ col v = j := by
    constructor
    · intro h
      by_contra hne
      exact disjoint_left.1 (hC _ _ hne) (hcol v) h
    · rintro rfl
      exact hcol v
  have hclass (j : Fin (d + 1)) : (univ.filter fun v => col v = j).card = (C j).card := by
    have himg : (univ.filter fun v => col v = j).image P = C j := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (hcol_iff v j).2 hv
      · intro hx
        have hxS : x ∈ S := mem_biUnion.2 ⟨j, mem_univ _, hx⟩
        have hPx : P (e.symm ⟨x, hxS⟩) = x := by simp [P]
        exact ⟨e.symm ⟨x, hxS⟩, (hcol_iff _ j).1 (by rw [hPx]; exact hx), hPx⟩
    rw [← himg, card_image_of_injective _ hPinj]
  let g : (Fin (N + 1) → ℝ) → E d := fun x => ∑ v, x v • P v
  let f : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun x => WithLp.ofLp (g x)
  have hf : Continuous f := (PiLp.continuous_ofLp 2 _).comp
    (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)
  obtain ⟨σ, hσ, hdisj, y, hy⟩ := colored_tverberg_two_mul hr col
    (fun c => by rw [hclass]; exact hcard c) f hf.continuousOn
  have hcls (c : Fin (d + 1)) : r ≤ (univ.filter fun v => col v = c).card := by
    rw [hclass]
    have := hcard c
    omega
  obtain ⟨τ, hστ, hτdisj, hτcol⟩ :=
    exists_rainbow_completion col hcls σ (fun i => (hσ i).2) hdisj
  refine ⟨fun i => (τ i).image P, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨v, -, rfl⟩ := mem_image.1 hx
    exact hPS v
  · intro i i' hii'
    rw [disjoint_image hPinj]
    exact hτdisj i i' hii'
  · intro i j
    have hint : (τ i).image P ∩ C j = ((τ i).filter fun v => col v = j).image P := by
      ext x
      simp only [mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hx⟩
        exact ⟨v, ⟨hv, (hcol_iff v j).1 hx⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hc⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, (hcol_iff v j).2 hc⟩
    rw [hint, card_image_of_injective _ hPinj, hτcol]
  · refine ⟨WithLp.toLp 2 y, Set.mem_iInter.2 fun i => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hy i
    have hgx : g x = WithLp.toLp 2 y := by
      rw [← hxy]
    have hzero (v : Fin (N + 1)) (hv : v ∉ σ i) : x v = 0 := by
      by_contra h
      exact hv (hx.2 (mem_supp.2 h))
    have hsum : g x = ∑ v ∈ σ i, x v • P v :=
      (sum_subset (subset_univ (σ i)) fun v _ hv => by simp [hzero v hv]).symm
    have hw : ∑ v ∈ σ i, x v = 1 :=
      (sum_subset (subset_univ (σ i)) fun v _ hv => hzero v hv).trans hx.1.2
    rw [← hgx, hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) hw fun v hv =>
      subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem P (hστ i hv)))

end TopComb
