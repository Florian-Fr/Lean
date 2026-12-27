module

public import TopComb.ColoredTverberg.Corollaries
public import TopComb.Tverberg.AffineColored
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Cases of the Bárány–Larman conjecture

I. Bárány and D. G. Larman, *A colored version of Tverberg's theorem*, J. London Math. Soc. (2) 45
(1992), 314–320, ask whether `d + 1` color classes of `r` points each in `ℝ^d` can be divided into
`r` rainbow simplices with a common point. The following cases are proved here.

* `exists_rainbow_simplices_of_succ_prime`: `r + 1` is a prime, in every dimension; from the
  optimal colored Tverberg theorem of P. V. M. Blagojević, B. Matschke and G. M. Ziegler
  (`colored_tverberg_of_succ_prime`).
* `exists_rainbow_simplices_two`: `r = 2`, in every dimension (L. Lovász); this is the prime `3`.
* `exists_rainbow_simplices_line`: `d = 1`, for every `r`; one color is sorted in increasing and
  the other in decreasing order.

The points are given by labels, so that a point can occur several times. The forms for finite sets
of points are `exists_rainbow_simplices_of_succ_prime_finset` and
`exists_rainbow_simplices_line_finset`. The theorem of Bárány and Larman for `d = 2` and all `r` is
not contained in this file. The case of a prime number `r` is proved in `BaranyLarmanPrime.lean`.

The proofs follow the module `TverbergConstraints.CompleteTransversals` of the formalization of
arXiv:1401.0690.
-/

noncomputable section

open Finset

namespace TopComb

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {α : Type*} {r d : ℕ}

/-- **The Bárány–Larman conjecture for `r + 1` prime** (P. V. M. Blagojević, B. Matschke and
G. M. Ziegler): points of `ℝ^d` in `d + 1` colors, at least `r` of each color, contain `r` disjoint
rainbow sets of `d + 1` points whose convex hulls have a common point. The points are given by a
finite set `S` of labels, the positions `p` and the colors `col`. -/
theorem exists_rainbow_simplices_of_succ_prime (hr : Nat.Prime (r + 1)) (S : Finset α)
    (p : α → E d) (col : α → Fin (d + 1))
    (hcard : ∀ c, r ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  classical
  have hr' : 0 < r := by have := hr.two_le; omega
  choose T hT hTc using fun c => exists_subset_card_eq (hcard c)
  have hTcol {c x} (h : x ∈ T c) : col x = c := (mem_filter.1 (hT c h)).2
  let U := univ.biUnion T
  have hU : U ⊆ S := by
    intro x hx
    obtain ⟨c, -, hxc⟩ := mem_biUnion.1 hx
    exact (mem_filter.1 (hT c hxc)).1
  have hfilter (c) : (U.filter fun x => col x = c) = T c := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨c', -, hxc⟩ := mem_biUnion.1 h
      rwa [hTcol hxc]
    · exact fun h => ⟨mem_biUnion.2 ⟨c, mem_univ _, h⟩, hTcol h⟩
  have hsize : U.card = r * (d + 1) := by
    rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
    simp [hfilter, hTc, mul_comm]
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero
    (show U.card ≠ 0 by rw [hsize]; positivity)
  let e : Fin (N + 1) ≃ U := (finCongr hN.symm).trans U.equivFin.symm
  let P : Fin (N + 1) ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hPU : univ.map P = U := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    exact ⟨by rintro ⟨v, rfl⟩; exact (e v).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [P]⟩⟩
  have hclass (c) : (univ.filter fun v => (col ∘ P) v = c).card = r := by
    have h : ((univ.map P).filter fun x => col x = c).card = r := by rw [hPU, hfilter, hTc]
    rwa [filter_map, card_map] at h
  let g : (Fin (N + 1) → ℝ) → E d := fun x => ∑ v, x v • p (P v)
  let f : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun x => WithLp.ofLp (g x)
  have hf : Continuous f := (PiLp.continuous_ofLp 2 _).comp
    (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)
  obtain ⟨σ, hσ, hdisj, y, hy⟩ := colored_tverberg_of_succ_prime hr (hN.symm.trans hsize)
    (col ∘ P) (fun c => (hclass c).le) f hf.continuousOn
  change ∀ i : Fin r, _ at hy
  obtain ⟨τ, hστ, hτdisj, hτcol⟩ := exists_rainbow_completion (col ∘ P) (r := r)
    (fun c => (hclass c).ge) σ (fun i => (hσ i).2) hdisj
  refine ⟨fun i => (τ i).map P, fun i => ?_, fun i j hij => (disjoint_map P).2 (hτdisj i j hij),
    fun i c => ?_, WithLp.toLp 2 y, Set.mem_iInter.2 fun i => ?_⟩
  · exact ((map_subset_map.2 (subset_univ _)).trans hPU.subset).trans hU
  · rw [filter_map, card_map]
    exact hτcol i c
  · obtain ⟨x, hx, hxy⟩ := hy i
    have hgx : g x = WithLp.toLp 2 y := by rw [← hxy]
    have hzero (v : Fin (N + 1)) (hv : v ∉ σ i) : x v = 0 := by
      by_contra h
      exact hv (hx.2 (mem_supp.2 h))
    have hsum : g x = ∑ v ∈ σ i, x v • p (P v) :=
      (sum_subset (subset_univ (σ i)) fun v _ hv => by simp [hzero v hv]).symm
    have hw : ∑ v ∈ σ i, x v = 1 :=
      (sum_subset (subset_univ (σ i)) fun v _ hv => hzero v hv).trans hx.1.2
    rw [← hgx, hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) hw fun v hv =>
      subset_convexHull ℝ _ ⟨P v, mem_map.2 ⟨v, hστ i hv, rfl⟩, rfl⟩

/-- **The Bárány–Larman conjecture for two simplices** (L. Lovász): points of `ℝ^d` in `d + 1`
colors, at least two of each color, contain two disjoint rainbow sets of `d + 1` points whose
convex hulls intersect. -/
theorem exists_rainbow_simplices_two (S : Finset α) (p : α → E d) (col : α → Fin (d + 1))
    (hcard : ∀ c, 2 ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin 2 → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty :=
  exists_rainbow_simplices_of_succ_prime Nat.prime_three S p col hcard

/-- **The Bárány–Larman conjecture on the line** (I. Bárány and D. G. Larman): points of `ℝ` in two
colors, at least `r` of each color, contain `r` disjoint pairs of points of different colors such
that the intervals spanned by the pairs have a common point. -/
theorem exists_rainbow_simplices_line (S : Finset α) (p : α → ℝ) (col : α → Fin 2)
    (hcard : ∀ c, r ≤ (S.filter fun x => col x = c).card) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i c, ((A i).filter fun x => col x = c).card = 1) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  have hex (c) : ∃ f : Fin r → α, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, col (f i) = c := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin r) ≤ Fintype.card ↥(S.filter fun x => col x = c) by
        simpa using hcard c)
    exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
      fun i => (mem_filter.mp (e i).property).1, fun i => (mem_filter.mp (e i).property).2⟩
  obtain ⟨a, ha, hs, hc⟩ := hex 0
  obtain ⟨b, hb, ht, he⟩ := hex 1
  let x := a ∘ Tuple.sort (p ∘ a)
  let y := b ∘ Tuple.sortDesc (p ∘ b)
  have hx : Function.Injective x := ha.comp (Tuple.sort _).injective
  have hy : Function.Injective y := hb.comp (Tuple.sortDesc _).injective
  have hxc (i) : col (x i) = 0 := hc _
  have hyc (i) : col (y i) = 1 := he _
  have hxy (i j) : x i ≠ y j := by
    intro h
    have hh := hxc i
    rw [h, hyc] at hh
    contradiction
  have hmx : Monotone (p ∘ x) := Tuple.monotone_sort (p ∘ a)
  have hmy : Antitone (p ∘ y) := Tuple.antitone_sortDesc (p ∘ b)
  let A (i) : Finset α := {x i, y i}
  refine ⟨A, fun i => insert_subset (hs _) (singleton_subset_iff.mpr (ht _)), ?_, ?_, ?_⟩
  · intro i j hij
    simp [A, hxy, (hxy i j).symm, hx.ne hij.symm, hy.ne hij.symm]
  · intro i c
    fin_cases c <;> simp [A, filter_insert, filter_singleton, hxc, hyc]
  · obtain ⟨m, -, hm⟩ := exists_max_image (univ : Finset (Fin r))
      (fun i => min (p (x i)) (p (y i))) ⟨⟨0, hr⟩, mem_univ _⟩
    refine ⟨min (p (x m)) (p (y m)), Set.mem_iInter.mpr fun i => ?_⟩
    simp only [A, coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton,
      convexHull_pair, segment_eq_Icc']
    refine ⟨hm i (mem_univ i), ?_⟩
    rcases le_total m i with mi | im
    · exact (min_le_left _ _).trans ((hmx mi).trans (le_max_left _ _))
    · exact (min_le_right _ _).trans ((hmy im).trans (le_max_right _ _))

/-- Pairwise disjoint finite sets `C c` are the color classes of a coloring of their union. -/
theorem exists_coloring_of_pairwise_disjoint {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq α]
    [DecidableEq κ] (C : κ → Finset α) (hC : ∀ c c', c ≠ c' → Disjoint (C c) (C c')) :
    ∃ col : α → κ, (∀ c, ((univ.biUnion C).filter fun x => col x = c) = C c) ∧
      ∀ A ⊆ univ.biUnion C, ∀ c, (A.filter fun x => col x = c) = A ∩ C c := by
  have hex : ∀ x ∈ univ.biUnion C, ∃ c, x ∈ C c := fun x hx => by simpa using hx
  choose! col hcol using hex
  have hiff {x c} (hx : x ∈ univ.biUnion C) : col x = c ↔ x ∈ C c := by
    refine ⟨fun h => h ▸ hcol x hx, fun h => ?_⟩
    by_contra hne
    exact disjoint_left.1 (hC _ _ hne) (hcol x hx) h
  refine ⟨col, fun c => ?_, fun A hA c => ?_⟩
  · ext x
    rw [mem_filter]
    refine ⟨fun h => (hiff h.1).1 h.2, fun h => ?_⟩
    have hx : x ∈ univ.biUnion C := mem_biUnion.2 ⟨c, mem_univ _, h⟩
    exact ⟨hx, (hiff hx).2 h⟩
  · ext x
    rw [mem_filter, mem_inter]
    exact and_congr_right fun h => hiff (hA h)

/-- **The Bárány–Larman conjecture for `r + 1` prime, for sets of points**: pairwise disjoint sets
`C₀, …, C_d ⊆ ℝ^d` of at least `r` points contain `r` pairwise disjoint sets `Aᵢ` with
`|Aᵢ ∩ C_c| = 1` for all `i`, `c`, whose convex hulls have a common point. -/
theorem exists_rainbow_simplices_of_succ_prime_finset (hr : Nat.Prime (r + 1))
    (C : Fin (d + 1) → Finset (E d)) (hC : ∀ c c', c ≠ c' → Disjoint (C c) (C c'))
    (hcard : ∀ c, r ≤ (C c).card) :
    ∃ A : Fin r → Finset (E d), (∀ i, A i ⊆ univ.biUnion C) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i c, (A i ∩ C c).card = 1) ∧
      (⋂ i, convexHull ℝ (A i : Set (E d))).Nonempty := by
  classical
  obtain ⟨col, h1, h2⟩ := exists_coloring_of_pairwise_disjoint C hC
  obtain ⟨A, hA, hd, hc, h⟩ := exists_rainbow_simplices_of_succ_prime hr (univ.biUnion C) id col
    fun c => by rw [h1]; exact hcard c
  exact ⟨A, hA, hd, fun i c => by rw [← h2 _ (hA i), hc], by simpa only [Set.image_id] using h⟩

/-- **The Bárány–Larman conjecture on the line, for sets of points**: two disjoint sets of at least
`r` points of the line contain `r` pairwise disjoint pairs with one point of each set such that the
intervals spanned by the pairs have a common point. -/
theorem exists_rainbow_simplices_line_finset (C : Fin 2 → Finset (E 1))
    (hC : ∀ c c', c ≠ c' → Disjoint (C c) (C c')) (hcard : ∀ c, r ≤ (C c).card) :
    ∃ A : Fin r → Finset (E 1), (∀ i, A i ⊆ univ.biUnion C) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i c, (A i ∩ C c).card = 1) ∧
      (⋂ i, convexHull ℝ (A i : Set (E 1))).Nonempty := by
  classical
  obtain ⟨col, h1, h2⟩ := exists_coloring_of_pairwise_disjoint C hC
  obtain ⟨A, hA, hd, hc, y, hy⟩ := exists_rainbow_simplices_line (univ.biUnion C) (fun x => x 0)
    col fun c => by rw [h1]; exact hcard c
  refine ⟨A, hA, hd, fun i c => by rw [← h2 _ (hA i), hc], WithLp.toLp 2 fun _ => y,
    Set.mem_iInter.2 fun i => ?_⟩
  let q : E 1 →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap
  have hq : q '' convexHull ℝ (A i : Set (E 1)) =
      convexHull ℝ ((fun x : E 1 => x 0) '' (A i : Set (E 1))) :=
    q.image_convexHull _
  obtain ⟨z, hz, hzy⟩ := hq.symm.subset (Set.mem_iInter.1 hy i)
  convert hz using 1
  ext j
  rw [Subsingleton.elim j 0]
  exact hzy.symm

end TopComb
