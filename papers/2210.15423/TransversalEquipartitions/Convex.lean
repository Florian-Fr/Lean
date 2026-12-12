module

public import TransversalEquipartitions.RadonPairs
public import TransversalEquipartitions.Polytopes

/-!
# Finite families of convex sets

Section 1.2 of arXiv:2210.15423 states Theorems 1.2, 1.5 and 1.6 for finite families of
polytopes and extends them to compact convex sets by approximation. For a finite family `K` of
convex sets an inner approximation suffices: for every pair of members that meet, choose a
common point; the convex hull `P_i` of the points chosen in `K_i` lies in `K_i`, and `P_i` meets
`P_j` whenever `K_i` meets `K_j`. Hence the Kneser hypergraphs of `K` and of `(P_i)` have the same
colorings and hyperplanes piercing `(P_i)` pierce `K`. Compactness is not needed.

* `exists_inner_polytopes`: the inner polytopes;
* `AffinePiercing.convex`: piercing of polytopes gives piercing of finite families of convex sets;
* `theorem_1_2_convex`, `theorem_1_5_convex`, `theorem_1_6_t_neg_one_convex`,
  `theorem_1_6_three_convex`: Theorems 1.2, 1.5 and the cases of Theorem 1.6 in
  `RadonPairs.lean`, for finite families of convex sets.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace TransversalEquipartitions

/-- A finite family of convex sets has inner polytopes with the same pairwise intersections. -/
theorem exists_inner_polytopes {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E]
    (K : ι → Set E) (hK : ∀ i, Convex ℝ (K i)) :
    ∃ P : ι → Finset E, (∀ i, convexHull ℝ (P i : Set E) ⊆ K i) ∧
      ∀ i j, (K i ∩ K j).Nonempty →
        (convexHull ℝ (P i : Set E) ∩ convexHull ℝ (P j : Set E)).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  let w : ι → ι → E := fun i j => if h : (K i ∩ K j).Nonempty then h.some else 0
  have hw {i j : ι} (h : (K i ∩ K j).Nonempty) : w i j ∈ K i ∩ K j := by
    simp only [w, h, ↓reduceDIte]
    exact h.some_mem
  let P : ι → Finset E := fun i =>
    (univ.filter fun j => (K i ∩ K j).Nonempty).image (fun j => w i j) ∪
      (univ.filter fun j => (K j ∩ K i).Nonempty).image (fun j => w j i)
  have hPK (i : ι) : (P i : Set E) ⊆ K i := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (hw (Finset.mem_filter.mp hj).2).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (hw (Finset.mem_filter.mp hj).2).2
  refine ⟨P, fun i => convexHull_min (hPK i) (hK i), fun i j hij => ⟨w i j, ?_, ?_⟩⟩
  · refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ ?_))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  · refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- Piercing of finite families of polytopes with `χ(KG^{2^k}) ≤ m` gives piercing of finite
families of convex sets with `χ(KG^{2^k}) ≤ m`. -/
theorem AffinePiercing.convex {c k m : ℕ} (h : AffinePiercing c k m) {ι : Type} [Finite ι]
    (K : ι → Set (Pt c)) (hconv : ∀ i, Convex ℝ (K i)) (hK : KGColorable (2 ^ k) m K) :
    ∃ H : Fin k → Pt c × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K := by
  obtain ⟨P, hPK, hPmeet⟩ := exists_inner_polytopes K hconv
  obtain ⟨col, hcol, hprop⟩ := hK
  have hP : KGColorable (2 ^ k) m fun i => convexHull ℝ (P i : Set (Pt c)) := by
    refine ⟨col, hcol, fun σ hσ => hprop σ fun a b hab => ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    exact Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp (hσ a b hab))
      (hPmeet _ _ hne)
  obtain ⟨H, hH, hpier⟩ := h ι P hP
  refine ⟨H, hH, fun i => ?_⟩
  obtain ⟨t, z, hz, hzt⟩ := hpier i
  exact ⟨t, z, hPK i hz, hzt⟩

/-- Theorem 1.2 of arXiv:2210.15423 (Dolnikov) for finite families of convex sets: if each of
`d` finite families of convex sets in `ℝ^d` is intersecting, one affine hyperplane meets every
member of every family. -/
theorem theorem_1_2_convex {d : ℕ} (hd : 1 ≤ d) (K : Fin d → Finset (Set (Pt d)))
    (hconv : ∀ i, ∀ A ∈ K i, Convex ℝ A) (hint : ∀ i, ∀ A ∈ K i, ∀ B ∈ K i, (A ∩ B).Nonempty) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ ∀ i, ∀ A ∈ K i, ∃ z ∈ A, ⟪u, z⟫ = c := by
  classical
  let ι := Σ i : Fin d, {A // A ∈ K i}
  obtain ⟨Q, hQK, hQmeet⟩ := exists_inner_polytopes (ι := ι) (fun p => p.2.1)
    fun p => hconv p.1 p.2.1 p.2.2
  let P : Fin d → Finset (Finset (Pt d)) := fun i => (K i).attach.image fun A => Q ⟨i, A⟩
  have hP (i : Fin d) : ∀ A ∈ P i, ∀ B ∈ P i,
      (convexHull ℝ (A : Set (Pt d)) ∩ convexHull ℝ (B : Set (Pt d))).Nonempty := by
    intro A hA B hB
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hB
    exact hQmeet ⟨i, A⟩ ⟨i, B⟩ (hint i A.1 A.2 B.1 B.2)
  obtain ⟨u, c, hu, hpier⟩ := theorem_1_2 hd P hP
  refine ⟨u, c, hu, fun i A hA => ?_⟩
  obtain ⟨z, hz, hzc⟩ := hpier i (Q ⟨i, ⟨A, hA⟩⟩)
    (Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩)
  exact ⟨z, hQK ⟨i, ⟨A, hA⟩⟩ hz, hzc⟩

/-- Theorem 1.5 of arXiv:2210.15423 for finite families of convex sets. -/
theorem theorem_1_5_convex {p q k : ℕ} (hq : q < 2 ^ p) {ι : Type} [Finite ι]
    (K : ι → Set (Pt (2 ^ (k + p - 1) + q))) (hconv : ∀ i, Convex ℝ (K i))
    (hK : KGColorable (2 ^ k) (2 ^ p + q) K) :
    ∃ H : Fin k → Pt (2 ^ (k + p - 1) + q) × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K :=
  AffinePiercing.convex (fun _ _ P hP => theorem_1_5 hq P hP) K hconv hK

/-- The case `t = -1` of Theorem 1.6 of arXiv:2210.15423 for finite families of convex sets. -/
theorem theorem_1_6_t_neg_one_convex {s m : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s - 1) {ι : Type}
    [Finite ι] (K : ι → Set (Pt ((3 * m + 1) / 2))) (hconv : ∀ i, Convex ℝ (K i))
    (hK : KGColorable 4 m K) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K :=
  AffinePiercing.convex (k := 2) (fun _ _ P hP => theorem_1_6_t_neg_one hs hm P hP) K hconv hK

/-- The case `(t, s) = (1, 1)` (also `t = −1`, `s = 2`), that is `m = 3`, of Theorem 1.6 of
arXiv:2210.15423 for finite families of convex sets. -/
theorem theorem_1_6_three_convex {ι : Type} [Finite ι] (K : ι → Set (Pt 5))
    (hconv : ∀ i, Convex ℝ (K i)) (hK : KGColorable 4 3 K) :
    ∃ H : Fin 2 → Pt 5 × ℝ, (∀ t, (H t).1 ≠ 0) ∧ Pierces H K :=
  AffinePiercing.convex (k := 2) (fun _ _ P hP => theorem_1_6_three P hP) K hconv hK

end TransversalEquipartitions
