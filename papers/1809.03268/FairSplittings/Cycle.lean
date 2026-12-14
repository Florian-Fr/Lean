module

public import FairSplittings.Stretched
public import TopComb.Kneser.Sarkaria

/-!
# Almost fair splittings of cycles

Sarkaria's theorem for joins of skeleta gives Theorem 3.2 of arXiv:1809.03268. Applying it to
the stretched moment curve proves Theorem 3.1: every partition of a cycle into odd-sized parts
admits a balanced almost fair splitting by two independent sets. The final example concerns
two vertex-disjoint triangles in one part of a partition.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {m N : ℕ}

/-- The join of the skeleta associated with a partition into blocks. -/
abbrev skelJoin (c : Fin (N + 1) → Fin m) (k : Fin m → ℕ) : Cx N := quotaCx c k

private theorem quotaCx_eq_ofMissing (c : Fin (N + 1) → Fin m) (k : Fin m → ℕ) :
    quotaCx c k = Cx.ofMissing
      (⋃ j : Fin m, {τ : Finset (Fin (N + 1)) | τ ⊆ part c j ∧ k j < τ.card}) := by
  apply Cx.eq_of_faces_eq
  ext σ
  constructor
  · rintro ⟨hne, hquota⟩
    refine ⟨hne, ?_⟩
    intro τ hτ hτσ
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hτ
    have hsub : τ ⊆ σ ∩ part c j := subset_inter hτσ hj.1
    have hcard := (card_le_card hsub).trans (hquota j)
    exact (not_lt_of_ge hcard) hj.2
  · rintro ⟨hne, havoid⟩
    refine ⟨hne, fun j => ?_⟩
    by_contra hlarge
    exact havoid (σ ∩ part c j)
      (Set.mem_iUnion.mpr ⟨j, inter_subset_right, by omega⟩) inter_subset_left

/-- Theorem 3.2 of arXiv:1809.03268 (Sarkaria): two disjoint faces in the join of the indicated
skeleta have meeting images under any continuous map to the prescribed Euclidean space. -/
theorem theorem_3_2 (c : Fin (N + 1) → Fin m) (k : Fin m → ℕ)
    (hc : ∀ j, (part c j).card = 2 * k j + 1) (hk : 1 ≤ ∑ j, k j)
    (f : (Fin (N + 1) → ℝ) → Fin (2 * ((∑ j, k j) - 1)) → ℝ)
    (hf : ContinuousOn f (skelJoin c k).space) :
    ∃ S : Fin 2 → Finset (Fin (N + 1)), (∀ i, S i ∈ (skelJoin c k).faces) ∧
      Disjoint (S 0) (S 1) ∧ ImagesMeet f S := by
  let C : Fin m → Set (Finset (Fin (N + 1))) :=
    fun j => {τ | τ ⊆ part c j ∧ k j < τ.card}
  have hC : ∀ j, NoDisjointFamily 2 (C j) := by
    intro j S hS hd
    have hsub : S 0 ∪ S 1 ⊆ part c j := union_subset (hS 0).1 (hS 1).1
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint (hd 0 1 (by decide)), hc j] at hcard
    have h₀ := (hS 0).2
    have h₁ := (hS 1).2
    omega
  have htotal : N + 1 = 2 * (∑ j, k j) + m := by
    calc
      N + 1 = ∑ j, (part c j).card := by simpa using (sum_card_part c).symm
      _ = ∑ j, (2 * k j + 1) := sum_congr rfl (fun j _ => hc j)
      _ = 2 * (∑ j, k j) + m := by simp [sum_add_distrib, mul_sum]
  have hN : (2 - 1) * (2 * ((∑ j, k j) - 1) + m + 1) ≤ N := by omega
  have hcomplex : skelJoin c k = Cx.ofMissing (⋃ j, C j) := quotaCx_eq_ofMissing c k
  obtain ⟨S, hS, hd, hm⟩ := sarkaria Nat.prime_two.isPrimePow hN (⋃ j, C j) C hC
    Set.Subset.rfl f (by simpa only [← hcomplex] using hf)
  refine ⟨S, ?_, hd 0 1 (by decide), hm⟩
  simpa only [← hcomplex] using hS

/-- Theorem 3.1 of arXiv:1809.03268: an odd-sized partition of a cycle has a balanced almost
fair splitting by two independent sets. Empty splitting sets are allowed. -/
theorem theorem_3_1 (n : ℕ) (c : Fin n → Fin m)
    (hodd : ∀ j, Odd (part c j).card) :
    ∃ S : Fin 2 → Finset (Fin n),
      (∀ i, IsIndep (SimpleGraph.cycleGraph n) (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S := by
  classical
  cases n with
  | zero =>
    refine ⟨fun _ => ∅, ?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
      simp [IsIndep, part, IsBalanced]
  | succ N =>
    choose k hk using hodd
    by_cases hzero : (∑ j, k j) = 0
    · have hkzero (j : Fin m) : k j = 0 := by
        have := single_le_sum (fun j _ => Nat.zero_le (k j)) (mem_univ j)
        omega
      have hfair := almostFair_balanced_of_exact (by decide : 1 ≤ 2) c k (fun _ => ∅)
        (fun j => by rw [hk j]; omega) (by simp)
        (fun i j => by simp [hkzero j])
      exact ⟨fun _ => ∅, by simp [IsIndep], hfair⟩
    · have hkpos : 1 ≤ ∑ j, k j := by omega
      obtain ⟨S, hS, hd, hm⟩ := theorem_3_2 c k hk hkpos
        (affMap (stretchedPts (2 * ((∑ j, k j) - 1)) (N + 1)))
        (continuous_affMap _).continuousOn
      have hdall : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hij rfl).elim
      have hbound (i : Fin 2) : (S i).card ≤ ∑ j, k j := by
        rw [← sum_card_inter_part c (S i)]
        exact sum_le_sum (fun j _ => (hS i).2 j)
      have htotal := card_le_of_isTverbergTuple_stretchedPts (by decide : 1 ≤ 2)
        ((imagesMeet_affMap_stretched_iff hdall).mp hm)
      simp only [Fin.sum_univ_two, Nat.reduceSub, one_mul] at htotal
      have hcard (i : Fin 2) : (S i).card = ∑ j, k j := by
        have h₀ := hbound 0
        have h₁ := hbound 1
        have hc₀ : (S 0).card = ∑ j, k j := by omega
        have hc₁ : (S 1).card = ∑ j, k j := by omega
        fin_cases i
        · exact hc₀
        · exact hc₁
      have hcount (i : Fin 2) (j : Fin m) : (S i ∩ part c j).card = k j := by
        exact (sum_eq_sum_iff_of_le (fun j _ => (hS i).2 j)).mp
          ((sum_card_inter_part c (S i)).trans (hcard i)) j (mem_univ j)
      have htotalEq : (∑ i, (S i).card) =
          (2 - 1) * (2 * ((∑ j, k j) - 1) + 1) + 1 := by
        simp only [Fin.sum_univ_two, hcard, Nat.reduceSub, one_mul]
        omega
      have hcolor := (theorem_6_2_affine (by decide : 2 ≤ 2) hdall htotalEq).mp hm
      have heven : Even (2 * ((∑ j, k j) - 1)) := ⟨(∑ j, k j) - 1, by omega⟩
      refine ⟨S, fun i => isIndep_cycle_of_isColorfulTuple heven hcolor i, ?_⟩
      exact almostFair_balanced_of_exact (by decide : 1 ≤ 2) c k S
        (fun j => by rw [hk j]; omega) hdall hcount

/-- The disjoint union of two triangles. -/
def twoTriangles : SimpleGraph (Fin 2 × Fin 3) where
  Adj v w := v.1 = w.1 ∧ v ≠ w

/-- An independent set meets each of the two triangles in at most one vertex. -/
theorem card_le_two_of_indep_twoTriangles {s : Finset (Fin 2 × Fin 3)}
    (hs : IsIndep twoTriangles s) : s.card ≤ 2 := by
  have hcard := card_le_card_of_injOn Prod.fst
    (s := s) (t := (univ : Finset (Fin 2))) (fun _ _ => mem_univ _) (by
      intro v hv w hw heq
      by_contra hne
      exact hs v hv w hw ⟨heq, hne⟩)
  simpa using hcard

/-- The example after Remark 3.3 of arXiv:1809.03268: putting two disjoint triangles in one
partition part prevents an almost fair splitting by two independent sets. -/
theorem two_triangles :
    ¬ ∃ S : Fin 2 → Finset (Fin 2 × Fin 3), (∀ i, IsIndep twoTriangles (S i)) ∧
      IsAlmostFairSplitting (fun _ => (0 : Fin 1)) S := by
  rintro ⟨S, hS, hfair⟩
  have h₀ := card_le_two_of_indep_twoTriangles (hS 0)
  have h₁ := card_le_two_of_indep_twoTriangles (hS 1)
  have hcover := hfair.covers 0
  simp [part] at hcover
  have hunion : (univ.biUnion S).card ≤ (S 0).card + (S 1).card := by
    simpa only [Fin.sum_univ_two] using (card_biUnion_le (s := univ) (t := S))
  have htotal := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion S))
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at htotal
  omega

/-- The example after Remark 3.3 of arXiv:1809.03268 also permits edges joining the two
triangles: adding edges preserves the obstruction to an almost fair splitting. -/
theorem two_triangles_of_le (G : SimpleGraph (Fin 2 × Fin 3)) (hG : twoTriangles ≤ G) :
    ¬ ∃ S : Fin 2 → Finset (Fin 2 × Fin 3), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting (fun _ => (0 : Fin 1)) S := by
  rintro ⟨S, hS, hfair⟩
  exact two_triangles ⟨S, fun i v hv w hw hadj => hS i v hv w hw (hG hadj), hfair⟩

/-- The example after Remark 3.3 of arXiv:1809.03268 in its printed generality: if a graph
contains two vertex-disjoint triangles whose six vertices lie in one part of a partition, then no
two independent sets form an almost fair splitting. Adding two edges to a path can create such
triangles. -/
theorem not_almostFair_of_twoTriangles {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (c : V → Fin m) (j : Fin m) (f : twoTriangles →g G)
    (hf : Function.Injective f) (hc : ∀ x, c (f x) = j) :
    ¬ ∃ S : Fin 2 → Finset V, (∀ i, IsIndep G (S i)) ∧ IsAlmostFairSplitting c S := by
  rintro ⟨S, hS, hfair⟩
  let P (i : Fin 2) : Finset (Fin 2 × Fin 3) := univ.filter fun x => f x ∈ S i
  have hP (i : Fin 2) : (P i).card ≤ 2 := by
    refine card_le_two_of_indep_twoTriangles ?_
    intro v hv w hw hadj
    simp only [P, mem_filter, mem_univ, true_and] at hv hw
    exact hS i _ hv _ hw (f.map_adj hadj)
  have hsub : (univ \ (P 0 ∪ P 1)).image f ⊆ part c j \ univ.biUnion S := by
    intro v hv
    simp only [P, mem_image, mem_sdiff, mem_union, mem_filter, mem_univ, true_and,
      not_or] at hv
    obtain ⟨x, ⟨h0, h1⟩, rfl⟩ := hv
    simp only [mem_sdiff, mem_part, mem_biUnion, mem_univ, true_and, not_exists]
    refine ⟨hc x, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hf] at hcard
  have hunion := card_union_le (P 0) (P 1)
  have hsd := card_sdiff_add_card_eq_card (subset_univ (P 0 ∪ P 1))
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hsd
  have hcov := hfair.covers j
  have h0 := hP 0
  have h1 := hP 1
  omega

end FairSplittings
