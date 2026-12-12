module

public import TopComb.Necklace.Splitting
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic

/-!
# Refinement and padding of necklace partitions

Common refinements of finitely many cut sequences use at most the sum of their interior-cut
counts. Padding with empty intervals preserves class increments. These constructions give
the cut bound in the composite case of Theorem 2.2 of arXiv:1806.02484.
-/

@[expose] public section

noncomputable section
open Set Finset
namespace TopComb.Necklace

/-- A positive interval containing no cut in its interior lies in one piece of the cut sequence. -/
theorem exists_cell_of_no_cut {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hno : ∀ p, t p ≤ x ∨ y ≤ t p) :
    ∃ j : Fin (n + 1), t j.castSucc ≤ x ∧ y ≤ t j.succ := by
  classical
  let F : Finset (Fin (n + 2)) := univ.filter (fun p ↦ t p ≤ x)
  have h0 : (0 : Fin (n + 2)) ∈ F := by simp [F, ht.2.1, hx]
  have hne : F.Nonempty := ⟨0, h0⟩
  let p := F.max' hne
  have hp : t p ≤ x := (Finset.mem_filter.1 (Finset.max'_mem F hne)).2
  have hpval : p.val < n + 1 := by
    by_contra h
    have heq : p = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [heq, ht.2.2] at hp
    linarith
  let j : Fin (n + 1) := ⟨p.val, hpval⟩
  have hj : j.castSucc = p := Fin.ext rfl
  refine ⟨j, hj ▸ hp, ?_⟩
  rcases hno j.succ with hle | hle
  · have hmem : j.succ ∈ F := by simp [F, hle]
    have hmax := Finset.le_max' F j.succ hmem
    have hv := Fin.le_def.mp hmax
    change p.val + 1 ≤ p.val at hv
    omega
  · exact hle

/-- Sorting a finite set containing the endpoints produces a strict cut sequence. -/
theorem exists_sorted_cuts (F : Finset ℝ) (h0 : 0 ∈ F) (h1 : 1 ∈ F)
    (hF : ∀ x ∈ F, x ∈ Icc (0 : ℝ) 1) :
    ∃ n : ℕ, n + 2 = F.card ∧
      ∃ t : Fin (n + 2) → ℝ, IsCutSeq t ∧ StrictMono t ∧ Set.range t = F := by
  classical
  have htwo : 2 ≤ F.card := by
    have hs : ({0, 1} : Finset ℝ) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact h1
    have hcard := Finset.card_le_card hs
    simpa using hcard
  let n := F.card - 2
  have hn : n + 2 = F.card := by omega
  let t := F.orderEmbOfFin hn.symm
  have hmem (p : Fin (n + 2)) : t p ∈ F := F.orderEmbOfFin_mem hn.symm p
  have hrange : Set.range t = F := F.range_orderEmbOfFin hn.symm
  have hz : t 0 = 0 := by
    obtain ⟨p, hp⟩ : (0 : ℝ) ∈ Set.range t := by rw [hrange]; exact h0
    exact le_antisymm (hp ▸ t.monotone (Fin.zero_le p)) (hF _ (hmem 0)).1
  have ho : t (Fin.last (n + 1)) = 1 := by
    obtain ⟨p, hp⟩ : (1 : ℝ) ∈ Set.range t := by rw [hrange]; exact h1
    exact le_antisymm (hF _ (hmem _)).2 (hp ▸ t.monotone (Fin.le_last p))
  exact ⟨n, hn, t, ⟨t.monotone, hz, ho⟩, t.strictMono, hrange⟩

/-- Common refinement for the composite case of Theorem 2.2 of arXiv:1806.02484. The
interior-cut count is at most the sum of the original counts, and each refined interval
lies in a piece of each original sequence. -/
theorem exists_common_refinement {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (t : ∀ i, Fin (n i + 2) → ℝ) (ht : ∀ i, IsCutSeq (t i)) :
    ∃ N : ℕ, N ≤ ∑ i, n i ∧
      ∃ u : Fin (N + 2) → ℝ, IsCutSeq u ∧ StrictMono u ∧
        ∀ i (e : Fin (N + 1)), ∃ j : Fin (n i + 1),
          t i j.castSucc ≤ u e.castSucc ∧ u e.succ ≤ t i j.succ := by
  classical
  let F : Finset ℝ :=
    univ.biUnion (fun i ↦ univ.image (fun j : Fin (n i) ↦ t i j.succ.castSucc))
  let S := insert (0 : ℝ) (insert 1 F)
  have hFc : F.card ≤ ∑ i, n i := by
    calc
      F.card ≤ ∑ i, (Finset.univ.image (fun j : Fin (n i) ↦ t i j.succ.castSucc)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ i, n i := by
        apply Finset.sum_le_sum
        intro i hi
        simpa using
          (Finset.card_image_le (s := Finset.univ)
            (f := fun j : Fin (n i) ↦ t i j.succ.castSucc))
  have hSc : S.card ≤ F.card + 2 := by
    exact (Finset.card_insert_le _ _).trans (by
      have h := Finset.card_insert_le (1 : ℝ) F
      omega)
  have hSmem : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · norm_num
    · norm_num
    · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact (ht i).mem_Icc _
  have hcuts (i : ι) (p : Fin (n i + 2)) : t i p ∈ S := by
    rcases p.eq_zero_or_eq_succ with rfl | ⟨q, rfl⟩
    · simp [S, (ht i).2.1]
    rcases q.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.2
      refine ⟨i, Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.2
      exact ⟨j, Finset.mem_univ _, congrArg (t i) (Fin.ext rfl)⟩
    · change t i (Fin.last (n i + 1)) ∈ S
      rw [(ht i).2.2]
      simp [S]
  obtain ⟨N, hN, u, hu, hsu, hur⟩ :=
    exists_sorted_cuts S (by simp [S]) (by simp [S]) hSmem
  refine ⟨N, by omega, u, hu, hsu, ?_⟩
  intro i e
  apply exists_cell_of_no_cut (ht i) (hu.mem_Icc e.castSucc).1
    (hsu (Fin.castSucc_lt_succ (i := e))) (hu.mem_Icc e.succ).2
  intro p
  obtain ⟨q, hq⟩ : t i p ∈ Set.range u := by rw [hur]; exact hcuts i p
  by_cases hle : t i p ≤ u e.castSucc
  · exact Or.inl hle
  · right
    have heq : e.castSucc < q := hsu.lt_iff_lt.mp (by simpa [hq] using lt_of_not_ge hle)
    have hle' : e.succ ≤ q := by exact_mod_cast heq
    simpa [hq] using hsu.monotone hle'

/-- Padding by one empty last interval preserves all class increments. -/
theorem exists_pad_succ {n r : ℕ} (t : Fin (n + 2) → ℝ) (ht : IsCutSeq t)
    (T : Fin (n + 1) → Fin r) (i₀ : Fin r) :
    ∃ u : Fin (n + 1 + 2) → ℝ, IsCutSeq u ∧
      ∃ U : Fin (n + 1 + 1) → Fin r,
        ∀ g i, classIncr g u U i = classIncr g t T i := by
  classical
  let u : Fin (n + 1 + 2) → ℝ := Fin.snoc t 1
  let U : Fin (n + 1 + 1) → Fin r := Fin.snoc T i₀
  have hu : IsCutSeq u := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.monotone_iff_le_succ]
      intro e
      rcases e.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
      · simpa only [u, Fin.snoc_castSucc, Fin.succ_castSucc] using
          ht.1 (Fin.castSucc_le_succ j)
      · simp [u, ht.2.2]
    · simpa [u] using ht.2.1
    · simp [u]
  refine ⟨u, hu, U, ?_⟩
  intro g i
  unfold classIncr
  simp_rw [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  have hlast : u (Fin.last (n + 1)).castSucc = 1 := by simp [u, ht.2.2]
  simp only [U, Fin.snoc_castSucc, Fin.snoc_last, hlast, Fin.succ_last, u]
  simp only [sub_self, ite_self, add_zero, Fin.succ_castSucc,
    Fin.snoc_castSucc]

/-- Empty terminal intervals pad a partition to a prescribed cut count, as allowed in
Theorem 2.2 of arXiv:1806.02484, without changing its class increments. -/
theorem exists_pad {n N r : ℕ} (hn : n ≤ N) (t : Fin (n + 2) → ℝ)
    (ht : IsCutSeq t) (T : Fin (n + 1) → Fin r) (i₀ : Fin r) :
    ∃ u : Fin (N + 2) → ℝ, IsCutSeq u ∧
      ∃ U : Fin (N + 1) → Fin r,
        ∀ g i, classIncr g u U i = classIncr g t T i := by
  induction N, hn using Nat.le_induction with
  | base => exact ⟨t, ht, T, fun _ _ ↦ rfl⟩
  | succ N hN ih =>
    obtain ⟨u, hu, U, hU⟩ := ih
    obtain ⟨v, hv, V, hV⟩ := exists_pad_succ u hu U i₀
    exact ⟨v, hv, V, fun g i ↦ (hV g i).trans (hU g i)⟩

end TopComb.Necklace
