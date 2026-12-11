module

public import TopComb.Tverberg.Constraints.Partition
public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# Unavoidable subcomplexes

The pigeonhole examples of Lemma 4.1 of *Tverberg plus constraints*, including
the general bound on the number of vertices in a specified set and the
nonuniform skeleton used to prescribe different face dimensions.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

/-- Every Tverberg partition for `f` has at least one face in `K`.
Existence of a partition is deliberately not part of this definition. -/
def TvUnavoidable (r : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (K : Cx N) : Prop :=
  ∀ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ → ∃ i, σ i ∈ K.faces

/-- Unavoidability is preserved on enlarging the complex. -/
theorem TvUnavoidable.mono {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {K L : Cx N}
    (hK : TvUnavoidable r f K) (hKL : K.faces ⊆ L.faces) : TvUnavoidable r f L := by
  intro σ hσ
  obtain ⟨i, hi⟩ := hK σ hσ
  exact ⟨i, hKL hi⟩

/-- The faces with at most `s` vertices in the specified vertex set `S`. -/
def cxAtMost (S : Finset (Fin (N + 1))) (s : ℕ) : Cx N where
  faces := {σ | σ.Nonempty ∧ (σ ∩ S).card ≤ s}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hτσ hτ :=
    ⟨hτ, (card_le_card (inter_subset_inter hτσ subset_rfl)).trans h.2⟩

@[simp] theorem mem_cxAtMost {S σ : Finset (Fin (N + 1))} {s : ℕ} :
    σ ∈ (cxAtMost S s).faces ↔ σ.Nonempty ∧ (σ ∩ S).card ≤ s := Iff.rfl

/-- Disjoint faces use at most `S.card` vertices of `S`, counted with multiplicity. -/
theorem sum_card_inter_le_of_disjoint (σ : Fin r → Finset (Fin (N + 1)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (S : Finset (Fin (N + 1))) : ∑ i, (σ i ∩ S).card ≤ S.card := by
  classical
  rw [← card_biUnion (fun i _ j _ hij =>
    (hdisj i j hij).mono inter_subset_left inter_subset_left)]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

/-- General form of Lemma 4.1: at most `(s+1)r-1` marked vertices force a
face with at most `s` marked vertices in every disjoint `r`-tuple. -/
theorem tvUnavoidable_cxAtMost (S : Finset (Fin (N + 1))) (s : ℕ)
    (hS : S.card < (s + 1) * r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxAtMost S s) := by
  intro σ hσ
  by_contra h
  have hlarge (i : Fin r) : s + 1 ≤ (σ i ∩ S).card := by
    have hi : ¬ (σ i ∩ S).card ≤ s := fun hi => h ⟨i, hσ.1 i, hi⟩
    omega
  have hsum : r * (s + 1) ≤ ∑ i, (σ i ∩ S).card := by
    calc
      _ = ∑ _i : Fin r, (s + 1) := by simp
      _ ≤ _ := sum_le_sum fun i _ => hlarge i
  have hbound := sum_card_inter_le_of_disjoint σ hσ.2.1 S
  nlinarith

/-- The simplex induced on a chosen subset of the vertices. -/
def cxInduced (S : Finset (Fin (N + 1))) : Cx N where
  faces := {σ | σ.Nonempty ∧ σ ⊆ S}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hτσ hτ := ⟨hτ, hτσ.trans h.2⟩

@[simp] theorem mem_cxInduced {S σ : Finset (Fin (N + 1))} :
    σ ∈ (cxInduced S).faces ↔ σ.Nonempty ∧ σ ⊆ S := Iff.rfl

/-- Lemma 4.1(i): omitting fewer than `r` vertices gives an unavoidable
induced simplex. -/
theorem tvUnavoidable_cxInduced (S : Finset (Fin (N + 1)))
    (hS : (univ \ S).card < r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxInduced S) := by
  classical
  apply (tvUnavoidable_cxAtMost (univ \ S) 0 (by simpa using hS) f).mono
  intro σ hσ
  refine ⟨hσ.1, fun v hv => ?_⟩
  by_contra hvs
  have hz : σ ∩ (univ \ S) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hσ.2)
  have : v ∈ σ ∩ (univ \ S) := mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, hvs⟩⟩
  exact notMem_empty v (hz ▸ this)

/-- Lemma 4.1(ii): at most `2r-1` vertices in one class give an unavoidable
complex of faces with at most one vertex of that class. -/
theorem tvUnavoidable_cxAtMost_one (S : Finset (Fin (N + 1)))
    (hS : S.card < 2 * r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxAtMost S 1) :=
  tvUnavoidable_cxAtMost S 1 hS f

/-- Lemma 4.1(iii): the `k`-skeleton is unavoidable if `r(k+2)>N+1`. -/
theorem tvUnavoidable_skeleton (k : ℕ) (hN : N + 1 < r * (k + 2))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    TvUnavoidable r f ((Cx.full N).skel k) := by
  apply (tvUnavoidable_cxAtMost univ (k + 1) (by simpa [mul_comm] using hN) f).mono
  intro σ hσ
  exact ⟨hσ.1, by simpa using hσ.2⟩

/-- All faces with at most `k` vertices, together with faces with at most
`k+1` vertices supported in `S`. This includes the case `k=0` without a
truncated natural-number interpretation of the `(-1)`-skeleton. -/
def cxNonuniform (S : Finset (Fin (N + 1))) (k : ℕ) : Cx N where
  faces := {σ | σ.Nonempty ∧ (σ.card ≤ k ∨ (σ.card ≤ k + 1 ∧ σ ⊆ S))}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hτσ hτ := by
    refine ⟨hτ, ?_⟩
    rcases h.2 with h | ⟨h, hS⟩
    · exact Or.inl ((card_le_card hτσ).trans h)
    · exact Or.inr ⟨(card_le_card hτσ).trans h, hτσ.trans hS⟩

@[simp] theorem mem_cxNonuniform {S σ : Finset (Fin (N + 1))} {k : ℕ} :
    σ ∈ (cxNonuniform S k).faces ↔
      σ.Nonempty ∧ (σ.card ≤ k ∨ (σ.card ≤ k + 1 ∧ σ ⊆ S)) := Iff.rfl

/-- Every face of the nonuniform skeleton has dimension at most `k`. -/
theorem card_le_of_mem_cxNonuniform {S σ : Finset (Fin (N + 1))} {k : ℕ}
    (hσ : σ ∈ (cxNonuniform S k).faces) : σ.card ≤ k + 1 := by
  rcases hσ.2 with h | h
  · omega
  · exact h.1

/-- A `k`-dimensional face of the nonuniform skeleton lies in `S`. -/
theorem subset_of_mem_cxNonuniform_of_card {S σ : Finset (Fin (N + 1))} {k : ℕ}
    (hσ : σ ∈ (cxNonuniform S k).faces) (hc : σ.card = k + 1) : σ ⊆ S := by
  rcases hσ.2 with h | h
  · omega
  · exact h.2

/-- Lemma 4.1(iv): the union of the `(k-1)`-skeleton with the `k`-skeleton
on all but at most `r-s` vertices is unavoidable. -/
theorem tvUnavoidable_cxNonuniform (S : Finset (Fin (N + 1))) (k s : ℕ)
    (hs : s ≤ r) (hS : (univ \ S).card ≤ r - s)
    (hN : N + 1 < r * (k + 1) + s)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxNonuniform S k) := by
  classical
  intro σ hσ
  by_contra h
  have hnot (i : Fin r) : ¬ ((σ i).card ≤ k ∨ ((σ i).card ≤ k + 1 ∧ σ i ⊆ S)) :=
    fun hi => h ⟨i, hσ.1 i, hi⟩
  let J : Finset (Fin r) := univ.filter fun i => ¬ σ i ⊆ S
  have hJ : J.card ≤ (univ \ S).card := by
    calc
      J.card = ∑ i ∈ J, 1 := by simp
      _ ≤ ∑ i ∈ J, (σ i ∩ (univ \ S)).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨v, hv, hvs⟩ := not_subset.mp (mem_filter.mp hi).2
        exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ v, hvs⟩⟩⟩
      _ ≤ ∑ i, (σ i ∩ (univ \ S)).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := sum_card_inter_le_of_disjoint σ hσ.2.1 (univ \ S)
  have hlarge (i : Fin r) : k + 2 ≤ (σ i).card + if i ∈ J then 1 else 0 := by
    by_cases hi : σ i ⊆ S
    · have hc : k + 2 ≤ (σ i).card := by
        by_contra hc
        exact hnot i (Or.inr ⟨by omega, hi⟩)
      simpa [J, hi] using hc
    · have hc : k + 1 ≤ (σ i).card := by
        by_contra hc
        exact hnot i (Or.inl (by omega))
      simp only [J, mem_filter, mem_univ, true_and, hi, not_false_eq_true, ite_true]
      omega
  have hsum : r * (k + 2) ≤ (∑ i, (σ i).card) + J.card := by
    have h := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => hlarge i)
    simpa [sum_add_distrib, sum_boole] using h
  have htotal : ∑ i, (σ i).card ≤ N + 1 := by
    simpa using sum_card_inter_le_of_disjoint σ hσ.2.1 univ
  have heq : r * (k + 2) = r * (k + 1) + r := by ring
  omega

end TopComb
