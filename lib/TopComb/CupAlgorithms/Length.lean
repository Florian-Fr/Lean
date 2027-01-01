module

public import TopComb.CupAlgorithms.Products

/-!
# Reading the persistent cup length

The order of times is the order of the maps on cohomology. An order-`k`
product survives from `s` to `t` precisely when a bar of the order-`k` product
module covers both times. This is the criterion in Appendix A of arXiv:2212.01633.
-/

@[expose] public section

noncomputable section

open Set Submodule Finsupp
open scoped Classical
open TopComb.RelativePersistence TopComb.PersistenceModules

namespace TopComb.CupAlgorithms.Data

variable {K ι τ : Type*} [Field K] [LinearOrder τ] (X : Data K ι τ) {s t : τ}

/-- An individual product at the source has nonzero class at the target. -/
def survives (L : List ℕ) (s t : τ) :=
  ∃ x ∈ X.pure L s, x ∉ X.complex.boundaries t

theorem survives_iff (L : List ℕ) : X.survives L s t ↔
    ¬ X.products L s ≤ X.complex.boundaries t := by
  rw [products, span_le]
  exact (Set.not_subset).symm

/-- Raising the minimum support degree is the part of the grading needed to
truncate the search for the maximum length. -/
def Graded : Prop := ∀ (p q : ℕ) (x y : ι →₀ K),
  x ∈ supported K K {i | p ≤ X.degree i} →
  y ∈ supported K K {i | q ≤ X.degree i} →
  X.cup x y ∈ supported K K {i | p + q ≤ X.degree i}

theorem degree_bound (hg : X.Graded) (L : List ℕ) {x : ι →₀ K} (hx : x ∈ X.pure L s) :
    x ∈ supported K K {i | L.length ≤ X.degree i} := by
  have h₁ (p : ℕ) (y : ι →₀ K) (hy : y ∈ X.factors p s) :
      y ∈ supported K K {i | 1 ≤ X.degree i} :=
    supported_mono (s := X.mask p) (fun _ hi => hi.1) hy.2
  induction L generalizing x with
  | nil => simp [pure] at hx
  | cons p L ih =>
    cases L with
    | nil => exact h₁ p x hx
    | cons q L =>
      rw [pure] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [List.length_cons, Nat.add_comm]
      exact hg _ _ a b (h₁ _ _ ha) (ih hb)

theorem survives_length_le (hg : X.Graded) {d : ℕ} (hd : ∀ i, X.degree i ≤ d)
    {L : List ℕ} (h : X.survives L s t) : L.length ≤ d := by
  obtain ⟨x, hx, hn⟩ := h
  by_contra! hl
  have he : x = 0 := by
    ext i
    exact (mem_supported' K x).mp (X.degree_bound hg L hx) i (not_le.mpr ((hd i).trans_lt hl))
  exact hn (he ▸ zero_mem _)

variable [Finite ι]

/-- Factoring through the simultaneous basis, every structure rank counts bars
containing both endpoints, as in §3.1 of arXiv:2212.01633. -/
theorem rank (L : List ℕ) (h : s ≤ t) :
    Module.finrank K (LinearMap.range (structureMap (X.image L).persistence h)) =
    {a | s ∈ X.barcode L a ∧ t ∈ X.barcode L a}.ncard := by
  let : IsPointwiseFinite (X.image L).persistence :=
    (X.decomposition L).isPointwiseFinite fun _ => toFinite _
  exact (X.decomposition L).finrank_range_structureMap h

/-- Appendix A of arXiv:2212.01633. A nonzero product exists precisely when an
interval covers the two requested indices. -/
theorem survives_iff_bar (L : List ℕ) (h : s ≤ t) :
    X.survives L s t ↔ ∃ a, s ∈ X.barcode L a ∧ t ∈ X.barcode L a := by
  rw [survives_iff, ← X.compute_space L s, Flag.space, X.first.boundaries_eq t]
  change ¬ columns _ _ ≤ X.coboundaries.space t ↔ _
  rw [← X.aligned L t]
  have hst := WithTop.coe_le_coe.mpr h
  constructor
  · intro hn
    have he : ∃ i, (X.compute L).time i ≤ s ∧ (t : WithTop τ) < X.death i := by
      by_contra! he
      exact hn (map_mono (supported_mono fun i hi => he i hi))
    obtain ⟨i, hi, ht⟩ := he
    have hb : X.birth L i ≤ s := min_le_of_left_le hi
    exact ⟨⟨i, (hb.trans hst).trans_lt ht⟩, ⟨hb, hst.trans_lt ht⟩, hb.trans hst, ht⟩
  · rintro ⟨a, hs, ht⟩ hn
    have hb : (X.compute L).time a.val ≤ s := (min_le_iff.mp
      (show X.birth L a.val ≤ s from hs.1)).resolve_right hs.2.not_ge
    exact ht.2.not_ge ((mem_columns _ _ _).mp (hn ((mem_columns _ _ a.val).mpr hb)))

/-- Proposition 28 of arXiv:2212.01633, the criterion for each product length. -/
theorem survives_iff_rank (k : ℕ) (h : s ≤ t) :
    X.survives (List.replicate k 0) s t ↔
      Module.finrank K (LinearMap.range
        (structureMap (X.image (List.replicate k 0)).persistence h)) ≠ 0 := by
  rw [X.rank, ← Nat.pos_iff_ne_zero, Set.ncard_pos, X.survives_iff_bar _ h]
  rfl

/-- The largest order of a bar covering the query. The maximum of an empty
collection of positive orders is zero. -/
def readLength (d : ℕ) (s t : τ) : ℕ :=
  (Finset.range (d + 1)).sup fun k =>
    if ∃ a, s ∈ X.barcode (List.replicate k 0) a ∧ t ∈ X.barcode (List.replicate k 0) a
    then k else 0

/-- Appendix A of arXiv:2212.01633. The interval scan computes the maximum
number of positive-degree multiplicands giving a nonzero class on the query. -/
theorem readLength_spec (hg : X.Graded) {d : ℕ} (hd : ∀ i, X.degree i ≤ d)
    (h : s ≤ t) : IsGreatest {k | k = 0 ∨ X.survives (List.replicate k 0) s t}
      (X.readLength d s t) := by
  let P (k : ℕ) := ∃ a, s ∈ X.barcode (List.replicate k 0) a ∧ t ∈ X.barcode (List.replicate k 0) a
  let f (k : ℕ) := if P k then k else 0
  constructor
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.range (d + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ f
    rw [readLength, show (fun k => if P k then k else 0) = f from rfl, hk]
    unfold f
    split
    next hp => exact Or.inr ((X.survives_iff_bar _ h).mpr hp)
    next => exact Or.inl rfl
  · rintro k (rfl | hk)
    · exact Nat.zero_le _
    have hl := X.survives_length_le hg hd hk
    rw [List.length_replicate] at hl
    have hp : P k := (X.survives_iff_bar _ h).mp hk
    exact Finset.le_sup_of_le (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) (by
      simp [f, hp])

end TopComb.CupAlgorithms.Data
