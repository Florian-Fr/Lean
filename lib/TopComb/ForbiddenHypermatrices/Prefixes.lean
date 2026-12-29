module

public import TopComb.ForbiddenHypermatrices.Parts
public import Mathlib.Order.Hom.Basic

@[expose] public section

/-!
# Prefix unions of ordered partitions

A length vector and a permutation specify the ordered partition. The
prefix-union order is the componentwise order on prefix lengths. A
permutation pattern realizing the poset therefore forces an induced copy.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

variable [PartialOrder P] {n : ℕ} {l x y : ι → ℕ}
  {R : Pattern ι P} {F : Finset (Finset (Fin n))}

/-- The pattern gives a realizer of the poset. -/
def Realizes (R : Pattern ι P) : Prop :=
  ∀ p q, p ≤ q ↔ ∀ i, R i p ≤ R i q

/-- No order embedding into the family under inclusion. -/
def Free (P : Type) [PartialOrder P] (F : Finset (Finset (Fin n))) :=
  ¬Nonempty (P ↪o ↥F)

/-- Positions before the individual cuts. -/
def slots (l x : ι → ℕ) : Finset (Σ i, Fin (l i)) :=
  univ.sigma (fun i => univ.filter (fun z : Fin (l i) => z.val < x i))

lemma card_slots (h : x ≤ l) : #(slots l x) = ∑ i, x i := by
  rw [slots, card_sigma]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (card_range (x i))
  exact card_bij (fun z _ => z.val) (fun _ m => mem_range.mpr (mem_filter.mp m).2)
    (fun _ _ _ _ e => Fin.ext e) fun a m =>
      ⟨⟨a, (mem_range.mp m).trans_le (h i)⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp m⟩, rfl⟩

lemma slots_le (h : x ≤ l) : slots l x ⊆ slots l y ↔ x ≤ y := by
  constructor
  · intro s i
    by_contra! lt
    let z : Σ j, Fin (l j) := ⟨i, ⟨y i, lt.trans_le (h i)⟩⟩
    have m : z ∈ slots l x := mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, lt⟩⟩
    exact lt_irrefl _ (mem_filter.mp (mem_sigma.mp (s m)).2).2
  · intro le z m
    have a := mem_filter.mp (mem_sigma.mp m).2
    exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨a.1, a.2.trans_le (le _)⟩⟩

/-- A numbering of all positions before permutation. -/
def numbering (h : l ∈ parts ι n) : (Σ i, Fin (l i)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma] using mem_parts.mp h)

/-- The prefix union with cut lengths x. -/
def prefixes (l : ι → ℕ) (σ : Equiv.Perm (Fin n)) (x : ι → ℕ) :=
  if h : l ∈ parts ι n then
    ((slots l x).map (numbering h).toEmbedding).map σ.toEmbedding
  else ∅

lemma prefixes_le (m : l ∈ parts ι n) (h : x ≤ l) (σ : Equiv.Perm (Fin n)) :
    prefixes l σ x ⊆ prefixes l σ y ↔ x ≤ y := by
  rw [prefixes, prefixes, dite_eq_left m, dite_eq_left m, map_subset_map, map_subset_map,
    slots_le h]

/-- The prefix matrix for the indicated ordered partition. -/
def grid (l : ι → ℕ) (σ : Equiv.Perm (Fin n)) (F : Finset (Finset (Fin n))) :=
  (Fintype.piFinset (fun i => range (l i + 1))).filter fun x => prefixes l σ x ∈ F

lemma mem_grid {σ : Equiv.Perm (Fin n)} : x ∈ grid l σ F ↔ x ≤ l ∧ prefixes l σ x ∈ F := by
  simp [grid, Fintype.mem_piFinset, Pi.le_def, Nat.lt_succ_iff]

lemma avoid_grid (r : Realizes R) (free : Free P F)
    (m : l ∈ parts ι n) (σ : Equiv.Perm (Fin n)) :
    ¬Contains R univ (grid l σ F) := by
  rintro ⟨f, mem, ord⟩
  let g (p : P) : ↥F := ⟨_, (mem_grid.mp (mem p)).2⟩
  refine free ⟨OrderEmbedding.ofMapLEIff g fun p q => ?_⟩
  change prefixes l σ (f p) ⊆ prefixes l σ (f q) ↔ _
  rw [prefixes_le m (mem_grid.mp (mem p)).1, r p q]
  constructor
  · intro h i
    exact le_of_not_gt fun lt => (ord i (mem_univ _) q p lt).not_ge (h i)
  · intro h i
    rcases (h i).lt_or_eq with lt | e
    · exact (ord i (mem_univ _) p q lt).le
    · rw [(R i).injective e]

/-- Apply the rectangular estimate to a single prefix matrix. -/
lemma grid_bound [Nonempty ι] {K : ℝ} (r : Realizes R) (bound : CubeBound R K)
    (free : Free P F) (m : l ∈ parts ι n) (σ : Equiv.Perm (Fin n)) :
    (#(grid l σ F) : ℝ) ≤ K * ↑(∑ i, area l i) := by
  obtain ⟨j, mj, u⟩ := exists_min_image univ l univ_nonempty
  have av := avoid_grid r free m σ
  refine (bound.rectangle (j := j) (fun i => u i (mem_univ _))
    (fun x m => (mem_grid.mp m).1) av).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (single_le_sum (f := area l) (fun _ _ => Nat.zero_le _) mj)) (bound.nonneg av)

end TopComb.ForbiddenHypermatrices
