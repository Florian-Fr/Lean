module

public import Mathlib.Data.Nat.Log
public import PaperLib.Analysis.AbstractConvexity.Radon
public import TopComb.AbstractConvexity.Basic

/-!
# Partition numbers of convexity spaces

Let `C` be a convexity space on `X`. The `k`-th *partition number* `r_k` is the least `n` such that
the members of every family of `n` points, in which points may be repeated, can be divided into `k`
parts whose hulls have a common point. The parts are then nonempty, since the hull of the empty set
is empty. For `k = 2` this is the *Radon number*; for `k ≥ 3` it can be larger than the number
`C.radonNumber k` for sets of points.

* `TopComb.AbstractConvexity.PartitionBound`: the predicate `r_k ≤ n`.
* `TopComb.AbstractConvexity.partitionNumber`: the number `r_k`, in `ℕ∞`;
  `TopComb.AbstractConvexity.partitionNumber_le_iff`.
* `TopComb.AbstractConvexity.partitionBound_two_iff`: `r_2 ≤ n` means that the Radon number
  `C.radonNumber 2` for sets is at most `n`.
* `TopComb.AbstractConvexity.PartitionBound.mul`: `r_(k l) ≤ r_k r_l`.
* `TopComb.AbstractConvexity.partitionNumber_le_pow`: **the bound of R. E. Jamison**,
  `r_k ≤ r_2 ^ ⌈log₂ k⌉`.

## References

* R. E. Jamison, *Partition numbers for trees and ordered sets*, Pacific J. Math. 96 (1981),
  115–140.
* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
-/

@[expose] public section

open Finset
open scoped Function

namespace TopComb.AbstractConvexity

variable {X : Type*} {C : Convex.ClosureSpace X} {k l m n : ℕ}

variable (C) in
/-- `PartitionBound C k n`: every family of `n` points can be divided into `k` parts whose hulls
have a common point. In other words, the `k`-th partition number is at most `n`. The points of the
family may coincide. -/
def PartitionBound (k n : ℕ) : Prop :=
  ∀ x : Fin n → X, ∃ π : Fin n → Fin k, (⋂ j, C.hull (x '' (π ⁻¹' {j}))).Nonempty

/-- The definition of `PartitionBound` for arbitrary index types of the right cardinalities. -/
theorem partitionBound_of_forall {ι κ : Type*} [Fintype ι] [Fintype κ] (hι : Fintype.card ι = n)
    (hκ : Fintype.card κ = k)
    (h : ∀ x : ι → X, ∃ π : ι → κ, ∃ z, ∀ j, z ∈ C.hull (x '' (π ⁻¹' {j}))) :
    PartitionBound C k n := by
  intro x
  let e := Fintype.equivFinOfCardEq hι
  let e' := Fintype.equivFinOfCardEq hκ
  obtain ⟨π, z, hz⟩ := h (x ∘ e)
  refine ⟨fun i => e' (π (e.symm i)), z, Set.mem_iInter.2 fun j => ?_⟩
  refine C.hull_mono ?_ (hz (e'.symm j))
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨e i, by simpa [Equiv.eq_symm_apply] using hi, rfl⟩

/-- Among at least `n` points there are `k` disjoint parts whose hulls have a common point, if the
`k`-th partition number is at most `n`. The parts together have at most `n` members and need not
exhaust the family. -/
theorem PartitionBound.exists_parts (h : PartitionBound C k n) {ι : Type*} {s : Finset ι}
    (hs : #s = n) (x : ι → X) : ∃ P : Fin k → Finset ι, (∀ j, P j ⊆ s) ∧
      Pairwise (Disjoint on P) ∧ ∃ z, ∀ j, z ∈ C.hull (x '' (P j : Set ι)) := by
  classical
  let e := s.equivFinOfCardEq hs
  obtain ⟨π, z, hz⟩ := h fun i => x (e.symm i)
  refine ⟨fun j => (univ.filter fun i => π i = j).map
    (e.symm.toEmbedding.trans (Function.Embedding.subtype _)), fun j i hi => ?_, ?_, z,
    fun j => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.1 hi
    exact (e.symm i).2
  · intro j j' hjj
    refine (disjoint_map _).2 (disjoint_filter.2 fun i _ hi hi' => hjj (hi.symm.trans hi'))
  · refine C.hull_mono ?_ (Set.mem_iInter.1 hz j)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨e.symm i, by simpa using hi, rfl⟩

/-- A family of at least `n` points, indexed by a finite set, can be divided into `k` parts whose
hulls have a common point, if the `k`-th partition number is at most `n`. -/
theorem PartitionBound.exists_of_le_card (h : PartitionBound C k n) (hk : 0 < k) {ι : Type*}
    {s : Finset ι} (hs : n ≤ #s) (x : ι → X) :
    ∃ π : ι → Fin k, ∃ z, ∀ j, z ∈ C.hull (x '' {i ∈ (s : Set ι) | π i = j}) := by
  classical
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hs
  obtain ⟨P, hP, hd, z, hz⟩ := h.exists_parts ht x
  refine ⟨fun i => if hi : ∃ j, i ∈ P j then hi.choose else ⟨0, hk⟩, z, fun j => ?_⟩
  refine C.hull_mono (Set.image_mono ?_) (hz j)
  intro i hi
  have hi' : ∃ j, i ∈ P j := ⟨j, hi⟩
  refine ⟨hts (hP j hi), ?_⟩
  simp only [dite_eq_left hi']
  by_contra hne
  exact disjoint_left.1 (hd hne) hi'.choose_spec hi

/-- The division into parts for a finite index type with at least `n` elements. -/
theorem PartitionBound.exists_of_le_card_univ (h : PartitionBound C k n) (hk : 0 < k) {ι : Type*}
    [Fintype ι] (hι : n ≤ Fintype.card ι) (x : ι → X) :
    ∃ π : ι → Fin k, ∃ z, ∀ j, z ∈ C.hull (x '' (π ⁻¹' {j})) := by
  obtain ⟨π, z, hz⟩ := h.exists_of_le_card hk (s := univ) (by simpa using hι) x
  exact ⟨π, z, fun j => by simpa [Set.preimage] using hz j⟩

/-- `PartitionBound C k n` is monotone in `n`. -/
theorem PartitionBound.mono_right (h : PartitionBound C k m) (hk : 0 < k) (hmn : m ≤ n) :
    PartitionBound C k n :=
  partitionBound_of_forall (Fintype.card_fin n) (Fintype.card_fin k)
    (h.exists_of_le_card_univ hk (by simpa using hmn))

/-- `PartitionBound C k n` is antitone in `k ≥ 1`: parts can be united. -/
theorem PartitionBound.mono_left (h : PartitionBound C l n) (hk : 0 < k) (hkl : k ≤ l) :
    PartitionBound C k n := by
  intro x
  obtain ⟨π, z, hz⟩ := h x
  refine ⟨fun i => if hi : (π i : ℕ) < k then ⟨π i, hi⟩ else ⟨0, hk⟩, z,
    Set.mem_iInter.2 fun j => C.hull_mono (Set.image_mono fun i hi => ?_)
      (Set.mem_iInter.1 hz ⟨j, j.2.trans_le hkl⟩)⟩
  have hi : π i = ⟨j, j.2.trans_le hkl⟩ := hi
  simp [hi]

variable (C) in
/-- One point is enough for one part. -/
theorem partitionBound_one_one : PartitionBound C 1 1 := fun x =>
  ⟨fun _ => 0, x 0, Set.mem_iInter.2 fun _ => C.subset_hull _ ⟨0, (Subsingleton.elim _ _), rfl⟩⟩

/-- For at least one part, at least one point is needed. -/
theorem PartitionBound.pos (h : PartitionBound C k n) (hk : 0 < k) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨π, z, hz⟩ := h Fin.elim0
    have h1 := Set.mem_iInter.1 hz ⟨0, hk⟩
    rw [Set.eq_empty_of_isEmpty ((π ⁻¹' _) : Set (Fin 0)), Set.image_empty, C.hull_empty] at h1
    exact h1.elim
  · exact hn

/-- **Partition numbers are submultiplicative** (R. E. Jamison): `r_(k l) ≤ r_k r_l`. Divide the
points into groups, take a common point of the hulls of `l` parts of each group, and divide these
points into `k` parts. -/
theorem PartitionBound.mul (hk : PartitionBound C k m) (hl : PartitionBound C l n) :
    PartitionBound C (k * l) (m * n) := by
  refine partitionBound_of_forall (ι := Fin m × Fin n) (κ := Fin k × Fin l) (by simp) (by simp)
    fun x => ?_
  choose ρ y hy using fun i => hl fun j => x (i, j)
  obtain ⟨π, z, hz⟩ := hk y
  refine ⟨fun p => (π p.1, ρ p.1 p.2), z, fun ⟨c, d⟩ => ?_⟩
  refine image_hull_subset C (C.hull_mem _) (fun i hi => ?_) (Set.mem_iInter.1 hz c)
  refine C.hull_mono ?_ (Set.mem_iInter.1 (hy i) d)
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨(i, j), Prod.ext hi hj, rfl⟩

/-- `r_(k ^ e) ≤ r_k ^ e`. -/
theorem PartitionBound.pow (h : PartitionBound C k n) (e : ℕ) :
    PartitionBound C (k ^ e) (n ^ e) := by
  induction e with
  | zero => simpa using partitionBound_one_one C
  | succ e ih => exact ih.mul h

/-! ### The Radon number -/

/-- A bound for families of points gives the same bound for sets of points. -/
theorem PartitionBound.radonNumber_le (h : PartitionBound C k n) (hk : 0 < k) :
    C.radonNumber k ≤ n := by
  refine (C.radonNumber_le_iff_finset hk).2 fun P hP => ?_
  obtain ⟨π, z, hz⟩ := h.exists_of_le_card hk hP id
  refine C.hasRadonPartition_iff.2
    ⟨fun j => {i ∈ (P : Set X) | π i = j}, fun i j hij => ?_, ?_, z, ?_⟩
  · exact Set.disjoint_left.2 fun a ha ha' => hij (ha.2.symm.trans ha'.2)
  · ext a
    simp
  · simpa using hz

/-- **The Radon number for sets and for families of points agree**: `C.radonNumber 2 ≤ n` holds if
and only if the members of every family of `n` points, which may coincide, can be divided into two
parts whose hulls meet. Two equal points are put into different parts. -/
theorem partitionBound_two_iff : PartitionBound C 2 n ↔ C.radonNumber 2 ≤ n := by
  refine ⟨fun h => h.radonNumber_le two_pos, fun h x => ?_⟩
  by_cases hx : Function.Injective x
  · obtain ⟨A, B, hAB, hd, z, hzA, hzB⟩ := (C.hasRadonPartition_two_iff _).1
      ((C.radonNumber_le_iff).1 h (Set.range x) (by simp [hx.encard_range]))
    classical
    refine ⟨fun i => if x i ∈ A then 0 else 1, z, Set.mem_iInter.2 fun j => ?_⟩
    have hr : ∀ a ∈ A ∪ B, ∃ i, x i = a := fun a ha => by rwa [hAB] at ha
    fin_cases j
    · refine C.hull_mono (fun a ha => ?_) hzA
      obtain ⟨i, rfl⟩ := hr a (Or.inl ha)
      exact ⟨i, by simp [ha], rfl⟩
    · refine C.hull_mono (fun a ha => ?_) hzB
      obtain ⟨i, rfl⟩ := hr a (Or.inr ha)
      exact ⟨i, by simp [Set.disjoint_right.1 hd ha], rfl⟩
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hx
    refine ⟨fun a => if a = i then 0 else 1, x i, Set.mem_iInter.2 fun c => ?_⟩
    fin_cases c
    · exact C.subset_hull _ ⟨i, by simp, rfl⟩
    · exact C.subset_hull _ ⟨j, by simp [hne.symm], hij.symm⟩

/-- **The bound of R. E. Jamison** (Lemma 2.1 of arXiv:1903.01068), as a statement on families of
points: if the Radon number is at most `r`, then `r ^ ⌈log₂ k⌉` points, which may coincide, can be
divided into `k` parts whose hulls have a common point. -/
theorem partitionBound_pow_clog {r : ℕ} (h : C.radonNumber 2 ≤ r) (hk : 0 < k) :
    PartitionBound C k (r ^ Nat.clog 2 k) :=
  ((partitionBound_two_iff.2 h).pow _).mono_left hk (Nat.le_pow_clog one_lt_two k)

/-! ### The numbers -/

variable (C) in
/-- The `k`-th *partition number* `r_k` of a convexity space: the least `n` such that every family
of `n` points, which may coincide, can be divided into `k` parts whose hulls have a common point; it
is `⊤` if there is no such `n`. -/
noncomputable def partitionNumber (k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : PartitionBound C k n), (n : ℕ∞)

/-- `partitionNumber C k ≤ n` means that every family of `n` points can be divided into `k` parts
whose hulls have a common point. -/
theorem partitionNumber_le_iff (hk : 0 < k) : partitionNumber C k ≤ n ↔ PartitionBound C k n := by
  refine ⟨fun h => ?_, fun h => iInf₂_le n h⟩
  by_contra hn
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ partitionNumber C k := le_iInf₂ fun m hm => by
    rw [Nat.cast_le]
    by_contra! hlt
    exact hn (hm.mono_right hk (by omega))
  have h2 := h1.trans h
  rw [Nat.cast_le] at h2
  omega

/-- The second partition number is the Radon number. -/
theorem partitionNumber_two : partitionNumber C 2 = C.radonNumber 2 := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rcases n with _ | n
  · simp
  · have h1 (a : ℕ∞) : ((n + 1 : ℕ) : ℕ∞) ≤ a ↔ ¬ a ≤ n := by
      rw [not_le, Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top n)]
    rw [h1, h1, partitionNumber_le_iff two_pos, partitionBound_two_iff]

/-- The Radon number for sets of points is at most the partition number for families. -/
theorem radonNumber_le_partitionNumber (hk : 0 < k) : C.radonNumber k ≤ partitionNumber C k :=
  le_iInf₂ fun _ h => h.radonNumber_le hk

variable (C) in
/-- **The bound of R. E. Jamison** for the partition numbers (Lemma 2.1 of arXiv:1903.01068):
`r_k ≤ r_2 ^ ⌈log₂ k⌉`. -/
theorem partitionNumber_le_pow (hk : 0 < k) :
    partitionNumber C k ≤ C.radonNumber 2 ^ Nat.clog 2 k := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 k) with h0 | h0
  · have hk1 : k ≤ 1 := by simpa [h0] using Nat.le_pow_clog one_lt_two k
    obtain rfl : k = 1 := by omega
    simpa [h0] using (partitionNumber_le_iff one_pos).2 (partitionBound_one_one C)
  · rcases eq_or_ne (C.radonNumber 2) ⊤ with ht | ht
    · rw [ht, ENat.top_pow h0.ne']
      exact le_top
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ht
      rw [← hr]
      exact_mod_cast (partitionNumber_le_iff hk).2 (partitionBound_pow_clog hr.ge hk)

end TopComb.AbstractConvexity
