module

public import Mathlib.NumberTheory.PrimeCounting
public import TopComb.BorsukUlamBall
public import TopComb.Convex.GeneralPositionBisection

/-!
# Horton sets in higher dimensions

Valtr's Horton sets in `ℝ^d` are defined by induction on `d`. Let `H` be a finite set in general
position in `ℝ^d` such that no two of its points have a common coordinate, and let its points be
numbered from left to right, that is, by the first coordinate. For numbers `q` and `r` let `H_{q,r}`
be the set of the points whose number is congruent to `r` modulo `q`. All finite sets in `ℝ^1` are
Horton sets. For `d ≥ 2` let `p` be the prime number with the index `d - 1`. The set `H` is a Horton
set if

* its projection to the first `d - 1` coordinates is a Horton set in `ℝ^(d-1)`, and
* `H` has at most one point, or all sets `H_{p,r}` are Horton sets and every set `I` of at least two
  residues modulo `p` is the union of two disjoint nonempty sets `J` and `K` such that the union of
  the sets `H_{p,r}` with `r ∈ J` lies high above the union of those with `r ∈ K`.

Here `A` lies high above `B` if every hyperplane that is determined by `d` points of `A` lies above
all points of `B`, and every hyperplane that is determined by `d` points of `B` lies below all
points of `A`. This module contains the definition and its translation to sequences of points: the
sets that occur in the recursion belong to arithmetic progressions of numbers.

## Main definitions

* `TopComb.ConvexPosition.residueClass q r H`: the set `H_{q,r}`; the first point has the number
  `0`.
* `TopComb.ConvexPosition.LiesHighAbove A B`: `A` lies high above `B`.
* `TopComb.ConvexPosition.IsHortonOfDim d H`: `H` is a Horton set in `ℝ^(d+1)`.
* `TopComb.ConvexPosition.HasHortonPartitions`, `TopComb.ConvexPosition.IsHortonSequence`: the
  conditions for a sequence of points.

## Main results

* `TopComb.ConvexPosition.isHortonOfDim_succ_iff`: the definition as above.
* `TopComb.ConvexPosition.isHortonOfDim_iff_isHortonSequence`: a finite set, numbered from left to
  right, is a Horton set if and only if the sequence of its points satisfies the conditions.

## References

* P. Valtr, *Sets in `ℝ^d` with no large empty convex subsets*, Discrete Math. 108 (1992), 115–124.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace TopComb.ConvexPosition

open TopComb.BorsukUlam TopComb.Transversal

variable {d : ℕ}

/-! ### The definition -/

/-- The points of `H` whose number is congruent to `r` modulo `q`. The number of a point is the
number of points of `H` with a smaller first coordinate. -/
def residueClass (q r : ℕ) (H : Finset (Pt (d + 1))) : Finset (Pt (d + 1)) :=
  {x ∈ H | #{y ∈ H | y 0 < x 0} % q = r}

/-- The set `A` **lies high above** `B` in `ℝ^(d+1)`: every hyperplane `⟪u, x⟫ = c` through `d + 1`
points of `A` lies above all points of `B`, and every hyperplane through `d + 1` points of `B` lies
below all points of `A`. The hyperplanes are not vertical, and the normal vector `u` points
upwards. -/
structure LiesHighAbove (A B : Finset (Pt (d + 1))) : Prop where
  above : ∀ T ⊆ A, #T = d + 1 → ∀ (u : Pt (d + 1)) (c : ℝ), 0 < u (Fin.last d) →
    (∀ t ∈ T, ⟪u, t⟫ = c) → ∀ b ∈ B, ⟪u, b⟫ < c
  below : ∀ T ⊆ B, #T = d + 1 → ∀ (u : Pt (d + 1)) (c : ℝ), 0 < u (Fin.last d) →
    (∀ t ∈ T, ⟪u, t⟫ = c) → ∀ a ∈ A, c < ⟪u, a⟫

theorem LiesHighAbove.mono {A B A' B' : Finset (Pt (d + 1))} (h : LiesHighAbove A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : LiesHighAbove A' B' where
  above T hT hTd u c hu huc b hb := h.above T (hT.trans hA) hTd u c hu huc b (hB hb)
  below T hT hTd u c hu huc a ha := h.below T (hT.trans hB) hTd u c hu huc a (hA ha)

/-- Sets with at most `d` points in `ℝ^(d+1)` lie high above each other. -/
theorem liesHighAbove_of_card_le {A B : Finset (Pt (d + 1))} (hA : #A ≤ d) (hB : #B ≤ d) :
    LiesHighAbove A B where
  above T hT hTd := by have := card_le_card hT; omega
  below T hT hTd := by have := card_le_card hT; omega

/-- The points of `H` are in general position, and no two of them have a common coordinate. -/
def InStrongPosition (H : Finset (Pt (d + 1))) : Prop :=
  InGeneralPosition H ∧ ∀ i, Set.InjOn (fun x : Pt (d + 1) => x i) H

open scoped Classical in
/-- The sets that arise from sets with the property `Q` for the projection by the recursion for the
modulus `p`. -/
inductive HortonRecursion (p : ℕ) (Q : Finset (Pt (d + 1)) → Prop) : Finset (Pt (d + 2)) → Prop
  | small (H : Finset (Pt (d + 2))) (h : InStrongPosition H) (hQ : Q (H.image (dropLast (d + 1))))
      (hH : #H ≤ 1) : HortonRecursion p Q H
  | step (H : Finset (Pt (d + 2))) (h : InStrongPosition H) (hQ : Q (H.image (dropLast (d + 1))))
      (hr : ∀ r < p, HortonRecursion p Q (residueClass p r H))
      (hI : ∀ I ⊆ range p, 2 ≤ #I → ∃ J K, J ∪ K = I ∧ Disjoint J K ∧ J.Nonempty ∧ K.Nonempty ∧
        LiesHighAbove (J.biUnion fun r => residueClass p r H)
          (K.biUnion fun r => residueClass p r H)) : HortonRecursion p Q H

/-- **Horton sets in higher dimensions** (P. Valtr). `IsHortonOfDim d H` says that `H` is a Horton
set in `ℝ^(d+1)`. In `ℝ^1` all finite sets are Horton sets. In `ℝ^(d+2)` the modulus is the prime
number with the index `d`, where `2` has the index `0`. J. Matoušek, *Lectures on Discrete
Geometry*, Section 3.2. -/
def IsHortonOfDim : (d : ℕ) → Finset (Pt (d + 1)) → Prop
  | 0 => fun _ => True
  | d + 1 => HortonRecursion (Nat.nth Nat.Prime d) (IsHortonOfDim d)

open scoped Classical in
/-- **The definition of Horton sets**: a finite set `H` in `ℝ^(d+2)` is a Horton set if and only if
it is in general position, no two points have a common coordinate, its projection to `ℝ^(d+1)` is a
Horton set, and it has at most one point or satisfies the condition on the residue classes. -/
theorem isHortonOfDim_succ_iff {H : Finset (Pt (d + 2))} : IsHortonOfDim (d + 1) H ↔
    InStrongPosition H ∧ IsHortonOfDim d (H.image (dropLast (d + 1))) ∧ (#H ≤ 1 ∨
      (∀ r < Nat.nth Nat.Prime d, IsHortonOfDim (d + 1) (residueClass (Nat.nth Nat.Prime d) r H)) ∧
      ∀ I ⊆ range (Nat.nth Nat.Prime d), 2 ≤ #I → ∃ J K, J ∪ K = I ∧ Disjoint J K ∧
        J.Nonempty ∧ K.Nonempty ∧
          LiesHighAbove (J.biUnion fun r => residueClass (Nat.nth Nat.Prime d) r H)
            (K.biUnion fun r => residueClass (Nat.nth Nat.Prime d) r H)) := by
  constructor
  · rintro (⟨_, h, hQ, hH⟩ | ⟨_, h, hQ, hr, hI⟩)
    · exact ⟨h, hQ, Or.inl hH⟩
    · exact ⟨h, hQ, Or.inr ⟨hr, hI⟩⟩
  · rintro ⟨h, hQ, hH | ⟨hr, hI⟩⟩
    · exact .small H h hQ hH
    · exact .step H h hQ hr hI

/-! ### Sequences of points -/

/-- The first coordinates of the first `n` points of a sequence increase. -/
def IncreasesUpTo (y : ℕ → Pt (d + 1)) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → y i 0 < y j 0

/-- The numbers below `n` that are congruent modulo `q` to an element of `J`. -/
def congruentTo (q n : ℕ) (J : Finset ℕ) : Finset ℕ := {i ∈ range n | ∃ j ∈ J, i ≡ j [MOD q]}

theorem mem_congruentTo {q n i : ℕ} {J : Finset ℕ} :
    i ∈ congruentTo q n J ↔ i < n ∧ ∃ j ∈ J, i ≡ j [MOD q] := by
  rw [congruentTo, mem_filter, mem_range]

open scoped Classical in
/-- The condition on residue classes for a sequence of points: every set `I` of numbers that are
congruent modulo `p^m`, but not all congruent modulo `p^(m+1)`, is the union of two nonempty sets
`J` and `K` without congruent elements modulo `p^(m+1)`, such that the points with numbers congruent
to elements of `J` lie high above those with numbers congruent to elements of `K`. -/
def HasHortonPartitions (p : ℕ) (y : ℕ → Pt (d + 1)) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (I : Finset ℕ), (∀ i ∈ I, ∀ j ∈ I, i ≡ j [MOD p ^ m]) →
    (∃ i ∈ I, ∃ j ∈ I, ¬ i ≡ j [MOD p ^ (m + 1)]) → ∃ J K, J ∪ K = I ∧ J.Nonempty ∧ K.Nonempty ∧
      (∀ i ∈ J, ∀ j ∈ K, ¬ i ≡ j [MOD p ^ (m + 1)]) ∧
        LiesHighAbove ((congruentTo (p ^ (m + 1)) n J).image y)
          ((congruentTo (p ^ (m + 1)) n K).image y)

open scoped Classical in
/-- The conditions of Horton sets in `ℝ^(d+1)` for the first `n` points of a sequence. -/
def IsHortonSequence : (d : ℕ) → (ℕ → Pt (d + 1)) → ℕ → Prop
  | 0 => fun y n => IncreasesUpTo y n
  | d + 1 => fun y n => IsHortonSequence d (fun i => dropLast (d + 1) (y i)) n ∧
      InStrongPosition ((range n).image y) ∧ HasHortonPartitions (Nat.nth Nat.Prime d) y n

/-- The number of `k` with `r + q k < n`, for `r < q`. -/
def progressionLength (n q r : ℕ) : ℕ := (n + q - 1 - r) / q

theorem lt_progressionLength_iff {n q r k : ℕ} (hr : r < q) :
    k < progressionLength n q r ↔ r + q * k < n := by
  rw [progressionLength, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul,
    mul_comm k q]
  omega

theorem IncreasesUpTo.injOn {y : ℕ → Pt (d + 1)} {n : ℕ} (h : IncreasesUpTo y n) :
    Set.InjOn y (range n) := fun i hi j hj hij => by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd (hij ▸ h i j h1 (mem_range.1 hj)) (lt_irrefl _)
  · exact h1
  · exact absurd (hij ▸ h j i h1 (mem_range.1 hi)) (lt_irrefl _)

theorem IncreasesUpTo.lt_iff {y : ℕ → Pt (d + 1)} {n : ℕ} (h : IncreasesUpTo y n) {i j : ℕ}
    (hi : i < n) (hj : j < n) : y i 0 < y j 0 ↔ i < j := by
  refine ⟨fun h1 => ?_, fun h1 => h i j h1 hj⟩
  by_contra! h2
  rcases h2.eq_or_lt with rfl | h2
  · exact lt_irrefl _ h1
  · exact lt_asymm h1 (h j i h2 hi)

theorem IncreasesUpTo.progression {y : ℕ → Pt (d + 1)} {n q r : ℕ} (h : IncreasesUpTo y n)
    (hr : r < q) : IncreasesUpTo (fun k => y (r + q * k)) (progressionLength n q r) :=
  fun i j hij hj => h _ _ (by have := Nat.mul_lt_mul_of_pos_left hij (by omega : 0 < q); omega)
    ((lt_progressionLength_iff hr).1 hj)

open scoped Classical in
/-- A finite set of points with distinct first coordinates, numbered from left to right. -/
theorem exists_increasesUpTo {H : Finset (Pt (d + 1))}
    (hH : Set.InjOn (fun x : Pt (d + 1) => x 0) H) :
    ∃ y : ℕ → Pt (d + 1), IncreasesUpTo y #H ∧ H = (range #H).image y := by
  have hc : #(H.image fun x => x 0) = #H := card_image_of_injOn hH
  let e := (H.image fun x => x 0).orderEmbOfFin hc
  have he : ∀ i, ∃ x ∈ H, x 0 = e i := fun i => mem_image.1 (orderEmbOfFin_mem _ hc i)
  choose f hf hfe using he
  let y : ℕ → Pt (d + 1) := fun i => if h : i < #H then f ⟨i, h⟩ else 0
  have hy : ∀ i (h : i < #H), y i = f ⟨i, h⟩ := fun i h => by simp [y, h]
  have hinc : IncreasesUpTo y #H := fun i j hij hj => by
    rw [hy i (hij.trans hj), hy j hj, hfe, hfe]
    exact e.strictMono hij
  refine ⟨y, hinc, (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [hy i (mem_range.1 hi)]
    exact hf _
  · rw [card_image_of_injOn hinc.injOn, card_range]

/-- No two points of a Horton set have the same first coordinate. -/
theorem IsHortonOfDim.injOn {H : Finset (Pt (d + 1))} (h : IsHortonOfDim d H) :
    Set.InjOn (fun x : Pt (d + 1) => x 0) H := by
  rcases d with _ | d
  · intro x _ z _ hxz
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact hxz
  · exact (isHortonOfDim_succ_iff.1 h).1.2 0

/-- The numbers of the points of a sequence with increasing first coordinates. -/
theorem residueClass_image [DecidableEq (Pt (d + 1))] {y : ℕ → Pt (d + 1)} {n : ℕ}
    (h : IncreasesUpTo y n) (q r : ℕ) :
    residueClass q r ((range n).image y) = ({i ∈ range n | i % q = r} : Finset ℕ).image y := by
  have h1 : ∀ i < n, #{z ∈ (range n).image y | z 0 < y i 0} = i := fun i hi => by
    have h2 : {z ∈ (range n).image y | z 0 < y i 0} = (range i).image y := by
      ext z
      simp only [mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, h2⟩
        exact ⟨j, (h.lt_iff hj hi).1 h2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj.trans hi, rfl⟩, h j i hj hi⟩
    rw [h2, card_image_of_injOn (h.injOn.mono (by simpa using hi.le)), card_range]
  ext z
  simp only [residueClass, mem_filter, mem_image, mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h2⟩
    exact ⟨i, ⟨hi, by rwa [h1 i hi] at h2⟩, rfl⟩
  · rintro ⟨i, ⟨hi, h2⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, by rwa [h1 i hi]⟩

/-- A residue class of a sequence is the set of points of an arithmetic progression. -/
theorem image_filter_mod [DecidableEq (Pt (d + 1))] (y : ℕ → Pt (d + 1)) {n q r : ℕ} (hr : r < q) :
    ({i ∈ range n | i % q = r} : Finset ℕ).image y =
      (range (progressionLength n q r)).image fun k => y (r + q * k) := by
  ext z
  simp only [mem_filter, mem_image, mem_range]
  constructor
  · rintro ⟨i, ⟨hi, h2⟩, rfl⟩
    have h3 : r + q * (i / q) = i := by rw [← h2]; exact Nat.mod_add_div i q
    exact ⟨i / q, (lt_progressionLength_iff hr).2 (by rwa [h3]), by rw [h3]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨(lt_progressionLength_iff hr).1 hk, by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩, rfl⟩

theorem InStrongPosition.mono {H H' : Finset (Pt (d + 1))} (h : InStrongPosition H)
    (h' : H' ⊆ H) : InStrongPosition H' :=
  ⟨fun S hS => h.1 S (hS.trans h'), fun i => (h.2 i).mono (coe_subset.2 h')⟩

/-! ### Arithmetic progressions of numbers -/

/-- The condition on residue classes passes to arithmetic progressions whose difference is the prime
number `p` or relatively prime to `p`. -/
theorem HasHortonPartitions.progression {p : ℕ} (hp : 0 < p) {y : ℕ → Pt (d + 1)} {n q r : ℕ}
    (h : HasHortonPartitions p y n) (hq : q = p ∨ q.Coprime p) (hr : r < q) :
    HasHortonPartitions p (fun k => y (r + q * k)) (progressionLength n q r) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∀ m k l : ℕ,
      r + q * k ≡ r + q * l [MOD p ^ (m + s)] ↔ k ≡ l [MOD p ^ m] := by
    rcases hq with rfl | hq
    · refine ⟨1, fun m k l => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have h1 := Nat.ModEq.add_left_cancel' r h
        rw [pow_succ'] at h1
        exact Nat.ModEq.mul_left_cancel' hp.ne' h1
      · rw [pow_succ']
        exact (h.mul_left' q).add_left r
    · refine ⟨0, fun m k l => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left m hq.symm)
          (Nat.ModEq.add_left_cancel' r h)
      · exact (h.mul_left q).add_left r
  have hq0 : 0 < q := by omega
  let f : ℕ → ℕ := fun k => r + q * k
  have hf : Function.Injective f := fun k l hkl =>
    Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_left_cancel hkl)
  intro m I hI ⟨i₀, hi₀, j₀, hj₀, hne⟩
  obtain ⟨J, K, hJK, ⟨j, hj⟩, ⟨k, hk⟩, hsep, habove⟩ := h (m + s) (I.image f) (by
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun i hi j hj => (hs m i j).2 (hI i hi j hj))
    ⟨f i₀, mem_image_of_mem f hi₀, f j₀, mem_image_of_mem f hj₀, fun h => hne ((hs _ _ _).1 (by
      rwa [add_right_comm] at h))⟩
  have hsub : ∀ {L : Finset ℕ}, (congruentTo (p ^ (m + 1)) (progressionLength n q r)
      {i ∈ I | f i ∈ L}).image (fun k => y (r + q * k)) ⊆
        (congruentTo (p ^ (m + s + 1)) n L).image y := fun {L} z hz => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
    obtain ⟨hkn, l, hl, hkl⟩ := mem_congruentTo.1 hk
    refine mem_image_of_mem y (mem_congruentTo.2 ⟨(lt_progressionLength_iff hr).1 hkn, f l,
      (mem_filter.1 hl).2, ?_⟩)
    rw [add_right_comm]
    exact (hs _ _ _).2 hkl
  have hmem : ∀ i, i ∈ J ∪ K → ∃ k ∈ I, f k = i := fun i hi => by
    rw [hJK] at hi
    exact mem_image.1 hi
  refine ⟨{i ∈ I | f i ∈ J}, {i ∈ I | f i ∈ K}, ?_, ?_, ?_, fun a ha b hb hab => ?_,
    habove.mono hsub hsub⟩
  · rw [← filter_or]
    refine filter_true_of_mem fun i hi => mem_union.1 (hJK ▸ mem_image_of_mem f hi)
  · obtain ⟨i, hi, rfl⟩ := hmem j (mem_union_left _ hj)
    exact ⟨i, mem_filter.2 ⟨hi, hj⟩⟩
  · obtain ⟨i, hi, rfl⟩ := hmem k (mem_union_right _ hk)
    exact ⟨i, mem_filter.2 ⟨hi, hk⟩⟩
  · refine hsep (f a) (mem_filter.1 ha).2 (f b) (mem_filter.1 hb).2 ?_
    rw [add_right_comm]
    exact (hs _ _ _).2 hab

/-- The subsequence of an arithmetic progression whose difference is a prime number satisfies the
conditions of Horton sets. -/
theorem IsHortonSequence.progression {q r n : ℕ} (hq : q.Prime) (hr : r < q) :
    ∀ {d : ℕ} {y : ℕ → Pt (d + 1)}, IsHortonSequence d y n →
      IsHortonSequence d (fun k => y (r + q * k)) (progressionLength n q r)
  | 0, _, h => IncreasesUpTo.progression h hr
  | d + 1, y, h => by
    classical
    have hp : (Nat.nth Nat.Prime d).Prime := Nat.prime_nth_prime d
    refine ⟨h.1.progression hq hr, h.2.1.mono ?_, h.2.2.progression hp.pos ?_ hr⟩
    · rw [← image_filter_mod y hr]
      exact image_subset_image (filter_subset _ _)
    · rcases eq_or_ne q (Nat.nth Nat.Prime d) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ((Nat.coprime_primes hq hp).2 h1)

/-! ### The conditions for sequences -/

theorem IncreasesUpTo.dropLast {y : ℕ → Pt (d + 2)} {n : ℕ} (h : IncreasesUpTo y n) :
    IncreasesUpTo (fun i => BorsukUlam.dropLast (d + 1) (y i)) n :=
  fun i j hij hj => h i j hij hj

theorem IsHortonSequence.increasesUpTo {n : ℕ} : ∀ {d : ℕ} {y : ℕ → Pt (d + 1)},
    IsHortonSequence d y n → IncreasesUpTo y n
  | 0, _, h => h
  | _ + 1, _, h => fun i j hij hj => h.1.increasesUpTo i j hij hj

/-- Sequences with at most one point satisfy the condition on residue classes. -/
theorem hasHortonPartitions_of_le_one (p : ℕ) (y : ℕ → Pt (d + 2)) {n : ℕ} (hn : n ≤ 1) :
    HasHortonPartitions p y n := by
  classical
  intro m I _ ⟨i₀, hi₀, j₀, hj₀, hne⟩
  have hcard : ∀ L, #((congruentTo (p ^ (m + 1)) n L).image y) ≤ d + 1 := fun L => by
    refine (card_image_le.trans (card_filter_le _ _)).trans ?_
    rw [card_range]
    omega
  refine ⟨{i ∈ I | i ≡ i₀ [MOD p ^ (m + 1)]}, {i ∈ I | ¬ i ≡ i₀ [MOD p ^ (m + 1)]},
    filter_union_filter_not_eq _ _, ⟨i₀, mem_filter.2 ⟨hi₀, rfl⟩⟩,
    ⟨j₀, mem_filter.2 ⟨hj₀, fun h => hne h.symm⟩⟩, fun i hi j hj hij => ?_,
    liesHighAbove_of_card_le (hcard _) (hcard _)⟩
  exact (mem_filter.1 hj).2 (hij.symm.trans (mem_filter.1 hi).2)

open scoped Classical in
/-- The condition on residue classes follows from the condition for the numbers modulo `p` and the
conditions for the arithmetic progressions with the difference `p`. -/
theorem hasHortonPartitions_of_progressions {p : ℕ} (hp : 0 < p) {y : ℕ → Pt (d + 1)} {n : ℕ}
    (h0 : ∀ I : Finset ℕ, (∃ i ∈ I, ∃ j ∈ I, ¬ i ≡ j [MOD p]) → ∃ J K, J ∪ K = I ∧ J.Nonempty ∧
      K.Nonempty ∧ (∀ i ∈ J, ∀ j ∈ K, ¬ i ≡ j [MOD p]) ∧
        LiesHighAbove ((congruentTo p n J).image y) ((congruentTo p n K).image y))
    (h : ∀ r < p, HasHortonPartitions p (fun k => y (r + p * k)) (progressionLength n p r)) :
    HasHortonPartitions p y n := by
  classical
  intro m I hIm ⟨i₀, hi₀, j₀, hj₀, hne⟩
  rcases m with _ | m
  · simp only [zero_add, pow_one] at hne ⊢
    exact h0 I ⟨i₀, hi₀, j₀, hj₀, hne⟩
  · -- all numbers belong to one residue class modulo `p`
    set r := i₀ % p with hr
    have hrp : r < p := Nat.mod_lt _ hp
    let f : ℕ → ℕ := fun k => r + p * k
    have hfI : ∀ i ∈ I, f (i / p) = i := fun i hi => by
      have h1 : i ≡ i₀ [MOD p] :=
        (hIm i hi i₀ hi₀).of_dvd (dvd_pow_self p (by omega))
      change i₀ % p + p * (i / p) = i
      rw [← show i % p = i₀ % p from h1]
      exact Nat.mod_add_div i p
    have hs : ∀ a k l : ℕ, f k ≡ f l [MOD p ^ (a + 1)] ↔ k ≡ l [MOD p ^ a] := fun a k l => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := Nat.ModEq.add_left_cancel' r h
        rw [pow_succ'] at h1
        exact Nat.ModEq.mul_left_cancel' hp.ne' h1
      · rw [pow_succ']
        exact (h.mul_left' p).add_left r
    obtain ⟨J, K, hJK, ⟨j, hj⟩, ⟨k, hk⟩, hsep, habove⟩ := h r hrp m (I.image (· / p))
      (by
        simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact fun i hi j hj => (hs m _ _).1 (by
          rw [hfI i hi, hfI j hj]
          exact hIm i hi j hj))
      ⟨i₀ / p, mem_image_of_mem _ hi₀, j₀ / p, mem_image_of_mem _ hj₀, fun h => hne (by
        have h1 := (hs _ _ _).2 h
        rwa [hfI i₀ hi₀, hfI j₀ hj₀] at h1)⟩
    have hmem : ∀ i, i ∈ J ∪ K → f i ∈ I := fun i hi => by
      rw [hJK] at hi
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
      exact (hfI a ha).symm ▸ ha
    have hsub : ∀ {L : Finset ℕ}, (congruentTo (p ^ (m + 1 + 1)) n (L.image f)).image y ⊆
        (congruentTo (p ^ (m + 1)) (progressionLength n p r) L).image
          fun k => y (r + p * k) := fun {L} z hz => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      obtain ⟨hin, l, hl, hil⟩ := mem_congruentTo.1 hi
      obtain ⟨l, hlL, rfl⟩ := mem_image.1 hl
      have h1 : f (i / p) = i := by
        have h1 : i ≡ f l [MOD p] := hil.of_dvd (dvd_pow_self p (by omega))
        have h2 : i % p = r := by
          rw [show i % p = f l % p from h1]
          change (r + p * l) % p = r
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrp]
        change r + p * (i / p) = i
        rw [← h2]
        exact Nat.mod_add_div i p
      refine mem_image.2 ⟨i / p, mem_congruentTo.2 ⟨(lt_progressionLength_iff hrp).2 ?_, l, hlL,
        (hs _ _ _).1 (by rwa [h1])⟩, congrArg y h1⟩
      change f (i / p) < n
      rwa [h1]
    refine ⟨J.image f, K.image f, ?_, ⟨f j, mem_image_of_mem f hj⟩, ⟨f k, mem_image_of_mem f hk⟩,
      ?_, habove.mono hsub hsub⟩
    · rw [← image_union, hJK, image_image]
      exact (image_congr fun i hi => hfI i hi).trans image_id
    · simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun a ha b hb hab => hsep a ha b hb ((hs _ _ _).1 hab)

/-- The conditions on the residue classes follow from the recursion. -/
private theorem hasHortonPartitions_of_recursion {p : ℕ} (hp : 0 < p)
    {Q : Finset (Pt (d + 1)) → Prop} {H : Finset (Pt (d + 2))} (hH : HortonRecursion p Q H) :
    ∀ (y : ℕ → Pt (d + 2)) (n : ℕ), IncreasesUpTo y n →
      (∀ z, z ∈ H ↔ ∃ i < n, y i = z) → HasHortonPartitions p y n := by
  classical
  induction hH with
  | small H _ _ hH =>
    intro y n hy hyH
    refine hasHortonPartitions_of_le_one p y (not_lt.1 fun hn => ?_)
    have h1 := card_le_one.1 hH (y 0) ((hyH _).2 ⟨0, by omega, rfl⟩) (y 1) ((hyH _).2 ⟨1, hn, rfl⟩)
    exact (hy 0 1 one_pos hn).ne (congrArg (fun z : Pt (d + 2) => z 0) h1)
  | step H _ _ _ hI ih =>
    intro y n hy hyH
    obtain rfl : H = (range n).image y := by
      ext z
      rw [hyH, mem_image]
      simp only [mem_range]
    refine hasHortonPartitions_of_progressions hp (fun I ⟨i₀, hi₀, j₀, hj₀, hne⟩ => ?_)
      fun r hr => ?_
    · -- the residue classes modulo `p`
      obtain ⟨J, K, hJK, hdis, ⟨j, hj⟩, ⟨k, hk⟩, habove⟩ := hI (I.image fun i => i % p)
        (fun r hr => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hr
          exact mem_range.2 (Nat.mod_lt _ hp))
        (one_lt_card.2 ⟨i₀ % p, mem_image_of_mem _ hi₀, j₀ % p, mem_image_of_mem _ hj₀, hne⟩)
      have hsub : ∀ {L : Finset ℕ}, (congruentTo p n {i ∈ I | i % p ∈ L}).image y ⊆
          L.biUnion fun r => residueClass p r ((range n).image y) := fun {L} z hz => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
        obtain ⟨hin, l, hl, hil⟩ := mem_congruentTo.1 hi
        refine mem_biUnion.2 ⟨i % p, ?_, ?_⟩
        · rw [show i % p = l % p from hil]
          exact (mem_filter.1 hl).2
        · rw [residueClass_image hy]
          exact mem_image_of_mem y (mem_filter.2 ⟨mem_range.2 hin, rfl⟩)
      refine ⟨{i ∈ I | i % p ∈ J}, {i ∈ I | i % p ∈ K}, ?_, ?_, ?_, fun a ha b hb hab => ?_,
        habove.mono hsub hsub⟩
      · rw [← filter_or]
        exact filter_true_of_mem fun i hi => mem_union.1 (hJK ▸ mem_image_of_mem _ hi)
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hJK ▸ mem_union_left K hj)
        exact ⟨i, mem_filter.2 ⟨hi, hj⟩⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hJK ▸ mem_union_right J hk)
        exact ⟨i, mem_filter.2 ⟨hi, hk⟩⟩
      · refine disjoint_left.1 hdis (mem_filter.1 ha).2 ?_
        rw [show a % p = b % p from hab]
        exact (mem_filter.1 hb).2
    · refine ih r hr (fun k => y (r + p * k)) (progressionLength n p r) (hy.progression hr)
        fun z => ?_
      rw [residueClass_image hy, image_filter_mod y hr, mem_image]
      simp only [mem_range]

/-- The recursion follows from the conditions on sequences. -/
private theorem recursion_of_isHortonSequence {Q : Finset (Pt (d + 1)) → Prop}
    (hQ : ∀ (z : ℕ → Pt (d + 1)) (n : ℕ), IsHortonSequence d z n → Q ((range n).image z)) (n : ℕ) :
    ∀ y : ℕ → Pt (d + 2), IsHortonSequence (d + 1) y n →
      HortonRecursion (Nat.nth Nat.Prime d) Q ((range n).image y) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hy
    set p := Nat.nth Nat.Prime d with hpd
    have hp : p.Prime := Nat.prime_nth_prime d
    have hyi := hy.increasesUpTo
    have hQ' : Q (((range n).image y).image (dropLast (d + 1))) := by
      rw [image_image]
      exact hQ _ n hy.1
    rcases le_or_gt n 1 with hn | hn
    · exact .small _ hy.2.1 hQ' (card_image_le.trans (by simpa using hn))
    refine .step _ hy.2.1 hQ' (fun r hr => ?_) fun I hI hI2 => ?_
    · rw [residueClass_image hyi, image_filter_mod y hr]
      refine ih _ ?_ _ (hy.progression hp hr)
      by_contra! h1
      have h2 := (lt_progressionLength_iff (n := n) (k := n - 1) hr).1 (by omega)
      have h3 := Nat.mul_le_mul_right (n - 1) hp.two_le
      omega
    · have hmod : ∀ i ∈ I, i % p = i := fun i hi => Nat.mod_eq_of_lt (mem_range.1 (hI hi))
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hI2
      obtain ⟨J, K, hJK, hJ, hK, hsep, habove⟩ := hy.2.2 0 I
        (fun i _ j _ => by rw [pow_zero]; exact Nat.modEq_one) ⟨i, hi, j, hj, fun h => hij (by
          rw [zero_add, pow_one] at h
          rw [← hmod i hi, ← hmod j hj]
          exact h)⟩
      rw [zero_add, pow_one] at hsep habove
      have hsub : ∀ {L : Finset ℕ}, L ⊆ I → (L.biUnion fun r =>
          residueClass p r ((range n).image y)) ⊆ (congruentTo p n L).image y :=
            fun {L} hL z hz => by
        obtain ⟨r, hr, hz⟩ := mem_biUnion.1 hz
        rw [residueClass_image hyi] at hz
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
        obtain ⟨hin, hir⟩ := mem_filter.1 hi
        exact mem_image_of_mem y (mem_congruentTo.2 ⟨mem_range.1 hin, r, hr,
          hir.trans (hmod r (hL hr)).symm⟩)
      refine ⟨J, K, hJK, disjoint_left.2 fun a ha hb => hsep a ha a hb rfl, hJ, hK,
        habove.mono (hsub (hJK ▸ subset_union_left)) (hsub (hJK ▸ subset_union_right))⟩

open scoped Classical in
/-- **Horton sets in terms of sequences.** Let the first coordinates of the points
`y 0, …, y (n - 1)` of `ℝ^(d+1)` increase. The set of these points is a Horton set if and only if
the sequence satisfies the conditions `IsHortonSequence`. -/
theorem isHortonOfDim_iff_isHortonSequence : ∀ {d : ℕ} {y : ℕ → Pt (d + 1)} {n : ℕ},
    IncreasesUpTo y n → (IsHortonOfDim d ((range n).image y) ↔ IsHortonSequence d y n)
  | 0, _, _, hy => ⟨fun _ => hy, fun _ => trivial⟩
  | d + 1, y, n, hy => by
    have hp : 0 < Nat.nth Nat.Prime d := (Nat.prime_nth_prime d).pos
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2, -⟩ := isHortonOfDim_succ_iff.1 h
      rw [image_image] at h2
      refine ⟨(isHortonOfDim_iff_isHortonSequence hy.dropLast).1 h2, h1,
        hasHortonPartitions_of_recursion hp h y n hy fun z => ?_⟩
      rw [mem_image]
      simp only [mem_range]
    · exact recursion_of_isHortonSequence
        (fun z n hz => (isHortonOfDim_iff_isHortonSequence hz.increasesUpTo).2 hz) n y h

end TopComb.ConvexPosition
