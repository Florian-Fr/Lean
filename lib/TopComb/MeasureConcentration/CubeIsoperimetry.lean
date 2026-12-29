module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.InformationTheory.Hamming
public import TopComb.Combinatorics.VertexIsoperimetry
import TopComb.Combinatorics.BinomialTail

/-!
# The isoperimetric inequality in the Hamming cube

The words of length `n` over the alphabet with two letters form the Hamming cube. The distance of
two words is the number of places in which they differ. By Harper's theorem the balls have the
smallest neighbourhoods among all sets of the same size. The neighbourhoods of a ball are balls, and
the size of a ball is estimated by the tail of the binomial distribution. So if `A` contains at
least half of the words, then the words at distance more than `t` from `A` are at most
`exp (-2 t² / n) 2^n` in number, for every natural number `t`.

* `TopComb.mem_iterate_cubeNeighbourhood`: the subsets reached in `t` steps.
* `TopComb.card_hammingDist_ball_le`: balls have the smallest neighbourhoods.
* `TopComb.card_hammingDist_le_exp`: concentration of measure on the cube.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, Journal of Combinatorial
  Theory 1 (1966), 385–393.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

public section

open Finset

open scoped symmDiff

namespace TopComb

/-- In `t` steps to neighbours one reaches from the members of a family the sets at distance at
most `t`. -/
theorem mem_iterate_cubeNeighbourhood {α : Type*} [LinearOrder α] {S : Finset α}
    {𝒜 : Finset (Finset α)} (hA : 𝒜 ⊆ S.powerset) {t : ℕ} {x : Finset α} :
    x ∈ (cubeNeighbourhood S)^[t] 𝒜 ↔ x ⊆ S ∧ ∃ a ∈ 𝒜, (x ∆ a).card ≤ t := by
  induction t generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.le_zero, card_eq_zero]
    refine ⟨fun h => ⟨mem_powerset.1 (hA h), x, h, symmDiff_self x⟩, fun ⟨_, a, ha, h⟩ => ?_⟩
    rwa [symmDiff_eq_bot.1 h]
  | succ t ih =>
    rw [Function.iterate_succ_apply', mem_cubeNeighbourhood]
    refine and_congr_right fun hx => ⟨fun ⟨y, hy, hxy⟩ => ?_, fun ⟨a, ha, hxa⟩ => ?_⟩
    · obtain ⟨-, a, ha, hya⟩ := ih.1 hy
      have h1 := (card_le_card (symmDiff_triangle x y a)).trans (card_union_le _ _)
      exact ⟨a, ha, by omega⟩
    · rcases (x ∆ a).eq_empty_or_nonempty with h | ⟨i, hi⟩
      · exact ⟨x, ih.2 ⟨hx, a, ha, by simp [h]⟩, by simp⟩
      · have haS := mem_powerset.1 (hA ha)
        have hiS : {i} ⊆ S := singleton_subset_iff.2
          ((mem_symmDiff.1 hi).elim (fun h => hx h.1) fun h => haS h.1)
        have h1 : (x ∆ {i}) ∆ a = (x ∆ a).erase i := by
          ext j
          simp only [mem_symmDiff, mem_singleton, mem_erase]
          rw [mem_symmDiff] at hi
          by_cases hj : j = i
          · subst hj; tauto
          · tauto
        refine ⟨x ∆ {i}, ih.2 ⟨fun j hj => ?_, a, ha, ?_⟩, ?_⟩
        · rcases mem_symmDiff.1 hj with h | h
          · exact hx h.1
          · exact hiS h.1
        · have := card_erase_add_one hi
          rw [h1]
          omega
        · rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff, card_singleton]

section Words

variable {n : ℕ}

/-- The number of words of length `n` at distance at most `s` from a fixed word. -/
theorem card_hammingDist_ball (v : Fin n → Bool) (s : ℕ) :
    ({x | hammingDist x v ≤ s} : Finset (Fin n → Bool)).card =
      ((univ : Finset (Fin n)).powerset.filter fun z => z.card ≤ s).card := by
  refine card_bij (fun x _ => univ.filter fun i => x i ≠ v i) (fun x hx => ?_)
    (fun x _ y _ h => ?_) fun z hz => ?_
  · rw [mem_filter] at hx ⊢
    exact ⟨mem_powerset.2 (subset_univ _), hx.2⟩
  · funext i
    have h1 := Finset.ext_iff.1 h i
    simp only [mem_filter, mem_univ, true_and, ne_eq, not_iff_not] at h1
    cases hx : x i <;> cases hy : y i <;> cases hv : v i <;> simp_all
  · have h1 : (univ.filter fun i => (if i ∈ z then !v i else v i) ≠ v i) = z := by
      ext i
      by_cases hi : i ∈ z <;> simp [hi]
    refine ⟨fun i => if i ∈ z then !v i else v i, ?_, h1⟩
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [hammingDist, h1]
    exact hz.2

/-- **Balls have the smallest neighbourhoods in the Hamming cube** (Harper; J. Matoušek, *Lectures
on Discrete Geometry*, Section 14.2). Let `A` be a set of words of length `n` over the alphabet with
two letters that has at least as many elements as the ball of radius `r`. Then the set of the words
at distance at most `t` from `A` has at least as many elements as the ball of radius `r + t`. -/
theorem card_hammingDist_ball_le {A : Finset (Fin n → Bool)} (v : Fin n → Bool) {r : ℕ}
    (hA : ({x | hammingDist x v ≤ r} : Finset (Fin n → Bool)).card ≤ A.card) (t : ℕ) :
    ({x | hammingDist x v ≤ r + t} : Finset (Fin n → Bool)).card ≤
      ({x | ∃ a ∈ A, hammingDist x a ≤ t} : Finset (Fin n → Bool)).card := by
  let e : (Fin n → Bool) → Finset (Fin n) := fun x => univ.filter fun i => x i = true
  have he : Function.Injective e := fun x y h => by
    funext i
    have h1 := Finset.ext_iff.1 h i
    simp only [e, mem_filter, mem_univ, true_and] at h1
    exact Bool.eq_iff_iff.2 h1
  have hsurj : ∀ z, e (fun i => decide (i ∈ z)) = z := fun z => by
    ext i
    simp [e]
  have hd : ∀ x y, (e x ∆ e y).card = hammingDist x y := fun x y => by
    rw [hammingDist]
    congr 1
    ext i
    simp only [e, mem_symmDiff, mem_filter, mem_univ, true_and]
    cases x i <;> cases y i <;> simp
  have hball : ∀ s, (cubeNeighbourhood univ)^[s] ((univ : Finset (Fin n)).powerset.filter
      fun z => z.card ≤ r) = univ.powerset.filter fun z => z.card ≤ r + s := fun s => by
    ext z
    rw [mem_iterate_cubeNeighbourhood (filter_subset _ _), mem_filter, mem_powerset]
    refine and_congr_right fun _ => ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ?_⟩
    · have h1 : z ⊆ z ∆ a ∪ a := fun j hj => by
        by_cases hja : j ∈ a
        · exact mem_union_right _ hja
        · exact mem_union_left _ (mem_symmDiff.2 (.inl ⟨hj, hja⟩))
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := (mem_filter.1 ha).2
      omega
    · obtain ⟨a, ha, hac⟩ := exists_subset_card_eq (min_le_left z.card r)
      refine ⟨a, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hac.le.trans (min_le_right _ _)⟩, ?_⟩
      have h1 : z ∆ a = z \ a := by
        rw [symmDiff_def, sdiff_eq_empty_iff_subset.2 ha, union_empty]
      rw [h1, card_sdiff_of_subset ha]
      omega
  have h1 := card_iterate_cubeNeighbourhood_le (isSimplicialSegment_ball (univ : Finset (Fin n)) r)
    (ℬ := A.image e) (fun z _ => mem_powerset.2 (subset_univ z))
    (by rwa [card_image_of_injective _ he, ← card_hammingDist_ball v]) t
  rw [hball, ← card_hammingDist_ball v] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← card_image_of_injective _ he]
  congr 1
  ext z
  rw [mem_iterate_cubeNeighbourhood fun z _ => mem_powerset.2 (subset_univ z), mem_image]
  constructor
  · rintro ⟨-, b, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    refine ⟨fun i => decide (i ∈ z), mem_filter.2 ⟨mem_univ _, a, ha, ?_⟩, hsurj z⟩
    rwa [← hd, hsurj]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨-, a, ha, h⟩ := mem_filter.1 hx
    exact ⟨subset_univ _, e a, mem_image_of_mem e ha, by rwa [hd]⟩

/-- **Concentration of measure on the Hamming cube** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.2). Let `A` contain at least half of the `2^n` words of length `n`. For every natural
number `t` at most `exp (-2 t² / n) 2^n` words have distance more than `t` from all elements of
`A`. -/
theorem card_hammingDist_le_exp {A : Finset (Fin n → Bool)} (hA : 2 ^ n ≤ 2 * A.card) (t : ℕ) :
    (({x | ∀ a ∈ A, t < hammingDist x a} : Finset (Fin n → Bool)).card : ℝ) ≤
      Real.exp (-2 * (t : ℝ) ^ 2 / n) * 2 ^ n := by
  have hcompl : ({x | ∀ a ∈ A, t < hammingDist x a} : Finset (Fin n → Bool)).card +
      ({x | ∃ a ∈ A, hammingDist x a ≤ t} : Finset (Fin n → Bool)).card = 2 ^ n := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
      fun x => ∀ a ∈ A, t < hammingDist x a
    simpa using h1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 : ((({x | ∀ a ∈ A, t < hammingDist x a} : Finset (Fin 0 → Bool)).card : ℕ) : ℝ) ≤
        (2 ^ 0 : ℕ) := by exact_mod_cast (Nat.le_add_right _ _).trans hcompl.le
    simpa using h2
  set r := (n - 1) / 2 with hr
  have hr1 : 2 * r < n := by omega
  have hr2 : n ≤ 2 * (r + 1) := by omega
  -- the ball of radius `r` contains at most half of the words
  have hhalf : 2 * ((univ : Finset (Fin n)).powerset.filter fun z => z.card ≤ r).card ≤ 2 ^ n := by
    have h1 : ((univ : Finset (Fin n)).powerset.filter fun z => z.card ≤ r).card ≤
        ((univ : Finset (Fin n)).powerset.filter fun z => ¬z.card ≤ r).card := by
      refine card_le_card_of_injOn compl (fun z hz => ?_) (compl_injective.injOn)
      have h2 := (mem_filter.1 (mem_coe.1 hz)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_⟩)
      rw [card_compl, Fintype.card_fin]
      omega
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powerset)
      fun z => z.card ≤ r
    rw [card_powerset, card_univ, Fintype.card_fin] at h3
    omega
  let v : Fin n → Bool := fun _ => false
  have h1 := card_hammingDist_ball_le (A := A) v (r := r) (by
    rw [card_hammingDist_ball]
    omega) t
  rw [card_hammingDist_ball] at h1
  have h2 : ({x | ∀ a ∈ A, t < hammingDist x a} : Finset (Fin n → Bool)).card ≤
      ∑ i ∈ (range (n + 1)).filter (fun i : ℕ => ((r + t + 1 : ℕ) : ℝ) ≤ i), n.choose i := by
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powerset)
      fun z => z.card ≤ r + t
    rw [card_powerset, card_univ, Fintype.card_fin] at h3
    have h4 : ((univ : Finset (Fin n)).powerset.filter fun z => ¬z.card ≤ r + t).card =
        ∑ i ∈ (range (n + 1)).filter (fun i : ℕ => ((r + t + 1 : ℕ) : ℝ) ≤ i), n.choose i := by
      rw [card_eq_sum_card_fiberwise (f := card)
        (t := (range (n + 1)).filter fun i : ℕ => ((r + t + 1 : ℕ) : ℝ) ≤ i)]
      · refine sum_congr rfl fun i hi => ?_
        have h5 : r + t + 1 ≤ i := by exact_mod_cast (mem_filter.1 hi).2
        have h6 : n.choose i = (powersetCard i (univ : Finset (Fin n))).card := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
        rw [h6]
        congr 1
        ext z
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
        rw [h.2]
        omega
      · intro z hz
        have h5 := (mem_filter.1 (mem_coe.1 hz)).2
        have h6 := card_le_univ z
        rw [Fintype.card_fin] at h6
        refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩)
        exact_mod_cast (by omega : r + t + 1 ≤ z.card)
    omega
  have hr2' : (n : ℝ) ≤ 2 * (r + 1) := by exact_mod_cast hr2
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have h3 := sum_choose_filter_le n (a := ((r + t + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  have h4 : (({x | ∀ a ∈ A, t < hammingDist x a} : Finset (Fin n → Bool)).card : ℝ) ≤
      ∑ i ∈ (range (n + 1)).filter (fun i : ℕ => ((r + t + 1 : ℕ) : ℝ) ≤ i), (n.choose i : ℝ) := by
    exact_mod_cast h2
  refine h4.trans (h3.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine div_le_div_of_nonneg_right ?_ hn'.le
  have h5 : (t : ℝ) ≤ ((r + t + 1 : ℕ) : ℝ) - n / 2 := by push_cast; linarith
  nlinarith [mul_self_le_mul_self ht h5]

end Words

end TopComb
