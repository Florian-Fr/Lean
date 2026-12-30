module

public import TopComb.ShatterHelly.AlgMain
public import TopComb.ShatterHelly.AlgNumbers
public import TopComb.ShatterHelly.TopData

/-!
# Fractional Helly theorems from Betti numbers of low-order intersections

Let `F` be a field, let `d ≥ 1`, and let `X` be a metrizable space that is `d`-thin over `F`, for
example `ℝ^d`. Let `A` be a finite family of arbitrary subsets of `X`. The numbers `b_q(S)` are the
dimensions of the singular homology groups `H_q(A_S; F)` of the intersections, `t` is the largest
size of an intersecting subfamily, and `f_d` is the number of intersecting `(d + 1)`-element
subfamilies.

## Main results

* `TopComb.ShatterHelly.strong_inequality`, `TopComb.ShatterHelly.intersectingCount_le`: the bound
  `f_d ≤ ∑_{r=1}^d t.choose r * B_{r-1}(d+1-r)`. It involves `b_q(S)` only for `|S| + q ≤ d`.
* `TopComb.ShatterHelly.fractional_helly`: if these numbers are at most `B` and a proportion `α` of
  the `(d + 1)`-element subfamilies intersect, then some `α n / (B (3 e)^(d+1))` members intersect.
* `TopComb.ShatterHelly.fractional_helly_of_shatterFunction`, `TopComb.ShatterHelly.kalai_meshulam`:
  the conjecture of Kalai and Meshulam on the homological shatter function, over every field and
  without a condition on its growth.
* `TopComb.ShatterHelly.fractional_helly_of_totalReducedBetti`: the version in which the sum of the
  reduced Betti numbers of an intersection of `m` members is at most `γ m^(d+1)`.
-/

@[expose] public section

noncomputable section

open Finset Module TopologicalSpace
open scoped ENNReal

universe u

namespace TopComb.ShatterHelly

variable (F : Type u) [Field F] {X : Type u} [TopologicalSpace X] {n d : ℕ}

section Main

variable [MetrizableSpace X]

/-- **The counting inequality.** For a finite family of arbitrary subsets of a metrizable `d`-thin
space with finite numbers `b_q(S)` for `|S| + q ≤ d`, the number of intersecting subfamilies of size
`s ≤ d + 1`, with the weights `d.choose (s-1)`, is at most `∑_{r=1}^d t.choose r B_{r-1}(d+1-r)`. -/
theorem strong_inequality (hd : 1 ≤ d) (hX : IsThin F d X) (A : Fin n → Set X)
    (hA : FiniteLowBetti F A d) :
    ∑ s ∈ Icc 1 (d + 1), d.choose (s - 1) * ((intersectingSets A).filter (·.card = s)).card ≤
      ∑ r ∈ Icc 1 d, (maxIntersecting A).choose r *
        weightedSum (bettiInter F A) (r - 1) (d + 1 - r) := by
  obtain ⟨K, _, a, ha, ⟨H⟩⟩ := exists_hellyData F hd hX A hA
  exact H.strong_inequality ha

/-- **The bound for the number of intersecting `(d + 1)`-element subfamilies.** -/
theorem intersectingCount_le (hd : 1 ≤ d) (hX : IsThin F d X) (A : Fin n → Set X)
    (hA : FiniteLowBetti F A d) :
    intersectingCount A d ≤ ∑ r ∈ Icc 1 d, (maxIntersecting A).choose r *
      weightedSum (bettiInter F A) (r - 1) (d + 1 - r) := by
  refine le_trans ?_ (strong_inequality F hd hX A hA)
  rw [intersectingCount_eq]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨Nat.le_add_left 1 d, le_rfl⟩))
  rw [Nat.add_sub_cancel, Nat.choose_self, one_mul]

omit [TopologicalSpace X] [MetrizableSpace X] in
theorem maxIntersecting_le (A : Fin n → Set X) : maxIntersecting A ≤ n :=
  Finset.sup_le fun S _ => (card_le_univ S).trans_eq (Fintype.card_fin n)

omit [TopologicalSpace X] [MetrizableSpace X] in
/-- An intersecting subfamily of the largest size, if some `(d + 1)`-element subfamily
intersects. -/
theorem exists_intersecting_of_le {A : Fin n → Set X} {α β : ℝ} (hα : 0 < α) (hn : d + 1 ≤ n)
    (h : α * n.choose (d + 1) ≤ intersectingCount A d) (hβ : β ≤ maxIntersecting A) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧ β ≤ S.card := by
  have h1 : (0 : ℝ) < n.choose (d + 1) := by exact_mod_cast Nat.choose_pos hn
  have h2 : 0 < intersectingCount A d := by exact_mod_cast (mul_pos hα h1).trans_le h
  rw [intersectingCount_eq] at h2
  obtain ⟨S, hS⟩ := card_pos.mp h2
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_card_eq_maxIntersecting ⟨S, (mem_filter.mp hS).1⟩
  exact ⟨T, hT1, hT2, by rwa [hT3]⟩

/-- **The fractional Helly theorem.** Let `A` be a family of `n ≥ d + 1` subsets of a metrizable
`d`-thin space with `b_q(S) ≤ B` for all `S ≠ ∅` and `q` with `|S| + q ≤ d`. If at least
`α n.choose (d+1)` of its `(d + 1)`-element subfamilies intersect, then it has an intersecting
subfamily with at least `α n / (B (3 e)^(d+1))` members. -/
theorem fractional_helly (hd : 1 ≤ d) (hX : IsThin F d X) (A : Fin n → Set X) (hn : d + 1 ≤ n)
    (hA : FiniteLowBetti F A d) {B α : ℝ} (hB : 1 ≤ B)
    (hAB : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, S.card + q ≤ d → (bettiInter F A S q : ℝ) ≤ B)
    (hα : 0 < α) (h : α * n.choose (d + 1) ≤ intersectingCount A d) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧
      α / (B * (3 * Real.exp 1) ^ (d + 1)) * n ≤ S.card := by
  refine exists_intersecting_of_le hα hn h (fractional_of_upper hn (by linarith) (by norm_num)
    hα.le h ?_)
  exact (Nat.cast_le.mpr (intersectingCount_le F hd hX A hA)).trans
    (sum_le_three_pow (by omega) (maxIntersecting_le A) (by linarith) hAB)

end Main

section Shatter

/-- The reduced Betti number as an extended natural number, `⊤` if the homology has infinite
dimension. -/
def reducedBettiENat (Y : Type u) [TopologicalSpace Y] (q : ℕ) : ℕ∞ :=
  Cardinal.toENat (Module.rank F (reducedFieldHomology F Y q))

variable {F} in
theorem reducedBettiENat_le_iff {Y : Type u} [TopologicalSpace Y] {q m : ℕ} :
    reducedBettiENat F Y q ≤ m ↔
      Module.Finite F (reducedFieldHomology F Y q) ∧ reducedBetti F Y q ≤ m := by
  rw [reducedBettiENat, Cardinal.toENat_le_natCast]
  constructor
  · intro h
    exact ⟨Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0),
      Module.finrank_le_of_rank_le h⟩
  · rintro ⟨h1, h2⟩
    rw [← Module.finrank_eq_rank]
    exact_mod_cast h2

/-- The **homological shatter function** `φ^(h)_A(k)`: the supremum of the reduced Betti numbers in
degrees at most `h` of the intersections of at most `k` members of the family. The intersection of
no members is not taken into account. -/
def shatterFunction (A : Fin n → Set X) (h k : ℕ) : ℕ∞ :=
  ⨆ (S : Finset (Fin n)) (_ : S.Nonempty) (_ : S.card ≤ k) (q : ℕ) (_ : q ≤ h),
    reducedBettiENat F (inter A S) q

/-- The sum of the reduced Betti numbers of a space. -/
def totalReducedBetti (Y : Type u) [TopologicalSpace Y] : ℝ≥0∞ :=
  ∑' q, (reducedBettiENat F Y q : ℝ≥0∞)

variable [MetrizableSpace X]

/-- The fractional Helly theorem for reduced Betti numbers that are at most `m`. -/
theorem fractional_helly_reduced (hd : 1 ≤ d) (hX : IsThin F d X) (A : Fin n → Set X)
    (hn : d + 1 ≤ n) {B α : ℝ} (hB : 0 ≤ B)
    (hAB : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ d → ∀ q ≤ d,
      ∃ m : ℕ, (m : ℝ) ≤ B ∧ reducedBettiENat F (inter A S) q ≤ m)
    (hα : 0 < α) (h : α * n.choose (d + 1) ≤ intersectingCount A d) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧
      α / ((B + 1) * (3 * Real.exp 1) ^ (d + 1)) * n ≤ S.card := by
  refine fractional_helly F hd hX A hn (fun S hS q hq => ?_) (by linarith)
    (fun S hS q hq => ?_) hα h
  · obtain ⟨m, -, hm⟩ := hAB S hS (by omega) q (by omega)
    have := (reducedBettiENat_le_iff.mp hm).1
    exact finite_of_finite_reduced F _ q
  · obtain ⟨m, hmB, hm⟩ := hAB S hS (by omega) q (by omega)
    obtain ⟨m', -, hm'⟩ := hAB S hS (by omega) 0 (by omega)
    have := (reducedBettiENat_le_iff.mp hm').1
    have h1 := betti_le_reducedBetti_add_one F (inter A S) q
    have h2 := (reducedBettiENat_le_iff.mp hm).2
    have h3 : (bettiInter F A S q : ℝ) ≤ m + 1 := by exact_mod_cast h1.trans (by omega)
    linarith

/-- **The conjecture of Kalai and Meshulam on the homological shatter function.** Let `A` be a
family of `n ≥ d + 1` subsets of a metrizable `d`-thin space, for example of `ℝ^d`, and let
`φ^(d)_A ≤ Ψ`. If at least `α n.choose (d+1)` of the `(d + 1)`-element subfamilies intersect, then
some subfamily with at least `α n / ((Ψ d + 1) (3 e)^(d+1))` members intersects. Only the value of
the shatter function at `d` is used, and no condition on the growth of `Ψ` is needed. -/
theorem fractional_helly_of_shatterFunction (hd : 1 ≤ d) (hX : IsThin F d X) (Ψ : ℕ → ℕ)
    (A : Fin n → Set X) (hn : d + 1 ≤ n) (hA : shatterFunction F A d d ≤ Ψ d) {α : ℝ}
    (hα : 0 < α) (h : α * n.choose (d + 1) ≤ intersectingCount A d) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧
      α / ((Ψ d + 1) * (3 * Real.exp 1) ^ (d + 1)) * n ≤ S.card := by
  refine fractional_helly_reduced F hd hX A hn (Nat.cast_nonneg _) (fun S hS hSd q hq =>
    ⟨Ψ d, le_rfl, ?_⟩) hα h
  refine le_trans ?_ hA
  exact le_iSup_of_le S (le_iSup_of_le hS (le_iSup_of_le hSd (le_iSup_of_le q
    (le_iSup_of_le hq le_rfl))))

/-- **The conjecture of Kalai and Meshulam in the form of Bárány and Kalai.** Let `A` be a family of
`n ≥ d + 1` subsets of a metrizable `d`-thin space, for example of `ℝ^d`, such that the sum of the
reduced Betti numbers of the intersection of any `m ≤ d` members is at most `γ m^(d+1)`. If at least
`α n.choose (d+1)` of the `(d + 1)`-element subfamilies intersect, then some subfamily with at least
`α n / ((γ d^(d+1) + 1) (3 e)^(d+1))` members intersects. -/
theorem fractional_helly_of_totalReducedBetti (hd : 1 ≤ d) (hX : IsThin F d X) {γ : ℝ}
    (hγ : 0 ≤ γ) (A : Fin n → Set X) (hn : d + 1 ≤ n)
    (hA : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ d →
      totalReducedBetti F (inter A S) ≤ ENNReal.ofReal (γ * S.card ^ (d + 1))) {α : ℝ}
    (hα : 0 < α) (h : α * n.choose (d + 1) ≤ intersectingCount A d) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (inter A S).Nonempty ∧
      α / ((γ * d ^ (d + 1) + 1) * (3 * Real.exp 1) ^ (d + 1)) * n ≤ S.card := by
  refine fractional_helly_reduced F hd hX A hn (by positivity) (fun S hS hSd q hq => ?_) hα h
  have h1 : (reducedBettiENat F (inter A S) q : ℝ≥0∞) ≤ ENNReal.ofReal (γ * S.card ^ (d + 1)) :=
    (le_tsum (fun q => (reducedBettiENat F (inter A S) q : ℝ≥0∞)) q).trans (hA S hS hSd)
  have h2 : reducedBettiENat F (inter A S) q ≠ ⊤ := by
    intro h2
    rw [h2, ENat.toENNReal_top, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h2
  refine ⟨m, ?_, hm.ge⟩
  rw [← hm, ENat.toENNReal_coe] at h1
  have h3 := (ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top m) (by positivity)).mp h1
  rw [ENNReal.toReal_natCast] at h3
  refine h3.trans ?_
  gcongr

end Shatter

/-- **The conjecture of Kalai and Meshulam for subsets of `ℝ^d`.** Let `d ≥ 1`, let `F` be a field,
and let `Ψ` be a function. There is a function `β` from `(0, 1)` to `(0, 1)` such that every family
of `n ≥ d + 1` subsets of `ℝ^d` whose homological shatter function over `F` is at most `Ψ` has the
following property. If a proportion `α` of the `(d + 1)`-element subfamilies intersect, then some
point lies in at least `β α * n` members. -/
theorem kalai_meshulam (F : Type) [Field F] (hd : 1 ≤ d) (Ψ : ℕ → ℕ) :
    ∃ β : ℝ → ℝ, (∀ α ∈ Set.Ioo (0 : ℝ) 1, β α ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (n : ℕ) (A : Fin n → Set (EuclideanSpace ℝ (Fin d))),
        d + 1 ≤ n → (∀ k, shatterFunction F A d k ≤ Ψ k) →
        α * n.choose (d + 1) ≤ intersectingCount A d →
        ∃ S : Finset (Fin n), (inter A S).Nonempty ∧ β α * n ≤ S.card := by
  have h1 : (1 : ℝ) ≤ (Ψ d + 1) * (3 * Real.exp 1) ^ (d + 1) := by
    refine one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (Ψ d)])
      (one_le_pow₀ ?_)
    linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨fun α => α / ((Ψ d + 1) * (3 * Real.exp 1) ^ (d + 1)), fun α hα => ⟨?_, ?_⟩, ?_⟩
  · exact div_pos hα.1 (by linarith)
  · exact (div_le_self hα.1.le h1).trans_lt hα.2
  · intro α hα n A hn hA h
    have hX : IsThin F d (EuclideanSpace ℝ (Fin d)) :=
      isThin_normedSpace F _ (by simp) (by omega)
    obtain ⟨S, -, hS, hS'⟩ := fractional_helly_of_shatterFunction F hd hX Ψ A hn (hA d) hα.1 h
    exact ⟨S, hS, hS'⟩

/-- **The conjecture of Kalai and Meshulam in the form of Bárány and Kalai for subsets of `ℝ^d`.**
Let `d ≥ 1`, let `F` be a field, and let `γ ≥ 0`. If the sum of the reduced Betti numbers over `F`
of the intersection of any `m` members is at most `γ m^(d+1)`, then the family has the fractional
Helly property of order `d`: for every `α > 0` there is a `β > 0` that depends only on `d`, `γ` and
`α` such that, if at least `α n.choose (d+1)` of the `(d + 1)`-element subfamilies of a finite
subfamily with `n ≥ d + 1` members intersect, then some point lies in at least `β n` of these
members. -/
theorem barany_kalai (F : Type) [Field F] (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) {α : ℝ} (hα : 0 < α) :
    ∃ β > (0 : ℝ), ∀ {ι : Type} (𝒜 : ι → Set (EuclideanSpace ℝ (Fin d))),
      (∀ S : Finset ι, S.Nonempty →
        totalReducedBetti F (⋂ i ∈ S, 𝒜 i) ≤ ENNReal.ofReal (γ * S.card ^ (d + 1))) →
      ∀ (n : ℕ) (e : Fin n ↪ ι), d + 1 ≤ n →
        α * n.choose (d + 1) ≤ intersectingCount (𝒜 ∘ e) d →
        ∃ S : Finset (Fin n), (inter (𝒜 ∘ e) S).Nonempty ∧ β * n ≤ S.card := by
  refine ⟨α / ((γ * d ^ (d + 1) + 1) * (3 * Real.exp 1) ^ (d + 1)), by positivity, ?_⟩
  intro ι 𝒜 hA n e hn h
  have hX : IsThin F d (EuclideanSpace ℝ (Fin d)) :=
    isThin_normedSpace F _ (by simp) (by omega)
  obtain ⟨S, -, hS, hS'⟩ := fractional_helly_of_totalReducedBetti F hd hX hγ (𝒜 ∘ e) hn
    (fun S hS _ => by
      have h1 := hA (S.map e) (hS.map)
      rw [card_map] at h1
      have h2 : (⋂ i ∈ S.map e, 𝒜 i) = inter (𝒜 ∘ e) S := by
        ext x
        simp [inter]
      rwa [h2] at h1) hα h
  exact ⟨S, hS, hS'⟩

end TopComb.ShatterHelly
