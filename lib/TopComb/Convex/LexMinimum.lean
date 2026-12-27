module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lexicographic minima of compact sets and of intersections of convex sets

The points of `ℝ^d` are ordered lexicographically: `toLex x < toLex y` if `x i < y i` for the first
coordinate `i` in which `x` and `y` differ.

* `TopComb.IsLexMin K v`: `v` is the lexicographically smallest point of `K`.
* `TopComb.existsUnique_isLexMin`: a nonempty compact set has exactly one lexicographically smallest
  point.
* `TopComb.convex_setOf_toLex_lt`: the points that are smaller than a given one form a convex set.
* `TopComb.IsLexMin.exists_subset_card_le`: **the lexicographic minimum of the intersection of
  finitely many convex sets is the lexicographic minimum of the intersection of at most `d` of
  them**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 8.1.2.
-/

@[expose] public section

open Finset Module

namespace TopComb

variable {d : ℕ}

/-- The lexicographic order compares the first coordinates in which two points differ. -/
theorem toLex_lt_toLex_iff {x y : Fin d → ℝ} :
    toLex x < toLex y ↔ ∃ i, (∀ j < i, x j = y j) ∧ x i < y i :=
  Iff.rfl

/-- The point `v` is the lexicographically smallest point of the set `K ⊆ ℝ^d`. -/
def IsLexMin (K : Set (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  v ∈ K ∧ ∀ x ∈ K, toLex v ≤ toLex x

theorem IsLexMin.unique {K : Set (Fin d → ℝ)} {v w : Fin d → ℝ} (hv : IsLexMin K v)
    (hw : IsLexMin K w) : v = w :=
  toLex.injective (le_antisymm (hv.2 w hw.1) (hw.2 v hv.1))

/-- The lexicographic minimum of a set is the lexicographic minimum of every subset that contains
it. -/
theorem IsLexMin.anti {K L : Set (Fin d → ℝ)} {v : Fin d → ℝ} (hv : IsLexMin L v) (hKL : K ⊆ L)
    (hvK : v ∈ K) : IsLexMin K v :=
  ⟨hvK, fun x hx => hv.2 x (hKL hx)⟩

/-- A nonempty compact set has a lexicographically smallest point. -/
theorem exists_isLexMin {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ v, IsLexMin K v := by
  induction d with
  | zero =>
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, fun x _ => (congrArg toLex (Subsingleton.elim v x)).le⟩
  | succ d ih =>
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne (continuous_apply (0 : Fin (d + 1))).continuousOn
    have htail : Continuous (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) := by
      unfold Fin.tail
      fun_prop
    have hK' : IsCompact (Fin.tail '' (K ∩ {x : Fin (d + 1) → ℝ | x 0 = w 0})) :=
      (hK.inter_right (isClosed_eq (continuous_apply 0) continuous_const)).image htail
    obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := ih hK' ⟨_, w, ⟨hw, rfl⟩, rfl⟩
    refine ⟨v, hv.1, fun x hx => ?_⟩
    have h0 : v 0 ≤ x 0 := (show v 0 = w 0 from hv.2).trans_le (hmin hx)
    rcases h0.lt_or_eq with h | h
    · exact (toLex_lt_toLex_iff.2 ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩).le
    · rcases (hv' _ ⟨x, ⟨hx, h.symm.trans hv.2⟩, rfl⟩).lt_or_eq with h1 | h1
      · obtain ⟨i, hi, hlt⟩ := toLex_lt_toLex_iff.1 h1
        refine (toLex_lt_toLex_iff.2 ⟨i.succ, fun j hj => ?_, hlt⟩).le
        induction j using Fin.cases with
        | zero => exact h
        | succ j => exact hi j (Fin.succ_lt_succ_iff.1 hj)
      · have h2 : v = x := by
          funext j
          induction j using Fin.cases with
          | zero => exact h
          | succ j => exact congrFun (toLex.injective h1) j
        exact (congrArg toLex h2).le

/-- **A nonempty compact subset of `ℝ^d` has exactly one lexicographically smallest point.** -/
theorem existsUnique_isLexMin {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃! v, IsLexMin K v :=
  let ⟨v, hv⟩ := exists_isLexMin hK hne
  ⟨v, hv, fun _ hw => hw.unique hv⟩

/-- The points that are lexicographically smaller than a given point form a convex set. -/
theorem convex_setOf_toLex_lt (v : Fin d → ℝ) : Convex ℝ {x : Fin d → ℝ | toLex x < toLex v} := by
  have key : ∀ x y : Fin d → ℝ, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ∀ i j : Fin d, i ≤ j →
      (∀ k < i, x k = v k) → x i < v i → (∀ k < j, y k = v k) → y j < v j →
      toLex (a • x + b • y) < toLex v := by
    intro x y a b ha hb hab i j hij hx hxi hy hyj
    refine toLex_lt_toLex_iff.2 ⟨i, fun k hk => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx k hk, hy k (hk.trans_le hij)]
      rw [← add_mul, hab, one_mul]
    · have hyi : y i ≤ v i := by
        rcases hij.lt_or_eq with h | rfl
        · exact (hy i h).le
        · exact hyj.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * x i + b * y i < a * v i + b * v i :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha)
              (mul_le_mul_of_nonneg_left hyi hb.le)
        _ = v i := by rw [← add_mul, hab, one_mul]
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab => ?_
  obtain ⟨i, hi, hi'⟩ := toLex_lt_toLex_iff.1 hx
  obtain ⟨j, hj, hj'⟩ := toLex_lt_toLex_iff.1 hy
  rcases le_total i j with h | h
  · exact key x y a b ha hb hab i j h hi hi' hj hj'
  · rw [add_comm]
    exact key y x b a hb ha (by rwa [add_comm]) j i h hj hj' hi hi'

/-- **The lexicographic minimum of an intersection of convex sets in `ℝ^d` is determined by at most
`d` of the sets**: if `v` is the lexicographically smallest point of `⋂ i ∈ I, F i`, then it is the
lexicographically smallest point of `⋂ i ∈ J, F i` for some `J ⊆ I` with at most `d` elements.
Compactness is only needed for the existence of `v`. -/
theorem IsLexMin.exists_subset_card_le {ι : Type*} {F : ι → Set (Fin d → ℝ)} {I : Finset ι}
    (hF : ∀ i ∈ I, Convex ℝ (F i)) {v : Fin d → ℝ} (hv : IsLexMin (⋂ i ∈ I, F i) v) :
    ∃ J ⊆ I, #J ≤ d ∧ IsLexMin (⋂ i ∈ J, F i) v := by
  classical
  let G : Option ι → Set (Fin d → ℝ) := fun o => o.elim {x | toLex x < toLex v} F
  have hvI := Set.mem_iInter₂.1 hv.1
  -- by Helly's theorem at most `d + 1` of the sets have no common point
  obtain ⟨T, hT, hcard, hempty⟩ : ∃ T ⊆ insertNone I, #T ≤ d + 1 ∧ ¬ (⋂ o ∈ T, G o).Nonempty := by
    by_contra! h
    have hG : ∀ o ∈ insertNone I, Convex ℝ (G o) := by
      rintro (_ | i) hi
      · exact convex_setOf_toLex_lt v
      · exact hF i (by simpa using hi)
    obtain ⟨x, hx⟩ := Convex.helly_theorem' (s := insertNone I) hG fun T hT hc =>
      h T hT (by simpa using hc)
    rw [Set.mem_iInter₂] at hx
    have h1 : toLex x < toLex v := hx none (by simp)
    exact absurd (hv.2 x (Set.mem_iInter₂.2 fun i hi => hx (some i) (by simpa using hi))) h1.not_ge
  have hnone : none ∈ T := by
    by_contra hnone
    refine hempty ⟨v, Set.mem_iInter₂.2 ?_⟩
    rintro (_ | i) hi
    · exact absurd hi hnone
    · exact hvI i (by simpa using hT hi)
  have hJ : eraseNone T ⊆ I := fun i hi => by simpa using hT (mem_eraseNone.1 hi)
  refine ⟨eraseNone T, hJ, ?_, Set.mem_iInter₂.2 fun i hi => hvI i (hJ hi), fun x hx => ?_⟩
  · have h1 := card_eraseNone_of_mem hnone
    omega
  · by_contra hlt
    refine hempty ⟨x, Set.mem_iInter₂.2 ?_⟩
    rintro (_ | i) hi
    · exact not_le.1 hlt
    · exact Set.mem_iInter₂.1 hx i (mem_eraseNone.2 hi)

end TopComb
