module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Tactic.Linarith

/-!
# The cyclic order of finitely many directions

Finitely many directions in the plane are given by angles `θ i`. An angle of the direction `i` is a
real number that differs from `θ i` by a multiple of `2π`. The next direction `next θ i` in the
counterclockwise cyclic order is the one that has the smallest angle `nextAngle θ i` larger than
`θ i`.

* `TopComb.SphereGraphs.next_injective`: the map `next` is a permutation of different directions.
* `TopComb.SphereGraphs.exists_Icc_iff_of_card_lt`: if the directions are two-coloured, and fewer
  than four directions have a colour different from the colour of the next direction, then the
  directions of the first colour are those with an angle in some interval `[α, β]`.
-/

@[expose] public section

open Set Real

namespace TopComb.SphereGraphs

variable {ι : Type*}

/-- The real number `φ` is an angle of the direction `i`. -/
def IsAngle (θ : ι → ℝ) (i : ι) (φ : ℝ) : Prop := ∃ k : ℤ, φ = θ i + k * (2 * π)

theorem isAngle_self (θ : ι → ℝ) (i : ι) : IsAngle θ i (θ i) := ⟨0, by simp⟩

theorem IsAngle.add {θ : ι → ℝ} {i : ι} {φ : ℝ} (h : IsAngle θ i φ) (m : ℤ) :
    IsAngle θ i (φ + m * (2 * π)) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + m, by push_cast; ring⟩

/-- An angle in `[α, α + 2π)` is the representative of its direction in this interval. -/
theorem IsAngle.eq_toIcoMod {θ : ι → ℝ} {i : ι} {φ α : ℝ} (h : IsAngle θ i φ)
    (hφ : φ ∈ Ico α (α + 2 * π)) : toIcoMod two_pi_pos α (θ i) = φ := by
  obtain ⟨k, rfl⟩ := h
  exact (toIcoMod_eq_iff two_pi_pos).2 ⟨hφ, -k, by simp⟩

theorem isAngle_toIcoMod (θ : ι → ℝ) (i : ι) (α : ℝ) :
    IsAngle θ i (toIcoMod two_pi_pos α (θ i)) :=
  ⟨-toIcoDiv two_pi_pos α (θ i), by simp [toIcoMod, sub_eq_add_neg]⟩

variable [Finite ι]

theorem exists_next (θ : ι → ℝ) (i : ι) : ∃ j ψ, IsAngle θ j ψ ∧ θ i < ψ ∧
    ∀ l φ, IsAngle θ l φ → θ i < φ → ψ ≤ φ := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min fun j => toIocMod two_pi_pos (θ i) (θ j)
  refine ⟨j, toIocMod two_pi_pos (θ i) (θ j), ⟨-toIocDiv two_pi_pos (θ i) (θ j), by
    simp [toIocMod, sub_eq_add_neg]⟩, (toIocMod_mem_Ioc two_pi_pos _ _).1, ?_⟩
  rintro l _ ⟨k, rfl⟩ hφ
  refine (hj l).trans ?_
  have h1 := toIocMod_mem_Ioc two_pi_pos (θ i) (θ l)
  have h2 : toIocMod two_pi_pos (θ i) (θ l) =
      θ l - toIocDiv two_pi_pos (θ i) (θ l) * (2 * π) := by
    rw [← zsmul_eq_mul, self_sub_toIocDiv_zsmul]
  set m := toIocDiv two_pi_pos (θ i) (θ l)
  have h3 : -m ≤ k := by
    by_contra! h
    have h4 : (k : ℝ) + 1 ≤ -m := by exact_mod_cast h
    nlinarith [h1.2, two_pi_pos]
  have h4 : -(m : ℝ) ≤ k := by exact_mod_cast h3
  rw [h2]
  nlinarith [two_pi_pos]

/-- The next direction in the counterclockwise cyclic order. -/
noncomputable def next (θ : ι → ℝ) (i : ι) : ι := (exists_next θ i).choose

/-- The first angle after `θ i` of one of the directions. -/
noncomputable def nextAngle (θ : ι → ℝ) (i : ι) : ℝ := (exists_next θ i).choose_spec.choose

theorem isAngle_nextAngle (θ : ι → ℝ) (i : ι) : IsAngle θ (next θ i) (nextAngle θ i) :=
  (exists_next θ i).choose_spec.choose_spec.1

theorem lt_nextAngle (θ : ι → ℝ) (i : ι) : θ i < nextAngle θ i :=
  (exists_next θ i).choose_spec.choose_spec.2.1

theorem nextAngle_le {θ : ι → ℝ} {i l : ι} {φ : ℝ} (h : IsAngle θ l φ) (hφ : θ i < φ) :
    nextAngle θ i ≤ φ :=
  (exists_next θ i).choose_spec.choose_spec.2.2 l φ h hφ

theorem next_injective {θ : ι → ℝ} (hθ : ∀ i j, IsAngle θ i (θ j) → i = j) :
    Function.Injective (next θ) := by
  intro i j h
  obtain ⟨k, hk⟩ := isAngle_nextAngle θ i
  obtain ⟨m, hm⟩ := isAngle_nextAngle θ j
  rw [← h] at hm
  have h1 : θ j + (k - m : ℤ) * (2 * π) ≤ θ i := by
    by_contra! h2
    have := nextAngle_le ((isAngle_self θ j).add _) h2
    have := lt_nextAngle θ j
    push_cast at *
    linarith
  have h2 : θ i + (m - k : ℤ) * (2 * π) ≤ θ j := by
    by_contra! h2
    have := nextAngle_le ((isAngle_self θ i).add _) h2
    have := lt_nextAngle θ i
    push_cast at *
    linarith
  refine hθ i j ⟨m - k, ?_⟩
  push_cast at *
  linarith

/-- If all changes from the second to the first colour lead to the same direction `a`, then the
directions of the first colour are those with an angle in some interval. -/
theorem exists_Icc_iff {θ : ι → ℝ} (hθ : ∀ i j, IsAngle θ i (θ j) → i = j) (c : ι → Bool) {a : ι}
    (ha : c a = true) (h : ∀ i, c i = false → c (next θ i) = true → next θ i = a) :
    ∃ α β, ∀ i, c i = true ↔ ∃ φ ∈ Icc α β, IsAngle θ i φ := by
  let f : ι → ℝ := fun i => toIcoMod two_pi_pos (θ a) (θ i)
  have hf : ∀ i, f i ∈ Ico (θ a) (θ a + 2 * π) := fun i => toIcoMod_mem_Ico two_pi_pos _ _
  have hfa : ∀ i, IsAngle θ i (f i) := fun i => isAngle_toIcoMod θ i _
  have hfinj : Function.Injective f := fun i j hij => by
    obtain ⟨k, hk⟩ := hfa i
    obtain ⟨m, hm⟩ := hfa j
    refine hθ i j ⟨k - m, ?_⟩
    push_cast
    linarith
  -- the next direction has the next representative
  have hnext : ∀ i j, f i < f j → f i < f (next θ i) ∧ f (next θ i) ≤ f j := by
    intro i j hij
    obtain ⟨k, hk⟩ := hfa i
    have h1 := (hfa j).add (-k)
    have h2 : nextAngle θ i ≤ f j + (-k : ℤ) * (2 * π) :=
      nextAngle_le h1 (by push_cast; linarith)
    have h3 := (isAngle_nextAngle θ i).add k
    have h4 := lt_nextAngle θ i
    push_cast at h2
    have h5 : f (next θ i) = nextAngle θ i + k * (2 * π) :=
      h3.eq_toIcoMod ⟨by linarith [(hf i).1], by linarith [(hf j).2]⟩
    exact ⟨by linarith, by linarith⟩
  have key : ∀ i j, c i = false → c j = true → f j < f i := by
    intro i j hi hj
    by_contra! hle
    have hlt : f i < f j := hle.lt_of_ne fun h => by simp [hfinj h, hj] at hi
    obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := (toFinite {i | c i = false ∧ f i < f j}).exists_maximalFor f _
      ⟨i, hi, hlt⟩
    obtain ⟨h1, h2⟩ := hnext m j hm2
    have h3 : c (next θ m) = true := by
      by_contra h4
      rw [Bool.not_eq_true] at h4
      have h5 : f (next θ m) < f j := h2.lt_of_ne fun h => by simp [hfinj h, hj] at h4
      exact (hm3 ⟨h4, h5⟩ h1.le).not_gt h1
    have h4 := h m hm1 h3
    rw [h4] at h1
    have h5 : f a = θ a := (isAngle_self θ a).eq_toIcoMod ⟨le_rfl, by linarith [two_pi_pos]⟩
    linarith [(hf m).1]
  obtain ⟨b, hb1, hb2⟩ := (toFinite {i | c i = true}).exists_maximalFor f _ ⟨a, ha⟩
  refine ⟨θ a, f b, fun i => ⟨fun hi => ⟨f i, ⟨(hf i).1, ?_⟩, hfa i⟩, ?_⟩⟩
  · exact (le_total (f b) (f i)).elim (fun h => hb2 hi h) id
  · rintro ⟨φ, hφ, hi⟩
    have h1 : f i = φ := hi.eq_toIcoMod ⟨hφ.1, hφ.2.trans_lt (hf b).2⟩
    by_contra h2
    rw [Bool.not_eq_true] at h2
    have := key i b h2 hb1
    linarith [hφ.2]

open Finset in
/-- **Fewer than four colour changes.** If fewer than four of the directions have a colour different
from the colour of the next direction, and the first colour occurs, then the directions of the first
colour are those with an angle in some interval. -/
theorem exists_Icc_iff_of_card_lt [Fintype ι] {θ : ι → ℝ}
    (hθ : ∀ i j, IsAngle θ i (θ j) → i = j) (c : ι → Bool)
    (h : #{i | c i ≠ c (next θ i)} < 4) (hc : ∃ i, c i = true) :
    ∃ α β, ∀ i, c i = true ↔ ∃ φ ∈ Set.Icc α β, IsAngle θ i φ := by
  classical
  have h1 : #{i | c i = true} = #{i | c (next θ i) = true} := by
    refine (card_bij (fun i _ => next θ i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => next_injective hθ h) fun j hj => ?_).symm
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 (next_injective hθ)) j
    exact ⟨i, by simpa using hj, rfl⟩
  have h2 := card_filter_add_card_filter_not (s := {i | c i = true})
    fun i => c (next θ i) = true
  have h3 := card_filter_add_card_filter_not (s := {i | c (next θ i) = true})
    fun i => c i = true
  have h4 := card_filter_add_card_filter_not (s := {i | c i ≠ c (next θ i)})
    fun i => c i = true
  simp only [filter_filter] at h2 h3 h4
  have h5 : #{i | c (next θ i) = true ∧ c i = true} = #{i | c i = true ∧ c (next θ i) = true} :=
    congrArg card (filter_congr fun i _ => and_comm)
  have h6 : #{i | c i ≠ c (next θ i) ∧ c i = true} = #{i | c i = true ∧ ¬c (next θ i) = true} :=
    congrArg card (filter_congr fun i _ => by cases c i <;> cases c (next θ i) <;> simp)
  have h7 : #{i | c i ≠ c (next θ i) ∧ ¬c i = true} =
      #{i | c (next θ i) = true ∧ ¬c i = true} :=
    congrArg card (filter_congr fun i _ => by cases c i <;> cases c (next θ i) <;> simp)
  have h8 : #{i | c (next θ i) = true ∧ ¬c i = true} ≤ 1 := by omega
  by_cases h9 : ∃ i, c i = false ∧ c (next θ i) = true
  · obtain ⟨i, hi, hi'⟩ := h9
    refine exists_Icc_iff hθ c hi' fun j hj hj' => ?_
    rw [card_le_one.1 h8 j (by simp [hj, hj']) i (by simp [hi, hi'])]
  · obtain ⟨a, ha⟩ := hc
    exact exists_Icc_iff hθ c ha fun j hj hj' => absurd ⟨j, hj, hj'⟩ h9

end TopComb.SphereGraphs
