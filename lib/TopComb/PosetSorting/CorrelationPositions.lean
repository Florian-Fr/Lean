module

public import TopComb.PosetSorting.CorrelationInsertion
public import Mathlib.Data.Fintype.Sum
import TopComb.PosetSorting.CorrelationUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlations of positions in a uniform linear extension

For two subsets `A`, `B` of a finite poset, adjoin two minimal elements, one below each subset.
The slots for inserting these two elements into a linear extension are counted by the first
positions of points of `A` and of `B`. The upper bound on the correlation of two deletions then
gives a bound on these first positions. Taking singleton subsets gives the bound for two points.

## References

* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*, Theorems 1.2 and 1.8.
-/

@[expose] public section

open Finset

namespace TopComb.PosetSorting

universe u

variable {X : Type u} {Y : Type*} [Fintype X] [Fintype Y]

/-- The expectation of a natural-number statistic under the uniform distribution on the
linear extensions of `r`. -/
noncomputable def extensionMean (r : X → X → Prop) (F : (X → X → Prop) → ℕ) : ℝ :=
  ((∑ s ∈ linearExtensions r, F s : ℕ) : ℝ) / #(linearExtensions r)

namespace Insertion

private theorem first_pos (s : X → X → Prop) [IsLinearOrder _ s] (U : X → Prop) :
    0 < first s U :=
  lt_first.2 ⟨Nat.zero_le _, fun a _ => (mem_Icc.1 (position_mem_Icc (s := s) a)).1⟩

private theorem first_union [DecidableEq X] (s : X → X → Prop) (A B : Finset X) :
    first s (· ∈ A ∪ B) = min (first s (· ∈ A)) (first s (· ∈ B)) := by
  apply eq_of_forall_lt_iff
  intro d
  simp only [lt_min_iff, lt_first, mem_union]
  exact ⟨fun ⟨h, h'⟩ => ⟨⟨h, fun a ha => h' a (.inl ha)⟩, h, fun b hb => h' b (.inr hb)⟩,
    fun ⟨⟨h, ha⟩, _, hb⟩ => ⟨h, fun a h' => h'.elim (ha a) (hb a)⟩⟩

private theorem first_singleton (s : X → X → Prop) [IsLinearOrder _ s] (x : X) :
    first s (· ∈ ({x} : Finset X)) = position s x := by
  apply eq_of_forall_lt_iff
  intro d
  simp only [lt_first, mem_singleton, forall_eq]
  exact and_iff_right_of_imp fun h => h.le.trans (mem_Icc.1 (position_mem_Icc x)).2

private def transport (e : X ≃ Y) (t : Y → Y → Prop) : X → X → Prop :=
  fun a b => t (e a) (e b)

private theorem position_transport (e : X ≃ Y) (t : Y → Y → Prop) (a : X) :
    position (transport e t) a = position t (e a) := by
  classical
  unfold position
  refine card_bij (fun b _ => e b) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro b hb
    rw [mem_filter_univ] at hb ⊢
    exact hb
  · intro c hc
    obtain ⟨b, rfl⟩ := e.surjective c
    refine ⟨b, ?_, rfl⟩
    rw [mem_filter_univ] at hc ⊢
    exact hc

private theorem sum_transport (e : X ≃ Y) {r : X → X → Prop} {q : Y → Y → Prop}
    (he : ∀ a b, r a b ↔ q (e a) (e b)) (F : (X → X → Prop) → ℕ) :
    ∑ t ∈ linearExtensions q, F (transport e t) = ∑ s ∈ linearExtensions r, F s := by
  refine sum_bij (fun t _ => transport e t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨htlin, ht⟩ := mem_linearExtensions.1 ht
    exact mem_linearExtensions.2 ⟨e.injective.isLinearOrder_onFun t,
      fun a b h => ht _ _ ((he a b).1 h)⟩
  · intro t _ u _ h
    funext a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact congrFun (congrFun h a) b
  · intro s hs
    obtain ⟨hslin, hs⟩ := mem_linearExtensions.1 hs
    refine ⟨transport e.symm s, mem_linearExtensions.2
      ⟨e.symm.injective.isLinearOrder_onFun s, fun a b h => ?_⟩, ?_⟩
    · exact hs _ _ ((he _ _).2 (by simpa using h))
    · ext
      simp [transport]

/-- Adjoin two distinct minimal points below the upward closures of the two subsets. -/
private def augmented (r : X → X → Prop) (U : Bool → Finset X) :
    X ⊕ Bool → X ⊕ Bool → Prop
  | .inl a, .inl b => r a b
  | .inr i, .inl b => ∃ a ∈ U i, r a b
  | .inl _, .inr _ => False
  | .inr i, .inr j => i = j

omit [Fintype X] in
private instance (r : X → X → Prop) [IsPartialOrder X r] (U : Bool → Finset X) :
    IsPartialOrder (X ⊕ Bool) (augmented r U) where
  refl := by
    rintro (a | i)
    · exact refl_of r a
    · exact Eq.refl i
  trans := by
    rintro (a | i) (b | j) (c | k) hab hbc <;> simp only [augmented] at *
    · exact trans_of r hab hbc
    · obtain ⟨a, ha, hab⟩ := hab
      exact ⟨a, ha, trans_of r hab hbc⟩
    · exact hab.symm ▸ hbc
    · exact hab.trans hbc
  antisymm := by
    rintro (a | i) (b | j) hab hba <;> simp only [augmented] at *
    · exact congrArg Sum.inl (antisymm_of r hab hba)
    · exact congrArg Sum.inr hab

omit [Fintype X] in
private theorem minimal (r : X → X → Prop) (U : Bool → Finset X) (i : Bool) :
    ∀ z, augmented r U z (.inr i) → z = .inr i := by
  rintro (a | j) h
  · exact False.elim h
  · exact congrArg Sum.inr h

variable [DecidableEq X]

private def base (X : Type u) [DecidableEq X] :
    X ≃ {z : X ⊕ Bool // z ∉ ({Sum.inr false, Sum.inr true} : Finset (X ⊕ Bool))} where
  toFun a := ⟨.inl a, by simp⟩
  invFun
    | ⟨.inl a, _⟩ => a
    | ⟨.inr i, h⟩ => False.elim (by cases i <;> simp at h)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a | i, h⟩
    · rfl
    · cases i <;> simp at h

private theorem limit_eq (r : X → X → Prop) [IsPartialOrder X r]
    (U : Bool → Finset X) (i : Bool)
    {t} (ht : t ∈ linearExtensions
      (deleteSet (augmented r U) {Sum.inr false, Sum.inr true})) :
    insertionLimit (augmented r U) (.inr i) t = first (transport (base X) t) (· ∈ U i) := by
  obtain ⟨htlin, ht⟩ := mem_linearExtensions.1 ht
  apply eq_of_forall_lt_iff
  intro d
  rw [insertionLimit, lt_first, lt_first, Fintype.card_congr (base X)]
  refine and_congr_right fun _ => ⟨fun h a ha => ?_, fun h b hb => ?_⟩
  · rw [position_transport]
    exact h (base X a) ⟨a, ha, refl_of r _⟩
  · obtain ⟨b, rfl⟩ := (base X).surjective b
    change ∃ a ∈ U i, r a b at hb
    obtain ⟨a, ha, hab⟩ := hb
    have h' := h a ha
    rw [position_transport] at h'
    by_cases he : base X a = base X b
    · exact he ▸ h'
    exact h'.trans_le (Nat.le_of_succ_le (position_add_one_le (ht _ _ hab) he))

private theorem sum_limits (r : X → X → Prop) [IsPartialOrder X r]
    (U : Bool → Finset X) (F : ℕ → ℕ → ℕ) :
    ∑ t ∈ linearExtensions (deleteSet (augmented r U) {Sum.inr false, Sum.inr true}),
        F (insertionLimit (augmented r U) (.inr false) t)
          (insertionLimit (augmented r U) (.inr true) t) =
      ∑ s ∈ linearExtensions r, F (first s (· ∈ U false)) (first s (· ∈ U true)) := by
  refine Eq.trans ?_ (sum_transport (base X)
    (q := deleteSet (augmented r U) {Sum.inr false, Sum.inr true}) (r := r)
    (fun _ _ => Iff.rfl) (fun s => F (first s (· ∈ U false)) (first s (· ∈ U true))))
  refine sum_congr rfl fun t ht => ?_
  rw [limit_eq r U false ht, limit_eq r U true ht]

private theorem sum_bound [Nonempty X] (r : X → X → Prop) [IsPartialOrder X r]
    (U : Bool → Finset X) :
    (∑ s ∈ linearExtensions r, (first s (· ∈ U false) * first s (· ∈ U true) +
      min (first s (· ∈ U false)) (first s (· ∈ U true)))) * #(linearExtensions r) ≤
    2 * (∑ s ∈ linearExtensions r, first s (· ∈ U false)) *
      (∑ s ∈ linearExtensions r, first s (· ∈ U true)) := by
  have hn : 2 < Fintype.card (X ⊕ Bool) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    have := Fintype.card_pos (α := X)
    omega
  have hxy : (Sum.inr false : X ⊕ Bool) ≠ .inr true := by simp
  have h := correlation_upper (augmented r U) hn (minimal r U false) (minimal r U true) hxy
  obtain ⟨hx, hy, hxy'⟩ := card_linearExtensions_insertion (augmented r U)
    (.inr false) (.inr true) hxy (minimal r U false) (minimal r U true)
  have he : deletedCount (augmented r U) {Sum.inr false, Sum.inr true} = #(linearExtensions r) := by
    unfold deletedCount
    symm
    exact card_linearExtensions_congr (base X) (fun _ _ => Iff.rfl)
  rw [he, hx, hy, hxy', sum_limits r U (fun i _ => i), sum_limits r U (fun _ j => j),
    sum_limits r U (fun i j => i * j + min i j)] at h
  rwa [mul_right_comm 2] at h

end Insertion

open Insertion

private theorem normalize {p q i j n : ℕ} (hn : 0 < n) (hi : 0 < i) (hj : 0 < j)
    (h : (p + q) * n ≤ 2 * i * j) :
    ((p : ℝ) / n + (q : ℝ) / n) / (((i : ℝ) / n) * ((j : ℝ) / n)) ≤ 2 := by
  have hc : ((p : ℝ) + q) * n ≤ 2 * i * j := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity), ← add_div, div_mul_div_comm, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (((p : ℝ) + q) * n) * n := by ring
    _ ≤ (2 * (i : ℝ) * j) * n := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private theorem first_sum_pos (r : X → X → Prop) [IsPartialOrder X r] (A : Finset X) :
    0 < ∑ s ∈ linearExtensions r, first s (· ∈ A) := by
  refine sum_pos (fun s hs => ?_) (linearExtensions_nonempty r)
  have := (mem_linearExtensions.1 hs).1
  exact first_pos s _

/-- Chan and Pak, Theorem 1.8. The bound also holds for empty subsets, with the first
position of an empty subset taken to be one past the end. -/
theorem correlation_first [DecidableEq X] [Nonempty X] (r : X → X → Prop) [IsPartialOrder X r]
    (A B : Finset X) :
    (extensionMean r (fun s => first s (· ∈ A) * first s (· ∈ B)) +
      extensionMean r (fun s => first s (· ∈ A ∪ B))) /
      (extensionMean r (fun s => first s (· ∈ A)) * extensionMean r (fun s => first s (· ∈ B))) ≤
      2 := by
  unfold extensionMean
  apply normalize (card_linearExtensions_pos r) (first_sum_pos r A) (first_sum_pos r B)
  simpa only [first_union, sum_add_distrib, Bool.false_eq_true, ↓reduceIte]
    using sum_bound r (fun i => if i then B else A)

private theorem mean_singleton (r : X → X → Prop) (x : X) :
    extensionMean r (fun s => first s (· ∈ ({x} : Finset X))) = height r x := by
  unfold extensionMean height
  rw [Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have := (mem_linearExtensions.1 hs).1
  rw [first_singleton]

/-- Chan and Pak, Theorem 1.2. The two marked elements are allowed to coincide. -/
theorem correlation_positions (r : X → X → Prop) [IsPartialOrder X r] (x y : X) :
    (extensionMean r (fun s => position s x * position s y) +
      extensionMean r (fun s => min (position s x) (position s y))) /
      (height r x * height r y) ≤ 2 := by
  classical
  have : Nonempty X := ⟨x⟩
  have h := correlation_first r {x} {y}
  rw [mean_singleton, mean_singleton] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  · unfold extensionMean
    congr 2
    refine sum_congr rfl fun s hs => ?_
    have := (mem_linearExtensions.1 hs).1
    simp only [first_singleton]
  · unfold extensionMean
    congr 2
    refine sum_congr rfl fun s hs => ?_
    have := (mem_linearExtensions.1 hs).1
    simp only [first_union, first_singleton]

end TopComb.PosetSorting
