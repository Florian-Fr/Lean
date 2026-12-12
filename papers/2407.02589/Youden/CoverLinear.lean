module

public import Youden.CoverRestriction
public import Youden.CoverSplit

@[expose] public section

/-! # Cover's formula for ordered linear separations -/

noncomputable section

namespace Youden.Cover

open Module Finset

private def regionNumber : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, d => 2 * ∑ i ∈ range d, n.choose i

/-- Summing Pascal's identity gives the deletion/restriction recurrence. -/
private theorem regionNumber_succ (n d : ℕ) :
    regionNumber (n+1) (d+1) = regionNumber n (d+1) + regionNumber n d := by
  cases n with
  | zero =>
    simp [regionNumber, sum_range_succ']
  | succ n =>
    change 2*(∑ i ∈ range (d+1), (n+1).choose i) =
      2*(∑ i ∈ range (d+1), n.choose i) + 2*∑ i ∈ range d, n.choose i
    rw [sum_range_succ' (fun i => (n+1).choose i), sum_range_succ' (fun i => n.choose i)]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib, Nat.succ_eq_add_one]
    omega

private theorem card_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Fin 0 → Module.Dual ℝ E) : (strictSeparations f).card = 1 := by
  have eq : strictSeparations f = {∅} := by
    ext A
    have a : A=∅ := Subsingleton.elim _ _
    rw [a,mem_strictSeparations]
    exact ⟨fun _ => mem_singleton_self _, fun _ => ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  rw [eq,card_singleton]

private theorem empty_of_rank_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : Fin (n+1) → Module.Dual ℝ E) (hd : finrank ℝ E=0) : strictSeparations f=∅ := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hd
  apply eq_empty_of_forall_notMem
  intro A h
  obtain ⟨v,p,m⟩ := mem_strictSeparations.mp h
  have zero : v=0 := Subsingleton.elim _ _
  by_cases hi : (0 : Fin (n+1)) ∈ A
  · simpa [zero] using p 0 hi
  · simpa [zero] using m 0 hi

private theorem card_eq_regionNumber {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {f : Fin n → Module.Dual ℝ E} (h : GeneralPosition f) :
    (strictSeparations f).card = regionNumber n (finrank ℝ E) := by
  induction n generalizing E with
  | zero => exact card_zero f
  | succ n ih =>
    by_cases hd : finrank ℝ E=0
    · simp [empty_of_rank_zero f hd,hd,regionNumber]
    · have pos := Nat.pos_of_ne_zero hd
      have nz := h.last_ne_zero pos
      rw [card_strictSeparations_succ f nz, ih h.initial, ih (h.restrict pos),
        ← finrank_hyperplane nz, regionNumber_succ]

/-- **Cover–Eckhoff, ordered linear separations.** For a nonempty family in
linear general position, the number of strictly realizable sign patterns is
twice the sum of the first d binomial coefficients in row n−1. This includes
the zero-dimensional case. Empty and full positive sides count whenever
realizable. -/
theorem count_strictSeparations {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {f : Fin n → Module.Dual ℝ E} (hn : 0<n) (h : GeneralPosition f) :
    (strictSeparations f).card = 2 * ∑ i ∈ range (finrank ℝ E), (n-1).choose i := by
  cases n with
  | zero => omega
  | succ n => exact card_eq_regionNumber h

end Youden.Cover
