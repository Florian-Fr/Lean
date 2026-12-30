module

public import TopComb.ThinBands.Network

/-!
# Sampling between consecutive exceptional levels

A finite ordered family admits regular cuts on both sides of every
member, including outside the two extreme levels. Consecutive closed
slabs contain at most one member of the family.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

variable {n : ℕ} {C S : Set ℝ}

/-- A cut after the first `i` levels. -/
def Separates (x : Fin n ↪o ℝ) (i : ℕ) (r : ℝ) : Prop :=
  ∀ j : Fin n, (j.val < i → x j < r) ∧ (i ≤ j.val → r < x j)

theorem gap (x : Fin n ↪o ℝ) (i : ℕ) : ∃ r, Separates x i r := by
  by_cases h₀ : i = 0
  · obtain ⟨r,hr⟩ := (Set.finite_range x).bddBelow
    exact ⟨r - 1,fun j => ⟨fun h => by omega,
      fun _ => (sub_lt_self _ zero_lt_one).trans_le (hr ⟨j,rfl⟩)⟩⟩
  by_cases hn : n ≤ i
  · obtain ⟨r,hr⟩ := (Set.finite_range x).bddAbove
    exact ⟨r + 1,fun j => ⟨fun _ => (hr ⟨j,rfl⟩).trans_lt (lt_add_one r),
      fun h => by omega⟩⟩
  let a : Fin n := ⟨i-1,by omega⟩
  let b : Fin n := ⟨i,by omega⟩
  obtain ⟨r,hr,hs⟩ := exists_between (x.strictMono (show a < b by
    change i-1 < i
    omega))
  refine ⟨r,fun j => ⟨fun hj => ?_,fun hj => ?_⟩⟩
  · exact (x.monotone (show j ≤ a by change j.val ≤ i-1; omega)).trans_lt hr
  exact hs.trans_le (x.monotone (show b ≤ j from hj))

/-- Exceptional levels and the interspersed regular values. -/
structure Sampling (C : Set ℝ) (n : ℕ) where
  /-- Ordered exceptional heights. -/
  levels : Fin n ↪o ℝ
  exhaust : range levels = C
  /-- Regular cuts. -/
  s : ℕ → ℝ
  mono : StrictMono s
  gap : ∀ i, i ≤ n → Separates levels i (s i)

theorem samples (hC : C.Finite) : ∃ n, Nonempty (Sampling C n) := by
  let n := hC.toFinset.card
  let x : Fin n ↪o ℝ := hC.toFinset.orderEmbOfFin rfl
  have hx : range x = C := (Finset.range_orderEmbOfFin _ _).trans hC.coe_toFinset
  choose r hr using gap x
  let s (i : ℕ) := r (min i n) + ((i-n : ℕ) : ℝ)
  have hs (i) (hi : i ≤ n) : Separates x i (s i) := by
    simpa [s,min_eq_left hi,Nat.sub_eq_zero_of_le hi] using hr i
  refine ⟨n,⟨⟨x,hx,s,strictMono_nat_of_lt_succ ?_,hs⟩⟩⟩
  intro i
  by_cases hi : i < n
  · let j : Fin n := ⟨i,hi⟩
    exact ((hs i hi.le j).2 le_rfl).trans ((hs (i+1) hi j).1 (Nat.lt_succ_self i))
  simp only [s,min_eq_right (show n ≤ i by omega),min_eq_right (show n ≤ i+1 by omega),
    add_lt_add_iff_left,Nat.cast_lt]
  omega

namespace Sampling

variable (D : Sampling C n)

theorem regular (i : ℕ) (hi : i ≤ n) : D.s i ∉ C := by
  intro hx
  obtain ⟨j,h⟩ := D.exhaust.symm.subset hx
  rcases lt_or_ge j.val i with h₁ | h₂
  · exact ((D.gap i hi j).1 h₁).ne h
  exact ((D.gap i hi j).2 h₂).ne h.symm

theorem before {x : ℝ} (hx : x ∈ C) : D.s 0 < x := by
  rw [← D.exhaust] at hx
  obtain ⟨i,rfl⟩ := hx
  exact (D.gap 0 (Nat.zero_le n) i).2 (Nat.zero_le _)

theorem after {x : ℝ} (hx : x ∈ C) : x < D.s n := by
  rw [← D.exhaust] at hx
  obtain ⟨i,rfl⟩ := hx
  exact (D.gap n le_rfl i).1 i.isLt

theorem bracket (i : Fin n) :
    D.s i.val < D.levels i ∧ D.levels i < D.s (i.val+1) :=
  ⟨(D.gap _ i.isLt.le i).2 le_rfl,(D.gap _ i.isLt i).1 (Nat.lt_succ_self _)⟩

theorem one (i : ℕ) (hi : i < n) :
    (C ∩ Icc (D.s i) (D.s (i+1))).Subsingleton := by
  have he (u : ℝ) (hu : u ∈ C ∩ Icc (D.s i) (D.s (i+1))) :
      u = D.levels ⟨i,hi⟩ := by
    obtain ⟨hC,hu⟩ := hu
    rw [← D.exhaust] at hC
    obtain ⟨j,rfl⟩ := hC
    have hl : i ≤ j.val := le_of_not_gt fun h => ((D.gap i hi.le j).1 h).not_ge hu.1
    have hr : j.val < i+1 := lt_of_not_ge fun h => ((D.gap (i+1) hi j).2 h).not_ge hu.2
    exact congrArg D.levels (Fin.ext (by change j.val = i; omega))
  exact fun _ hy _ hz => (he _ hy).trans (he _ hz).symm

end Sampling

theorem strict_sweep (hS : S.Finite) (lo hi : ℝ) :
    ∃ n : ℕ, ∃ s : ℕ → ℝ, StrictMono s ∧ s 0 < lo ∧ hi < s n ∧
      (∀ i, i ≤ n → s i ∉ S) ∧
      ∀ i < n, (S ∩ Icc (s i) (s (i+1))).Subsingleton := by
  obtain ⟨n,⟨D⟩⟩ := samples ((hS.insert hi).insert lo)
  refine ⟨n,D.s,D.mono,D.before (.inl rfl),D.after (.inr (.inl rfl)),
    fun i hi h => D.regular i hi (.inr (.inr h)),?_⟩
  intro i hi x hx y hy
  exact D.one i hi ⟨.inr (.inr hx.1),hx.2⟩ ⟨.inr (.inr hy.1),hy.2⟩

end TopComb.ThinBands
