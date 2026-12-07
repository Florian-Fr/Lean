module

public import TopologicalFLM.Index
public import TopologicalFLM.Potential

@[expose] public section

/-!
# The analytic proposition and the exact constant

`SimplexEstimate` is a proposition, not an axiom. The cell reduction takes
a proof of it as an explicit argument. All of its finite matrix hypotheses
are collected in `PairedMatrix`.
-/

noncomputable section
open Finset Set
namespace TopologicalFLM

def temperature (n : ℕ) (ρ : ℝ) := ρ / (2 * Real.log n)
def targetDim (m n : ℕ) (ρ : ℝ) := ⌊4 * Real.log n * Real.log m / ρ^2⌋₊

theorem temperature_pos {n : ℕ} {ρ : ℝ} (hn : 1 < n) (hρ : 0 < ρ) :
    0 < temperature n ρ :=
  div_pos hρ (mul_pos zero_lt_two (Real.log_pos (by exact_mod_cast hn)))

theorem le_targetDim {m n d : ℕ} {ρ : ℝ} (hm : 1 < m) (hn : 1 < n) (hρ : 0 < ρ)
    (h : temperature n ρ * temperature m ρ * (d : ℝ) ≤ 1) : d ≤ targetDim m n ρ := by
  have hlogm := Real.log_pos (x := (m : ℝ)) (by exact_mod_cast hm)
  have hlogn := Real.log_pos (x := (n : ℝ)) (by exact_mod_cast hn)
  have he : temperature n ρ * temperature m ρ = ρ^2 / (4 * Real.log n * Real.log m) := by
    unfold temperature
    ring
  rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, mul_comm (ρ^2)] at h
  exact Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos hρ)).mpr h)

structure PairedMatrix (I J : Type*) where
  B : I → J → ℝ
  r : Equiv.Perm I
  s : Equiv.Perm J
  rr : Function.Involutive r
  ss : Function.Involutive s
  neg_row : ∀ i j, B (r i) j = -B i j
  neg_col : ∀ i j, B i (s j) = -B i j
  bound : ∀ i j, |B i j| ≤ 1

variable {I J : Type*} [Fintype I] [Fintype J]
/-- The closed probability simplex as a subset of the coordinate space. -/
def simplex (K : Type*) [Fintype K] : Set (K → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

theorem coord_le_one {p : J → ℝ} (h : p ∈ simplex J) (j : J) : p j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => h.1 k) (Finset.mem_univ j)).trans_eq h.2

theorem closed_simplex (K : Type*) [Fintype K] : IsClosed (simplex K) := by
  have he : simplex K = Set.Ici 0 ∩ {p | ∑ j, p j = 1} := rfl
  rw [he]
  exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)

theorem compact_simplex (K : Type*) [Fintype K] : IsCompact (simplex K) :=
  (isCompact_Icc (a := (0 : K → ℝ)) (b := 1)).of_isClosed_subset (closed_simplex K)
    (fun _ hp => ⟨hp.1, coord_le_one hp⟩)

namespace PairedMatrix
variable (A : PairedMatrix I J)

def region (ρ : ℝ) : Set (J → ℝ) :=
  {p | p ∈ simplex J ∧ ∃ i, ρ ≤ row A.B p i}

omit [Fintype I] in
theorem row_swap (p : J → ℝ) (i : I) :
    row A.B (p ∘ A.s) i = -row A.B p i := by
  unfold row
  rw [← Equiv.sum_comp A.s (fun j => A.B i j * (p ∘ A.s) j)]
  simp only [Function.comp_apply, A.ss _, A.neg_col, neg_mul, sum_neg_distrib]

omit [Fintype I] in
theorem row_neg (p : J → ℝ) (i : I) :
    row A.B p (A.r i) = -row A.B p i := by simp [row, A.neg_row]

omit [Fintype I] in
theorem row_fixed {p : J → ℝ} (h : p ∘ A.s = p) (i : I) : row A.B p i = 0 := by
  have he := A.row_swap p i
  rw [h] at he
  linarith

omit [Fintype I] in
theorem mem_region_swap {ρ : ℝ} {p : J → ℝ} (hp : p ∈ A.region ρ) :
    p ∘ A.s ∈ A.region ρ := by
  obtain ⟨⟨hp, hs⟩, i, hi⟩ := hp
  exact ⟨⟨fun j => hp (A.s j), (Equiv.sum_comp A.s p).trans hs⟩, A.r i, by
    simpa only [A.row_swap, A.row_neg, neg_neg] using hi⟩

def swap (ρ : ℝ) : A.region ρ → A.region ρ := fun p => ⟨p.val ∘ A.s, A.mem_region_swap p.property⟩

theorem compact_region (ρ : ℝ) : IsCompact (A.region ρ) := by
  have hc (i : I) : Continuous (fun p => row A.B p i) := by unfold row; fun_prop
  have he : A.region ρ = simplex J ∩ ⋃ i, {p | ρ ≤ row A.B p i} := by
    ext p
    simp [region]
  rw [he]
  exact (compact_simplex J).inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_le continuous_const (hc i))

/-- The Morse index bound with exactly the target dimension in the simplex theorem. -/
theorem morseIndex_le_target [Nontrivial I] [Nontrivial J] {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : J → ℝ) (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L) (x : E)
    (hp : ∀ j, 0 < (c + L x) j) (hs : ∑ j, (c + L x) j = 1)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) (hR' : ∀ v, 0 ≤ TauCeti.hessianQuadraticForm R x v) :
    TauCeti.morseIndex (fun y => negPotential A.B (temperature (Fintype.card J) ρ)
      (temperature (Fintype.card I) ρ) η (c + L y) + R y) x ≤
        targetDim (Fintype.card I) (Fintype.card J) ρ :=
  le_targetDim Fintype.one_lt_card Fintype.one_lt_card hρ <|
    morseIndex_negPotential _ A.bound _ _ _ (temperature_pos Fintype.one_lt_card hρ) hη
      c L hL x hp hs R hR hR'

end PairedMatrix

/-- Intermediate target (proved in Main), defined explicitly so reduction theorems can
take it as a hypothesis. No instance is postulated. -/
def SimplexEstimate (I J : Type*) [Fintype I] [Fintype J] : Prop :=
  ∀ (_ : Nontrivial I) (_ : Nontrivial J) (A : PairedMatrix I J) (ρ : ℝ),
    0 < ρ → ρ ≤ 1 → IndexLE (A.swap ρ) (targetDim (Fintype.card I) (Fintype.card J) ρ)

end TopologicalFLM
