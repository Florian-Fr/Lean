module

public import TopologicalFLM.Simplex
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Separation of the paired region from the fixed locus

The signs are reversed from §2.2 because we work with sublevels of -F.
The barrier is zero in the first comparison on the closed simplex.
-/

noncomputable section
open Finset Set Filter Topology
namespace TopologicalFLM
open TopComb
variable {I J : Type*} [Fintype I] [Fintype J]

theorem entropy_bounds [Nonempty J] {p : J → ℝ} (hp : p ∈ simplex J) :
    -Real.log (Fintype.card J) ≤ ∑ j, p j * Real.log (p j) ∧ ∑ j, p j * Real.log (p j) ≤ 0 := by
  let N : ℝ := Fintype.card J
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := J)
  have hj (j : J) : N*p j - 1 ≤ N * (p j * Real.log N + p j * Real.log (p j)) := by
    by_cases he : p j = 0
    · simp [he]
    have h := Real.self_sub_one_le_mul_log (mul_nonneg hn.le (hp.1 j))
    rw [Real.log_mul hn.ne' he] at h
    convert h using 1; ring
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
    simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_mul, hp.2, mul_one,
      one_mul, sum_const, card_univ, nsmul_eq_mul] at h
    change N - N ≤ N * _ at h
    rw [sub_self] at h
    have ht := (mul_nonneg_iff_of_pos_left hn).mp h
    change -Real.log N ≤ _
    linarith only [ht]
  · exact sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 j)
      (Real.log_nonpos (hp.1 j) (coord_le_one hp j)))

theorem temperature_mul_log (n : ℕ) (hn : 1 < n) (ρ : ℝ) :
    temperature n ρ * Real.log n = ρ / 2 := by
  have h := (Real.log_pos (x := (n : ℝ)) (by exact_mod_cast hn)).ne'
  unfold temperature
  field_simp

theorem softmax_strict [Nontrivial I] (u : I → ℝ) (i : I) {b : ℝ} (hb : 0 < b) :
    u i < b * Real.log (partitionSum b u) := by
  obtain ⟨j, hj⟩ := exists_ne i
  have ht : weight b u i < partitionSum b u :=
    Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (Real.exp_pos _)
      (fun _ _ _ => (Real.exp_pos _).le)
  have h := Real.log_lt_log (show 0 < weight b u i from Real.exp_pos _) ht
  rw [weight, Real.log_exp] at h
  exact (inv_mul_lt_iff₀ hb).mp h

namespace PairedMatrix
variable (A : PairedMatrix I J)

def G (ρ η : ℝ) := negPotential A.B (temperature (Fintype.card J) ρ)
  (temperature (Fintype.card I) ρ) η

theorem G_swap (ρ η : ℝ) (p : J → ℝ) : A.G ρ η (p ∘ A.s) = A.G ρ η p := by
  have hrow : row A.B (p ∘ A.s) = row A.B p ∘ A.r :=
    funext fun i => (A.row_swap p i).trans (A.row_neg p i).symm
  have hpart (b : ℝ) : partitionSum b (row A.B (p ∘ A.s)) = partitionSum b (row A.B p) := by
    rw [hrow]
    exact Equiv.sum_comp A.r (weight b (row A.B p))
  unfold G negPotential
  rw [hpart]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp A.s (fun j => p j * Real.log (p j)), Equiv.sum_comp A.s (fun j => Real.log (p j))]

theorem G_barrier (ρ η : ℝ) (p : J → ℝ) :
    A.G ρ η p = A.G ρ 0 p - η * ∑ j, Real.log (p j) := by
  unfold G negPotential
  ring

theorem continuous_G_zero [Nonempty I] (ρ : ℝ) : Continuous (A.G ρ 0) := by
  have ha (b : ℝ) : Continuous (fun p => Real.log (partitionSum b (row A.B p))) := by
    apply Continuous.log _ (fun p => (partitionSum_pos b (row A.B p)).ne')
    unfold partitionSum weight row
    fun_prop
  have he : Continuous (fun p : J → ℝ => ∑ j, p j * Real.log (p j)) :=
    continuous_finsetSum _ fun j _ => Real.continuous_mul_log.comp (continuous_apply j)
  change Continuous (fun p => negPotential _ _ _ _ p)
  simp only [negPotential, neg_zero, zero_mul, add_zero]
  exact (continuous_const.mul (ha _)).add (continuous_const.mul he)

variable [Nontrivial I] [Nontrivial J] {ρ η : ℝ}

theorem G_fixed (hρ : 0 < ρ) (hη : 0 ≤ η) {p : J → ℝ} (hp : p ∈ simplex J)
    (hs : p ∘ A.s = p) : -ρ ≤ A.G ρ η p := by
  have he : partitionSum (temperature (Fintype.card I) ρ) (row A.B p) = Fintype.card I := by
    simp [partitionSum, weight, A.row_fixed hs]
  have hj := mul_le_mul_of_nonneg_left (entropy_bounds hp).1
    (temperature_pos (n := Fintype.card J) Fintype.one_lt_card hρ).le
  rw [mul_neg, temperature_mul_log _ Fintype.one_lt_card] at hj
  have hh : 0 ≤ (-η) * ∑ j, Real.log (p j) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη)
      (sum_nonpos fun j _ => Real.log_nonpos (hp.1 j) (coord_le_one hp j))
  unfold G negPotential
  rw [he, neg_mul, temperature_mul_log _ Fintype.one_lt_card]
  linarith

theorem G_region_lt (hρ : 0 < ρ) {p : J → ℝ} (hp : p ∈ A.region ρ) : A.G ρ 0 p < -ρ := by
  obtain ⟨hs, i, hi⟩ := hp
  have h := hi.trans_lt (softmax_strict (row A.B p) i
    (temperature_pos (n := Fintype.card I) Fintype.one_lt_card hρ))
  have hj := mul_nonpos_of_nonneg_of_nonpos
    (temperature_pos (n := Fintype.card J) Fintype.one_lt_card hρ).le (entropy_bounds hs).2
  unfold G negPotential
  linarith

end PairedMatrix
end TopologicalFLM
