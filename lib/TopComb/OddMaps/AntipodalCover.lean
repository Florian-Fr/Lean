module

public import TopComb.Rips.Angular
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Antipodal pairs in covers from a balanced finite set

The distance-to-a-set argument works when each of the first `n` sets is open or
closed. No regularity is required for the last set. The covering hypothesis is
implied by the small-set hypothesis and is not needed separately.

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): the proof of Theorem 15.
-/

noncomputable section
open scoped BigOperators
open Set Metric
namespace TopComb.OddMaps
open Rips

/-- An open or closed set without antipodal pairs cannot contain a point whose
antipode belongs to its closure. -/
theorem neg_not_mem_closure {d : ℕ} {A : Set (S d)}
    (hoc : IsOpen A ∨ IsClosed A) (hno : ∀ x ∈ A, -x ∉ A)
    {x : S d} (hx : x ∈ A) : -x ∉ closure A := by
  rcases hoc with ho | hc
  · have hclosed : IsClosed {y : S d | -y ∉ A} :=
      (ho.preimage continuous_neg).isClosed_compl
    have hsub : closure A ⊆ {y : S d | -y ∉ A} :=
      closure_minimal (fun y hy => hno y hy) hclosed
    intro h
    have hh := hsub h
    exact hh (by simpa using hx)
  · simpa [hc.closure_eq] using hno x hx

/-- Equality of nonnegative weighted distances transfers containment to closure.
The set is explicitly nonempty, so the empty-set convention for `infDist` is harmless. -/
theorem mem_closure_of_distance_balance {ι X : Type*} [PseudoMetricSpace X]
    (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (x y : ι → X) (A : Set X)
    (hsub : ∀ i ∈ s, x i ∈ A)
    (he : ∑ i ∈ s, w i * infDist (x i) A = ∑ i ∈ s, w i * infDist (y i) A) :
    ∀ i ∈ s, y i ∈ closure A := by
  obtain ⟨j, hj⟩ := hs
  have hA : A.Nonempty := ⟨x j, hsub j hj⟩
  have hz : ∑ i ∈ s, w i * infDist (y i) A = 0 := by
    rw [← he]
    apply Finset.sum_eq_zero
    intro i hi
    rw [infDist_zero_of_mem (hsub i hi), mul_zero]
  intro i hi
  apply (mem_closure_iff_infDist_zero hA).mpr
  have hterm := Finset.single_le_sum
    (fun j hj => mul_nonneg (hw j hj).le (infDist_nonneg : 0 ≤ infDist (y j) A)) hi
  rw [hz] at hterm
  have hwi := hw i hi
  have hdist : 0 ≤ infDist (y i) A := infDist_nonneg
  nlinarith

/-- A balanced finite set of sufficiently small diameter forces an antipodal
pair in a cover (the proof of Theorem 15 of arXiv:2106.14677). Only the first `n` cover sets
need to be open or closed. -/
theorem antipodal_pair_of_distance_balance {d n : ℕ} {δ : ℝ}
    (A : Fin (n+1) → Set (S d))
    (hoc : ∀ i : Fin n, IsOpen (A i.castSucc) ∨ IsClosed (A i.castSucc))
    (hsmall : ∀ Y : Set (S d),
      (∀ a ∈ Y, ∀ b ∈ Y, θ a b ≤ δ) → ∃ i, Y ⊆ A i)
    (X : Finset (S d)) (hX : X.Nonempty) (w : S d → ℝ)
    (hw : ∀ a ∈ X, 0 < w a)
    (hd : ∀ a ∈ X, ∀ b ∈ X, θ a b ≤ δ)
    (he : ∀ i : Fin n,
      ∑ a ∈ X, w a * infDist a (A i.castSucc) =
        ∑ a ∈ X, w a * infDist (-a) (A i.castSucc)) :
    ∃ i x, x ∈ A i ∧ -x ∈ A i := by
  classical
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hX
  have hX : X.Nonempty := ⟨a, ha⟩
  have hf (j : Fin n) (hsub : ∀ x ∈ X, x ∈ A j.castSucc) : False := by
    have hc := mem_closure_of_distance_balance X hX w hw id Neg.neg (A j.castSucc)
      hsub (he j) a ha
    exact neg_not_mem_closure (hoc j) (h j.castSucc) (hsub a ha) hc
  have hb (j : Fin n) (hsub : ∀ x ∈ X, -x ∈ A j.castSucc) : False := by
    have hc := mem_closure_of_distance_balance X hX w hw Neg.neg id (A j.castSucc)
      hsub (he j).symm a ha
    exact neg_not_mem_closure (hoc j) (h j.castSucc) (hsub a ha) (by simpa using hc)
  obtain ⟨i, hi⟩ := hsmall (X : Set (S d)) hd
  obtain ⟨j, hj⟩ := hsmall (Neg.neg '' (X : Set (S d))) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [neg_both] using hd x hx y hy)
  by_cases hil : i = Fin.last n
  · by_cases hjl : j = Fin.last n
    · exact h i a (hi ha) (by
        rw [hil, ← hjl]
        exact hj ⟨a, ha, rfl⟩)
    · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hjl
      exact hb k (fun x hx => by rw [hk]; exact hj ⟨x, hx, rfl⟩)
  · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hil
    exact hf k (fun x hx => by rw [hk]; exact hi hx)

end TopComb.OddMaps
