module

public import TopComb.EquitableKneser.Reduction
public import Mathlib.Data.Nat.PrimeFin

/-! # The chromatic-number inequalities -/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Set (Finset α)}
  {s : α → ℕ} {r : ℕ}

/-- The largest prime factor of `r`. -/
def largestPrime (r : ℕ) (hr : 2 ≤ r) : ℕ :=
  r.primeFactors.max' (Nat.nonempty_primeFactors.mpr hr)

theorem largestPrime_spec (hr : 2 ≤ r) :
    (largestPrime r hr).Prime ∧ largestPrime r hr ∣ r := by
  have h := Nat.mem_primeFactors.mp
    (r.primeFactors.max'_mem (Nat.nonempty_primeFactors.mpr hr))
  exact ⟨h.1,h.2.1⟩

theorem colorable_chromatic (hr : 2 ≤ r) (hs : ∀ x, s x < r) (hF : ∅ ∉ F) :
    Colorable r (chromatic r s F) s F := by
  classical
  apply csInf_mem (s := {k | Colorable r k s F})
  let e := Fintype.equivFin (Finset α)
  refine ⟨Fintype.card (Finset α), fun E => (e E).val, fun E _ => (e E).isLt, ?_⟩
  intro A hA hd
  let i : Fin r := ⟨0,by omega⟩
  have hne : (A i).Nonempty := nonempty_iff_ne_empty.mpr fun he => hF (he ▸ hA i)
  by_contra! hm
  exact hd.not_all (by simpa using hs) ⟨i,hne⟩ fun j k => e.injective (Fin.ext (hm j k))

/-- **Theorem 3.** The ceiling bound for the s-disjoint Kneser multihypergraph.
The proof also allows zero multiplicities. -/
theorem chromatic_bound (hr : 2 ≤ r) (hs : ∀ x, s x < largestPrime r hr) (hF : ∅ ∉ F) :
    defect r s F ⌈/⌉ (r-1) ≤ chromatic r s F := by
  obtain ⟨hp,hd⟩ := largestPrime_spec hr
  have hle := Nat.le_of_dvd (show 0 < r by omega) hd
  exact (ceilDiv_le_iff_le_mul (by omega)).mpr (defect_le_mul hr ⟨_,hp,hd,hs⟩ hF
    (colorable_chromatic hr (fun x => (hs x).trans_le hle) hF))

/-- Equitable colorability defect as a minimum deletion count, expressed by
the largest total size of disjoint independent sets with balanced sizes. -/
noncomputable def equitableDefect (r : ℕ) (F : Set (Finset α)) : ℕ := by
  classical
  exact Fintype.card α - (univ.filter fun A : Fin r → Finset α =>
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ Balanced A ∧
    ∀ i, ∀ E ∈ F, ¬ E ⊆ A i).sup fun A => ∑ i, #(A i)

theorem defect_one (r : ℕ) (F : Set (Finset α)) :
    defect r (fun _ => 1) F = equitableDefect r F := by
  classical
  unfold defect covered equitableDefect Avoids
  simp [admissible_one]

/-- **Theorem 1.** Equitable colorability defect bounds the chromatic number
of the ordinary Kneser hypergraph for every uniformity at least two. -/
theorem familyChromatic_bound (hr : 2 ≤ r) (hF : ∅ ∉ F) :
    equitableDefect r F ⌈/⌉ (r-1) ≤ familyChromatic r F := by
  rw [← defect_one, ← chromatic_one]
  exact chromatic_bound hr (fun _ => (largestPrime_spec hr).1.one_lt) hF

end TopComb.EquitableKneser
