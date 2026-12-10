module

public import AdmissiblePrescribable.CoreLemma.Dilworth
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The Core Lemma from the Dilworth bound (linear algebra)

Let `x : σ → ℝ^D` and `A : κ → Finset σ` be distinct sets, with each block `x(A j)` linearly
independent. Let `(δ, 𝓑)` be Dilworth data (`exists_dilworth`), and suppose
`dim W + ∑ δ ≤ D` for `W = ⋂ⱼ span x(A j)` (the generic bound, from the witness).

`finrank_add_le_of_dilworth`: if some vector of `W` has nonzero coordinates in every basis
`x(A j)`, then `dim W + (#κ - 1) D ≤ ∑ⱼ #A j` (transversality).

Proof. The trivial lower bound for intersections
(`sum_finrank_le_finrank_iInf`) gives `dim ⋂_{B ∈ 𝓑} span x(A_B) ≥ D - ∑ δ ≥ dim W`, and this
intersection is contained in `W`, so equals `W`. If every block of `𝓑` is a singleton, the
Dilworth identity is the claim. Otherwise a block contains `j ≠ j'`; as `A j ≠ A j'`, `A_B` is
strictly smaller than one of them, say `u ∈ A j \ A_B`, and the `x u`-coordinate of every vector of
`W ⊆ span x(A_B)` vanishes — a contradiction.
-/

noncomputable section

open Finset Module

namespace AdmissiblePrescribable

namespace CoreLemma

variable {D : ℕ}

/-- The trivial lower bound: `∑ dim V_b + D ≤ dim ⋂ V_b + #s * D`. -/
theorem sum_finrank_le_finrank_iInf {β : Type*} [DecidableEq β] (s : Finset β)
    (V : β → Submodule ℝ (Fin D → ℝ)) :
    ∑ b ∈ s, finrank ℝ ↥(V b) + D ≤ finrank ℝ ↥(⨅ b ∈ s, V b) + #s * D := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨅ b ∈ (∅ : Finset β), V b) = ⊤ :=
      iInf_eq_top.2 fun b => iInf_eq_top.2 fun h => absurd h (notMem_empty b)
    rw [h, finrank_top, Module.finrank_fin_fun]
    simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, sum_insert ha, card_insert_of_notMem ha, add_mul, one_mul]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V a) (⨅ b ∈ s, V b)
    have h2 := Submodule.finrank_le (V a ⊔ ⨅ b ∈ s, V b)
    rw [Module.finrank_fin_fun] at h2
    omega

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- Sums over a partition of `κ`. -/
theorem sum_partition (𝓑 : Finset (Finset κ))
    (hpd : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') (hcov : ∀ i, ∃ B ∈ 𝓑, i ∈ B)
    (f : κ → ℕ) : ∑ i, f i = ∑ B ∈ 𝓑, ∑ i ∈ B, f i := by
  have hcover : (univ : Finset κ) = 𝓑.biUnion id := by
    ext i
    simp only [mem_univ, mem_biUnion, id, true_iff]
    exact hcov i
  rw [hcover, sum_biUnion]
  · rfl
  · intro B hB B' hB' h
    exact hpd B hB B' hB' h

/-- **The Core Lemma from the Dilworth bound.** -/
theorem finrank_add_le_of_dilworth (x : σ → Fin D → ℝ) (A : κ → Finset σ)
    (hAinj : Function.Injective A) (hind : ∀ j, LinearIndependent ℝ fun u : ↥(A j) => x u)
    (δ : κ → ℕ) (𝓑 : Finset (Finset κ)) (hne : ∀ B ∈ 𝓑, B.Nonempty)
    (hpd : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') (hcov : ∀ i, ∃ B ∈ 𝓑, i ∈ B)
    (hid : ∑ i, δ i + ∑ B ∈ 𝓑, #(interS A B) = #𝓑 * D)
    (hW : finrank ℝ ↥(⨅ j, Submodule.span ℝ (x '' (A j : Set σ))) + ∑ i, δ i ≤ D)
    (hv : ∃ v : Fin D → ℝ, ∀ j, ∃ a : σ → ℝ, (∀ u ∈ A j, a u ≠ 0) ∧ ∑ u ∈ A j, a u • x u = v) :
    (finrank ℝ ↥(⨅ j, Submodule.span ℝ (x '' (A j : Set σ))) : ℤ) +
      ((Fintype.card κ : ℤ) - 1) * D ≤ ∑ j, (#(A j) : ℤ) := by
  set W := ⨅ j, Submodule.span ℝ (x '' (A j : Set σ)) with hWdef
  set UP := ⨅ B ∈ 𝓑, Submodule.span ℝ (x '' (interS A B : Set σ)) with hUPdef
  have hUW : UP ≤ W := by
    refine le_iInf fun j => ?_
    obtain ⟨B, hB, hjB⟩ := hcov j
    exact (iInf₂_le B hB).trans
      (Submodule.span_mono (Set.image_mono (coe_subset.2 (interS_subset A hjB))))
  have hindB : ∀ B ∈ 𝓑, LinearIndependent ℝ fun u : ↥(interS A B) => x u := by
    intro B hB
    obtain ⟨j, hj⟩ := hne B hB
    have := (hind j).comp (fun u : ↥(interS A B) => (⟨u.1, interS_subset A hj u.2⟩ : ↥(A j)))
      fun u u' h => Subtype.ext (by simpa using congrArg Subtype.val h)
    exact this
  have hrk : ∀ B ∈ 𝓑, finrank ℝ ↥(Submodule.span ℝ (x '' (interS A B : Set σ))) =
      #(interS A B) := by
    intro B hB
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card (hindB B hB)).trans (Fintype.card_coe _)
  have hL1 := sum_finrank_le_finrank_iInf 𝓑 fun B => Submodule.span ℝ (x '' (interS A B : Set σ))
  rw [sum_congr rfl hrk] at hL1
  have hfin : finrank ℝ ↥W ≤ finrank ℝ ↥UP := by
    rw [← hUPdef] at hL1
    omega
  have hEq : UP = W := Submodule.eq_of_le_of_finrank_le hUW hfin
  by_cases hs : ∀ B ∈ 𝓑, #B = 1
  · -- all blocks are singletons: the Dilworth identity is transversality
    have hsing : ∀ B ∈ 𝓑, ∃ i, B = {i} := fun B hB => card_eq_one.1 (hs B hB)
    have hA : ∑ B ∈ 𝓑, #(interS A B) = ∑ j, #(A j) := by
      rw [sum_partition 𝓑 hpd hcov]
      refine sum_congr rfl fun B hB => ?_
      obtain ⟨i, rfl⟩ := hsing B hB
      simp [interS]
    have hk : #𝓑 = Fintype.card κ := by
      have := sum_partition 𝓑 hpd hcov fun _ => 1
      simp only [sum_const, smul_eq_mul, mul_one, card_univ] at this
      rw [this, sum_congr rfl hs]
      simp
    rw [hA, hk] at hid
    have hcast : ((∑ j, #(A j) : ℕ) : ℤ) = ∑ j, (#(A j) : ℤ) := by push_cast; rfl
    rw [← hcast]
    have hW' : (finrank ℝ ↥W : ℤ) + ∑ i, (δ i : ℤ) ≤ D := by exact_mod_cast hW
    have hid' : ∑ i, (δ i : ℤ) + ((∑ j, #(A j) : ℕ) : ℤ) = (Fintype.card κ : ℤ) * D := by
      exact_mod_cast hid
    linarith
  · -- a block with two distinct sets: contradiction
    exfalso
    push Not at hs
    obtain ⟨B, hB, hB1⟩ := hs
    have h2 : 1 < #B := by
      have := (hne B hB).card_pos
      omega
    obtain ⟨i, hi, i', hi', hii'⟩ := one_lt_card.1 h2
    have hAii' : A i ≠ A i' := fun h => hii' (hAinj h)
    obtain ⟨j, hj, u, hu, huS⟩ : ∃ j ∈ B, ∃ u ∈ A j, u ∉ interS A B := by
      by_contra hcon
      push Not at hcon
      apply hAii'
      have e1 : A i = interS A B := subset_antisymm (fun u hu => hcon i hi u hu) (interS_subset A hi)
      have e2 : A i' = interS A B :=
        subset_antisymm (fun u hu => hcon i' hi' u hu) (interS_subset A hi')
      rw [e1, e2]
    obtain ⟨v, hv⟩ := hv
    have hvW : v ∈ W := by
      refine (Submodule.mem_iInf _).2 fun j' => ?_
      obtain ⟨a, -, ha⟩ := hv j'
      exact (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).2 ⟨a, ha⟩
    rw [← hEq] at hvW
    have hvS : v ∈ Submodule.span ℝ (x '' (interS A B : Set σ)) :=
      (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hvW B) hB
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hvS
    obtain ⟨a, ha0, ha⟩ := hv j
    classical
    let c' : σ → ℝ := fun t => if t ∈ interS A B then c t else 0
    have hc' : ∑ t ∈ A j, c' t • x t = v := by
      rw [← hc, ← sum_subset (interS_subset A hj) fun t _ ht => by simp [c', ht]]
      exact sum_congr rfl fun t ht => by simp [c', ht]
    have hzero := Fintype.linearIndependent_iff.1 (hind j) (fun w => a w - c' w) (by
      rw [Finset.sum_coe_sort (A j) fun w => (a w - c' w) • x w]
      simp only [sub_smul, sum_sub_distrib, ha, hc', sub_self]) ⟨u, hu⟩
    simp only [c', huS, ↓reduceIte, sub_zero] at hzero
    exact ha0 u hu hzero

end CoreLemma

end AdmissiblePrescribable
