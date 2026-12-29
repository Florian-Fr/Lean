module

public import TopComb.TopologicalPach.PatternDensity
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! # The number of realized patterns controls full-array density
This is Lemma 4 of Mubayi, arXiv:2611.33108, in logarithmic form. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
variable {s : ℕ}

/-- The finite set of all patterns realized by arrays of the prescribed side length. -/
def realizedPatterns (A : Finset (ι → V)) (s : ℕ) :
    Finset (Finset (ι → Fin s)) :=
  univ.image (realizedPattern A)

/-- Counting a prescribed transversal independently of its remaining array entries. -/
private theorem count_transversal (A : Finset (ι → V)) (a : ι → Fin s) :
    #{X : ι → Fin s → V | (fun i => X i (a i)) ∈ A} * Fintype.card (ι → V) =
      #A * Fintype.card (ι → Fin s → V) := by
  let R := (i : ι) → {j : Fin s // j ≠ a i} → V
  let e : (ι → Fin s → V) ≃ (ι → V) × R :=
    { toFun := fun X => (fun i => X i (a i), fun i j => X i j)
      invFun := fun p i j => if h : j = a i then p.1 i else p.2 i ⟨j,h⟩
      left_inv := by
        intro X
        ext i j
        by_cases h : j = a i <;> simp [h]
      right_inv := by
        rintro ⟨v,w⟩
        apply Prod.ext
        · funext i; simp
        · funext i j; simp [j.property] }
  have h1 := Fintype.card_congr e
  rw [Fintype.card_prod] at h1
  have h2 : #{X : ι → Fin s → V | (fun i => X i (a i)) ∈ A} = #A * Fintype.card R := by
    rw [← card_univ, ← card_product]
    refine card_nbij' e e.symm ?_ ?_ ?_ ?_
    · intro X hX
      simp only [mem_coe, mem_product, mem_univ, and_true]
      exact (mem_filter.1 (mem_coe.1 hX)).2
    · intro y hy
      have hm := (mem_product.1 (mem_coe.1 hy)).1
      apply mem_coe.2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have he := congrArg Prod.fst (e.apply_symm_apply y)
      change (fun i => (e.symm y) i (a i)) = y.1 at he
      rwa [he]
    · intro X _
      exact e.symm_apply_apply X
    · intro y _
      exact e.apply_symm_apply y
  rw [h1, h2]
  ac_rfl

private theorem sum_realizedPattern_card (A : Finset (ι → V)) :
    (∑ X : ι → Fin s → V, #(realizedPattern A X)) * Fintype.card (ι → V) =
      Fintype.card (ι → Fin s) * (#A * Fintype.card (ι → Fin s → V)) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (ι → Fin s → V))) (t := (univ : Finset (ι → Fin s)))
    (fun X a => (fun i => X i (a i)) ∈ A)
  simp only [bipartiteAbove, bipartiteBelow] at h
  change ∑ X, #(realizedPattern A X) = _ at h
  rw [h, sum_mul]
  simp_rw [count_transversal A]
  simp

private theorem average_log_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ a, 0 < f a) {q : ℝ}
    (h : ∑ a, f a ≤ q * Fintype.card α) :
    ∑ a, log (f a) ≤ (Fintype.card α:ℝ) * log q := by
  let M := (Fintype.card α:ℝ)
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  let w : α → ℝ := fun _ => M⁻¹
  have hw : ∑ a, w a = 1 := by simp [w, M, hM.ne']
  have hj := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn
    (t := (univ : Finset α)) (w := w) (p := f)
    (fun _ _ => by unfold w; positivity) hw (fun a _ => hf a)
  simp only [w, smul_eq_mul, ← mul_sum] at hj
  have hmean : 0 < M⁻¹ * ∑ a, f a := by
    exact mul_pos (inv_pos.2 hM) (sum_pos (fun a _ => hf a) univ_nonempty)
  have hh : M⁻¹ * ∑ a, f a ≤ q := by
    rw [inv_mul_le_iff₀ hM, mul_comm]
    exact h
  rw [← inv_mul_le_iff₀ hM]
  exact hj.trans (log_le_log hmean hh)


private theorem entropy_pattern {A : Finset (ι → V)} (hA : A.Nonempty) :
    -(Fintype.card (ι → Fin s → V):ℝ) * log (#(realizedPatterns A s):ℝ) ≤
      ∑ X : ι → Fin s → V, patternLogDensity A (realizedPattern A X) := by
  classical
  let B := ι → Fin s → V
  let M := (Fintype.card B:ℝ)
  have : Nonempty B := ⟨fun i _ => hA.choose i⟩
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  let P := realizedPatterns A s
  let f (J : Finset (ι → Fin s)) := M / (#(patternArrays A J):ℝ)
  have hf : ∀ J, 0 < f J := fun J => div_pos hM (patternArrays_pos hA J)
  have hbound : ∑ X : B, f (realizedPattern A X) ≤ (#P:ℝ) * M := by
    rw [← sum_fiberwise_of_maps_to (t := P) (g := realizedPattern A)
      (fun X _ => mem_image_of_mem _ (mem_univ X))]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun J _ => ?_
    have hsub : (univ.filter fun X : B => realizedPattern A X = J) ⊆ patternArrays A J := by
      intro X hX
      have he := (mem_filter.1 hX).2
      refine mem_patternArrays.2 fun a ha => ?_
      have hz : a ∈ realizedPattern A X := he ▸ ha
      simpa [realizedPattern] using hz
    calc
      _ = ∑ _X ∈ univ.filter (fun X : B => realizedPattern A X = J), f J :=
        sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2]
      _ = (#(univ.filter (fun X : B => realizedPattern A X = J)):ℝ) * f J := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (#(patternArrays A J):ℝ) * f J := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (hf J).le
      _ = M := by unfold f; field_simp [(patternArrays_pos hA J).ne']
  have hh := average_log_le (fun X : B => f (realizedPattern A X))
    (fun X => hf (realizedPattern A X)) hbound
  have he (X : B) : log (f (realizedPattern A X)) =
      - patternLogDensity A (realizedPattern A X) := by
    rw [show f (realizedPattern A X) = M / _ from rfl,
      log_div hM.ne' (patternArrays_pos hA _).ne']
    unfold patternLogDensity M B
    ring
  simp_rw [he, sum_neg_distrib] at hh
  change -M * log (#P:ℝ) ≤ _
  change _ ≤ M * log (#P:ℝ) at hh
  linarith

/-- Mubayi's full-pattern estimate. The logarithm of the density of arrays in which every
transversal belongs to the relation, multiplied by the density of the relation, is at least
minus the logarithm of the number of patterns. -/
theorem log_full_pattern_ge {A : Finset (ι → V)} (hA : A.Nonempty) (hs : 0 < s) :
    -log (#(realizedPatterns A s):ℝ) ≤
      (#A:ℝ) / (Fintype.card (ι → V):ℝ) *
        patternLogDensity A (univ : Finset (ι → Fin s)) := by
  let M := (Fintype.card (ι → Fin s → V):ℝ)
  let S := (Fintype.card (ι → Fin s):ℝ)
  let N := (Fintype.card (ι → V):ℝ)
  have : Nonempty (ι → Fin s → V) := ⟨fun i _ => hA.choose i⟩
  have : Nonempty (ι → Fin s) := ⟨fun _ => ⟨0, hs⟩⟩
  have : Nonempty (ι → V) := ⟨hA.choose⟩
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ι → Fin s → V))
  have hS : 0 < S := by unfold S; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ι → Fin s))
  have hN : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ι → V))
  let L := patternLogDensity A (univ : Finset (ι → Fin s))
  have hc : (∑ X : ι → Fin s → V, (#(realizedPattern A X):ℝ)) * N = S * (#A * M) := by
    unfold S N M
    exact_mod_cast sum_realizedPattern_card (s := s) A
  have hp : S * (∑ X : ι → Fin s → V, patternLogDensity A (realizedPattern A X)) ≤
      (∑ X : ι → Fin s → V, (#(realizedPattern A X):ℝ)) * L := by
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun X _ => logDensity_pattern_le hA hs _
  have he : S * (-M * log (#(realizedPatterns A s):ℝ)) ≤
      (∑ X : ι → Fin s → V, (#(realizedPattern A X):ℝ)) * L :=
    (mul_le_mul_of_nonneg_left (entropy_pattern (s := s) hA) hS.le).trans hp
  have h : S * (-M * log (#(realizedPatterns A s):ℝ)) * N ≤ S * (#A * M) * L := by
    calc
      _ ≤ ((∑ X : ι → Fin s → V, (#(realizedPattern A X):ℝ)) * L) * N :=
        mul_le_mul_of_nonneg_right he hN.le
      _ = ((∑ X : ι → Fin s → V, (#(realizedPattern A X):ℝ)) * N) * L := by ring
      _ = _ := by rw [hc]
  change _ ≤ #A / N * L
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  apply le_of_mul_le_mul_left _ (mul_pos hS hM)
  convert h using 1 <;> ring

end TopComb.TopologicalPach
