module

public import TopComb.Rips.Critical.CircleTransitions
public import TopComb.Rips.Critical.CirclePacking

@[expose] public section

/-! # Strict separation of cyclic supports by products of linear forms -/

noncomputable section
namespace TopComb.Rips
namespace CircleTransitions

open TopComb TopComb.Examples Real Finset
open TopComb.Rips (circlePoint)

private def cutForm (a : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  sin a • EuclideanSpace.projₗ 0 - cos a • EuclideanSpace.projₗ 1

private lemma cutForm_apply (a t : ℝ) : cutForm a (circlePoint t).val = sin (a-t) := by
  simp [cutForm,circlePoint,sin_sub]

/-- Put one line through each gap separating opposite signs, with the cut at
the midpoint of the gap. At a given sample the sign of the resulting product
depends precisely on how many such lines the half-circle has already crossed. -/
theorem exists_separator_of_samples {N l : ℕ} (u : ℝ) (t : Fin (N+1) → ℝ)
    (b : Fin (N+1) → Bool) (first : t 0=0) (last : t (Fin.last N)=π)
    (h₀ : b 0=true) (h₁ : b (Fin.last N)=false) (ht : StrictMono t)
    (gap : ∀ i : Fin N, b i.castSucc ≠ b i.succ → π/(2*(l:ℝ)+1) < t i.succ-t i.castSucc) :
    ∃ L : List (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      Odd L.length ∧ L.length ≤ 2*l-1 ∧ ∀ i,
        0 < (L.map fun f => f (if b i then (circlePoint (u+t i)).val
          else -(circlePoint (u+t i)).val)).prod := by
  classical
  let midpoint (j : Fin N) := (t j.castSucc+t j.succ)/2
  let form (j : Fin N) := cutForm (u+midpoint j)
  let magnitude (i : Fin (N+1)) := ∏ j ∈ changes b, |sin (midpoint j-t i)|
  have range (i : Fin (N+1)) : 0 ≤ t i ∧ t i ≤ π :=
    ⟨first ▸ ht.monotone (Fin.zero_le i),last ▸ ht.monotone (Fin.le_last i)⟩
  have cut (j : Fin N) : t j.castSucc < midpoint j ∧ midpoint j < t j.succ := by
    have lt := ht j.castSucc_lt_succ
    dsimp [midpoint]; constructor <;> linarith
  have right {i : Fin (N+1)} {j : Fin N} (hj : j.val < i.val) : sin (midpoint j-t i) < 0 := by
    have le := ht.monotone (show j.succ ≤ i from Fin.le_def.mpr (by change j.val+1 ≤ i.val; omega))
    apply sin_neg_of_neg_of_neg_pi_lt <;> linarith [(cut j).1,(cut j).2,(range j.castSucc).1,(range i).2]
  have left {i : Fin (N+1)} {j : Fin N} (hj : i.val ≤ j.val) : 0 < sin (midpoint j-t i) := by
    have le := ht.monotone (show i ≤ j.castSucc from Fin.le_def.mpr hj)
    apply sin_pos_of_pos_of_lt_pi <;> linarith [(cut j).1,(cut j).2,(range j.succ).2,(range i).1]
  have positive (i : Fin (N+1)) : 0 < magnitude i := by
    apply prod_pos
    intro j _
    apply abs_pos.mpr
    rcases lt_or_ge j.val i.val with h | h
    · exact (right h).ne
    · exact (left h).ne'
  have signs (i : Fin (N+1)) :
      (∏ j ∈ changes b, form j (circlePoint (u+t i)).val) =
        (if b i then (1:ℝ) else -1)*magnitude i := by
    calc
      _ = ∏ j ∈ changes b, (if j.val < i.val then (-1:ℝ) else 1) * |sin (midpoint j-t i)| := by
        apply prod_congr rfl
        intro j _
        rw [show form j (circlePoint (u+t i)).val = sin (midpoint j-t i) by
          rw [show form j = cutForm (u+midpoint j) from rfl,cutForm_apply]; congr 1; ring]
        split_ifs with h
        · simp [abs_of_neg (right h)]
        · simp [abs_of_pos (left (le_of_not_gt h))]
      _ = (-1:ℝ)^(preceding b i).card * magnitude i := by
        rw [prod_mul_distrib]
        simp [prod_ite,preceding,magnitude]
      _ = _ := by rw [signed_prefix b h₀]
  have odd := odd_card_changes b h₀ h₁
  refine ⟨(changes b).toList.map form,by simpa using odd,
    by simpa using card_changes_le pi_pos t b first last h₀ h₁ ht gap,?_⟩
  intro i
  simp only [List.map_map,Finset.prod_map_toList,Function.comp_apply]
  cases hb : b i
  · simp only [Bool.false_eq_true,ite_false,map_neg,Finset.prod_neg]
    rw [odd.neg_one_pow,signs,hb]
    simpa using positive i
  · simp only [ite_true,signs,hb,one_mul,positive i]

end CircleTransitions
end TopComb.Rips
