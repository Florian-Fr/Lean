module

public import TopComb.PosetSorting.GapProjection
public import TopComb.PosetSorting.GapSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing the equalities of a ranked word

A rank interval contributes to the first gap, the second gap or the
two exterior segments. Giving the three groups prescribed total lengths
produces an interpolation on the word, strictly increasing for positive
lengths. Unit totals realize its ties as the tight set of a network face.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

private def ticks (x y z i : ℕ) (a b c : ℝ) : ℝ :=
  ((min (i-x) (y-x) : ℕ) : ℝ) * a + ((min (i-y) (z-y) : ℕ) : ℝ) * b +
  ((i - min (i-x) (y-x) - min (i-y) (z-y) : ℕ) : ℝ) * c

private theorem ticks_strict {x y z : ℕ} (hxy : x < y) (hyz : y < z)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictMono (fun i => ticks x y z i a b c) := by
  apply strictMono_nat_of_lt_succ
  intro i
  let A (j : ℕ) := min (j-x) (y-x)
  let B (j : ℕ) := min (j-y) (z-y)
  let C (j : ℕ) := j - A j - B j
  change (A i : ℝ)*a + (B i : ℝ)*b + (C i : ℝ)*c <
    (A (i+1) : ℝ)*a + (B (i+1) : ℝ)*b + (C (i+1) : ℝ)*c
  have hA : (A i : ℝ)*a ≤ (A (i+1) : ℝ)*a :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold A; omega)) ha.le
  have hB : (B i : ℝ)*b ≤ (B (i+1) : ℝ)*b :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold B; omega)) hb.le
  have hC : (C i : ℝ)*c ≤ (C (i+1) : ℝ)*c :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold C A B; omega)) hc.le
  have h : A i < A (i+1) ∨ B i < B (i+1) ∨ C i < C (i+1) := by
    unfold C A B
    omega
  rcases h with h|h|h
  · exact add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) ha) hB) hC
  · exact add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt hA (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hb)) hC
  · exact add_lt_add_of_le_of_lt (add_le_add hA hB)
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hc)

variable {V E : Type*} {P : GapModel V E} {F : Finset E} {k l u : ℕ}
    {J : V → Fin (k+l+u+4)} [Fintype V] [Fintype E]

/-- Assign total increments `a`, `b`, `c` to the two internal gaps and to
the exterior segments together. -/
theorem interpolate (hj : J ∈ P.words F k l u) (a b c : ℝ) :
    ∃ p : V → ℝ, p P.y - p P.x = a ∧ p P.z - p P.y = b ∧
      p P.t - p P.o = a+b+c ∧ (∀ v w, J v = J w → p v = p w) ∧
      (0 < a → 0 < b → 0 < c → ∀ v w, J v < J w → p v < p w) := by
  obtain ⟨hJ,h₁,h₂⟩ := mem_words_iff.1 hj
  let x := (J P.x).val
  let y := (J P.y).val
  let z := (J P.z).val
  let m := (J P.t).val
  change y = x + (k+1) at h₁
  change z = y + (l+1) at h₂
  have hm : m+1 = k+l+u+4 := hJ.last
  have hxy : x < y := by omega
  have hyz : y < z := by omega
  have hzm : z ≤ m := by have hz : z < k+l+u+4 := (J P.z).isLt; omega
  let A := a / ((k+1 : ℕ) : ℝ)
  let B := b / ((l+1 : ℕ) : ℝ)
  let C := c / ((u+1 : ℕ) : ℝ)
  let f (i : ℕ) := ticks x y z i A B C
  have hA : ((k+1 : ℕ) : ℝ)*A = a := mul_div_cancel₀ _ (by positivity)
  have hB : ((l+1 : ℕ) : ℝ)*B = b := mul_div_cancel₀ _ (by positivity)
  have hC : ((u+1 : ℕ) : ℝ)*C = c := mul_div_cancel₀ _ (by positivity)
  have hx : f x = (x : ℝ)*C := by simp [f,ticks,Nat.sub_eq_zero_of_le hxy.le]
  have hy : f y = a + (x : ℝ)*C := by
    unfold f ticks
    rw [min_self,show y-x=k+1 by omega,Nat.sub_self,min_eq_left (Nat.zero_le _),
      show y-(k+1)-0=x by omega,hA,Nat.cast_zero,zero_mul,add_zero]
  have hz : f z = a + b + (x : ℝ)*C := by
    unfold f ticks
    rw [min_eq_right (show y-x ≤ z-x by omega),min_self,
      show y-x=k+1 by omega,show z-y=l+1 by omega,show z-(k+1)-(l+1)=x by omega,hA,hB]
  have ht : f m = a+b+c := by
    unfold f ticks
    rw [min_eq_right (show y-x ≤ m-x by omega),min_eq_right (show z-y ≤ m-y by omega),
      show y-x=k+1 by omega,show z-y=l+1 by omega,show m-(k+1)-(l+1)=u+1 by omega,hA,hB,hC]
  have ho : f (J P.o).val = 0 := by simp [hJ.first,f,ticks]
  refine ⟨fun v => f (J v).val, ?_, ?_, ?_, fun v w he => congrArg (fun i : Fin _ => f i.val) he,
    ?_⟩
  · change f y - f x = a
    rw [hy,hx]
    ring
  · change f z - f y = b
    rw [hz,hy]
    ring
  · change f m - f (J P.o).val = _
    rw [ht,ho,sub_zero]
  · intro ha hb hc v w hvw
    exact ticks_strict hxy hyz (a := A) (b := B) (c := C) (by unfold A; positivity)
      (by unfold B; positivity) (by unfold C; positivity) (Fin.lt_def.mp hvw)

/-- The three distinguished edges and all edges tied by the ranking. -/
def ties (P : GapModel V E) {n : ℕ} (J : V → Fin n) : Finset E :=
  univ.filter fun e => e ∈ P.B ∨ J (P.G.src e) = J (P.G.dst e)

theorem subset_ties (hj : J ∈ P.words F k l u) : F ⊆ P.ties J := by
  intro e he
  rw [ties,mem_filter_univ]
  exact or_iff_not_imp_left.mpr fun hb => (mem_words_iff.1 hj).1.tight e (mem_sdiff.2 ⟨he,hb⟩)

/-- Unit total lengths realize the ties on the reference polytope. -/
theorem strict_ties (hj : J ∈ P.words F k l u) : P.G.Strict P.base (P.ties J) := by
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅⟩ := interpolate hj 1 1 1
  refine ⟨p,?_,?_⟩
  · intro e he
    rw [ties,mem_filter_univ,not_or] at he
    have hne : e ≠ P.c := by
      intro h
      exact he.1 (by simp [h,B])
    rw [base,ite_eq_right hne,ite_eq_right he.1,zero_add,Network.grad,sub_pos]
    exact h₅ zero_lt_one zero_lt_one zero_lt_one _ _
      (lt_of_le_of_ne ((mem_words_iff.1 hj).1.mono e he.1) he.2)
  · intro e he
    rw [ties,mem_filter_univ] at he
    by_cases hb : e ∈ P.B
    · rw [base,ite_eq_left hb,Network.grad]
      simp only [B,mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl|rfl
      · rw [ite_eq_right P.ac, P.sa,P.da]
        linarith
      · rw [ite_eq_right P.bc, P.sb,P.db]
        linarith
      · rw [ite_eq_left rfl, P.sc,P.dc]
        linarith
    · have hne : e ≠ P.c := by
        intro h
        exact hb (by simp [h,B])
      rw [base,ite_eq_right hne,ite_eq_right hb,zero_add,Network.grad,
        h₄ _ _ (he.resolve_left hb),sub_self]

/-- Subtracting a function of rank makes a potential free on every edge
of the face while preserving all jumps on tied edges. -/
theorem free_on_ties (hj : J ∈ P.words F k l u) {g : V → ℝ} (hg : P.G.Free (F \ P.B) g) :
    ∃ q, P.G.Free F q ∧ (∀ e ∈ P.B, P.G.grad q e = 0) ∧
      ∀ e, J (P.G.src e) = J (P.G.dst e) → P.G.grad q e = P.G.grad g e := by
  obtain ⟨p,h₁,h₂,h₃,h₄,_⟩ := interpolate hj (g P.y-g P.x) (g P.z-g P.y)
    ((g P.t-g P.o)-(g P.z-g P.x))
  have hB (e) (he : e ∈ P.B) : P.G.grad (g-p) e = 0 := by
    simp only [B,mem_insert,mem_singleton] at he
    simp only [Network.grad,Pi.sub_apply]
    rcases he with rfl|rfl|rfl
    · rw [P.sa,P.da]; linarith
    · rw [P.sb,P.db]; linarith
    · rw [P.sc,P.dc]; linarith
  have heq (e) (he : J (P.G.src e) = J (P.G.dst e)) : P.G.grad (g-p) e = P.G.grad g e := by
    simp only [Network.grad,Pi.sub_apply,h₄ _ _ he]
    ring
  refine ⟨g-p,fun e he => ?_,hB,heq⟩
  by_cases hb : e ∈ P.B
  · exact hB e hb
  have he' := mem_sdiff.2 ⟨he,hb⟩
  exact (heq _ ((mem_words_iff.1 hj).1.tight _ he')).trans (hg e he')

end TopComb.PosetSorting.GapModel
