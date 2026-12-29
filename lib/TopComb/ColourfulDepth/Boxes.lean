module

public import TopComb.ColourfulDepth.Lower
public import Mathlib.Tactic.Zify

/-!
# From even boxes to the umbrella representation

In the mod-two sum over a box, allow a repeated vertex in a coordinate.
This case gives zero by pairing the two choices in that coordinate.
Fixing one corner then expresses the system as a sum of terms each
ignoring at least one coordinate (arXiv:1402.3413, §2).
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

variable {n : ℕ} {S : Finset (Tuple n)}

/-- The vertex of the box with opposite corners `x,y` specified by the binary choices `b`. -/
def corner (x y : Tuple n) (b : Fin n → Bool) : Tuple n :=
  fun i => if b i then y i else x i

/-- The parity condition in §2.1 of arXiv:1402.3413. -/
def EvenBoxes (S : Finset (Tuple n)) : Prop :=
  ∀ x y, (∀ i, x i ≠ y i) → Even (univ.filter fun b => corner x y b ∈ S).card

/-- The binary indicator of a set of edges. -/
def indicator (S : Finset (Tuple n)) : System n := fun x => if x ∈ S then 1 else 0

theorem EvenBoxes.sum (h : EvenBoxes S) (x y : Tuple n) :
    ∑ b, indicator S (corner x y b) = 0 := by
  by_cases he : ∀ i, x i ≠ y i
  · simp only [indicator, sum_boole]
    exact (h x y he).natCast_zmod_two
  push Not at he
  obtain ⟨i, hi⟩ := he
  let g (b : Fin n → Bool) := update b i (!b i)
  refine sum_involution (fun b _ => g b) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro b _
    have hh : corner x y (g b) = corner x y b := by
      funext j
      by_cases e : j = i
      · simp [e, corner, hi]
      simp [corner, g, e]
    rw [hh]
    exact (eq_neg_iff_add_eq_zero.mp (ZMod.neg_eq_self_mod_two _).symm)
  · intro b _ _ e
    have hh := congrFun e i
    simp [g] at hh
  · intro b _
    simp [g]

theorem EvenBoxes.oct (h : EvenBoxes S) : Oct univ (indicator S) := by
  let b₀ : Fin n → Bool := fun _ => false
  let g (b : Fin n → Bool) (x : Tuple n) := indicator S (corner x id b)
  have he : indicator S = ∑ b ∈ univ.erase b₀, g b := by
    funext x
    have hh := h.sum x id
    rw [← add_sum_erase _ _ (mem_univ b₀)] at hh
    rw [Finset.sum_apply, ← ZMod.neg_eq_self_mod_two (∑ b ∈ univ.erase b₀, g b x)]
    exact eq_neg_iff_add_eq_zero.mpr hh
  rw [he]
  apply Oct.sum
  intro b hb
  have hn := (mem_erase.mp hb).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have he' : b i = true := Bool.eq_true_of_not_eq_false hi
  refine Oct.part (mem_univ i) fun x y hxy => congrArg (indicator S) ?_
  funext k
  by_cases hk : k = i
  · simp [corner, hk, he']
  simp [corner, hxy k hk]

/-- Theorem 2 of arXiv:1402.3413. An octahedral system with at least `k` covered
classes has at least `k(n-2)+2` edges. -/
theorem EvenBoxes.card_lower (h : EvenBoxes S) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (hc : k ≤ (univ.filter fun i => ∀ a, ∃ x ∈ S, x i = a).card) :
    k * (n-2) + 2 ≤ S.card := by
  have hh : k ≤ (covered (indicator S)).card := by simpa [covered, indicator] using hc
  have hb := h.oct.lower hn (card_pos.mp (hk.trans hh))
  have he : edges (indicator S) = S := by ext; simp [indicator]
  rw [size, he] at hb
  zify [hn]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hh)
    (show (0:ℤ) ≤ (n:ℤ)-2 by omega)) _).trans hb

end TopComb.ColourfulDepth
