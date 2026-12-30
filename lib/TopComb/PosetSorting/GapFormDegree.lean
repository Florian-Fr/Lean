module

public import TopComb.PosetSorting.GapForm
public import TopComb.Convex.NetworkAFLimit
import Mathlib.Tactic.Ring

/-!
# The six coefficients of a mixed network degree

Keep all but two arguments fixed. Applying the network inequality
to a linear combination of the first two support vectors gives a
quadratic inequality with the third support vector as reference.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E}
    {h : E → ℝ} {F : Finset E} {L : List (E → ℝ)}
    (hb : G.Bounded) (hs : G.Simple h) (hf : G.Valid h F)

include hb hs hf

namespace Network

/-- Nonnegative mixed degrees for support vectors compatible on a face. -/
theorem degree_nonneg (hc : F.card + L.length + 1 = Fintype.card V)
    (ha : ∀ a ∈ L, ∀ D, F ⊆ D → G.Valid h D → G.Valid a D) :
    0 ≤ G.degree h F L := by
  induction L generalizing F with
  | nil => exact zero_le_one
  | cons x L ih =>
    rw [List.length_cons] at hc
    obtain ⟨p,hp,he⟩ := ha x (by simp) F (Subset.refl _) hf
    rw [degree_at hb hs hf (by omega) he]
    refine sum_nonneg fun i hi => mul_nonneg (hp i) ?_
    obtain ⟨hin,hiv⟩ := G.mem_link.mp hi
    refine ih hiv (by rw [card_insert_of_notMem hin]; omega) ?_
    intro b hb' D hd
    exact ha b (List.mem_cons_of_mem _ hb') D ((subset_insert i F).trans hd)

/-- Linearity of the degree in its leading support vector. -/
theorem degree_linear (hc : F.card + L.length + 2 = Fintype.card V)
    (u v : ℝ) (A B : E → ℝ) :
    G.degree h F ((u • A + v • B) :: L) =
      u * G.degree h F (A :: L) + v * G.degree h F (B :: L) := by
  let p := u • G.adjust F A + v • G.adjust F B
  have he (i : E) : (u • A + v • B) i + G.grad p i =
      u * G.normAt F A i + v * G.normAt F B i := by
    simp only [normAt, p, grad, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hp : ∀ i ∈ F, (u • A + v • B) i + G.grad p i = 0 := by
    intro i hi
    rw [he, normAt_zero hs hf A i hi, normAt_zero hs hf B i hi, mul_zero, mul_zero, add_zero]
  rw [degree_at hb hs hf hc hp]
  simp only [degree, he, add_mul, sum_add_distrib, mul_sum, mul_assoc]

/-- Quadratic expansion in the first two slots of the degree. -/
theorem degree_quadratic (hc : F.card + L.length + 3 = Fintype.card V)
    (u v : ℝ) (A B : E → ℝ) :
    G.degree h F ((u • A + v • B) :: (u • A + v • B) :: L) =
      G.degree h F (A :: A :: L) * u^2 + 2 * G.degree h F (A :: B :: L) * u * v +
      G.degree h F (B :: B :: L) * v^2 := by
  have hl (z : E → ℝ) := degree_linear (L := z :: L) hb hs hf
    (by rw [List.length_cons]; omega) u v A B
  rw [hl, degree_swap hb hs hf hc A, degree_swap hb hs hf hc B (u • A + v • B),
    hl, hl, degree_swap hb hs hf hc B A]
  ring

end Network


namespace PosetSorting

open Network

/-- The six coefficients for three compatible supports satisfy the
quadratic inequalities used for adjacent gap counts. -/
theorem gapForm_degree (L : List (E → ℝ)) (hc : F.card + L.length + 3 = Fintype.card V)
    (ha : ∀ a ∈ L, ∀ D, F ⊆ D → G.Valid h D → G.Valid a D)
    (A B C : E → ℝ)
    (hA : ∀ D, F ⊆ D → G.Valid h D → G.Valid A D)
    (hB : ∀ D, F ⊆ D → G.Valid h D → G.Valid B D)
    (hC : ∀ D, F ⊆ D → G.Valid h D → G.Valid C D) :
    GapForm (G.degree h F (A :: A :: L)) (G.degree h F (B :: B :: L))
      (G.degree h F (C :: C :: L)) (G.degree h F (A :: C :: L))
      (G.degree h F (B :: C :: L)) (G.degree h F (A :: B :: L)) := by
  have af (x y : E → ℝ) (hy : ∀ D, F ⊆ D → G.Valid h D → G.Valid y D) :
      G.degree h F (x :: x :: L) * G.degree h F (y :: y :: L) ≤
        G.degree h F (x :: y :: L)^2 := by
    have hn : 0 ≤ G.degree h F (y :: y :: L) := by
      refine degree_nonneg hb hs hf (by simp only [List.length_cons]; omega) ?_
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|hz
      · exact hy
      · exact hy
      · exact ha z hz
    rcases hn.eq_or_lt with he|hp
    · rw [← he, mul_zero]
      exact sq_nonneg _
    exact degree_af_limit hb hs hf L hc ha x y hp
  refine ⟨af A C hC, ?_, ?_, ?_⟩
  · rw [mul_comm, degree_swap hb hs hf hc B C]
    exact af C B hB
  · rw [mul_comm, degree_swap hb hs hf hc A B]
    exact af B A hA
  intro u v
  have hm := af (u • A + v • B) C hC
  rw [degree_quadratic hb hs hf hc, degree_linear (L := C :: L) hb hs hf
    (by rw [List.length_cons]; omega) u v A B, mul_comm u, mul_comm v] at hm
  exact hm

end PosetSorting
end TopComb
