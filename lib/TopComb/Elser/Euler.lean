module

public import TopComb.Elser.Recursion
import Mathlib.Tactic.LinearCombination

/-! # Nucleus complexes and deletion–contraction, arXiv:1905.11330 -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

/-- Reduced Euler characteristic by the marked face sum. The face of a
nucleus with edge set D is the complement of D. Distinct nuclei with the
same complement are counted separately as for the two facets in (3). -/
def Graph.chi (G : Graph V E) (U : Finset V) : ℤ :=
  ∑ W ∈ G.v.powerset, if U ⊆ W then
    ∑ D ∈ G.e.powerset, if G.Nucleus W D then (-1:ℤ)^(#(G.e \ D)+1) else 0
    else 0

/-- Surjections of k labelled marks onto a specified finite vertex set. -/
def sur (k : ℕ) (U : Finset V) := #((maps k U).filter fun f => marks f = U)

theorem beta_chi (G : Graph V E) (U : Finset V) :
    G.beta U = (-1:ℤ)^(#G.e + #G.v) * G.chi U := by
  unfold Graph.beta Graph.chi
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun W _ => ?_
  split
  next h =>
    rw [Graph.weight,mul_sum,mul_sum]
    refine sum_congr rfl fun D hD => ?_
    by_cases hn : G.Nucleus W D
    · rw [ite_eq_left hn,ite_eq_left hn,← pow_add,← pow_add]
      have hd := mem_powerset.mp hD
      have he : #G.e + #G.v + (#(G.e \ D) + 1) =
          #G.v + 1 + #D + 2 * (#G.e - #D) := by
        rw [card_sdiff_of_subset hd]
        have := card_le_card hd
        omega
      rw [he,pow_add _ _ (2 * _),pow_mul]
      norm_num
    simp [hn]
  next h => simp

/-- Theorem 3.4, grouped by the image of a map of marks. -/
theorem euler_formula (G : Graph V E) (k : ℕ) :
    G.els k = (-1:ℤ)^(#G.e+#G.v) * ∑ U ∈ G.v.powerset, (sur k U : ℤ) * G.chi U := by
  rw [els_maps,← sum_fiberwise_of_maps_to (t := G.v.powerset) (g := marks)
    (fun _ h => mem_powerset.mpr (maps_iff.mp h)),mul_sum]
  refine sum_congr rfl fun W hw => ?_
  have he : (maps k G.v).filter (fun f => marks f = W) =
      (maps k W).filter (fun f => marks f = W) := by
    ext f
    simp only [mem_filter,maps_iff]
    exact ⟨fun h => ⟨h.2.le,h.2⟩,fun h => ⟨h.1.trans (mem_powerset.mp hw),h.2⟩⟩
  rw [he,sum_eq_card_nsmul (b := G.beta W) (fun f h => by rw [(mem_filter.mp h).2]),
    nsmul_eq_mul,beta_chi]
  unfold sur
  ring

/-- Theorem 5.2. The edge is not a loop. The combinatorial face sum
continues to satisfy the recurrence without a non-bridge hypothesis. -/
theorem deletion_contraction (ha : e ∈ G.e) (hne : G.l e ≠ G.r e) (hu : U ⊆ G.v) :
    G.chi U = (G.contract e ha hne).chi (U.image (G.q e)) - (G.del e).chi U := by
  have h := beta_rec ha hne hu
  rw [beta_chi,beta_chi,beta_chi] at h
  let r := #(G.e.erase e) + #(G.v.erase (G.l e))
  have h₁ : #G.e + #G.v = r + 2 := by
    have h₁ := card_erase_add_one ha
    have h₂ := card_erase_add_one (G.ends e ha).1
    unfold r
    omega
  have h₂ : #(G.del e).e + #(G.del e).v = r + 1 := by
    change #(G.e.erase e) + #G.v = _
    unfold r
    rw [add_assoc,card_erase_add_one (G.ends e ha).1]
  have h₃ : #(G.contract e ha hne).e + #(G.contract e ha hne).v = r := rfl
  rw [h₁,h₂,h₃,pow_add _ r 2,pow_succ] at h
  apply mul_left_cancel₀ (pow_ne_zero r (by decide : (-1:ℤ) ≠ 0))
  linear_combination h

end TopComb.Elser
